import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s40611 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17114800375) (lf 1022439174357893188) (lf 90117)) (node (lf 125906229469349) (lf 95666437537838) (lf 8560262115688654241824) (lf 125906229469349)) (node (lf 17114325179) (lf 8855274920576303972398) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1144034160575987796) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 16712081633) (lf 8191183108030599725068) (lf 1006739467)) (node (lf 33538393350181) (lf 1135009369605242938) (lf 8191327249606954909756) (lf 33538393350181)) (node (lf 5973352521) (lf 9150512901047276126260) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644005) (lf 8855464099248444571744) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5704687637) (lf 3391797) (lf 6936714443421567451156) (lf 5704687637)) (node (lf 11879686313) (lf 1144037459715145824) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 123151745450038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811083) (lf 1022399588717477908) (lf 811083) (lf 811083))) (node (node (lf 270357) (lf 3375461) (lf 8560262110191096102934) (lf 270357)) (node (lf 11511308765289750265880) (lf 9150422824656682041388) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610110881991) (lf 9298140900131284402234) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 1022425977802244128) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1597575) (lf 136905775456473) (lf 7010402336126691033100) (lf 1597575)) (node (lf 127004935774371) (lf 1144009971319816199) (lf 8560081975002093977638) (lf 127004935774371)) (node (lf 1450145) (lf 1144009971320127534) (lf 1450145) (lf 1450145)) (node (lf 15101321423) (lf 1117024657037197396) (lf 15101321423) (lf 15101321423))) (node (node (lf 1171471) (lf 3293449) (lf 7305586271203111387150) (lf 1171471)) (node (lf 130304812916909) (lf 117656804573268) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663171) (lf 9298122882434240004148) (lf 1663171) (lf 1663171)) (node (lf 131407277777063) (lf 9371981942711529554020) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14429642899) (lf 3473723) (lf 7969786154746709934100) (lf 14429642899)) (node (lf 1482805) (lf 1135033558861054054) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1035947767908483126) (lf 14027448465) (lf 14027448465)) (node (lf 2056363) (lf 1130507970007253012) (lf 2056363) (lf 2056363))) (node (node (lf 14966595727) (lf 3408241) (lf 8191201130125690634266) (lf 14966595727)) (node (lf 94905178115550791936065562) (lf 9150548925446248644652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076770979996205891734) (lf 9372080998813587701818) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811091) (lf 1022418281623388198) (lf 811091) (lf 811091)))) (node (node (node (lf 122887) (lf 1007675) (lf 6936651388628737638412) (lf 122887)) (node (lf 3825606697) (lf 102263507337270) (lf 8191183127821809025072) (lf 3825606697)) (node (lf 13490495683) (lf 9371954891426951331886) (lf 13490495683) (lf 13490495683)) (node (lf 6510338081) (lf 9371954913417183887446) (lf 6510338081) (lf 6510338081))) (node (node (lf 3288473615) (lf 3227927) (lf 8191327224318187470862) (lf 3288473615)) (node (lf 61027123601455) (lf 138547525812308) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062963874826322060) (lf 9298185932829023305780) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 66528037642343) (lf 1022398488668962828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14563877015) (lf 3293511) (lf 7969849205141493235732) (lf 14563877015)) (node (lf 101716973625493) (lf 1144052852743716988) (lf 101716973625493) (lf 101716973625493)) (node (lf 102157552558725185994768402) (lf 1144040757645852726) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072813) (lf 1022425977131155478) (lf 2072813) (lf 2072813))) (node (node (lf 999903581216882830) (lf 3219847) (lf 7969741125347505913888) (lf 999903581216882830)) (node (lf 4094124077) (lf 9371981911925203976236) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930391) (lf 8486484171881704013902) (lf 136904298930391) (lf 136904298930391)) (node (lf 1859763) (lf 1022431476434206768) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1187975) (lf 115457101795695841518534718) (lf 8560009903114404757516) (lf 1187975)) (node (lf 3959791659) (lf 138547391594550) (lf 7010609525898806263864) (lf 3959791659)) (node (lf 127007486173379) (lf 1035926877187260468) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101206689) (lf 9298167939321234718810) (lf 15101206689) (lf 15101206689))) (node (node (lf 14027202705) (lf 3260711) (lf 7969687075554907602964) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 1008926172358901850) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300615) (lf 1026922976333217846) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835915945) (lf 1022398488803180558) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14698373275) (lf 3178841) (lf 7969714098252183502870) (lf 14698373275)) (node (lf 31339772698647) (lf 9371756731943835041836) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 1008908577555513402) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194287) (lf 1022431474957811738) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013887651) (lf 94566925910060) (lf 8191201133424225517600) (lf 12013887651)) (node (lf 139100905971885) (lf 927837185984872494) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245001371) (lf 9372062995410194464846) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712114357) (lf 1022425979681292348) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 155659) (lf 17114783959) (lf 1022439174492110918) (lf 155659)) (node (lf 8412526037914533249156) (lf 95666437783598) (lf 7010555471708161441828) (lf 8412526037914533249156)) (node (lf 12819308721) (lf 8043708253324154880046) (lf 12819308721) (lf 12819308721)) (node (lf 53332690001999) (lf 1117015860944044116) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11476770955) (lf 1144052860462170336) (lf 8191201122429109239820) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 963883579015348302) (lf 8191291221909447508030) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 981883680853753908) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229124) (lf 8855473106447699329120) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 83572884127876) (lf 3359031) (lf 7969732111551181389844) (lf 83572884127876)) (node (lf 16174686353) (lf 1080989263955099748) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 136347495596086) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 1130491477332590612) (lf 1958125) (lf 1958125))) (node (node (lf 4093812749) (lf 3359079) (lf 6789122479731647971354) (lf 4093812749)) (node (lf 16711622837) (lf 9298086849239174463532) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 8855446063959214129210) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177937) (lf 1022439171941974048) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1335443) (lf 16712114361) (lf 6051198665889813790732) (lf 1335443)) (node (lf 8486285992611741450374) (lf 98964972666932) (lf 7010609516003201613862) (lf 8486285992611741450374)) (node (lf 5570601027) (lf 9150548926545760272430) (lf 5570601027) (lf 5570601027)) (node (lf 14967070935) (lf 1144050653250650196) (lf 14967070935) (lf 14967070935))) (node (node (lf 81605370723237347941498886) (lf 3162383) (lf 6936696425724523053070) (lf 81605370723237347941498886)) (node (lf 130304812884109) (lf 123154362794068) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698537163) (lf 8855419039062914973748) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 9372063007504822370404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214797335) (lf 3350935) (lf 7674674278363839266836) (lf 2214797335)) (node (lf 33538930286613) (lf 1144040757645852679) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206729) (lf 1144034160575987766) (lf 15101206729) (lf 15101206729)) (node (lf 7584194661) (lf 1022435872601735188) (lf 7584194661) (lf 7584194661))) (node (node (lf 14966546583) (lf 3359091) (lf 6936714450018637217824) (lf 14966546583)) (node (lf 105015911276699) (lf 9150566939844758159404) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 1117005965339295822) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023669) (lf 1022425978204897318) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1171591) (lf 2056379) (lf 6493947545257412608012) (lf 1171591)) (node (lf 11879653543) (lf 117656670355510) (lf 7305757426680649449520) (lf 11879653543)) (node (lf 1630279) (lf 9371972905825460846638) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 9150621006130030886998) (lf 6510288977) (lf 6510288977))) (node (node (lf 5435957261) (lf 3178785) (lf 6789077440436839301140) (lf 5435957261)) (node (lf 97318524510375) (lf 139647037456468) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 9298194940028278063156) (lf 1695823) (lf 1695823)) (node (lf 66528037642341) (lf 1022407284762116108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12416458905) (lf 3211601) (lf 7969930269934786052116) (lf 12416458905)) (node (lf 134702322458773) (lf 783720898799976492) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569923) (lf 1144050653250650166) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 1044959918186889238) (lf 7584211047) (lf 7584211047))) (node (node (lf 1319065) (lf 3441021) (lf 7674638256163890004000) (lf 1319065)) (node (lf 68723570810925) (lf 9372062976718496792620) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117015867454570696) (lf 9371927887421373104206) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389599349) (lf 1022420481854636088) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1187973) (lf 9408965512754617893054) (lf 6494001588452941152268) (lf 1187973)) (node (lf 11745468587) (lf 139646903238710) (lf 8560136028093227171896) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 1144013269854765108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876195) (lf 9298185953719744233562) (lf 1876195) (lf 1876195))) (node (node (lf 5570256915) (lf 3440941) (lf 6493974571253223391252) (lf 5570256915)) (node (lf 1450033) (lf 1135026961187028997) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1144016568389681206) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063176) (lf 1022407284896333838) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214813717) (lf 3342681) (lf 8191102048734865047574) (lf 2214813717)) (node (lf 93696104730989123407855638) (lf 981879282806997036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721031) (lf 1116994970223018042) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114718415) (lf 1130531060154433562) (lf 17114718415) (lf 17114718415))) (node (node (lf 55528894341157) (lf 981879285692973100) (lf 7674701306558673305632) (lf 55528894341157)) (node (lf 69823216705591) (lf 1008901980485500974) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126020317460381850) (lf 1026938369496236116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1135043461982748852) (lf 1022439173821022268) (lf 1135043461982748852) (lf 1135043461982748852))))) (node (node (node (node (lf 548899) (lf 66527500640313) (lf 1044959922079203408) (lf 548899)) (node (lf 30239724216359) (lf 1035923580733145134) (lf 7674674287159932289060) (lf 30239724216359)) (node (lf 1564833) (lf 9371873826633658515502) (lf 1564833) (lf 1564833)) (node (lf 69825364451415) (lf 1080989262411497556) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476885643) (lf 3416479) (lf 5903624714399380570126) (lf 11476885643)) (node (lf 97318390292645) (lf 1080977169327194190) (lf 7674737355146901635140) (lf 97318390292645)) (node (lf 14564270277) (lf 1080962874132299828) (lf 14564270277) (lf 14564270277)) (node (lf 9003074083391570215076) (lf 9150666047623862812768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1237015) (lf 3522871) (lf 6936723450620822208532) (lf 1237015)) (node (lf 3959857203) (lf 1144039658134208517) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078771784) (lf 1008923970718318646) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1941675) (lf 1022413882368851988) (lf 1941675) (lf 1941675))) (node (node (lf 10805797015) (lf 3539303) (lf 7674566195271317061658) (lf 10805797015)) (node (lf 16711622809) (lf 1026915279752036396) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 8486529196882861523002) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 1022418281489170468) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 106501) (lf 16712016089) (lf 6936642381429482881036) (lf 106501)) (node (lf 1384489) (lf 1008905281503756340) (lf 8191210143922015158310) (lf 1384489)) (node (lf 14161600707) (lf 8855419035764380090414) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 8855419057754612645974) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13892722831) (lf 3293455) (lf 7969714093854136991758) (lf 13892722831)) (node (lf 8707709976289488486540) (lf 131950321729620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415749) (lf 8412724202890844700724) (lf 14027415749) (lf 14027415749)) (node (lf 8781695141208057757862) (lf 9298276032309361573990) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3825410069) (lf 3227973) (lf 7010609506107596963860) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 1144046255673950320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948497) (lf 1117015860944044086) (lf 16174948497) (lf 16174948497)) (node (lf 7315693613) (lf 1022405086409916438) (lf 7315693613) (lf 7315693613))) (node (node (lf 12819030159) (lf 3252619) (lf 7969732118148251156512) (lf 12819030159)) (node (lf 9224227824150620029082) (lf 8855446056262632734764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769429) (lf 8265105228598277226574) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007219) (lf 1044959919260631078) (lf 2007219) (lf 2007219)))) (node (node (node (lf 139271) (lf 16980484285) (lf 6493974566855176880140) (lf 139271)) (node (lf 12416524453) (lf 123154362794038) (lf 8560136023695180660784) (lf 12416524453)) (node (lf 56630687948871) (lf 9372026949020989390894) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738332016672) (lf 9298239994716249522262) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 9731956877) (lf 3178789) (lf 7969669061156398088212) (lf 9731956877)) (node (lf 131403519221927) (lf 1135024762163740677) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784583) (lf 9372026952319524274228) (lf 52232238784583) (lf 52232238784583)) (node (lf 108807751456828358694338600) (lf 1022420478901846028) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269787) (lf 3342673) (lf 8560289130689348747284) (lf 1269787)) (node (lf 9002839869819446395028) (lf 6862999537914772619308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 8265069188806141919290) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735143) (lf 1022408385213284378) (lf 8523735143) (lf 8523735143))) (node (node (lf 1335331) (lf 3383707) (lf 7010591498306157215776) (lf 1335331)) (node (lf 12685107373) (lf 810743596075876398) (lf 12685107373) (lf 12685107373)) (node (lf 9150593986187843141784) (lf 9298167932724164952142) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389566565) (lf 1022425979412856888) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1253521) (lf 2089209) (lf 6789194529629104635916) (lf 1253521)) (node (lf 11745452195) (lf 102263641767994) (lf 8191291218610912624696) (lf 11745452195)) (node (lf 1646665) (lf 8264979113515059462196) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 9298194960918998990938) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3440943) (lf 7305631310497920057364) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 1144034161180262490) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609439695047) (lf 1008919572671742006) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150666052579047833768) (lf 1022420479036063758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812111373) (lf 3473755) (lf 7010609507207108591638) (lf 1812111373)) (node (lf 31339772813337) (lf 1144008871808253996) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232641372183) (lf 8265105217603160948794) (lf 52232641372183) (lf 52232641372183)) (node (lf 1974385) (lf 1022413883174158368) (lf 1974385) (lf 1974385))) (node (node (lf 88255274414894044227608580) (lf 1026915282100977708) (lf 7674728328156437577760) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 1116988373153005614) (lf 12819325103) (lf 12819325103)) (node (lf 794715) (lf 1135024762163740756) (lf 794715) (lf 794715)) (node (lf 8121147479) (lf 1022431477373730878) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1335429) (lf 13872496543862660726840) (lf 5460875833932270125068) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1135002772535476270) (lf 8191210142822503530532) (lf 88859811084653856798556166)) (node (lf 1548449) (lf 1026916379263664174) (lf 1548449) (lf 1548449)) (node (lf 123710025195735) (lf 1080990361923141716) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 9887652990688889487364) (lf 3178761) (lf 7305577264003856629774) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 1144027563506122757) (lf 8560289158177139441734) (lf 103915728511141)) (node (lf 15638143177) (lf 8043744285419708792884) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798886) (lf 9372063005305799114848) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10256777044238889312262) (lf 3309881) (lf 6936768486617095995412) (lf 10256777044238889312262)) (node (lf 12148170899) (lf 1080990363332509798) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 1135024762163740726) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958059) (lf 1022420479438716948) (lf 1958059) (lf 1958059))) (node (node (lf 10805764239) (lf 3391851) (lf 6936768489915630878746) (lf 10805764239)) (node (lf 34638576115739) (lf 1144008871808499756) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116066455) (lf 9298239979323086733370) (lf 135804116066455) (lf 135804116066455)) (node (lf 958547) (lf 1022431475628900388) (lf 958547) (lf 958547)))) (node (node (node (lf 1155205) (lf 9187586568371679461560) (lf 7969660049559096819724) (lf 1155205)) (node (lf 7046766631) (lf 1116991672560844852) (lf 8560226090190170095654) (lf 7046766631)) (node (lf 11953868501719538221060) (lf 8412724199592309817390) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9371954918371161194702) (lf 8486511197877514797142) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7600842263877932630150) (lf 3277077) (lf 7674638246268285353998) (lf 7600842263877932630150)) (node (lf 34637904994347) (lf 136348502523988) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027366541) (lf 9371954894725486215220) (lf 14027366541) (lf 14027366541)) (node (lf 62129454243941) (lf 9372081028500401651824) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5973155865) (lf 3162439) (lf 8191201126827155750932) (lf 5973155865)) (node (lf 103915996995749) (lf 1135043454599921784) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107603027) (lf 1135032458745249846) (lf 6107603027) (lf 6107603027)) (node (lf 16175177901) (lf 1022418280549646358) (lf 16175177901) (lf 16175177901))) (node (node (lf 999887088542466190) (lf 3449251) (lf 7010510433512864399392) (lf 999887088542466190)) (node (lf 1548349) (lf 9150611975841031946284) (lf 1548349) (lf 1548349)) (node (lf 103972048106303450790821912) (lf 9298122896727891165262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023603) (lf 1130506872374657072) (lf 2023603) (lf 2023603)))) (node (node (node (lf 335897) (lf 14093884496544902529118) (lf 7305631306099873546252) (lf 335897)) (node (lf 15637881001) (lf 131950321729590) (lf 8191246178216592326704) (lf 15637881001)) (node (lf 98531217821735768226848774) (lf 837768490630168628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101321425) (lf 9372081014206750490710) (lf 15101321425) (lf 15101321425))) (node (node (lf 10805715085) (lf 3309861) (lf 6789095454835348815892) (lf 10805715085)) (node (lf 131403384938639) (lf 1144031961552699397) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 927843783054671926) (lf 52232104501263) (lf 52232104501263)) (node (lf 128108608659625) (lf 1022431474018287628) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12550627475) (lf 3424597) (lf 6936696430122569564182) (lf 12550627475)) (node (lf 31339772796967) (lf 8264952087519248678956) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852466261) (lf 9298086856935755857978) (lf 7852466261) (lf 7852466261)) (node (lf 8523735087) (lf 1130506870898262042) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476967587) (lf 3506559) (lf 8191183119025716002848) (lf 11476967587)) (node (lf 139100906021037) (lf 8855247898978539700270) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087579) (lf 9298194954321929224270) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 1044959920468590648) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1646745) (lf 16980582625) (lf 8191147079233580695564) (lf 1646745)) (node (lf 12550758539) (lf 1008908580172857402) (lf 7969876248729490063420) (lf 12550758539)) (node (lf 7047028807) (lf 9371783757939645825076) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 9298276025712291807322) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013756563) (lf 3244337) (lf 8560009907512451268628) (lf 12013756563)) (node (lf 132503030849709) (lf 1117015861950873696) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405532684431) (lf 1135020364117164086) (lf 131405532684431) (lf 131405532684431)) (node (lf 892971) (lf 1022431474152505358) (lf 892971) (lf 892971))) (node (node (lf 221197) (lf 3342687) (lf 7674737329858134196246) (lf 221197)) (node (lf 66524279119913) (lf 8043618180232095678508) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038389123694614) (lf 9371909862027747311674) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992432) (lf 1130506871300915232) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 125905692565667) (lf 1135001673023848492) (lf 7969930276531855818784) (lf 125905692565667)) (node (lf 17114325167) (lf 837765193840148526) (lf 17114325167) (lf 17114325167)) (node (lf 8389402709) (lf 1035947767908483156) (lf 8389402709) (lf 8389402709)) (node (lf 8523800631) (lf 1022439173955239998) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 548869) (lf 16712130791) (lf 1044959921273897028) (lf 548869)) (node (lf 125906229502117) (lf 95666571755566) (lf 8560289137286418513952) (lf 125906229502117)) (node (lf 12819341489) (lf 9150422825756193669166) (lf 12819341489) (lf 12819341489)) (node (lf 53332690034775) (lf 1026943867054456916) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1812062219) (lf 2040049) (lf 7010609501709550452748) (lf 1812062219)) (node (lf 26941055082509) (lf 1135009369739460666) (lf 8560289152679581302844) (lf 26941055082509)) (node (lf 7047094345) (lf 9298086853637220974644) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 9150612004428334268512) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 83418980840614172431630340) (lf 3424565) (lf 7010501419716539875348) (lf 83418980840614172431630340)) (node (lf 11879686289) (lf 1035953267547095140) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 125351037141046) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811051) (lf 1130485979774369812) (lf 811051) (lf 811051))) (node (node (lf 4093911053) (lf 3391845) (lf 8560289131788860375062) (lf 4093911053)) (node (lf 11511308765289616048152) (lf 9297996777246626889772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653084887) (lf 9371927876426256826426) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 1022431475360464928) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1204363) (lf 136905775456441) (lf 5534689831825006821388) (lf 1204363)) (node (lf 127005338443943) (lf 1144009971924451374) (lf 6936804525309719674918) (lf 127005338443943)) (node (lf 855787295642878112) (lf 8043744282121173909550) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 17114603743) (lf 1135039055815114836) (lf 17114603743) (lf 17114603743))) (node (node (lf 43433863553039) (lf 3326217) (lf 8191029986742780477454) (lf 43433863553039)) (node (lf 130304007577741) (lf 119855693643860) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794251) (lf 9371909858729212428340) (lf 1794251) (lf 1794251)) (node (lf 135805324288199) (lf 9298240002412830916708) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 963853893275631750) (lf 3506491) (lf 8191147083631627206676) (lf 963853893275631750)) (node (lf 31339638579237) (lf 1135033558995271782) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 1080983764853276726) (lf 123709085573321) (lf 123709085573321)) (node (lf 1663147) (lf 1022424877485293588) (lf 1663147) (lf 1663147))) (node (node (lf 14966841505) (lf 3441009) (lf 7969849208440028119066) (lf 14966841505)) (node (lf 94905178124557991190806554) (lf 9298122878036193493036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061472918) (lf 963883575726997582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811059) (lf 1022420480646676518) (lf 811059) (lf 811059)))) (node (node (node (lf 188423) (lf 2072827) (lf 7969669056758351577100) (lf 188423)) (node (lf 7046832169) (lf 113258623778870) (lf 8560118009296671146032) (lf 7046832169)) (node (lf 15369543875) (lf 8486529190285791756334) (lf 15369543875) (lf 15369543875)) (node (lf 53332690018385) (lf 8486529212276024311894) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957263) (lf 3277079) (lf 5903633724897170210836) (lf 5435957263)) (node (lf 34637770711055) (lf 139646433132549) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756332376204) (lf 9371972909123995729972) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129454243913) (lf 1022399588180606988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805780629) (lf 3342663) (lf 8191210134026410508308) (lf 10805780629)) (node (lf 134702591025317) (lf 1144052852877934716) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 1135039055815114806) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 1022431474689376278) (lf 16980484269) (lf 16980484269))) (node (node (lf 1318945) (lf 3375485) (lf 6789194540624220913696) (lf 1318945)) (node (lf 68723570860077) (lf 9298239971626505338924) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622509721) (lf 8855419053356566134862) (lf 123709622509721) (lf 123709622509721)) (node (lf 1728691) (lf 1022439173015715888) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1253511) (lf 17114783967) (lf 6493992581253686394892) (lf 1253511)) (node (lf 3959808043) (lf 138546787041287) (lf 7305757431078695960632) (lf 3959808043)) (node (lf 127008023044291) (lf 1080962874132054068) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976446263456) (lf 9371954915616207143002) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1204243) (lf 3309863) (lf 8191048004439824875540) (lf 1204243)) (node (lf 8781505959783715651726) (lf 1080983766262743130) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609573945547) (lf 1080966172666970166) (lf 122609573945547) (lf 122609573945547)) (node (lf 136905372803301) (lf 1022399588314824718) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 120409073868947) (lf 3211609) (lf 8191075027137100775446) (lf 120409073868947)) (node (lf 34638307680295) (lf 837764092583657516) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1026922976333430842) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 1022435873004388378) (lf 17114718439) (lf 17114718439))) (node (node (lf 8338730055520019054755) (lf 837764097616855084) (lf 8560136014899087638560) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 95663149203502) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1126021967331868874) (lf 9372081009808703979598) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980549861) (lf 1022431477239513148) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 286731) (lf 16577781975) (lf 1044959921408114758) (lf 286731)) (node (lf 8412526040113556504708) (lf 95666572001326) (lf 8560081973902582349860) (lf 8412526040113556504708)) (node (lf 12819308705) (lf 8265069182209072152622) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701911) (lf 1135030259721961556) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13624254603) (lf 3162371) (lf 8560136003903971360780) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 981897977524863054) (lf 8560226103384309628990) (lf 90673421184014633310388236)) (node (lf 14564270279) (lf 1008905279020630068) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 9150621011627589025888) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 810731505810817156) (lf 3408183) (lf 8560027921910960783380) (lf 810731505810817156)) (node (lf 8855234388183685070992) (lf 1117018060839911524) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192783) (lf 138546787287094) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941731) (lf 1022407285298987028) (lf 1941731) (lf 1941731))) (node (node (lf 172045) (lf 3408231) (lf 6936696432321592819738) (lf 172045)) (node (lf 136901614280873) (lf 963864884029325356) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804250415255) (lf 9150593969139103825978) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175177905) (lf 1044959918857977888) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1597587) (lf 136905641238745) (lf 6124985642184786214924) (lf 1597587)) (node (lf 1035920284480454790) (lf 98965106884660) (lf 8191201136722760400934) (lf 1035920284480454790)) (node (lf 13356277955) (lf 9298122879135705120814) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 1144052852273938516) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9961593105863934074886) (lf 3211535) (lf 7010483402019495477262) (lf 9961593105863934074886)) (node (lf 6936768500368374268044) (lf 125353251864660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 9150566944242804670516) (lf 13893197963) (lf 13893197963)) (node (lf 135805189808295) (lf 9372081021903331885156) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3825410071) (lf 3547567) (lf 7969822183543728963604) (lf 3825410071)) (node (lf 31339638464533) (lf 1144040758250029158) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 1026943867054456886) (lf 16174948553) (lf 16174948553)) (node (lf 8389533805) (lf 1022439171136667668) (lf 8389533805) (lf 8389533805))) (node (node (lf 12819062927) (lf 3391859) (lf 7010501426313609642016) (lf 12819062927)) (node (lf 105015911211163) (lf 9298140892434703007788) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1135020364117213262) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056437) (lf 1022431475763118118) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1237127) (lf 2072701) (lf 6936669403027247153164) (lf 1237127)) (node (lf 12416524455) (lf 119855693643830) (lf 7674692308155511570480) (lf 12416524455)) (node (lf 56630151028807) (lf 9298194936729743179822) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510288929) (lf 9298194958719975735382) (lf 6510288929) (lf 6510288929))) (node (node (lf 3288604689) (lf 3211553) (lf 6936651393026784149524) (lf 3288604689)) (node (lf 97318524510351) (lf 981902375571374166) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139655) (lf 9371981916323250487348) (lf 44535523139655) (lf 44535523139655)) (node (lf 66527500738633) (lf 1022408384273760268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14563942553) (lf 3244369) (lf 8191291198819703324692) (lf 14563942553)) (node (lf 6936804533563976614036) (lf 8264925065921484406828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 1144052852273938486) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 1022405086678351898) (lf 8523751535) (lf 8523751535))) (node (node (lf 1319057) (lf 3473789) (lf 7969786161343779700768) (lf 1319057)) (node (lf 8389107765) (lf 9372080991117006307372) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 8486511193479468286030) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131109) (lf 1022421581366280248) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1253509) (lf 17114833121) (lf 6936723446222775697420) (lf 1253509)) (node (lf 11611234467) (lf 139646432886791) (lf 7674701319752812838968) (lf 11611234467)) (node (lf 8486466154191170060422) (lf 837768492375031860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 9371972930014716657754) (lf 1892579) (lf 1892579))) (node (node (lf 10134659219) (lf 3457325) (lf 6789122476433113088020) (lf 10134659219)) (node (lf 62125695688749) (lf 1135026961791287386) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606508239) (lf 113255335444534) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052579048063144) (lf 1022408384407977998) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214813709) (lf 3359067) (lf 6936768487716607623190) (lf 2214813709)) (node (lf 93696104730988573316399126) (lf 1008900880973873196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 1135009369000935482) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718383) (lf 1022407286104293408) (lf 17114718383) (lf 17114718383))) (node (node (lf 88253503491431971867082756) (lf 981879285827190828) (lf 7969849211738563002400) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 1026916379263418414) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 1035945568885194836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023543) (lf 1044959920737026108) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543863466164312) (lf 1022439175700070488) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1080959577006932014) (lf 8560118002699601379364) (lf 56628540153895)) (node (lf 12685090977) (lf 963865983540953134) (lf 12685090977) (lf 12685090977)) (node (lf 69825364451407) (lf 1117018059967332436) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13624369291) (lf 3514795) (lf 6124985643284297842702) (lf 13624369291)) (node (lf 97318390292621) (lf 1117005966346223694) (lf 8191291226307494019142) (lf 97318390292621)) (node (lf 15638012101) (lf 1116991671688134708) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 9298240000213807661152) (lf 1892455) (lf 1892455))) (node (node (lf 10256632912558071889926) (lf 3178809) (lf 7010510426915794632724) (lf 10256632912558071889926)) (node (lf 3959873587) (lf 1144039658604183652) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502259728) (lf 1035945568885194806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958115) (lf 1130500273425743892) (lf 1958115) (lf 1958115))) (node (node (lf 10805797007) (lf 3211625) (lf 7969714100451206758426) (lf 10805797007)) (node (lf 1116994424494424216) (lf 1080958476085788716) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804653068487) (lf 9298185936127558189114) (lf 135804653068487) (lf 135804653068487)) (node (lf 16174948529) (lf 1022420480512458788) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 172037) (lf 16712016057) (lf 7010429357724455305228) (lf 172037)) (node (lf 2751782949) (lf 1026919680013271092) (lf 8560145025396877279270) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 9150566940944269787182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038159) (lf 9150566962934502342742) (lf 14967038159) (lf 14967038159))) (node (node (lf 11745222795) (lf 3326223) (lf 8191075022739054264334) (lf 11745222795)) (node (lf 8707709974640019669132) (lf 131950455947348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415693) (lf 8855446060660679245876) (lf 14027415693) (lf 14027415693)) (node (lf 9076843046387410583718) (lf 9372063008604333998182) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5972893717) (lf 3260741) (lf 7231970434992514236436) (lf 5972893717)) (node (lf 93091568007182266614972436) (lf 1144046255808168048) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609906933904) (lf 1135030259721961526) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389500973) (lf 1130491477466808342) (lf 8389500973) (lf 8389500973))) (node (node (lf 14966513807) (lf 3375481) (lf 6494001599448057430048) (lf 14966513807)) (node (lf 9224227824150619963546) (lf 9150593961442522431532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865737) (lf 8412679181188222074958) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056439) (lf 828759095103651888) (lf 2056439) (lf 2056439)))) (node (node (node (lf 204817) (lf 1139548161054703804) (lf 6789122472035066576908) (lf 204817)) (node (lf 15637749925) (lf 125353251864630) (lf 7305766433879904206896) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 9298276001523035996206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179345) (lf 9372026971011221946454) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10805715087) (lf 3195173) (lf 5903651739295679725588) (lf 10805715087)) (node (lf 105015240155279) (lf 1135024762768031830) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 9298276004821570879540) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789404901) (lf 1022421578413490188) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3959644179) (lf 3162451) (lf 6125039690877872898070) (lf 3959644179)) (node (lf 9002857884217955877012) (lf 810742496564248620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 8412643141396086767674) (lf 5704933445) (lf 5704933445)) (node (lf 7449927759) (lf 1022413882771505178) (lf 7449927759) (lf 7449927759))) (node (node (lf 2617548835) (lf 3408255) (lf 7305739403486046912544) (lf 2617548835)) (node (lf 16980091067) (lf 8043591159733843034158) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454455960) (lf 9371954909019137376334) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389566549) (lf 1022431476971077688) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1384593) (lf 2089201) (lf 6936768482219049484300) (lf 1384593)) (node (lf 12550791339) (lf 981886982274367546) (lf 7305766440476973973564) (lf 12550791339)) (node (lf 4899528773) (lf 8855274923874838855732) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 9371981937213971415130) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403111059) (lf 3457327) (lf 7674566191972782178324) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 1035951068658057312) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 113813078204559) (lf 1035941170838618166) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052578913616040) (lf 1022421578547707918) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 4093861909) (lf 3490139) (lf 7305757412386998288406) (lf 4093861909)) (node (lf 66524279136309) (lf 7600896322462261133356) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 8855401027962940342330) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722499121) (lf 1022418281220735008) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 95119098552483) (lf 1080958477495304236) (lf 8560172043696106668064) (lf 95119098552483)) (node (lf 1564859) (lf 1135002771930923054) (lf 1564859) (lf 1564859)) (node (lf 8389353557) (lf 1144031961552699476) (lf 8389353557) (lf 8389353557)) (node (lf 8121147447) (lf 972881979761164350) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1138823) (lf 13872496542763149099064) (lf 5903597691702104670220) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1135002772669693998) (lf 8560172045895129923620) (lf 88859811120682653817520134)) (node (lf 12416589985) (lf 1080959575597416494) (lf 12416589985) (lf 12416589985)) (node (lf 15101321435) (lf 1117019159478976596) (lf 15101321435) (lf 15101321435))) (node (node (lf 11610988683) (lf 3211529) (lf 7674512145478718750734) (lf 11610988683)) (node (lf 97318390243469) (lf 1144027563506122759) (lf 8191327260602071187536) (lf 97318390243469)) (node (lf 1663051) (lf 8265105214304626065460) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 9372081019704308629600) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10256777044238822162438) (lf 3359035) (lf 7010555462912068419604) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 1080990363466727526) (lf 12550824099) (lf 12550824099)) (node (lf 14027448521) (lf 1144031961552699446) (lf 14027448521) (lf 14027448521)) (node (lf 1859787) (lf 846758102060990484) (lf 1859787) (lf 1859787))) (node (node (lf 12819112087) (lf 3457387) (lf 7010555466210603302938) (lf 12819112087)) (node (lf 94905178124558541550665770) (lf 8043744281021662281772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571270) (lf 9372026955618059157562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958515) (lf 1022439172210409508) (lf 958515) (lf 958515)))) (node (node (node (lf 1220741) (lf 1024123) (lf 8191020978444014092300) (lf 1220741)) (node (lf 3288670245) (lf 1135006071070359604) (lf 6936804530807277813808) (lf 3288670245)) (node (lf 11953940559313576148996) (lf 8855446057362144362542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3326229) (lf 7010609502809062080526) (lf 1187857)) (node (lf 34637904994343) (lf 138546787287045) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906513037) (lf 8486529193584326639668) (lf 15906513037) (lf 15906513037)) (node (lf 66527500755045) (lf 9372081032898448162936) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268893333) (lf 3211591) (lf 8560136008302017871892) (lf 10268893333)) (node (lf 99517816152213) (lf 1144050653250650117) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 1144039658134208566) (lf 6107619411) (lf 6107619411)) (node (lf 16980484325) (lf 1022420479572934678) (lf 16980484325) (lf 16980484325))) (node (node (lf 999903581619568790) (lf 3473785) (lf 7231871362397781671968) (lf 999903581619568790)) (node (lf 33539064504365) (lf 9298185928430976794668) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584074776) (lf 9371909873022863589454) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056403) (lf 1022421580829409328) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598041) (lf 14093884496544902529086) (lf 7674566187574735667212) (lf 598041)) (node (lf 8560118009301034123428) (lf 136348368306230) (lf 7969930285327948841008) (lf 8560118009301034123428)) (node (lf 118211393167559) (lf 963869282075590708) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101272273) (lf 8412724223781565628506) (lf 15101272273) (lf 15101272273))) (node (node (lf 11879456909) (lf 3162407) (lf 6936669407425293664276) (lf 11879456909)) (node (lf 131404458745999) (lf 1144031961552699399) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 102260219002934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803303) (lf 1022435872064864268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14698111123) (lf 3359063) (lf 7010483406417541988374) (lf 14698111123)) (node (lf 31339772796951) (lf 8855247897879028072492) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385237) (lf 9371873833230728282170) (lf 5973385237) (lf 5973385237)) (node (lf 7449731119) (lf 1022421579353014298) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013838499) (lf 3539327) (lf 7010609512704666730528) (lf 12013838499)) (node (lf 12685058221) (lf 9150395804158429397038) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 9371981930616901648462) (lf 52232909840411) (lf 52232909840411)) (node (lf 7852433461) (lf 1022421581634715708) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1646761) (lf 2072825) (lf 8560081960708442816524) (lf 1646761)) (node (lf 6862972516324592599178) (lf 1026922978548154426) (lf 8191246184813662093372) (lf 6862972516324592599178)) (node (lf 5436416069) (lf 927840484922605620) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 9372063002007264231514) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161240211) (lf 3260721) (lf 6125057704176870785044) (lf 14161240211)) (node (lf 11879702697) (lf 1135030260326170720) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 1144027563506122806) (lf 131406606491791) (lf 131406606491791)) (node (lf 909411) (lf 1022435872199081998) (lf 909411) (lf 909411))) (node (node (lf 499739) (lf 3375457) (lf 8191246163922941165590) (lf 499739)) (node (lf 11511025036863824265240) (lf 8264979109117012951084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110882003) (lf 8265123232001670463546) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510795824) (lf 1022421579755667488) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 125906229436579) (lf 1135001673158066220) (lf 8191291205416773091360) (lf 125906229436579)) (node (lf 2089151) (lf 8043618181331607306286) (lf 2089151) (lf 2089151)) (node (lf 794709) (lf 1080983764853276756) (lf 794709) (lf 794709)) (node (lf 7986798679) (lf 1044959920871243838) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 90119) (lf 16712130775) (lf 1022431477910601798) (lf 90119)) (node (lf 6641602578041397330052) (lf 837765197128482862) (lf 6789194542823244169252) (lf 6641602578041397330052)) (node (lf 12819341473) (lf 9297996778346138517550) (lf 12819341473) (lf 12819341473)) (node (lf 53332690034767) (lf 1035951066443415636) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 9597722763) (lf 2040033) (lf 7674692288364302270476) (lf 9597722763)) (node (lf 33538393350157) (lf 1144016568860000314) (lf 8191237178713918963774) (lf 33538393350157)) (node (lf 7047159881) (lf 9371873829932193398836) (lf 7047159881) (lf 7047159881)) (node (lf 134706081079461) (lf 9298185957018279116896) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 99516071190675) (lf 3473717) (lf 7231862348601457147924) (lf 99516071190675)) (node (lf 16174686381) (lf 1035953267681312868) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 126450682986550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 614443) (lf 1022401787740766228) (lf 614443) (lf 614443))) (node (node (lf 270349) (lf 3424613) (lf 6125039693076896153626) (lf 270349)) (node (lf 12416622761) (lf 9371783753541599313964) (lf 12416622761) (lf 12416622761)) (node (lf 122610110881943) (lf 8412724206189379584058) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194321) (lf 1022435873407041568) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1335435) (lf 136905775325369) (lf 5682263784414951669772) (lf 1335435)) (node (lf 127005338427555) (lf 98964972421172) (lf 7674674288259443916838) (lf 127005338427555)) (node (lf 1597507) (lf 8265105211006091182126) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 1144046255204073556) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9961448974183116652550) (lf 3195149) (lf 6125039686479826386958) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 119855827861588) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 8412697181293080428596) (lf 1663115) (lf 1663115)) (node (lf 135805324288167) (lf 9372026978707803340900) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1253401) (lf 3522875) (lf 6936804515414115024916) (lf 1253401)) (node (lf 31339638579221) (lf 1144040757645852677) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595529) (lf 1117012562409111606) (lf 132505178595529) (lf 132505178595529)) (node (lf 9224444023323630321834) (lf 1022425976996937748) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111055) (lf 3457393) (lf 6493992592248802672672) (lf 10403111055)) (node (lf 103916399648923) (lf 8412697176895033917484) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 981897974504915022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 679987) (lf 1022421580158320678) (lf 679987) (lf 679987)))) (node (node (node (lf 319495) (lf 2089211) (lf 5903651734897633214476) (lf 319495)) (node (lf 7046897705) (lf 8926167094) (lf 7010609521500759752752) (lf 7046897705)) (node (lf 15369576645) (lf 9150611976940543574062) (lf 15369576645) (lf 15369576645)) (node (lf 53332690018337) (lf 9150611998930776129622) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2214731789) (lf 3293463) (lf 6051207677487115059220) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 139646903238740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 129755929673868) (lf 8855473082258443518004) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129454243881) (lf 1022401787203895308) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12416393365) (lf 3457359) (lf 7674737328758622568468) (lf 12416393365)) (node (lf 134702591025301) (lf 783720896786710572) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 1144046255204073526) (lf 14430134467) (lf 14430134467)) (node (lf 1941677) (lf 1022435872735952918) (lf 1941677) (lf 1941677))) (node (node (lf 6509830161) (lf 3391869) (lf 6936768493214165762080) (lf 6509830161)) (node (lf 8389107771) (lf 9372026947921477763116) (lf 8389107771) (lf 8389107771)) (node (lf 136903762043081) (lf 9150566958536455831630) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 1044959919931719728) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1384583) (lf 17114718431) (lf 6789140486433576091660) (lf 1384583)) (node (lf 3959775267) (lf 138547525812278) (lf 7674692312553558081592) (lf 3959775267)) (node (lf 127008023109831) (lf 1116991671687888948) (lf 127008023109831) (lf 127008023109831)) (node (lf 827491) (lf 8486529214475047567450) (lf 827491) (lf 827491))) (node (node (lf 1543675923) (lf 3375405) (lf 6051252713483388846100) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 1080983766396960858) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945543) (lf 1116994970222805046) (lf 122609573945543) (lf 122609573945543)) (node (lf 136904835899593) (lf 1022401787338113038) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 120409073868939) (lf 3227993) (lf 6936723451720333836310) (lf 120409073868939)) (node (lf 34638307581975) (lf 94563637575724) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 1035930175722389562) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040911055) (lf 1022439171539320858) (lf 16040911055) (lf 16040911055))) (node (node (lf 1351717) (lf 837764097751072812) (lf 7231979448788838760480) (lf 1351717)) (node (lf 1564735) (lf 963865983540707374) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 981902372551442516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980549813) (lf 972880880249536572) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548875) (lf 1144050661371723990) (lf 1022435876628267088) (lf 548875)) (node (lf 8412526040113757855876) (lf 1008901982968873006) (lf 6936804524210208047140) (lf 8412526040113757855876)) (node (lf 1564857) (lf 9150512897748741242926) (lf 1564857) (lf 1564857)) (node (lf 69825498701903) (lf 1144037459110920276) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 10403045515) (lf 3195139) (lf 8191210129628363997196) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1008919575289135182) (lf 8191327250706466537534) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 1026919677798547508) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 9298194964217533874272) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 98966046916740) (lf 3424567) (lf 6494001592850987663380) (lf 98966046916740)) (node (lf 1466419) (lf 1135032459349426276) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 139646433132598) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056429) (lf 1022408384810631188) (lf 2056429) (lf 2056429))) (node (node (lf 499733) (lf 3424615) (lf 7010483408616565243930) (lf 499733)) (node (lf 136901614280857) (lf 981879282807242796) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976631495) (lf 9298167921729048674362) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175145169) (lf 1130531060557086752) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1597603) (lf 136905641238713) (lf 6493920523659648335884) (lf 1597603)) (node (lf 1035923583082487942) (lf 963869285229969460) (lf 7674701309857208188966) (lf 1035923583082487942)) (node (lf 14161584323) (lf 8265123225404600696878) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 8265123247394833252438) (lf 14967070927) (lf 14967070927))) (node (node (lf 9961593105863866925062) (lf 3244303) (lf 7305631307199385174030) (lf 9961593105863866925062)) (node (lf 8707709976289488486564) (lf 126452763508820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 9298140896832749518900) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394310) (lf 9298240003512342544486) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5972893719) (lf 3178821) (lf 8191183112428646236180) (lf 5972893719)) (node (lf 33538661720085) (lf 1135039056419192944) (lf 33538661720085) (lf 33538661720085)) (node (lf 16175079633) (lf 1035951066443415606) (lf 16175079633) (lf 16175079633)) (node (lf 7584194605) (lf 1044959918052671508) (lf 7584194605) (lf 7584194605))) (node (node (lf 14966546575) (lf 3424627) (lf 7305649331493499338784) (lf 14966546575)) (node (lf 102816351084699) (lf 9371927868729675431980) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 1144027563506171982) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 1022435873809694758) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1368199) (lf 14020088513050675347516) (lf 7969687071156861091852) (lf 1368199)) (node (lf 15637749927) (lf 119855827861558) (lf 7969840213335401267248) (lf 15637749927)) (node (lf 56630687899719) (lf 9371981913024715604014) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510223393) (lf 9371981935014948159574) (lf 6510223393) (lf 6510223393))) (node (node (lf 5436088337) (lf 3244321) (lf 7010438369321756573716) (lf 5436088337)) (node (lf 105015240155303) (lf 1080981567373705302) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784587) (lf 9150666023434607001652) (lf 52232238784587) (lf 52232238784587)) (node (lf 66527500738601) (lf 1022413881831981068) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14564139161) (lf 3260753) (lf 8560226080294565445652) (lf 14564139161)) (node (lf 9002857885867424759972) (lf 9297942734051098345516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385299) (lf 927843783457488954) (lf 5973385299) (lf 5973385299)) (node (lf 7584211023) (lf 1130491477735243802) (lf 7584211023) (lf 7584211023))) (node (node (lf 1843361) (lf 3539325) (lf 8191147090228696973344) (lf 1843361)) (node (lf 8389107757) (lf 810743594062610478) (lf 8389107757) (lf 8389107757)) (node (lf 1117015867454570648) (lf 8855446074954330406990) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131093) (lf 882806688678707256) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1384581) (lf 2089213) (lf 7010510422517748121612) (lf 1384581)) (node (lf 12550774955) (lf 139647037456438) (lf 7969849224932702535736) (lf 12550774955)) (node (lf 8486466157489772093574) (lf 7896044232040197341236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859779) (lf 8855473103149164445786) (lf 1859779) (lf 1859779))) (node (node (lf 10403094675) (lf 3522861) (lf 6936696429023057936404) (lf 10403094675)) (node (lf 62125695688745) (lf 1135026961187028999) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609573945487) (lf 963883575726948406) (lf 122609573945487) (lf 122609573945487)) (node (lf 8855486620552901755048) (lf 1022413881966198798) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 4093911067) (lf 3391835) (lf 6936804516513626652694) (lf 4093911067)) (node (lf 1515577) (lf 1026915279751790636) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1144016568389894202) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040714415) (lf 1130493677161185312) (lf 16040714415) (lf 16040714415))) (node (node (lf 88255274378863047984037892) (lf 1008900883457245228) (lf 8191210140623480274976) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 1035923578652377134) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510305365) (lf 1080981565829988436) (lf 6510305365) (lf 6510305365)) (node (lf 8523817079) (lf 1022424880303865918) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1138821) (lf 13872496543863466164280) (lf 1044959922616074328) (lf 1138821)) (node (lf 56628540203047) (lf 1080959577141149742) (lf 7010609514903689986084) (lf 56628540203047)) (node (lf 1548473) (lf 981880382318870574) (lf 1548473) (lf 1548473)) (node (lf 69825364418639) (lf 1135032458745249876) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 6493920524759159963662) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1135020364721520718) (lf 8191327255104513048646) (lf 95119232770189)) (node (lf 14564335817) (lf 1135006070466052148) (lf 14564335817) (lf 14564335817)) (node (lf 57731273252903) (lf 9372026976508780085344) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10256777027746147745798) (lf 3227961) (lf 7305658332095684329492) (lf 10256777027746147745798)) (node (lf 12550840499) (lf 1144039658134208519) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226540187664) (lf 1080981565829988406) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056431) (lf 1130504671472320532) (lf 2056431) (lf 2056431))) (node (node (lf 12819112091) (lf 3309929) (lf 8191075029336124031002) (lf 12819112091)) (node (lf 1531963) (lf 1116987273641623596) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9371972912422530613306) (lf 122609976533143) (lf 122609976533143)) (node (lf 8892402629997261095088) (lf 1022421580024102948) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 303109) (lf 16711884985) (lf 7305577262904345001996) (lf 303109)) (node (lf 3288670247) (lf 1035926879268028468) (lf 7969930279830390702118) (lf 3288670247)) (node (lf 1613893) (lf 9298140893534214635566) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 9298140915524447191126) (lf 17114587351) (lf 17114587351))) (node (node (lf 13892706443) (lf 3178773) (lf 6936723447322287325198) (lf 13892706443)) (node (lf 8707709976289488437388) (lf 136347495596037) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624713357) (lf 9150593965840568942644) (lf 13624713357) (lf 13624713357)) (node (lf 9076870067985174806694) (lf 9372081023002843512934) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3825475609) (lf 3293509) (lf 7674692292762348781588) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 1135043453861691397) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 1144037459110920246) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 1022407285433204758) (lf 16175177957) (lf 16175177957))) (node (node (lf 14966841495) (lf 3408249) (lf 6789149504627947126816) (lf 14966841495)) (node (lf 9224218816401005428890) (lf 9298167914032467279916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426865689) (lf 8486466157483194499150) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023651) (lf 1022418282294476848) (lf 2023651) (lf 2023651)))) (node (node (node (lf 335889) (lf 2089087) (lf 6936696424625011425292) (lf 335889)) (node (lf 12416589993) (lf 126452763508790) (lf 8191210149419573297200) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 9372062977818008420398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321433) (lf 9298276023513268551766) (lf 15101321433) (lf 15101321433))) (node (node (lf 11879456911) (lf 3227941) (lf 6051225691885624573972) (lf 11879456911)) (node (lf 96218744414351) (lf 1135024762163740679) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784527) (lf 9372062981116543303732) (lf 52232238784527) (lf 52232238784527)) (node (lf 136904835916005) (lf 1022424876948422668) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6107389979) (lf 3277139) (lf 6493974572352735019030) (lf 6107389979)) (node (lf 9002857885867424645268) (lf 7896017206044386557996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 8855364999165921312826) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 1022418280818081818) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885984291) (lf 3441023) (lf 7674674284960909033504) (lf 2885984291)) (node (lf 103916399665325) (lf 8264952088618760306734) (lf 103916399665325) (lf 103916399665325)) (node (lf 1794139) (lf 9298185947122674466894) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 972878681226281016) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1646737) (lf 2089185) (lf 7010555458514021908492) (lf 1646737)) (node (lf 11745452171) (lf 981886982408585274) (lf 7969849227131725791292) (lf 11745452171)) (node (lf 5436416071) (lf 9150422829054728552500) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 9298239996915272777818) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013723795) (lf 3522863) (lf 7969714097152671875092) (lf 12013723795)) (node (lf 11216124826914660876304) (lf 1080987064931844192) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439694991) (lf 1080977167783411766) (lf 122609439694991) (lf 122609439694991)) (node (lf 909421) (lf 1022424877082640398) (lf 909421) (lf 909421))) (node (node (lf 221205) (lf 3539291) (lf 7674701301061115166742) (lf 221205)) (node (lf 66524279136297) (lf 837764094328520748) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151126) (lf 9150548933142830039098) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129454063665) (lf 1130504672277626912) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125905424130211) (lf 1080958476085460999) (lf 7674737335355692335136) (lf 125905424130211)) (node (lf 17114325179) (lf 1144009971319881774) (lf 17114325179) (lf 17114325179)) (node (lf 745557) (lf 1008926169741606996) (lf 745557) (lf 745557)) (node (lf 8523800679) (lf 1022435875420307518) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1204359) (lf 16712130777) (lf 6124958620587021942796) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1144009971319816197) (lf 6789194543922755797030) (lf 88859811120685952419553286)) (node (lf 1515697) (lf 1116988373153251374) (lf 1515697) (lf 1515697)) (node (lf 123710025162959) (lf 1135033558256894036) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 11611021453) (lf 3227913) (lf 8191020979543525720078) (lf 11611021453)) (node (lf 130304007577765) (lf 1144027564110495822) (lf 8560262142076933308496) (lf 130304007577765)) (node (lf 6107553867) (lf 8855401024664405458996) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563297027211302) (lf 9150621013826612281444) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 118207768879251) (lf 3391803) (lf 7305703368091958116372) (lf 118207768879251)) (node (lf 12550824083) (lf 1117019160351539302) (lf 12550824083) (lf 12550824083)) (node (lf 15101206735) (lf 1008926169741606966) (lf 15101206735) (lf 15101206735)) (node (lf 1859755) (lf 855765299705135124) (lf 1859755) (lf 1859755))) (node (node (lf 14966595735) (lf 3285391) (lf 7010609509406131847194) (lf 14966595735)) (node (lf 94905178124558541550665754) (lf 8265105209906579554348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191327264458147414166) (lf 9298276008120105762874) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 1044959919126413348) (lf 974947) (lf 974947)))) (node (node (node (lf 1351813) (lf 1040507) (lf 8559955859918876213260) (lf 1351813)) (node (lf 3825541157) (lf 1144013269854748677) (lf 7010591507102250238000) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 9150593962542034059310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 9150593984532266614870) (lf 6510338137) (lf 6510338137))) (node (node (lf 1140973581) (lf 3162391) (lf 8191201123528620867598) (lf 1140973581)) (node (lf 26941189316623) (lf 138547391594580) (lf 26941189316623) (lf 26941189316623)) (node (lf 129756332376260) (lf 8855464075059188760628) (lf 129756332376260) (lf 129756332376260)) (node (lf 57731273498697) (lf 124805710831654) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805780631) (lf 3227975) (lf 7305766418486741418004) (lf 10805780631)) (node (lf 103916265447589) (lf 1144050653720461432) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586627) (lf 1117019159478976566) (lf 6107586627) (lf 6107586627)) (node (lf 1941733) (lf 1022421579084578838) (lf 1941733) (lf 1941733))) (node (node (lf 999903581619568782) (lf 3539321) (lf 7305658338692754096160) (lf 999903581619568782)) (node (lf 4094124085) (lf 9371972904725949218860) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297449857048) (lf 8265123242996786741326) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056371) (lf 1022424879364341808) (lf 2056371) (lf 2056371)))) (node (node (node (lf 598057) (lf 14093884496544902398014) (lf 7969714092754625363980) (lf 598057)) (node (lf 1400875) (lf 136348502523958) (lf 8191291214212866113584) (lf 1400875)) (node (lf 127007486189767) (lf 981883680853508148) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709622460577) (lf 8855446081551400173658) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14026940557) (lf 3211559) (lf 7305604288900155785236) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 1144031962157006934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 981886979388424246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789404841) (lf 1022439170599796748) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12550627467) (lf 3424599) (lf 7305631311597431685142) (lf 12550627467)) (node (lf 34638441930791) (lf 9150395803058917769260) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 963872580610719802) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 1022424877887946778) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476983971) (lf 783720902088310828) (lf 7674692299359418548256) (lf 11476983971)) (node (lf 16980091061) (lf 9297969756748374245422) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825607806998102042) (lf 9298239990318203011150) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980582645) (lf 1130507972691607612) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 7379454317793767374980) (lf 2072817) (lf 7231952416195958210572) (lf 7379454317793767374980)) (node (lf 1417261) (lf 1080966174076698682) (lf 7969930291925018607676) (lf 1417261)) (node (lf 5973286981) (lf 8412643138097551884340) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132901) (lf 9372081016405773746266) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7748434236364146507923) (lf 3309873) (lf 6493992585651732906004) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 1135030260460388448) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 117653516222518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909387) (lf 1022439170734014478) (lf 909387) (lf 909387))) (node (node (lf 2214764557) (lf 3440993) (lf 8191291199919214952470) (lf 2214764557)) (node (lf 11511308765289750364184) (lf 8412553061706957799468) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 119311441748167) (lf 8855419042361449857082) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488242360368) (lf 1130507970812559392) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99517413531813) (lf 1144008872278605868) (lf 8560226086891635212320) (lf 99517413531813)) (node (lf 12819325103) (lf 8264979110216524578862) (lf 12819325103) (lf 12819325103)) (node (lf 1024097) (lf 1117012562409111636) (lf 1024097) (lf 1024097)) (node (lf 7986798647) (lf 1022425980218163268) (lf 7986798647) (lf 7986798647)))))) (node (node (node (node (node (lf 286727) (lf 17114783975) (lf 1022435875957178438) (lf 286727)) (node (lf 8412490009117514285188) (lf 927837189676056622) (lf 6936768495413189017636) (lf 8412490009117514285188)) (node (lf 1564861) (lf 9371783754641110941742) (lf 1564861) (lf 1564861)) (node (lf 69825498701915) (lf 1080987063388209236) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 10403029131) (lf 1974497) (lf 7969840193544191967244) (lf 10403029131)) (node (lf 33538124849165) (lf 113258623828046) (lf 7969930293024530235454) (lf 33538124849165)) (node (lf 13490512069) (lf 963869282075836468) (lf 13490512069) (lf 13490512069)) (node (lf 130307497435301) (lf 9371972933313251541088) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 810731505810817156) (lf 3522869) (lf 7674584206371291693076) (lf 810731505810817156)) (node (lf 16174686377) (lf 1080989263820882020) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 131948912214070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 109412288176133264657432618) (lf 1022405086275698708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 499745) (lf 3457381) (lf 6493974574551758274586) (lf 499745)) (node (lf 12416622745) (lf 8043708252224643252268) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 8486511182484352008250) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194289) (lf 999887084851019808) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1597579) (lf 16712114393) (lf 5903624713299868942348) (lf 1597579)) (node (lf 783718705347707014) (lf 837768495663366196) (lf 8560118003799113007142) (lf 783718705347707014)) (node (lf 4765294659) (lf 8855401021365870575662) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 1135043453861691476) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9961593089371192508422) (lf 3244301) (lf 6493974567954688507918) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 123154228576340) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 8486484157588052852788) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 9298276031209849946212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1677910037) (lf 3162431) (lf 7010591491709087449108) (lf 1677910037)) (node (lf 33538930286629) (lf 1144040758115811430) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353743) (lf 1135026961187029046) (lf 132506252353743) (lf 132506252353743)) (node (lf 1941613) (lf 1022431474555158548) (lf 1941613) (lf 1941613))) (node (node (lf 12819062935) (lf 3482023) (lf 6789140497428692369440) (lf 12819062935)) (node (lf 103916399583387) (lf 8855419034664868462636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1008919572671791182) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 1022424878693253158) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 581639) (lf 2056411) (lf 6051225687487578062860) (lf 581639)) (node (lf 11342766245) (lf 9060384822) (lf 7231970450385677025328) (lf 11342766245)) (node (lf 1026930679425286276) (lf 9298185929530488422446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332689952801) (lf 9298185951520720978006) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288473613) (lf 3326231) (lf 6124994653782087483412) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 139646433132551) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 129756332327052) (lf 9150620987438333214772) (lf 129756332327052) (lf 129756332327052)) (node (lf 66527500755017) (lf 1022405085738827788) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14563877013) (lf 3178833) (lf 8191246162823429537812) (lf 14563877013)) (node (lf 103915996881045) (lf 6862972516317008347180) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1135043453861691446) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1022439171270885398) (lf 1957999) (lf 1957999))) (node (node (lf 1297089471455625232) (lf 3416479) (lf 7010555469509138186272) (lf 1297089471455625232)) (node (lf 4094074925) (lf 9298276000423524368428) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043033) (lf 9298140911126400680014) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 846777891659677752) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1646727) (lf 17114587327) (lf 7010501415318493364236) (lf 1646727)) (node (lf 3959775243) (lf 139646432886789) (lf 8191201146618365050936) (lf 3959775243)) (node (lf 7896134315035445444742) (lf 1135006070465806388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843875) (lf 9150612001129799385178) (lf 843875) (lf 843875))) (node (node (lf 1812127763) (lf 3391789) (lf 6125039689778361270292) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 1117012563415990362) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967751) (lf 1135009369000722486) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835899561) (lf 1022405085873045518) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 981886983751221386) (lf 3277145) (lf 7674593214670058078230) (lf 981886983751221386)) (node (lf 93696104730989123407855654) (lf 963864884029079596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587159) (lf 1080966172667183162) (lf 48934106587159) (lf 48934106587159)) (node (lf 16040911023) (lf 1044959918455324698) (lf 16040911023) (lf 16040911023))) (node (node (lf 55528894308389) (lf 94566926155820) (lf 7305766425083811184672) (lf 55528894308389)) (node (lf 34638576148527) (lf 981880382318624814) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021967331803290) (lf 1008923970718318676) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16443547829) (lf 1022435875286089788) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286739) (lf 2039929) (lf 1022439175163199568) (lf 286739)) (node (lf 1368103) (lf 1026916381478387758) (lf 7231952429390097743908) (lf 1368103)) (node (lf 1564849) (lf 9298086850338686091310) (lf 1564849) (lf 1564849)) (node (lf 52232909938767) (lf 1035953265466703956) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11476787339) (lf 3326211) (lf 8191327223218675843084) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1026933973798649934) (lf 8560289153779092930622) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 1035926877187506228) (lf 14027399365) (lf 14027399365)) (node (lf 9003056068993060733092) (lf 9371981940512506298464) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 98966248267908) (lf 3473719) (lf 6789149498030877360148) (lf 98966248267908)) (node (lf 3691421747) (lf 1135032459483644004) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 981902372551442486) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941707) (lf 1130494775867523092) (lf 1941707) (lf 1941707))) (node (node (lf 499725) (lf 3457383) (lf 7305631313796454940698) (lf 499725)) (node (lf 16711622825) (lf 1008900880974118956) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 9371954898024021098554) (lf 122609976631447) (lf 122609976631447)) (node (lf 16175145137) (lf 1022408385884373028) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 7158066364012550996100) (lf 136905641107641) (lf 6789068428839538032652) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 981883683739484212) (lf 7969849215037097885734) (lf 1035923583015338118)) (node (lf 13624729795) (lf 8486484154289517969454) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 8412697199984778100822) (lf 17114587355) (lf 17114587355))) (node (node (lf 11745239183) (lf 3260687) (lf 7674566188674247294990) (lf 11745239183)) (node (lf 8707655931444491223180) (lf 126452897726548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 9371927873127721943092) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394278) (lf 9372026979807314968678) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214797333) (lf 3195205) (lf 8560117993903508357140) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 1135039056553410672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 1080987063388209206) (lf 15101206673) (lf 15101206673)) (node (lf 8389501029) (lf 1022401787874983958) (lf 8389501029) (lf 8389501029))) (node (node (lf 14966841499) (lf 3539315) (lf 7674584212968361459744) (lf 14966841499)) (node (lf 9224227824150620029098) (lf 8412724198492798189612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882073) (lf 8043744299713359953998) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007251) (lf 1022439172344627238) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1630343) (lf 16980549821) (lf 8191048000041778364428) (lf 1630343)) (node (lf 11879653541) (lf 123154228576310) (lf 8191201142220318539824) (lf 11879653541)) (node (lf 56630151012419) (lf 9298239972726016966702) (lf 56630151012419) (lf 56630151012419)) (node (lf 53332287299617) (lf 9150666042126304673878) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5436219409) (lf 3277089) (lf 7674521155976508391444) (lf 5436219409)) (node (lf 97318524477583) (lf 1117010364392734806) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139599) (lf 9298239976024551850036) (lf 44535523139599) (lf 44535523139599)) (node (lf 108807456308923179341512744) (lf 1022418279878557708) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7969822190145161576596) (lf 3293521) (lf 8191327227616722354196) (lf 7969822190145161576596)) (node (lf 9002857885867424759956) (lf 9371729710346070769708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 8043708259921224646714) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584210991) (lf 1022407285701640218) (lf 7584210991) (lf 7584210991))) (node (node (lf 15100813457) (lf 3359103) (lf 6936804522011184791584) (lf 15100813457)) (node (lf 12685107381) (lf 6862999539014284247086) (lf 12685107381) (lf 12685107381)) (node (lf 1117012018962432152) (lf 9150593980134220103758) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131061) (lf 1022424879901212728) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1646725) (lf 17114800369) (lf 7969741114352389636108) (lf 1646725)) (node (lf 11611234443) (lf 102263507550266) (lf 8191246182614638837816) (lf 11611234443)) (node (lf 8486466157489704943750) (lf 8043618184630142189620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 9150621008329054142554) (lf 1859747) (lf 1859747))) (node (node (lf 12013707411) (lf 3408175) (lf 7010483405318030360596) (lf 12013707411)) (node (lf 62125695688721) (lf 1135026961925505114) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405666967695) (lf 981897974504865846) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150634525732254580904) (lf 1022418280012775438) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 270363) (lf 3440987) (lf 7674674279463350894614) (lf 270363)) (node (lf 31339772813353) (lf 1135001672419295276) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641470535) (lf 8043744288718243676218) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762097385646) (lf 1022408385615937568) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88255274414891845003001860) (lf 1026915281966759980) (lf 8560145022098342395936) (lf 88255274414891845003001860)) (node (lf 1432213954964668462) (lf 1080959575597170734) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 8389402715) (lf 1117010363385823316) (lf 8389402715) (lf 8389402715)) (node (lf 8121147495) (lf 1022425979815510078) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1204357) (lf 13872496543863466033208) (lf 1044959923018727518) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1116988374025961518) (lf 7674692301558441803812) (lf 88858040197222780681601030)) (node (lf 1548465) (lf 1008901980485746734) (lf 1548465) (lf 1548465)) (node (lf 12913153249393756520526) (lf 1144039658134208596) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 1155085) (lf 3383707) (lf 7010429358823966933006) (lf 1155085)) (node (lf 103915460059277) (lf 1135020364855738446) (lf 8560262136579375169606) (lf 103915460059277)) (node (lf 15638077641) (lf 1144013269855010868) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798918) (lf 9298276029010826690656) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84023517546404981246148614) (lf 3277113) (lf 7674593213570546450452) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 1144039658738401380) (lf 12148170915) (lf 12148170915)) (node (lf 12396716473473078771728) (lf 1117010363385823286) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1958091) (lf 846758100450377748) (lf 1958091) (lf 1958091))) (node (node (lf 14966595739) (lf 3359083) (lf 8560009910810986151962) (lf 14966595739)) (node (lf 34638710399003) (lf 1135001672419541036) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068439) (lf 9298194943326812946490) (lf 135804653068439) (lf 135804653068439)) (node (lf 974965) (lf 1022424878559035428) (lf 974965) (lf 974965)))) (node (node (node (lf 565253) (lf 136904835801273) (lf 7674512144379207122956) (lf 565253)) (node (lf 3825541159) (lf 1080962875541815348) (lf 8191291208715307974694) (lf 3825541159)) (node (lf 55531042054213) (lf 9371927869829187059758) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587343) (lf 9371927891819419615318) (lf 17114587343) (lf 17114587343))) (node (node (lf 13892968591) (lf 3195157) (lf 6936768483318561112078) (lf 13892968591)) (node (lf 1433647) (lf 136348368306260) (lf 1433647) (lf 1433647)) (node (lf 15906513093) (lf 9298167918430513791028) (lf 15906513093) (lf 15906513093)) (node (lf 1908841) (lf 9298276037806919712880) (lf 1908841) (lf 1908841))) (node (node (lf 5972959257) (lf 3342661) (lf 7969840197942238478356) (lf 5972959257)) (node (lf 101716973740197) (lf 1135043454465704056) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1035953265466703926) (lf 5839167571) (lf 5839167571)) (node (lf 1974509) (lf 1022408384944848918) (lf 1974509) (lf 1974509))) (node (node (lf 855771900466610318) (lf 3424633) (lf 6936723457217891975200) (lf 855771900466610318)) (node (lf 9224227823600260169882) (lf 9371954890327439704108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103971162662587912732344344) (lf 9150548944137946316878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023635) (lf 1022420481317765168) (lf 2023635) (lf 2023635)))) (node (node (node (lf 598033) (lf 69826975096895) (lf 7010483400919983849484) (lf 598033)) (node (lf 15637815465) (lf 126452897726518) (lf 7969876242132420296752) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 9372062999808240975958) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14026940559) (lf 3260709) (lf 6493947549655459119124) (lf 14026940559)) (node (lf 105015105872015) (lf 1135024762902249558) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 9372080995515052818484) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108608659657) (lf 1022425976460066828) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 50031738707979) (lf 3391829) (lf 6789122477532624715798) (lf 50031738707979)) (node (lf 34638441930803) (lf 8043591158634331406380) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385285) (lf 9150512904345811009594) (lf 5973385285) (lf 5973385285)) (node (lf 8523735119) (lf 1022420479841370138) (lf 8523735119) (lf 8523735119))) (node (node (lf 11208532131) (lf 3473791) (lf 7969822190140798730272) (lf 11208532131)) (node (lf 139100906021045) (lf 8412526041208705155118) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087627) (lf 9150621001731984375886) (lf 6376087627) (lf 6376087627)) (node (lf 7852564565) (lf 1022439173552586808) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1384601) (lf 16980582641) (lf 7674638245168773726220) (lf 1384601)) (node (lf 12550758563) (lf 1008908580038639674) (lf 8191210156016643063868) (lf 12550758563)) (node (lf 5973286983) (lf 9297996781644673400884) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 9372026973210245202010) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161207443) (lf 3178801) (lf 8191075026037589147668) (lf 14161207443)) (node (lf 11879702701) (lf 1117015861816655968) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 1117005965339246646) (lf 122609439662223) (lf 122609439662223)) (node (lf 893003) (lf 1022425976594284558) (lf 893003) (lf 893003))) (node (node (lf 4093861901) (lf 3318163) (lf 8560145016600784257046) (lf 4093861901)) (node (lf 66524279136281) (lf 7896044227642150830124) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511405016791359471638) (lf 9298122885732774887482) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510992464) (lf 1022420480244023328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99517413499043) (lf 1116987274514333740) (lf 8191246169420499304480) (lf 99517413499043)) (node (lf 1564847) (lf 7600896323561772761134) (lf 1564847) (lf 1564847)) (node (lf 1024091) (lf 1026940568519524436) (lf 1024091) (lf 1024091)) (node (lf 8523800663) (lf 999903577525436478) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1335431) (lf 16712130745) (lf 6493893502061884063756) (lf 1335431)) (node (lf 96218610196643) (lf 1144009971790233646) (lf 6936768496512700645414) (lf 96218610196643)) (node (lf 1515681) (lf 1135002771931168814) (lf 1515681) (lf 1515681)) (node (lf 15101321431) (lf 1144040757645852756) (lf 15101321431) (lf 15101321431))) (node (node (lf 774698310208405636) (lf 3260681) (lf 5903633721598635327502) (lf 774698310208405636)) (node (lf 103915728511117) (lf 117656670355540) (lf 8560289168072744091736) (lf 103915728511117)) (node (lf 1695947) (lf 9150548929844295155764) (lf 1695947) (lf 1695947)) (node (lf 131407277777095) (lf 9298194966416557129828) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429659287) (lf 3440955) (lf 7674638249566820237332) (lf 14429659287)) (node (lf 837768498751226002) (lf 1117019160485757030) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16174948559) (lf 1026940568519524406) (lf 16174948559) (lf 16174948559)) (node (lf 2056395) (lf 1022421578950361108) (lf 2056395) (lf 2056395))) (node (node (lf 12819112079) (lf 3375473) (lf 7674692296060883664922) (lf 12819112079)) (node (lf 94905178124558541550600218) (lf 8855401020266358947884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061571222) (lf 9372062984415078187066) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974899) (lf 1022413883576811558) (lf 974899) (lf 974899)))) (node (node (node (lf 1613957) (lf 1007707) (lf 5903633720499123699724) (lf 1613957)) (node (lf 7046766629) (lf 1144013270325116980) (lf 7231952435987167510576) (lf 7046766629)) (node (lf 11953940565910847266820) (lf 9298167915131978907694) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510338129) (lf 9298167937122211463254) (lf 6510338129) (lf 6510338129))) (node (node (lf 2214731791) (lf 3211543) (lf 7969930266636251168782) (lf 2214731791)) (node (lf 34637904994319) (lf 138546787287047) (lf 34637904994319) (lf 34637904994319)) (node (lf 114362766885004) (lf 9150611980239078457396) (lf 114362766885004) (lf 114362766885004)) (node (lf 57731273498665) (lf 1022395190134030348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12416393367) (lf 3260743) (lf 7674701299961603538964) (lf 12416393367)) (node (lf 103916265447573) (lf 1144050653250650119) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 1135033558256894006) (lf 6107586579) (lf 6107586579)) (node (lf 15906676909) (lf 1022424877619511318) (lf 15906676909) (lf 15906676909))) (node (node (lf 999903581619536014) (lf 3187075) (lf 7674593220167616217120) (lf 999903581619536014)) (node (lf 68723570860085) (lf 9298194935630231552044) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509769) (lf 8412697195586731589710) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859795) (lf 1022425978875985968) (lf 1859795) (lf 1859795)))) (node (node (node (lf 79791760605869320014184452) (lf 14093884496544365527102) (lf 8191075021639542636556) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 138546787041285) (lf 8191327243009885143088) (lf 3154485291)) (node (lf 118211393151171) (lf 1008905279020384308) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101272225) (lf 9150593986731289870426) (lf 15101272225) (lf 15101272225))) (node (node (lf 14027071633) (lf 3227943) (lf 7674539170375017906196) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 1008926172224684122) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929432590) (lf 1008908577555300406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835915977) (lf 1044959917515800588) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14698111115) (lf 3473751) (lf 7674566193072293806102) (lf 14698111115)) (node (lf 34638441930775) (lf 9297969755648862617644) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704818709) (lf 981886979388637242) (lf 5704818709) (lf 5704818709)) (node (lf 16175194319) (lf 1022425977399590938) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013854883) (lf 810742499852582956) (lf 7969840204539308245024) (lf 12013854883)) (node (lf 16980091053) (lf 9371756733043346669614) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 9298276019115222040654) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712114405) (lf 1022424880169648188) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1138699) (lf 2072801) (lf 7969822179145682452492) (lf 1138699)) (node (lf 26941055131685) (lf 1116994971095728186) (lf 8191291220809935880252) (lf 26941055131685)) (node (lf 7047028805) (lf 8855364995867386429492) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 8486529217773582450784) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1220629) (lf 3375413) (lf 6789140490831622602772) (lf 1220629)) (node (lf 16174686383) (lf 1144037459580928096) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 119852807913526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909355) (lf 1044959917650018318) (lf 909355) (lf 909355))) (node (node (lf 4093911061) (lf 3490145) (lf 8560226081394077073430) (lf 4093911061)) (node (lf 94300641405253634983526424) (lf 8855274919476792344620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748119) (lf 9150566947541339553850) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 1022424878290599968) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 125905692598437) (lf 810743599364210734) (lf 8191327234213792120864) (lf 125905692598437)) (node (lf 140200551866543) (lf 8412553062806469427246) (lf 140200551866543) (lf 140200551866543)) (node (lf 1024085) (lf 1135026961187029076) (lf 1024085) (lf 1024085)) (node (lf 7986667575) (lf 1022435875822960708) (lf 7986667575) (lf 7986667575)))))))
set_option maxRecDepth 524288 in
private def p40611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50166de86151c59372671b86091b91500e305860d1b5d500648a88f8a7ff0fb460253ef99ce4fbc6a553fd86220c4c633490d937224329fdc7d9135b26e44d687a69203271c48053f9937e22a24b2c96527ef26c44664309a7ee0c2471a53f78c2218546e353f5931e24829f9c3e71a95257e3fd857312be1a5a4a4c949114b270445253f187d24fbe1f58bf2a7db0f0c1df89dea7d7037c03e53e991a6226a9f3c5bd113f017c44f8966a7cb012417348d59362235258bcb13162e01f29f1c0d700f94f860a6807ca5a71d643fb92d28613184c6dc430786120c1c03e53df8ec20b8a9eec5430862119a9edc8470ed212a443487b70bc54f3642385e70bca1c5c9e653d9a78e17a4392854b0a9209bc135802ea7af21041f4897ea7ab098413281ea92bb26e44ae53d3925624929adc2f705bd263e4d3898e98eb21041f4935a98cb319463a49cf939e246c42dc83d10b61e7c1cd53d1a5c2270a9e7c77905d20b7a9e6c7b710d14f2e9bd8724a6bb199c9ae53c98fea1d4442c53c78e361efc2f453c588a21a5a9e1c51f0a014f06249807ca54b212495183b5254a0c6c18e9388a77f227c02f52a390921c8c13b8279254524564d88914923325dc48c53bd8d4e1bba44bc89711c9266e3a588588e0f266c38353bb8e7212a49cd53b98ec20b7a9c3c8490f860c6c18e93870bd54ede2ad928ca76b21242f287c3076d27163e98c92912322444e253b3912e270c42653b1909209cc1f883b2a75f09cc39253ad86360c749c28724a75702dc2815399a73225729d4c84904e60ffc3b583af0f7221a24b5c9d112d5217e41e885ea74f212413c816507694e963ab885e90a7212442953238ebe4c8a4bfc7f910b9224e449897ea7471d2c3fc88588b9b215444445c98b9201e42e653a190921004434537990924de29cfc84902c24dda2d1c21f05cd16762d187b70b394e763ac883d0ff20fb442d539b8ebe1c929ccc9b913a94e5e25584a7005d4d4e2549352a72b20f43fa875110b51a76333869ca727127c9b75391849a091c345538f8cd619bc1144997912e265c383538d8e0e270c4e8899692e7224c4b9538b938e25b29c4c4af270f12b40175385894a128401752dda5ba25b29c1c3d90e860ab29c0ccb510fe334a9bfc6b90d314df64c689d4a6f719b4337802ea6f30fcc1db53778a8618a42f553758fee185442c5373938a271c4d05371a54e267a9b7c74526454db63a5936b907a216a9b4c6690fc61cec345536783be08ba9b2c0b704e60ff41714c6587d2319247ad34d139d225644a88f491e323c44c6c9b913194d8e13182c4a6c3097c17582c4a6bf1c6438a83d3075d26664cc8706a6bb114434e495f931e269c4af52d3907e098c1f5815525a621829adc31307354d66131831307454d5e29b8572a6ab1c5c38a85e2a69f1c4c384934ea6a7150c2f14859907a21629a8c5090eed4d3e3f1868aa69b27444e148f3934e23ca9a5c2270ece08aa9a4c04d044e1d9c97d53478702017c48b889f933a227a9a2c42b08d10d5601e824703ae08221a5c34b0f620d5204fc039053e027a9a1c5430bc94d0607880ef0f894cfe18a83aea67b00ec3f0810ea6771ee43e1859aa67315ec2c187c4a66f00ec0a2807ca66b1a9c246930e8d5319ac3548724a667075c103820526631f9c1a7532f83ae081a996c34f06961f843f382530ddd4cae027842f093e119a994d1e708f247ba8f9c249048e0ab28f8d1f123e611ec8fe53278e7a1cdc376532583ba09ea8f8c48308fe47c2278c4f10dd611b423584e5085612f2375c487091212f2278c4f10dd54c8e424826d0e494c863b2931f893e1c92987c04d261d4c76026824b00f9041e0768106a63709041bd53198bc21c9298bc0ed028a041a98ac84725fa4c4e13487452623128c392530f845600b4235530d8b2616343e2530b891213942995309809e123403e530787261b541045305854a4bf2981c0ed0682041a980d2fd0e8a0ab297fc49710661e3437852fd8072027a469c9c111a54bde02692f6a5f7091c97d440b8816106c2099244a5f701340eb822aa5f30b3400252f78456006403e4005809a09241164001801a0014000805f08a6226449cc9bf12714bd6294807ca5e70e3c1c8807ca5e3125c03e52ef935a26e448f52ed82c24bae1f992d6a5d303ac08652e780e2172a972c76d0a0d4b8e0ad815f005d4b864e8891aa5bf20f418987f907464b0442d52dd9122274a950d2a10bd54b6e22f802ea5b317ec70c52d7909209b41e883b2a5ab20f41f5875904c6217c969d2c1073d4ad633287d90e624ad2968c31506a54b3e334868890a70ec41d987b10e22214a966c847094617a2965c8430e82128c42987af0bd14b261e381e9258f040488052c587120d3a4bdd2a712f54b0e221802ea577211c95d52bd908e150c31284a90bd54ace3ea87330792213248ec83d257a225c4e192b3123a22444e9885d10be1e5c37a884ca5670e743cd92b2a583274c95fc9c712394af641e891b139e0e743cf885ca577150c25486250bc54ae6188839aa56f210c42952b583d219e2959c39f0df22132958c4930de14abe45489bf128d4ab641e875904be216c38389d31333271c4cc52ab86260e82954c31b04554a9e4e889cea54b17a43e183b4a54717a4950c5490a9600ba375c42f08dd1ba6374807b0dd5) (q (ReplayFast.packedGroup 6 0x1f2a0ec7cd0b62204aa0dc89b11fa0bd2a04c5430bc54f662d68812a7ab098c1d153c584ae1bc29b0c25f0e0d4d6638b84fea66710ac2355307826a4d1a981c5ab10254b7e41d941aa573211c9ec52ab84a24c1a4afc66712bd4a8642392a093a300f499949c78ff64f12278c04f09e127061f492de937f199ca3d42cb90920b2a4dcc17f286926de42092b89363010ca0449af8cce50724d4c7392891269e39c9440859b013416649a5806a4f524cec74f26c1168e13885a2932b0f9c9ac497f907a25fa4c4c14526051a6e333869a873f21041cf46758cca19d234bc6670d2d07b601a81ec83df00d40f741eb806a07aa21dc037087510e601b8438887b00dc21e40998062026208bc043022d045602181148237010c08d411980860462089c0430225040e0198102814b010405240a9808202a2056c041015902ae02080aa8433011410c421b808a086a10bc045042d10fe01b843e83e300d40f8421d808a08724c2c84125551156023845488af011c22b4453808e114a22cc04708b1217641e885c8d33199c34c48e7938e239a4abc9c712ad260e4e3898291472744451495b93a226224a6c9d112b524264e889089267267449948e1933a238246bc99d11ad23ee4ce88fa915f2674457493f933a253249ec99d127d24c64d8893091bf26c446f48c193622302495c9b1127924464958910920f24ac48348ed925623b2383c9a70e0d25e64d389a492ef26e44db49039372240a4acc9b912b125a64dc8984925324a44bc4937925224da4aac92912d125464948950928724a44a1495392ee265247ec97711f9238e4bb88e291b325dc46c488d93822232497c9c1125d22864df88a0911726fc4454927937e249a46dc9bf11b51e9e4d787a6914726a43d3454192aa1502450c9530a81017e451805e9137228402f48999136017a447c89900bd004e4478012911b2234009537f8e92199c9bf548793a625b64e3896d0bb94e9641e93a4873721041cd43a390820e8a1cec84107390e8642083a090c320f443045dd907e177233bc6650ced19e63328678a8ef013ca3b5479809e51e2a32c66d28c950863f09420a84719aca1154638a3e518aa1fc737287d4f7602793dca6a7211c9a953db8c564f6a9b3c04d26cd4d261239348a69701349a5409f81b6027a9c8c66927214d160279344a70709b49c153658eda4d929bac75726e94dde4239376a687211c9a1533f90924cfa997c247265d4c5e01d9316a66b093499a41078076041a97fc25925fd52160439304844f01341134229809a08a2115c04d045508be026822e88d7013c235446f809e11ba234c04f08d1119e027846688db013c2364869908a21a2116c04d0459081e01e8206a553013495445e7908e179a2f2c8470bc90ede42483b68bd7211c2f545e3908e178a2f4c8470bd1078e33781e2886719b4219410d80760432084c03b021102e602480b88d6b19ac35a52e980764ba2091c04b0245042e01d810a821f00ec087468b8cd21a2a347c6690d1d1ace33586b28d6319ac35846af8cd61aba356c66b0d59081601e8204841b00f41064209807a0822105c03d0415111e01f8446875f21241d743b190920ec21d9c84907650ed642483b4a56720ec959468d8cd21a32348c6690d2151c641d9470a8bb00f4a2e46898e6a1a229e3c847278d4e3e026938e9117222c00954838e3a09e413b87c5290315142a3802ea8ff1c7438d809526f551f690f923b06c245aaa3dc7510d3151e62709477885e11a2a3ac049009a0b82a39c73103d20a22a38c83f107a39f2a37c04f0b3951b63fa87f71c9551aea35860d0c1636e2a35cdd10c2a38faa34c7590ea2312aa33c60d0c0e371aa32c48b092210caa31c75f093e140aa30c181030a40eaa2fd0f32122134c878545d80ca007c104545ba0ae451e0c590eea27b425c89f84d3227942768a5909d09a6451aa2cd1e72156134c8f4542d87120d2a492c925125650b29d9c83b2765515e2ff8ac4a8ab4a9c4c05453a5ee0b7aa28c3eb07ce29a2a27c9e113ba0f9c4f1544b8cce1d543fe944aa89b17fc522544787d6511aa25c2150d31512618282b4a88f1d644e7c83b139d246e0989346912f225c48d544591e20b12a21c7d10e5e213641d884ca8830c1413682ae91d7269c475543f807200fc29684c6a87b05c47a5543b807600f478c8f9306563f229a6c5fd149d4ae613192b8a0cf00ec01c803d20cd273e426934d139d25164d38944a873184442c5437a86a41540b8918aa86b05a40be904aa7674ecc48d54338afa1f12a10c03b007a5082a18c31f0f8950be420826307ce0e6aa16c9db2729419e88191ab02fa419aa15c32f130f261c4d3890491d326144dc88e8a85323cc49052efa5de1e9aa13c1e91f2550961198fb085970b2c16983b6a8471d7435746898cd21f7c3718688a8430e241a848a9934e261a053c041137e22a4053541f8082029aa0ec7510d2d22764d8889d00bd4fa602f93e903d5506e3e8872f0cca0d441a781e5077219dc4269419930a26e44e45417827e01f2166c2cd045150562c08589037d504e4b088bd937e22f24d5c9c713561e9aa08c4d30ada2a229fbd3f7118122de4e088b6a81f0efc5bd540d96c20efc5c2540b91fa25dc458540981ca0452a03d4070c0618143038dbaa80f501c6e9860f1c81501e30886131b61) (ReplayFast.packedGroup 6 0x479424091e9090a47bc2e3805708e216549a284c909d242ac25c852120ae4f04040824d04a6095c8dc91ab238e0af414180a9115602622cac48123d211dc8f3848523de1a4c34f86a72372165428e852f08e211dc8f3847d23ca10ac233803f009e12048f4848523de171c7bd8f7d2782094c12b84b9096212dc8d591c720ae1c940e982830dba42ac04780b904e2048401746dd80ae017415e808104321b6e04c88a511b9165623b91e7090a47bc238848123d211f48f2842b0b2a47b431e804f0b8e1b6c36e93c10db2111a36ec4810a4247a236dc47723ce12148f786a30d3e11c424091e908fa4794215859510d21a9c8dc869323da00fc02785c700ae017423386db01ae037407090ab05ca415c8e38081057a302c6208613014a30b40de8121115a057c01788df03a2086236dd3c10dba14ca2cac4e50b2a119a2e3c7830db6171c8f5847d23ca11dc8f3842b090247a424291ef00e211c4223958509ca13a40df558588d21b4c29947838b8e47ac23e91e5090247a409d87828db7171c8f5847d23ca11dc8f3842b090247a424291ef00ba11c47bd8f7d088e147433886830cfe119c23491ab0d26202c35391b903a61b6c877813b028a4d048ad91d106c2086c46e88d303de0c8408646db8b8e47ac23e91e5090247a425c818b20ad171e02e8471028205340a3915b23a243bc2e386db2b0a47a423a847b0906479c8f291ef26661184353869323720d8422386710d0646ac19581d303de086c46d88d0ab0b196c0a395850b8e20c42e4558988564ccc36a8446ab0b47bc23f878323c922ae45288aa8db7171c238958523d256248f2847f08e647bc8f3846d00e21b6c32d85328db714b436d85c8ab13171cac291e9028e1e0aac2c47108ea11ec8f394b723c9171e0a3958523ca171c8f487838972516a2e3c783093e56148f285c70282018c035807708e23dec7be84750906479c8f7857d0b0e1604215846510b64c9c37887c50ebe518c392808f03c200bc07c81ba8f0756148f285630282456c0a390ef01ca05348e8805b00ba11c43c191e908ea120c8f391ef08564d1422386a70ce21a0c8dc91ab06c2074c195811703de23644624783ab0a47942e1814100e201dc23884b10a661e3499485870b0210ac9a287830eba5624357558b80c601ac03b826904ea081418c802eab13077411382d5037d56162e185c700e201dc238847f08e611ec8f791e723d25614ac3c78d0a655616232851f0de102a604080a8ab0747a423d91e48f0711c47bd8f7d0a661cdc39287830eba11a4994485b8cfe111a3d1d2a725c2216a3cec79d0f4656069b5957fa5820e6aabec4a90c5a17aa96dd4812aba166c09092daaaf7093c104557984a2081a9e0c03f278155de2a1859e92af255c4da557592ee2052ab9c26b25f955c6940927d0c8e477aab7c8a313655066a0c8674aadb030405f91c8aad7020ca0f5105819a030c8534517806600dc01a91048a23144402b8516a02312048085569a00e3eb434a9014aacf23644a755659d321aec74355638a7614dc70055618e661f4c426555faabe33543ed8e28aabf1f343e78c96aabb52042cf555b81fa00ba999c487266555661358724aaaf25dc4ea555583a607aaaa9c29b040d55463f184470979553e96794a92665553601f80390981552e0a3810eaa930c741da55478eca1c92aa2c75910c1550e187954182020cc2a9fc7591875393ea9f8ded0b62393aa9fc5ad0b5238824a4c949013154f60f28676aa771d9440584650d5954e624c86f2aa6f07a43ec8676aa6b0c3c4d655338e0a0e8aa98c3bf136d54be1e894d8aa5b1fbc4d6552b84d20b8aa94c7e70f89549e1348724a9070c54a41933eaa4b19c421d5523874a1f12a47c7e7291d548647e894eaa3f202c3e2551d8a3a127ca66c7652999546e3f392ceaa331f7ca615517810a00baa8ac76b29c9544e40186b4aa030fc4a8055118b5615d2a87c2030d1554361b98cd0aa174df4a2555098cce1ff44d65507862a0ec29b0c75b26c1541613c83b2aa071adc357550184e6532aa7fc977102d53f63e487d31c4153ee45189c2a9f301ec03b85d2a9ef083c35a52c58fc24b12a7ac723056153ce189839ca9e353c466783bd1b3153c61e583c518e553be39e8206a9db092c11654eb8d6e1a2a9e5d3cb07960f1c5e153cb999e0f345ad43ab82ca058c1d593caa9d3118401754e7862a0d3aa72c3f910d152c629b94b0a9c7080ca70c73f0d21537e03885d2a9bb1cf4223439f84c20e7aa6dc76d0e49536613683aea9af0c543e254d584da532aa69c08925f953460fb82aca99f128c2f154c39006530aa66c46509f9532e1e7933ea9930fc4a4a492b9256252aa63c025063d531635b84490d59530e36a94b98d5a1acc3848767272252e411354c18d6e169c40954bf91ea2132a5ec7670d5952ee2ff8d06a973075c34554b78856119aa5ac24d044d52ce21c893700bd52c62d58572a95f271ca56c8132957256c4d954a98e7a111496754a79356274aa52c27305cd528e1b6834ca8f71ceca3d54a184b21bb2a4fc7cb0d762052a4ec9b5102d526e17182e504e208aaa4cc8fd1135525e0a2810aa92b09cc1d754938196524644d88fd05e5523e101834ca91b2234455548b822e522645e888ea8f71f8c96754498a3a127c27e544184ae1bb2a1ac3030602))) (q (ReplayFast.packedGroup 6 0x1cfc96748a5828222929dec24d277958ee21584468d571aac11556398952140ab1bc5910b321f12b1ac8cd038d58ce125822aac6303ac09d8122ac5f075c102562d81b64bf2915d22b057e58ae161921ea45748ac15d90b7035a493a915d22b035a42d2b14c20906aa094c3575627863609dc1d754b58d6a52d435656258d22094c9675623a73e048ab10c73d08861a42b0fc745056558760b29504ac37051c08355cd8f965732b0cc4232c2f207c41487c4ac2b036426156138f26108ab08c04b00920702b07c1612c1b4e1cb04560b8946179ab04c1612c120eda9c3c7c3270d5826391827704f24a82a7fd4ff13a9581e3fc936aa99b127c28f94cc841b094410656059016520ab01d4bf10b1580633389c6abff1f0c2ef92a3076d57f63b48637274157ee3138868a95f1d3433386c1295d57e64e589790eed4e1e2f584af270d57de2a1859aabeb1194405859aa8731fdca1c55f3a73e058439183b6abe31b2440955ef8fc64adaaf6c16107614c863359320abd74f4c4ed936aabd3128c9bb46198c32533aaf3d5cb1025579640994ab0d2d240648089b4abc74dac37f839a8aa3240c4bb89ad0662154440b55e1902a577e4bb89a2864b0c9445155dd861e228aaedc6d51071575e22893750c2a275c4a284daab8f09841cd55c18d6e56f6174877896931d2c3f686c92b7a4daa505c5fd1416510c1dc83cd07960f142ff8b48a947200c3b74bd193ae275445489770cee20540f294a296931f44395874b16922f445fc8c1704da1d14a6583e517c61fe49b589d7115225e44428c1d0d921de433b82e92b81282e2fe872b141617fc60b8bf9078a21343e4888518394e9e3dc834c9833571c4eb4a0b8e56282c1dc884d0bfe1f541e78bd094171cac2ff85f72bae21343e387d517a20c5460c8a0b141230549528163274e1cf4aea820303f64b0caec55d5862a5752aecc4a3274e131425e80dd25f9575e2fb85ff079a0f2c5e88c19062a1f9c5058a091692305410192a502c65756968834d028a0422ae9c2030e7e0ab2ae8c983134155d6aba89d4ab9f1b2433b95cb102957363648674ab97260c4da553d8eee192440946e7915254f2372c73d097a131496780dd0dce1b9403e55c9856a0ac40fb826f005d571e4bc8778ab8b1edc41c55c38faa0efc42655c183ca0ab2a87c73f2a1d56fe1f48be2a9072124a4155bda6e21dda96cd2d91d112446a258215132224441b5411d8052008c08e955cab774d04ad555b98586085aaa3c46b08ce4cacaa355b7824656d607b80f50f8956ce3b382deab63568c44755af8aba039408155138dda544c37944c7898e1c3c25f55ad863609dc1da55ab82860422ad4c2d92651569e34a8218ab4b0d9434a821aa63f111c39e931eab4722f408955a180620324447559f8d3e13e4234559d8d46161c23541e783ce10f2acdc7e70d2156664a188c6ab2b15749acc427087114169ac8504ab231d8c434558f80ee1742ac4c0dd0a65560e089800f801e085a236c48d08d94d4e384871709854ca63a29526a3df01ec0398532a3cb11e444e48218e1e1c8c1564783870a108a370c7430cf71f9495b45c7896612ec392457d84b2126441b86f2815304cc072856d022d016e238805b23d615f48e380a901c247a423d91e5090647bc23a91e70856171c06d80d50986505499545c78cf6111a054c57d238e171c23880a923ca11fc239847b23de479c8f482570f224c2401c86e10a66139c27484e1098a1c4499387450d4e0b9c18546e18152479423d91e900b6196c8f540a98afa471c2e3803f015247a423a848323ce47bc12b9308815300fc2be91c70b8e11c4370825700fa11c402d91eb0b8e02a4024804b0ca606fa370c03f0afa471c02d91eb0b8e11c4994804f085601f412787828db713a405c457d8afa479c23a91e90db6415c239958e8afb1b6c82b805b23d6560c2c085892b2a016c8f595830b1215f42c086e108e2171c36d90572b22208401c82e91ef63df498482592b1247a423d91e50856216c9a287c526a606ec211959781f2021c1d28166ab13171c02d91eb08e21b7436d90572b22016c41891eaab071b6c82b959100b647ac2e384711062173a370c6db20ae564401c805b23d6171c23895830b9e562437091e5261211ec06e91e8ab071b6c82b95832b2211c42e3805b23d600e42c0858908c6565498486d9088e479423d865b23d1565606881beab07564401c805b23d6171c23885d30b961b5437084632612111c06e9582ab270c641c95591a3de120c23f91e92b1f12e48f2558d8b96147423351ab81f21f121a4c25300524d041a491478d020822410c8210b0e173a855c247044d22ae34186f2914b16240914783888e1cf434587df0dbb196c2e946dba28e171c08480ed02f246322cac0ed021112de41b8392815320c42e9405b890247a402d80dd20ae035c85580e1238e01cc23e91e508ee479c215848523de11c47bd8f7d096212dc29084690d261a7c3538725237202a436e81d3235604663418446815309f414191ab0d060764103405b8152456c23e91e508ee479c215804f090247a424291ef0b8e016c02e847127820934129825904ae46e48d591d1238e074c1b084b920ae0a0c2ca90ab09d2119c23485630d26086c47188c50231165602b805d057a020436d8216815311dc8f3804f08fa) (q (ReplayFast.packedGroup 6 0x193c322924b249e1e34986930b00e2564a4b2c965038d084628a916b00b20154118802b2e62071c46488cb117a22dc1088079090e0e4c92383212b5d5cc632786452496493c24484e508cd4ef6b4e924d00b2015411893bd072601e40a2814922324714b999731042314548b580e30422493c2b59686842300ac23384c90a2a45ac02c80550462038c01496dd09ca42dc925864f0226071c46493f901560adc1089735844e487ab99d24d0a2a45ac02c80550ac626c4b98c8bd1192192c0e353bd8f5e1ea47db8fb9066e1f9c9038233047e487c9de9250ad3b14548b5805900aa08c4071801d002e0534245969d00fa173c31d81cf0ac65cb68e2968727ee071a9acc05d26b1079e02e80592b5e15740f356e5a48e58662498446ab6b12342355595840a58f41044681829a20dc24c85ce8a2b03d407b82310a2a48ec09f95950726107c34053eb803a005c24793ea8d033edc7dc840d2c311456075911901e6466428a813d2e5d14561229251046200a411b921f04561a9c924802b047a481c7db8fb90d4a56d4b728119248e109c1908693044e0db407580f513a21a8488c805d00b2038c28a924d0aba040c45a893908ae15a492781b5036654aa28ac02b047a481c12292511f6e3ee41188029046e487c11586a52b6a5b9408c92470fc21a041b680eb01ea274413e86a724924464079919909325cbc00e801700fa1bcc4a480d301be1dc483990b72496134c28a5595827e5cb4928832101d6446407991990462007400b959502d201f40e591c4ae5f05a48e2571dae3a42dab96c0eb223203cc8cc8245247605a4b95c41f2389565602e805901c6123424c849324924934923855d020622e44999594ae5308ac90f57278922172ab92c8112e4518c640486312de15c8e20f923aae4311d4229571f92322312b8ec2d724895c6e32a924eae3303cc0915717884e15c4229571584a64c22b89c237046648ec1a09206ae23021c98051e5808e4792b87c017003a01f2b86c1db063d5c2e00a801b00f94cf699e8108ae134d04084433786860cdc3e2570788ea134428957058ece0b92b81c9ab13161a7299ed33d268152ce023842729655c0619b8208adff10ac99984672dfb1d94357408b8112022c392411989260462b7dc2c3014958be123962eadf3134ca0f4455884e1a5422a409981020262b7bc0d125f9252601c80d900f9145623d80c30102252428a56f588e6109c22984392de724bc49d56f18ed221a24a6c7f10a6e1f3440b89b3129a15dab77c7c910991b861f086e0addb18b42f156eb89e613e439256e988e224b4aca56e78ada0452455c493115525964b285b6adcb1a041aa56e3913624641bd56e1805a00a4223807902155b7e01380b8adbb13dc23352e780ea4b9ab6dc23303a607bab6cc93d277e000c2295635819658d2b6bc5332dab1cdc26252f181c24bc2a92c4972a4a1bb2b69c03708fa4efab68c083014926e64dc902502da40c2b67c7e50fc60822b66c56d1e91260e33b898313150df609a837cad9704340848341028e20e2b64c08d26f55b1e05f8ef8ad8b1dd47c14e0f8d82383ab5bc12701ca044a65fc6690cd632ec65f86c119795096b5b94251f395b0e1969554ad8304dc0978f28ad7f00f401c82b2ad7b1c743e086690cde1eb415882ad2ca65af2abdc6690cde55eab5ec34f04115aee1de8d66999b04ec0758108998f33346634f939f263c641938f0a9f270ca41958f92ad7301dc0fe810ead6f08fc11c8f8ead6b00dc01a8f96ad675acc0bf816d1e095ace78c81691ead3b6606280cd1db15ac620e82acad4b5a94768817d1e315a960bf96a4ad5f1d0c3d696ad87be4adab55c3411d115aa604280b8ad4f47cc11556a583063b02b51d5df0ef15a86b508fc5046a3ec2b50c24304723e7ab39c48b2ce55a7eb4f8f851f12190c7c1569fad3e4034322900ead3f193c3239012ad3b053424585d2ad373dfc0b48f5ca9431e44a5056999e4a15b4780569782ea3d2a5a4c72916915a560a1810ead27384c35c8e1aa8270454a0985b6925715a4495569181da0432666c6b919995a3e08380632ca53a26334866f2cb939feb478e7f0d923a22b47c6bb0d823a02b46d2e111fd5a2e2748468ad1319cc7bf568782520452b42c93311855a0e02380431e815a06334866b1bd61aec6f4567f8f6a1efc335866d0b42167c2728468acfb02c4281567b8cd619bc11556798c9a192c80656778cd219bc1298208aceb3dfc2ae8f84ace719ac336858108d559c61b08f30aca700ecb29566f9f3a3cb41958fd8acdb0514087566b80be24dc21f56698cd219ac03380650dd924961f58925136d599e7c5816f030259547b38f2d00c6041ab32c181030a3b02b31cf910ce63f3ab30d6611d8e05bc0c08ec52c363b02b30c18502f2062c7a5961b1e0d59560b79654ac6b2274b1a5499a9320bc2b2fc15f02b64deab2ec2510411596e4ea9394a80b2154a039404acb33dcc7b5832b1e0d595e80490130ada3d1ab2acf67030206147968edf2ca703b4043937aaca319a4335964f80f201dc376564d892e1e44b25c0e10a6559263a587ed26d5543e3f3950eac8f18443038d70ac8b35bc3058d7aa77b12349de489f913e16da495c4810c861344229892b0a25590e384871105c5590623b84270aba115c2dc893d12cd58fe1aa962f2c7b) (ReplayFast.packedGroup 6 0x19c42ae848d024e010c019805901c6008c0158fb71f7210fc496892f126e22f44b18899117656bc35182952a8e158c08b83730b711a8e83982b1019202f4134924b0db642da28ac55d024e010c0198059017659aa25bc029040a19c4093804300660164b35848d002e00ac7db8fb901764c240a491c5018a033405f9073249642dc14a959f0b8d12d60f3867122320d24923855d024e0c84ad788b9126610fa0f3c0a924920d24923848d2232049c021811100660164071802904120c8418c95af116a22e445e93bf03ce4cb4353947d0225079e00b80bb261200a4104848d00563edc7dc8149071a471437780cd017e1a8c92590b7066e13a42a384668153446401584b7015249340f38343824e038c01484270aba0d0cad78321041219c421e93bd12590d0e07193bd116902a625b80a92232049c021803300b200a47db8fb909320d2492384270d4a223c28a893904120c641a1932d069e1a4c3f084570ac612d2352c111003a005c01480bb00fa05340a5923b28fa47141af8227017e5c7228ac671084e049c021803300b2017c49b843a896f11cc1a4924681534464093804300660164054924d09320d249238427096e15c492786a500be24dc28a86710abe10f228ac0290a2a0822352c01d002e02ec03e814b238a02fc85b81ad0d4305d48cc44b7884e1264021805901c6007400b8117096e22fc4618693125e4efc05d807d02964714066924b0f1a549228ac319223202a49268349248e109c24c812701c63edc7dc8343069e4cb43f08693096e158c2b8971b0b9112de08b8379ab32115a1a1c3190932008c00e8017005220dc34083430dde5204a8f434980560462054c029005602a40f3c119248d02a605488bf116e049c1bc95af0ce20c84104405d89265ba49234059805208c402e851522d6079c91d823d048a481c9288059091a12642499249249a491c1a49119096e0c841b782090ce20de21a4c1e724760914928823d240e08dc90f823100523edc7dc834880b3079c91d824524a208f49038237243e08c40148fb71f7201641a4c6a9069101660f3923b046e487c118802900b208aa1bcc55d084e02a4b42843c80b300ac0f3923b047a481c12292510232491c88c8237243e14548b580590d261a9c92486a1249a12dc2b683792c811a8601581e7247608f4903824524a204649238237243e1a9c9248427005208c435082090daa1a94349914722323edc7dc882d0b9e052c8e293590f8a03ec955535981f24aae0b49198905b14548b5805d00b2038c2b1882388ae250c46381148daf052c4a446a18056079c91d823d240e09149288119248e446411b921f0a2a45ac02e805901c60c8418c834f265a1f8434986a72492109c25b924d096a158c22b893b116e157c08144b58b9e052c22c42118d4208a43b086f083cf14548b5805900aa08c4071802b042249240f38321063212d436b911910460d4c08c9247096e49340a688370d0212642b185d32e1e18ec0e7972c90471b5c88c84b503ce0c8410892490a2a45ac01587e10fce586492384b7249a053424c857d110e174a36bc4b503ce0c6411880291f6e3ee407883452e261f1490f86a98d4a08aa25bc0592b5e157445c893326b112d6928823f240e079c1a09119083e11660c091c4842705f483941e7846200a47db8fb90d52079c928823f0472481c90f820504125654113934b0e7e09a415884b50e49079e3548211249214548b5805d046200a40158fb71f7212dc926856d03ce19c422c822b243e08cc9038119248e109c36b91190aba10f44968939117a115c10980a88daf05149a088230725116628a916b249208c425b924d0ada017402c805501c61a4ca6186d30dae0e4c0388149238a20b422c84c92556071c46493bd917a5b9a955c63b0c9e14cc925482d9286231cb7346ab881a49120f3c51522d608c4014802b1f6e3ee410492070466487c11586930d4a4d0488c81e72dc912de0a684b683cf109c02e856d08ae24ec45b892f03cd1aa610892490a2a45ac02e823100521ea4354882d072601e40a68145249a44642b69147240e08cc90f822b0d261aac3f4896590fa1bca355c6710cfe491c213855d08ae5bcc21e46a98462494411c921f04564d2c3564211846200a410886a924a208fc90386ab0fbe1f8410446ab842208c401486a924a208e490f822b1006089c11f920712ca3edc7dc93410d56081410495950e7e09a424382b1013a5c3a355c21106324b12354c9650422203c28a916b00ba01641188017005200ac7db8fb9104612344168837261a4d04926921f223208cc9038119248e157435486d525565c0419095af116a22ec9fc89550d5616e2354d24d0a2a017402c80550046007400b802900563edc7dc846908d613242b194810b3e16e43e284f712c203e485b93f90d514c36353822a92cb0e4410846ab8a2a45ac02a802b1f6e3ee42b1856b2b6a119c92786a309925b743e290b701f61aa6ab5919884234ef4354911904225caa354c23100523edc7dc814526820e4cb8986ab243d08469de969d249a08c4011801d002e00a40158fb71f720844a408965243e08ac11386a7101649443e2823f2b260c64903820504125654ac5873f056212d43544965ad3a49341088563277a017402c8055046200ac7db8fb9047208cc92892070232491c2ae89650c76)))) (q (q (ReplayFast.packedGroup 6 0x1ec015848308ea494492484690db258620f7c0330086000402c802b08b2235c25b8343277e491c2419251049a094c12c921f240e48ec0e9832b03de19c4b0c44b78692471406190b7096e064c8cc44b7818642dc2648349238a038c08a88c712520684927847b8c7e176430b4459918626c21a4c16f233203b41a4443f83a6085a21ed2490d2a49421a1c03708f64efa15ac16b2331084e00e8017028e125403e414982de4662001c48b00f9000600080ed2332000c0b791c481a7020cb7c405d88e2120c23a925124923edc7dc847b0902491c069924c8007000400e81430006252402e907281a7216cace87c480bb03b40bc91988007000c926848b24921264928800101d645ac014805d01a604acb91413d904a20bc9a040d38006493424592490922491c213803709324944238813d24960004075916b00b2038c069924f0ae2208a001c471027a492c00080eb22d6010c076919900b200a4015812d00064924246848724a2491c01b81490ac615ac9278099111e4fe40d081a3216e4914b6882b7044e020cb7d921e829300dc075916b025a010c02c80e3022a230c46393bf12aa12d49278643087d000e00080eb22d604b409e924b01c6052400193bd0426491c249925101d645ac2b68449025a169c238804301da46640788059128e258444784b5249e16742f2844509a2190c2ec85110b761b247174149800204f49258213248e124c92880eb22d615b4096847102922584324843e842703ac8b5812d08e2038c9de8427006e03ac8b5856d025a010c02c80e3111e12d492784d12dce5664b90413d8002050c075916b003a005c09e80df27d6493403e924708e2125c2449251249215b42138149125a155c21c4149805224e40a4400183ce00020a4c05d08ad026622c8489096e492a02ec6930d2a5ca2000d16b0002493488c8149249215b40c091c500ba084c923405d800249342b6805d24a2121404c91190aba109c1a192070ce610f449789632e4a16e2109d1190426492c25c82b4842701749288001249a026488c848500b2156c109443fae4a16ea0a4d16b00ba4944000924d090a026488c805902921224243924b248e1574109856b249e10fc25bc0cd096a471221fc001249a44642ae804300ba494424280990066016401493bf113222e449795af087e0c8433886730412481a109c0430066084c8e284e1249e190c2db84b712c1084e066821289c3010c01984b5111e12de45e89b0896b030c0d090b6829344640c081492389084e327889e8293084c2b1916b008601749288001249a121404c911900660164071801d002e045446288c3118e24649df8955017601f40a4923b102216e40808382842745ac109802b008601749288001249a121404c91190066016400e80171186231c9df8955017601f422c924f0ad606048e28149247620442ad85b888b3119c27296dd2496030c85b42138056119c264916b008601749288001249a121404c9119006601640718029022a044c2b5924f09ca5b7492590b70186223c9fc80ab056e089c1094001800247141a4c1812231084e90f947d01030d9435540018132017492891190066016409e924b01024924000924f01a7065c0d09199216e030c04184d323ca22b4a0f4001810249240f3916b00ba494409e924b0906052c04c91190ae213440008491248e109c2298943118e26c2000c4d10ae2010c02c801d002e252403e90730176034cad08001216e4fe4b7c408183ce45ac021805d24a204f492584830296026402c801d002e122c4a4807d20e602ec06995a1216e4fe40408213249e1354a0f42138916052c2c086570b95079e1a49118827b12540f34099a23204c491d812f2e55017688c805d08b20ad400e80990ab6493204cc4990dad017688c84592232017409e916b0132084c15ac18b20e50aae15587110569084e093920700b2038c011801d0052252406c92fd02924c0413e923b04d20cac08188b911ae5554b9a413d803a03cc8cc816902e24714839813d12910176238848d092e1264249924924964934923813300ba45ac07982132e5e466202ec499249a04cc246924901c64ef402e4213806601640cc8213216d026688c809922d60d2607986a08427030ca5940a98abe491a04cd11900b2008c00b802b0222049c0549249091a0d24923809908fa11ec926924b03ce47141099309029a145446288e3096a42dc274846901721a4c35382b7243e51f410e44b5824e11f49268017005611ec925848d03ce471410993090a2a230c457959d00ae00a47db8fb902fa41cc25d84b509921384273956b0e4a466414a80fb01f20814a948206896b005c984848d005200ac23384690b861a7cac28207066f0a542e3421388f6492c06e821283cf052c06f970e813302a4924848d2232049c021803300b20074014802b03ce567425a80710176223c44e88bd114e0cdc25b91c51292034c83990b7013209f4102820706324cc219bc023003a005c0148fb71f7220dc3409481066e0e4a25ac48d024e010c0198059002e00a40159309029a48ec28a88c5118624649df86a5096a0824190837a8a2b052c8e2814d096f038c08896870226158c99a947c896b052c8e2848d019a02fc92590b709d2119c2e1958483cf02a49248349248e4464014924d0aba079c33884b5040a12dc91d85150cfa) (q (ReplayFast.packedGroup 6 0x4a5a1a1c07b0f6e073471f8afd0392072c1a186eb097a13fc22293c11ba23a1410e87d71d2e16ac3f8840b28d63a6cac888731d1a52bc749440ba1824a6c269929486871c243a288690a064bf474d8dd1098e51ac243909d0316156c84741ef839a07240e585fd0bf637fc55e8ac1108e128c056811b1be2067c3d787c30f6e1efc2a585492b7607bc2f3960902be00bc1a1837f8b9605c424a849106931d1497e84c68687064c3db87c30f5e17ec2fe8ac1157a07340e481cb068636acb7894631c56182c444821d069201f4984849709fd0d0e2fd85fd0c120d0c10e8e270b5a453c0c6841925010d0e3048d6b0f6e1f0c3d78ac1157a07240e5834900fa4f041a184971c5612f43848868869335ac12b825904a609341a881e3192a09c413583bd183e0f8c915927683df211c251819f0f7e1edc3d795bb0f8614d408d8df1015a2b0455e81cd0392072c30081a10c5e18b4aff8e2b1b5635ac3fb875703de0d0c03e93dd06921adc12b825904a609341a88d0b192a0fa41de886113ae274c4c792bf2c0226dc70e9705183d0d263fb87b70a6a070c10e8e270b5a4dd44ea89d912ba224c2b9865108a2142c70e8e230eba1ab21a1c7f7107a14d456081c9039601ec1a18e230e6e14ac25e84452782385410e86651c4e1f2c9ba89d5135a0c4c68543438eae1fdc0e1899b0a16275c4ec898f112619442d68e27043a1adc36f96011c3908763db87af03e3107c41c41ef9be2169c2e581710916126438487370e7a1ab47118e151c3a079e22886b912bd067e2f481970bc505c62e58495027b124425e411b8c525022081c7f10b5a1f24a5740ad832a068c2f340818bee17d4705405da77e259c2dd40598a0a4ccc99587650a050006000916b01d6079a000c00100ee01ec7db8fb900ba158c02c8127025604b488c923b249a04f42e7405980ba000403d856300ee020492685cf103a040c91d805d0ac6000403d8077010249342e7880f022201640718fb71f7202b41268253105651f4903934122320cac1bf95a3122502b602e8563000201ec015925103de02b41239207043a01742b18081249a040c92881ef000200ac03d80ad048e0d0c02b819f2332481c2358693247601dc2e7880f00e601640118fb71f721b444c988d302364d0488c832b03e205c413e92fd20e50d0e015800100f601742b181ef24a2020492680770686120cac6924a86870004015807b00ba158c0f780ad048e481c01a846b0d26494403b8081249a173c407804300b2226c4a986d1043b19c43398447248d07be02e8563000201ec03b8081249a49242b8924f0caa172a08dc05d0ac6000403d8077010249342e781110235067e000807b00ee173c7db8fb9104e026208dc7af0f621f8408780fc820701742b1800100f601dc040924d106a173a056c4672dfa11aa04cc0fb2355020602e85630086000403d805901c600ac2b6856b2492493c233809909ca492c24080ad233203b488c8033277e230c08981030496020490f4103a47601742b5924f0ada4924015800100f6158c23384e52496120402c8043013202b48cc80ed223200cc9df88c301c6044c1af81af248902b602e856b249e15b4924802b000201ec2b1846709ca492c24096dd216e132404c804302220164071956b115a230444e8113006a481c128824728f901761a491c500ba046c91d405d80ba493409680e3022a0174926812d0206446407680ad2331040e4638955117e22dc00080e30ab6040c195920704a6494424288110b7102b646280ad12320174926812d06924714088800100ee01640f790b7033e49141af837b07020c84408925104a6481c195810f223107be0a880a1087902b648c88e300ba49340968349238a000402c81a1034642dc922835f07022044928824d04a6487c90381d32b7101760f7923b02560d248e2805d0cba000403b807b00b2038c08a88c5123202b40d1924506be0d0a056c0e303de48ec09580010692471408a88c3115e231448c88e3081642dc088807b00b200ac9278459223211ec8cc8195248a0d7c1bd832b240e091c90f95b90586002c056821d099213643498469249111ee0888349238a102c0a8843c88b303b421ec4110381102e0f7923b02560d248e2805d0cba000403b807b00b2038c0cf8115248a23141af891906870e0440785d283df0d248e2811b88160004125921f04a2481c0e9825924a2017403d805900560d9408d88c511c6086cad295b90d264924b4590b68237038c08d405d8692471400080e324960174093812b223248ec125921f03de102c1b2811a83df000412c925104a2481c125921f00f600ac46288d903de491c33996db06425a520f7d695088e0d14077c73d0d150176021800100e601640718023005607bc88c80ef01e201741a18115118622f49df95a1006a41cc97e96b9240d0a5614a8724868707bc88c80ed23320d248e2800100e6038c01180c9018641cc85b84b525fa493c3a28115118e24a41a1921f23e609a421e80b8802300440f6434381c6030c85b80c920e607bc88c8349238a04544638929118a238c0cf9245096a493c076919906ca0d0c21ec4c908f50d0e000807300464bf403d805900565aa415b8269043a4c04349825308d210f20f7c349238a07bc06190b703261a820f7c1ef008626c4461803300b20d0c9df92470002) (ReplayFast.packedGroup 6 0x553a3cec6fb0f39274612389d0a2e70c4c8b953eb8e96581a4aac12d12a9231e01e88c681a7030c06953e181865be222ac47f08a908461268210890f121cb7f53df825a5b9a9e6c2332d854ef611c95a6a76f1fbca4f49c78ea6271a8a0c807228119761eb865ca75b0944b805391828e1652455c25311554c36126930ca6b312a4b765349846655529a2c7292b994cd63a99600a663093caa9532f818655b2882c0cf220926fe3fa89be9363049c4d849af8fea26ba166c249059926564208994931300ec4c4532d810a5bda995c1430b294bc6243963aa52f0344b545263900e5642926c7e729c5492e24394b6a4931224a3c524783ae4d22915c4872689487e01e932ea3571db405b82e6a3030fa4af58c74a2e709841f4839a8daf0c6436b516ba97e581a8a3d147171e1ccc396916aa28f46ac705872b1c0e468c8d58e0b0e56381c182914722e635841e29181243e46643fc8d00a43f0f941f58c170ec209a416f5181862634028b9d1ab1c161cac70383052302380c33486f50e4e212413683d10d520ab46808da703ca080c6458e0b07960c3c3ea87f9243e2754481832f06e645ca90fc85926ea184c6f38df509464e7a8d5d1811c061c9c3f196aca3031ca4397916b9c0e21f47055147a35638348c08e0b10f63824680914722d547ce43e8e06a35746044368e0aa3031cac7039181234721cc7065181a30234028ccc6f50df256028c0c72b1c0e451c8b59173910638228a3c72715522a9c1f683e9182e35848a3884904e61f048b98e0b0e56381c3b093aca2e71ec439383d3256d45ae68087f90dea4dac1078d0113ae27544c7890d22d6322c187837306cd45ae10786f522d6382c395872f0e66381c7018b8f2a1e1adc36986991c0945ae39387e507ba4ada8a3c3e507d23584a9794c9171e0f4c3998e0aa28318d4ac850c18932174a855c4a302353ee625187b70bd13c766a18d9907ce313a4c9c25527c125ee24b879104ae1bca1a2c145021e0d14b84496381de111a4b0c481019e223a4afc741256d25562b680e7022d2526021812d113924e6102951b040d24de0e981ec92531f7c34548fb8c66167246bc64309aa144a463d32f2c5e1f9ca5448bf8212043c011970f03fa4bf245dc0db03dd22e69578512916f1c643918506916b0fdc16e48af828e084c08448a78e121c64156485b91f6233a417c8050b4920b606b80b89057095c97848238126024439246e581c2095c3c8830a8db34e4411546d7862e00ba355c1d721551aa63af849f0e6e1c92353c84929ad1a9618b8319272d1a8e336866b0f7e1ed42cd82e5891211a216ec2e50e320b72350c4a30e82067c3d792b68d071cecaf746818f624ada32ed33f0fca195638892b68c2f276c42f45e593a64afca7945cd8faa580a2ddc419069d16e618a83cf258916de42384bb010e4f1c0454349869212f22d1c80f111116060fc81e28ab3537426144bf897e130c39e963a8a2b19b4334844689ff19b43348079088d139e4cd897b0ca113862a186270bc512de17f93de88b3050c084859501e217a210ec3bd073907ce06c81ef810e4bf204ac1cd012a02062f88080812b07340f7809503cf37d4056c5ff1cc102560f380950bfe02b20b8c7fb0b5652ba056c4a3033e15243db811b015a07346f38aa9154e12d46b083c502e2383431796f1279a56446d381911c0a11bc20c841f08a234048b9926306be49ca0b8c1cd094602b40cf8aa9154e12d46b083c50a92152c01787bf0f5e211c0e481cb02e238243e4821d13a6224422c9443109a380c39994a9171e01f40f987270d1512d63e195ff2c1111662e687370f1a1e0426195730e4908765538aa90946046c6f3819f0f8602b49ba8da70c5a179cb0481931ac2518c703821d2c9105c60e684a30236379c3fb8aa71552211c0cf87bf0f6e1ebcadd87c3015a05c49ba8da70c5a179cb0481931ac2518c703874b26d608761f48d0082e307344e988910832220c96296271c0e322c6b0872b2b85025642381cd0946067c3df87b70f5e56ec0e581c9015a05c43e1811b002a006c0af85e70c020684317862d2bfe17fc6f38d611b4e38343fb83c50eae02545c7873306fe382410e96030faa1f446458e0307120d4434186e486ff1f24b014095813609bc04a41718946046c1bf817102be179a0b8c11b0b9601bc03387af0c0218bc31695ff02e20d0e2ff8e0c82e3172c248806f00ce17242ff8de71b4e1fdc3ab81710dca1c9c70187d12c060f146b041e7908e07340e48afb1c162bf425180ad0236067c71f87af0a6a1edc3df95bb068618040cb862f0c5a57fc74d8dd11b1a1d5c22c85a70b9605c424584990e121cdc39e86ad1d263a140f38e8c88b31fdc699883d06260fa443089d508b23c748a08559135911660ba855b23450d0e42381cd1c16128c0cf87bf0f6e1ebcadd85490a961f0c08d8e3f015a2bf457d81c90396179cb048151032606440af8d8d005e0dfc1a1807d1a661ffc22c8e93096a12dc74d96f110e256446e88e971d1a16ac3e694ae896f34cc1f484e128d612dc281445990e6116474d83e909c34edc8a144b59a663a4c29996f11d3612dc3a585a3096912de3a3876d096b30fc23dc263138111664399463087b51ac74d43438f5e073471f8343092e14ac244821d29523a4c74b8e850d9216ac8c0929f0ae2))) (q (ReplayFast.packedGroup 6 0x578a3cec7030f395f6605082c6afaf06fc0dd808d01715f563ab8c0aa75f1d849d755558ec25552056c08101595f4e3d785a4aeb3199c24e9758afa321143b593aeaf9f05940b1937aaf9b35c46a881711b0d5f2e638953519bd5f264db8c3eae3b18bc20081612e39578628f95e0af8f1b4c3ca57c5901218d49d057658a92152cbb28724aa9b01bc01f803900d25b5caa657338e6e147cb9957c38a3e5f0624f84c0a9d707943f194eaaf7f083cbb6525b8c9a496abdec1b710ce06e2bddc6372de15ee6411974caf6f062482257b5add252d2bd9c4690b3957763f995dcaf631cb414457af8ec61ab2bd6c7f12ade4c0aa93c7432d5e549aa72c8090ed65392bd5c63510d15ea631b9262a9cb18d4a7257a7807e00f434857a59012166abd1c74f2d45544629b9510af43128c261552d8cce54b2bcfc29b06955e769968500ae6f130cb9b84c4af374e24bccc71b0f895e5e0b09756af2b14743315389862e4e22bc1c6212f055e4e36b87c4af231f4c41d85372e895e3e2848662af1b0894ae6578b8ce610eaae2c7af2b895e260808a3eaf0f1db428157858d6e10d496757838a3a5c12bc0cbbd0d722f02bbfc3fd2c0d5df63d887b910715dee39e8928aef31d6c383454f9026153c9a25777809a013c35a57758e460aba470c21711c2230ab94c7492e515dce3f9830f0aa15dc610a899caedf4ccc27e576d8e921b043f78698aed72024afb57698d821fbc40a57678e7a1a32ba2c6672e894d069a0810ca86300ac0169430aecb09d4138802eaec712a49d557618fde1a5abafc7cd120625dc198855b102d5d76ab795caaeb7150c3e257598ea6265ababc61b2c155bb601684432c014c0e3e69302ab971f34b7649058f9a2414198855b0abe572c40d49058f9a241448388a9137a4d142ab881aaeab1db42548724aea7021c0b35751888e131a4abd59b086a255aba7c0230211255e3e6868b06a21adc07f8956a6071fc4981574d8132059a4abc9570ac15d2e30d9749ac16567c971542b8e5a07a436495cf0cee1e7ca1557478e521b243bb57458ff626b2b51c7290d925a8caa8550391e625e41628779041e540aba1c6c11d3d5226a449686ae8334e4b9fc6b72a1d4c6e18b931aae7b1d8c40386ae8aa31f342a8531b84d64c6a159c70f0e460acab92c49f2e495cee01e80390555572eae59344aa231fc4a8857398922198ab9bc529088d5cd628e9733893e130a988c737262154d63f99534ae634cb40de572f86960d3c12787e7040d5cb60a2859487ab09b418a83d507695cae24e85dcac8f0854b2357298d821de2b92c51d0a054b0e3f392c2ae473adc751cea30d763ab2b90c6c91d615c761db87190e4621a43db85eaae3720142cf55cf8e52573a484c369121226cab89c7290d924d14ae8d5d10ef15c1624f93aaae071c2438b84bcadef124422346558caa0ed2b79d6f303025bdab80c74f0ef15bfe36a88030d5d4b0e39e92cf25861a2a15ac2b523895bf68c3817720a10ad615a9072adf7017c4a88512adf31f7c36a80eeadef5bcc0ba9186a8b7516c0c0818520655bce86b816f21d15bb63f885ab102d5ba60278463005d5b9e38b85eaadcb03740f756dd8d723ad2b6cc509098d5b4e4ad899eada3089401752f5a5ea178ab61c6c11d415af6049808709855ae6a5a871708655ab60258049037d5aa6246934e92af255c409569d82c2186c9dad3b50e46179ab4ac10119a15a1673d8de10c1e395ab12c7c3074a17a29a7d6250de24b3a108d62f04224d3ab35c2050d15591e3f787490d821a64a558814ac8b1cb41465641907e14e44d5563b8d164ac434841718f9a05c2b06c1610c365832b03c621016e06f2961c1fb258558063489625040957be39b875f093e518c27e932d25e213029d5c76d275557ae13983fd076d578624f873728c64cb426146e78d921f2c3948c192c920ba44eb86e7055955e618a95e101da4b44abc834eabc30c54aea820700ee0944084834eabaf098c189890f842a0d9c16288f3121d4e9e3d493a6a9a309aca6855cd8ece0b7cae086aeab8f1adc3bc55b984e64cfaad7c4a30e6e0eaaad3c7ed0ff23422ad2c72f0fa219da9c4c7c306324e242f555a1895e00baacfc549095a178aacec4a326dd4c6e0fb81e2a5eb1efc39242ef8a5e4bd2176cc192c920bb417789d7263623cc0228041058d4c6eb2489d711524d144ea897718321b243f69591102604e4b6989172635565639c959384da0ab2ac8c6c92b1b55d4b24558b8f961f447135445842a5114a71558584b21bca60cc74b0e5259243648c18aae7097ca39556d8d76512a1aac76104d20be439c82df06aa0ab2aaac2690e721c92aa9c48d08cd55463ec86c929ad4c8e39c84a9264518662a18618aa9f1d3c3ac8e24aa8f57843bc55318e621f6436494d72b9654daa94c6c92a49260e39486b91306538aa92c3ed29ae547eaab964891db0f2412f82eb256651cc47689cca97f52fc9b5551bab864f44a9854e38d72512aa6ec3110776571a707c6c91c1d535e1b987f31029530e3339702a5b718cc96d43ab90920eaa8b5c72b22d552de3d8952ea9671c2cb5e54af808e5b62a54c7fb295d527e3a09550a3031fe48c0547d80e2165246bc48111ad0dfe3f6837e929b16ac4a65479ac8e591208ec06b0239507e3ab95d692231ff448854098e7a) (q (ReplayFast.packedGroup 6 0x5f5442c46258c4a2dac4828fd590da34d2482c5f51209274617b984e920b18944368b6b1cc62dacbaf8e41101e172431289050fc62744189884112be16ac29b87f30f9a0f7420a8cb906e63f54bae575f8c4a24145b5975f13a15eb61b99646aebf0c4c3f9868307720f7c1ee8bb7197209841b9975f123e26144c3c1512bd12416bd689d106262dac31287cd10da3a1c39486c9120a0ee41ef83dd176e261c65c4905af5a27441898b6b0c4a21b474386c912be1f9465c8373077a2412bd6cb6b2f5a609c3124b6b96d66194c17c5f51a392daebd689d10c4a6194697874b305e34acc3583b907be0f745b58c5f04c20c44080873b0fc61fb425190ab30665e14688581bb0365922c35c62530ca60bcc34c6831a5560bebd698651a5e274431287cd0e521b24c3483b907be0f745b5982f18bd261e0808986b0d36194bd68d2f0c4a153cc1d860130cf128c4af87af0bc5153e36487290fda1f342a78323061a317c3f28bd0b0cb61944e89773877a1e761b983e906261fb442097db0f3a5dcac32c9d107d25eb4312986530ce32ccb2489d3257e618c5ac83df0d05619e31283dd0d0561964e883e906265eb4312985f30c1618e1e09172b0c332ccc248cb0b0bf1f941ee895eb0830fa418985e30bd218040a8984110b961665d88baf3093153cb24584792065502c21c261230160a64ea8860af9b047c0e497d6af970404451984693a318944368cdf0c4a1f346c789d107da2ff4c148d870ea25f2c8558d7110fa36242ba86c130865f3430089a309521db4421952727562dec284872d0eed610e36087f3131a25dcbb6835d102960a6be58cdf1b1e27441f68bfd14ee29e431290ab1ae221f46c485750c0218546a884a9016e4b9423084a90ece210c3a0932130525d922bac537307627544ae89770ae927466c797ad1b122744be5c5f51af53fce31980b73091274641e964913aa42ac4bb8cdf0fe618943e6880f0b9235c429b85ab2b96610c9818ff306da0d6418686b70d925f2c9178d850fca0f7439d950f0d165e1407f89d0af5b21f4312c62530aa5eb405645758fe616acae5835f0ae95eb6bf3985f30b2210418988730bfe3a4c71f862f24c63a3433397acb0bf5f9c1f4985d8bfe3a6ac2dc1e5051d61662ff8d3307d20f9c74d94e5187d5e364e589c9131e25dcbc6584d91ea4dd21abc35710296126232849f25c95e36bb4835d2ed95b46138978ca6871d8431485432aaa118c2f193430e4612bc0ad96d105bd60a604882713051555640586290a8616942cd86ad023e4302312d855015a1894aaa887309c26134bf38841062617fc7498e3f1d1a5eb636097acacb71b044ca93f5289555563128841101e5f9c3f983132aaa17242ff8e9b1c7e3a34c21965aafcf17fc6995555901e222431285ff1d363a349ca89d3257e1d4418984a30e6e615c4e08995073a09741308c3f07722ed417f876105be4bec15646258c4a18bc93146258cd6210442387cd101e22242ff8d331d361fcc18986250b9238fc29b984930865f746e889d5078212a49b58bb52aaa5f9a312cd330eba19ac42384a326220974c2b89c10eae374431294ccb0af05449bb58558bfe3632c24c5ab0a6e1fcc30a937513aa25744bb9843309215d2c29c3c9297d15362a689acb0871f34c215851a5f60b7ac27c2692ba55dae313976ab09b203c2e486671fe616ac71c55e79af60c4c68e45538aa6579aab0c261078655849e8839aabcf1b24af39344b0975a44086831d076161261ad95cab08f23fc1985845ae7e512ac21c5370b563fcc4d65841a5820e8a478c8f1058d60fe10a976cabe7058431493872be560f6317960eb0771fb44cd58398e9650e2c1bc82302cd57be28f95eeaf5b1f3429b97ac91d31ca4175953711d251cac1ac2eb1f8960ce48f89d5074221640a886010bcd60c610592c8b05f0404188898783d254dc4c38334b05b1d7c28f979d25e212f2b46c31104c207a41d0968d066960ae0f483c722015e162d585370f9a25644bb97850ac156061f5875904c65602bc2d785260560a60ad802eb04f21b474a58258d921ca43a589d7064625e45ac8bd530470bac3bc43238d921ca43f687cd064560861758c188647275c4ea854f115225dc33b83231029607e19186768a9f1b2433287ed107a1f344eb89d5115225dc2a789acb03b02dc3b693ab0e460b8aafdd2e113011386afd871709c1606e4e992bf29b95de624e9778b03302dc0df58178e320ac2c0ac44308655686acf95a10bc557d61f18422a98354eca6095f4b0271ce4158469d8ea21a72a23c3c304c21ccca23581186225e42c07c2630741603625184e0a98b1fc42d5853712ba25dc2b994c5260555861e19560a9f70c44a7d95c2b0171ca438358098f5a19a490f834cb00f0ba4410580590121f12c01c4a90c5a179abe6d7cd1b1160062a186270bd55ffe3148543108e167c0d3979b26ed5ff601e803b06a55fee31596f0abf72024afd57f988ca202c3b294b4afef1d64a5f57f5816e0b72bf9c5392fb95fc60b095eaafdf085434e57ed8ebe147c3ca57dd907a5f72bf5c0b728c55fa63ac936aafcf1d6461f5765a78e5d942f45565aaca3a3abcec51f2f3a5ccabeac7592fa95f963a5872b297d5f8e36493450aae204abf0c8472fbf1d8498957db923e5f6abeec79d0f4e26b49e997db93aa) (ReplayFast.packedGroup 6 0x4afc4ea89770626612471a8e6926061adca8798631755080e10185ff2ee632b2101c3e906261fcc3e68c9d309259244ea89d312ee4afc2ff8aeb15de39a4c318bab2a1e080c926873f0d6e5634409836d0b4e523c9d3834b0f860c5c18c8ccd0b42167c2158659270a1b5c04d84c2993b221c527c5ff1ce91bee42a857507d202b444387f30f9a1864b58986107d20c4c41e87f30f9a293c6678e5106e614dcae589b5136626ac95386fb26d5293e1f483130fe61f34527975f19395ac605688550aea0fa43f987cd0bfe5ac4c30c74b2c9261544ea56b18c320fa418988870fe61f347288b2f165a14dcbee83c11786186ca67974b0e8a1ebc3e196b0b0b306e40dd83f7252d615630d8313107a6152b58c1f704d65ac41a65855a99e582c29a8151135a1c0c4e0584791f20bc223dc75908f560b687781872261547630e951cb04f17fc6c058258be636622bac5750bfe17d46c0578f90261ddc2d3978e8a9f1cf49c2854f005d581e1fb96068aeb02b4bcb857492131fcc1b9830f12115f9e3d794ceafc718640564575815a5f9cc1297e307da18642ff8c051aee5e0c2ba86151ab15f3603897ccafcf5f9cc12c5ff1b415f9e30c97e32c9227544bb97e72606572c35b86c906e6186cb05815b02be17fc5418a8118ee4b0c6c957e78bfe35dabf1c8870bfe36622a7c443097902b605684070a9d3f563ac8733297d153ebf1867b1faa5f8c33d80ad07ca21f469796490a9e61a2bf1c67b2fcd5f5696581af30cd58968cc94bea6ab270c37f92e118e91e9624f982c8cf719ec3d2962510da4d52b12c5f51cc519ee33d9355015a101c341554d8f9a5f5233dc67b0e824d5233dc7a50fe602b43e693552a9a0fd4743867b19720dcc43e8e9507ea103cae781e503d24e0c5db554d8f4a02b41f283fb07ee363c6208e8710821994aa690ab1c81549e3b69526a6ab02b43d283fb30b92f562fa8e5c8f4b1e943a087a517aa0f4c34197e3015a0f949aa982730c21e945ea810106e602b41f883e50f9a58944ea890306660cc40f283c730b2103c9c15355afc61e945ea83d3015a0fc41f2830f304e32cc6589649304a09b4373467b87a619ea5eac7a50e824d5418987f3015a609c1fb8bd5305f1d64131958102f62702c13c0ad080e609ab12c7f32c494d5605683e52fc63624b2487a50e822754481982f0f9a0ee41ee935518e160be05683e52fc63624b2489d512ee240c3d287cd304e31c41b9830f2aa2535c080833329d63612c13c67b0f495f8e43e87a497ab2ff4bb98bd4abcf0dccae555438e2e4dda2d1c8550b451e964078855111202043d254c58cd61d7498847a5815a0fcc3d295430fe653146bd8e612bce5f8aa62c7370fe6128c2ff8d8d187e5314742831304c61d645b59581196e27044ea87e730ae05ccbc28e3eaebf14dcbaf47a58fe602b43e695430f4958761b98101077a0cc2aa6c26306261fcc3e68537135a247c4ca817b07351e961f2961d0a6a1e94aa68d7b1cc25f8e61683c52b01587641e961d16d62ff461f83132ebf0f14bee561d8cca27544d6831330a9553696684a3035e178aaa1c3f701595316bb98d8ca96f0c4c1d153af8f9a5f8a1bac8130eee1de41bb837512c1242648495ca96971d2c8b54a5192060cba527c3bf0f39189639b8624937b2dec9598c70920f1d74a624625807e00e4be1954c875b5ba435a40ad815a60bc31280ad0bfe34cc1e99627149e2944b0e93af005e21b469a87ed10fa1a0cacf8d2f1a5618043a5854f10b102b61d6886d015a18941d6886d0bfe52dc7468b4b079e32dc1b987cd061e0ee40808331120e26f4bb488731d2552de3128b4b079e0eb443685ff196e0dcc3e6830f077204041988907137a498c313975ea6ab0dccaa14f1b8e124d4c262848f0a653c5e9aa886896970eb4436982701592c0638c97c4875b18941d683d3296e2d2cc238cb9061e0dcc5808aff0c4a0eb41e987cd176e612c08083c71e360cc478b88ff2bba14e429b8e632be63902c35c0710615619618a835301da57525a5c625075a0f4c5a594b78e8652dc95b4b4b8c4a0eb4c2383d30d062d2a61cc3d30d052d2e312887d07a6612cc3786252c4e082cc32986b17aa2d2ca988c38b0d71fcc1f68b6b304a32c4c358baeb0df1894c36c3d329921ec44af586b82020f1c898586599662ec49648e80b08f189432e83acae5f1074b9758338a56110425e57d586e60c3c1e59540acd7117c219562596d6592461d53af863a058c1d852a38e961d5c6e643ada54602b440788890c4a59acc2e83ad0772105c9d79624af9f012c02481b6875b1894976880f111259ac312961d2c4e128c1d697d4aebf572c71f43ad89461cd41d6975d807e00e4262566b8c4a0f3c18a83b102c65874b1394d50e6a5d7ab12c7f30f9a5d745b589d50bfe32dc1b9830f308d1e062e985a0875b058c39a8669109258943d883ad2dda4c44017878100ca59aabafc7e72f4e0c54b12d5d9088600bc2ff8afca547203c44480ad2f9e61743f986252eba609c39b84a316d60f44b1289d7305a263caa681612ebe0edc2f4875d25461edcbbb5827894618940b097d587621f0c2f457cf901e222431282ff275f1cdc251884904e61d84a3a82df275e19bc33587c104560edc03697ceaebf5d742ff8e852ada3a32baec5ff187d2dae1f697e8920b))))) (q (q (q (ReplayFast.packedGroup 6 0xab4c2a9413283a5f543738e2307ee0be2a09c2f704d21d14989973b28265d0ac2accc1192a332435d941cafe761bc9a157439d461b9cba15313908e19ac3b39312aeaf18ec44454d78be230d24e3c9c729ae27544bb954304062d243f9831306d25d5ca8786b7283a60bc60f5757aa862d243f98313305e2f72a6bd54304062d241f487f32c924dac9eb8b6b189e2584a34860b0da654ec61543698f9e0dcc10183e90fe60c4c4ea890d12ee0d9ca6b823906d1271eaa182031692159c4e889c72eae5f1e2f88cac938f159c4e882690e7e19a4aa1820316920fa43f988472eaa5d5c641875726d6275c4c7897909465f849898ccf0ece142c66486670d82271c3bb8ca10df2615c4e057578e7e09a42b382f7055a07941f487f306260dcc3e7975712060ef41975757877a5f6aae9d3d716d6181c61a55c18eba5f1aa09c30509461d14423876104d251d4bb282ad03fa504a2d1c2030c762d242d154138e8a0c14156876128ea5f8417c840d2965080e5a48855101e5fcc3b88203111114f617b83f708450dd60969412843b543cae095d284070fa4bf99875040661cc5a48567043a0dd43e587cd2faa27440aa847b183d0dd65a4821d07d259244e992bf13aa25dc4eb89790e96159c3f98313108217d455f8abb02aa11ec1d18c1f0df21c0c133826513a226b470a853f0a7a5644364888b06e9087618983e92c92274c95f975702aa0872babc5f51929080ec3a83e92fe62d242b38395040661cc5a485671bfe61dc64a98550f965f544e88c1f08f60544bab585587d259244ea874b0fe66152c3cc17b08f561de1f4964913aa1d2c3f987cf30a961d6bf98b490ace0e54c3a85f5040561d61f4964913a64afcbef98738f9261c61e28b4aafbf618c5cb5533aa66177217cc84705f25f7c33592fab09f026418f57f3afe617d4c2758619c3a55b460f584f9692159c1ca82032fe72d24bf995431c155fce5a488872a86388abeace152a870f14bf954eb8e2e13125c9c7cf29ad0da64e992bf30c627544bb890d12060fa43f9831306e61f3c1de97d506620d9c1b4958117260cba8f9d5592ff12d2643f954323e62d241f4964913a64afc2b3831302aa17c4c31847b073a0e8c60b8b8f077a097417b874319161b9cc278e0296930fa48f9964913a64afcaa18b4930c62e3437083e92c9227544bb986129d632228f9d54310fe61c42f891f2b0e3550c5a4887d1bf561866fb9551191155560c7818720ad2d26aa1887f0ace0fa4aaa964913a64afcc33895f259618b43f287e302a22d241de94f2abe31f2caf854eb8e760fa43f9831306e61f3c1de97db120625dc19794eb29ad5556aa1887d07d2159c43f9554afab0fa43f9831306e61f3c1de881712ee5f6aaaace07101e257c85597d50fca17246f68c910b5a0ef493a554390fe549e2fd80ac98f71f944af4b5b9086549a5a4cc8b18f632342858b4896a70f041de8b5a8f3b09a41564567aa8655541dc83e906261fcc2b397db12ee243448197f32b022d4c3ce8b9707b661bcc308bdcb0df02dc1fb82f72ee71db4a955543aaaa0ee41f483130fe6159cbed8977121a240cbf9958116a6550cbb9986186e61f3ca6b8331065e0da41b3881704722e4e2d68b93118a26c25c9c1d31725550eaaa83b907d20c4c3f985672fb625dc48697f32b022d4c3ce8c1f1b562e5c1fb875707b60bdc134936b192a274c1b987cf257e0d9c40b94f3041e16b40a882df2a8637c2aaac3b90ace5fcc3f983132b022d4c3ce826122e646049e987510eae276c9eb860b0c0e36acaaa8e35186a3fcc73855558f3a2d4c2b383b92fe609848c087510eae45cc9e989db27ae36ac30587470c76203c70e8df108ca5552b03c1cd2c0d5dce1dc83e930de1d5c9b589d3257e53ccbb99860b0df320c1ed8b8885f309a43b082f905bd248e9e989db124625cc29d861110c21bf637e85dcaee70ee41ed9772b0d30fdc16f586182aa32b22b3cb530f3a0ee42b397f31c16221c711874b230209841ed8b96afe71fccbf9456796a61e741dc87f30ace3254bf9c7c926a9159e3e78566a76f1b0499a4b9391c6236410c93b703d92d4e1dc879d07be0f745c987cf16a52e4e1dc83dd07be1e745c98b5396a609848c0874b10fa3242bafc15125992e4e1ef83b907d20c4c3f997db12ee240c3ce837329ae0cbc35b81e510fa4da41f4975f172255445c9575fb03607a4708456787721fcc1f483132fba5f6c4bb890d12061e741b994d70662205c1b480e5024e12142b39412abcf11942d25343ac924dac3ab8ddc9bb30fa43f9880f26d64f5c9ca875712c251ac6ec8a97152a0bfc1fb93428f3b1e7433dc5fb0cf51e761dc87cd2ebe0fa43f983132bce21fc443879d07b65fcc5d58e75193b098464e479d90fe579c1dc87cd07d21fcc18997f30f9a5d7c3ce8cacaee70fa4a79917302aa2eaabafc7f326a95ac63ab861510c158763e683132c3925863ac8960ac4b069c2d255e78f9a0ee41f487f30626221c43f97dd0f3a14dc9aa86191ca232843a583db230209845d1535586260fa48cc884d26aa589264ec74b23010a76039807107250a46148829d0e49225e44b828c92c31d5c60746fb8ef21ddc4b088128aeb1d74358420390aa02b4443857507d21bec1018a4f2c9232744ea89770bfe38d4af38cac993b17fc1f4964913a6) (q (ReplayFast.packedGroup 6 0x3adc1fd97bb10ea1ca46ef8e970bda39e4317951524c6314c75886b9299a268c4c694e31a8d384e3f08e131e2e21d4c4b98a30bde3822c51c7e110ea17ccc4bcdfd0bf2397a78bce130fc239ec2f98e289c271f8470987e50f5e61cc4444e138f5e1ea41fd8f169a07340c3f387e1312e384a753c7f926a9340ec4b87e71a063a9c3d898a31c2e080c6b183cf2bda6292c51cea70fce625c1fd98a3314b17dc6fb58a38f5e1ea478bc62f1e2d62863b09310b13f18bca8a54c18f8e1ebca60589d895217aaad7d5af2599626e02380450d3962662fc80acabdb0fccaf658978bfe3a9a670c3ed19c162461e783b0a75f1fbca5689be9d4f1f9c3f087e51d4e3854a9387e70fca38543d793af0bea533c734588d8eae184c42c53af8fce1f9470a861b0bea39a2587c5ff312621d458785530fca352c3f387e51a721f943d793af30761804a6798898bea349a9d7c9d713aa22a44bb93ae961f624c2ff88750fca1f9c3d887af161e36846c985f50d923604a6786190c0262446bb4b0f879e5324a6a9627161e622462b8d4b17961ca43a787f305d66232587d8990bea1d2c3f698970e5a62345868b0f2e9639a2c46c6c9311962662fa989705d6286461a8a1b2e95625e5d589fb13f25d2ac49c5ff0fc21f94c4998958bea39e2c49c7af30e56246c1d9557260555d63f695753075623e3a6874f182162363bc97131346155c4bb95f09c23384471086bb1c315a4e7079692b117388c71386c91c29622643a8eaab10f1b0435c8ea686470c8cc1d53af8fda4ebac42c76909f9620e27e9881891611aac3fc4a90c56178ac3ec8051071604e18298129b2f524412082431029361e254961c9acb365c6b28d86b0f7182cc3bc7f7133535962fd8d649b2f365cc3ac5ff1ac961ce30d94ceb0b71fb442c575584e25d52c2bc3fb0c61361e43f8d86b0ab151c0b35849804a00a40b35845816e18cc25492e308be4b92ac1c7650f521eac3579321059309240ee82c9044d237e46088df2b050a7e14f88bab083124401f804901aa264a829d053031643aac1ec4a30c4960ce4059340b05f1e1c0454a5194a22722a6dc27329b5550eaa1884cb0131284c1957c38f826022bacc83f2eb15ebe200983caf1711fcbc556ed8e7a5bb2baac8472ea94c46423931091af030c46b411d80c60472ae0c7352b8127461ed89d0ad631fdcb584625a87e189234ec7f50d395d8e39b97c2ab1718b4bb155378fae562a9d6c7312a6d076e0ed93acab630114ad84bd18f962f423cec2f70f3952ae03986f2a8c31aec75253f59856312c2288c0e92eb5f5c06a81be92df518487b818b20bd255ea1793f5307d240640397ae911725bc4ba89ad27a61c0c1d0467b8a3e13f22a9c9570cf6080c44594ab0b5621fc2ff85530406240466b54ab8bfe17eca558e58afe70eec5e557858bea38d22a9c5ff0aa6255e43a867a8aa7617c10197e30bf602b430d985f0406210418987f3111639642d585fb015a221c75c85531d561cf43f397e312ae0ee41ed8bcb0e5a5e124abc20330be5f8c2fd80ad299e1f0cb05884106261fcc4458e590b56221c75c85531d561cf429b8b431682255c0fd974a92af1f9c4ab972d06a55f8e2fa8e7caf0b0984a67960b0f8605441d08921123e23ac4bb97852b9603fc0c5836d30b60d42befc3fb24c55f5636086bb19795e5644380acaebf263cc2257478e765e9aa99c8750159222e4459532ae871b4c346488b8bf65f8a37dc88b0df5537e03a94deac3b02dc97255e792f25332ae9c7292adf1b24af895df299954cea99867aaa874f44a17553390ea080c2fa85ff0bf652ac73e49018f9a1fcc1b9961d1202205aa66c74d0a161ddaa62c3e717bd52ae43f80ac91e30854478956c8aa71f342a99342a2830fec8a054698fe61b04c1f9467a9565072a17c313285d504e30e9794a6871994ab795f0a3e7098c1cd4dd98e9a142cba34b6b9016579a5a4cdf50b5a37924e3d2bf271654ca2b3d50f1d090be62d68df084070fa43f98b490406550c2b382f927ae4e54ae9860728ce182c7388ff31c69159eaa1820316920fa43f9856705f259249b593d716d62584a3486010c16313ca668c2a85f3550c5a482f913a64afc10185fb2fbd168e285877a8acf1fcc1f48b49040618ecaa1856727ae182c2d186011bb2147cbb145a3a72a59249a18ead1fe639422b3c84705f2550c1018b4907d21fcc18989d513a625dc95f85670b46097413097df309250744e386bb0ec22efc33593108b47128c420831313aa159c33287f30f9626b429a98408acf274c95f884705f2550c5a485a30ec2159c1f48313074605ec63a49c7b0c62f0a373c74b0eed159e12e8261262219a45dd42f986261fcc5a482032a860be42b3982f29ad159e17c954304062d241f487f3108e159cb24936b27ae2dac3a3896128d2182c62784a90cd630ac39c91f28acf0be4aa1820316921fcc4ea89770946159c3e586e7283a204c60f85ad08f6615c6f846e790820c4c4ea85670f961fcc33289ad0a6a274c95f82f92a862d2435d85a32ebe211c1f4831308f60e8c625825d2989159e17c89c72a862d243f98313305e311a17ccb490406550c17c85f106d317ec6ff42f9aa86080c31d8b4907d21fcc17c97f330de376217cc56705ee09a44e3954304062d241f487f313aa0da44bb87452626) (ReplayFast.packedGroup 6 0x175e3ac883d07e65354a65825d0e0e175c1e68b8cafcf16d447897e10bee3052478d7e109ae1f943d88d0b040635ac47895ed1bfd23c63f284d71a16080c6b583cf183e0fb43ac8ac1157a07543008d030f621ea430986111b5637c41f998912996589c0ac815d04ba1c64bda802f1c3a117c47880a1116d5f8626b97e12a02555abf0c5b509ae0754bf082032f0616cabf0c5b503aa54046af86132f063532aabcd6104063402a11cd05040661d22dad7e703a916ce67f861319d509fe1f58c1883ab1ebc2d9987304fe135c0ea8d030e5e17dc2da941d9abe4fa61018cfe8b6b0fcca8094d5182a555c5c645b384fe07543f287b10b6a4fa4af685b28b6b135c0ea8d030b6a1d5c39783c506fd4fa62fe8d60920f4d646a646cd810237d22dac27f03aa16d42fe8da68b6b075413f87e50f5e4d642d9c0810bfa37d2147c28f018e0a22164c6cd047a569213fc5ff03ab20f426b8d030cca1f9c3f087e506421f1c2d98abf157616d46d58757120e37fc24e82c93116388cc1d87291c2655d44eb89d3133204e44548979268a19dc3bb877908fa08f413f81d50a1a4fa2164c5b30fca16d46d589071bfe2af426b87ed1a061ec43d482c9311a275c4c788871c1616b46f88d0b040635ac1f995013122532c13c827730c20564c5942c98e6e16cc3f285b51b56241c6ff849d0eae135c3f68d030f8e1ec43d4988d13ae27544a2897710261adc35d8e1d0eba508c356844909b614243ca8d0b082e103c1648203075e35aa483c5b309ae1f943d898c48b6b13243f285b315762afc26b87ed1a061f9c3f087c70b6a622c711983b0e521d2c709957513ae275409c88a912f225dc9a286770eee1de423e823d019e22744a5953d0a2516d62d984d70fce1f943d687ab0d525074bf045b389ae1f9c3f287ad0f5617d42d985b5120e371c354941d31973604c64c2031a4d507639b826d0f49241e3d787b12bda1f9448393591ab1241e26b87e5040633e43d793588b6b16cc2fa84d70fda340c3f287b10f521d5c44380ad10b227544bb941d0d7616d4af690ab120e080cc6449079aee241c6b258c99a7e241c68c4aed840634fa574c7370f5a1ea43ae942326220b243ca45b59a06135c44380ad0fda1d5c42c89d512ee507435d86b70fca1ec43d48aeb1ce21d7448386ad1c6a349c1018d8107e66244a65827904ee0564b7445b38bea135c68187e50f8e1ebc3d498c90eae632c31d9873039a2bb45748e7530761ca43648e132aea275c2d385b30b6a16ac45489791c6a4d1433b87790c3e167c2ae823d2c6a047c090810921ed632e26b8d030fca1ec4c6558c98bea135c68187e50f626324c65d8b11c2639d4af698aeb19317d426b8d030fce1f843f287af0f5261cc73a8dc730761b24709862113ae169c2d588a91c6a4d14a8e859f0aba1ba46669150b18f4df4ab658c5abda5f82c61c20319f963061018cea99e7080c67958bf9ab2080c67c58b59ace080c68358b18b6202b2c57cd99314f080c6a15897981e30aca8e8c4ab12b117c27e58938eae1d645fb461d8c3a5302c38c3c116dd53dea7b820317c6341c13182ecafc335acad3c2031a15555e3ac83cd06fd53de3a587591835384e3f6983b2aae57c226bc4d70bfa384a47ac8f510bd4e961308984a6ab0f0c9aa539f987a4c8e9ce8d3098072fc41f48c029c27135c3f098a9110e384a4c3c2e905c5135e70987e50fc2135c4398eba89af1f843f293a518a6135c1f68d4689af1f843f28e27312a1f843f289871b3a384c3f387ad0e6e135c99187a489af128c3f087e5130e36749d28c530eb2569c41e8e271c26340c33287a91bbe0584bcb939f07aa3a5c72a946b178e16a43fb85372d621cc44eb89d50e0e23cc4ae85730892114426b8eb1058e1d74a7b54a78f5e1ea430f85a4930f1f943f08d470fca1f849d28c531c4e340c3e394a71bbe5f844c38e54afc30c4c3fc87e50fc24e946298759107a389c68186650f8e1ebc29b89ad123e27544ca886102a21844abe8e78a94f0c4c3fc883d0fca1f847138d030cca1f1cbf08e550a6e529cb5857e18fca1f849d28c531c4e340c3e38987a73a0c4c3fc866513a64afcb208995130e39e29d2c7e50fc2389c70987af3126377cc4b8e7930e63a5c30697e130e24e92bf0c9d3257e1f943f095011c26389c6ce98971cf21eb4bf08bc730c6351ac49ce130fc21f9471398931cf2625e4439896b127384c28f958aa7334e6443058718fca1f84a8098b51b39569e3f287e12b4e62c473c55a78fc21f94ad38d9d079e1f943f095a71b3a1ec412e81610769569e3f287e11c261eb4131826118a65f845e352ef907a0c4c9778c749c2762bc70987e1312638846fe874b314e61c4ad387e11ad2340c3f28e270e5e2adc55c87c7297e0ee40b092a4b0e3629c70987e1312638843f28e270f8e61c468458a79c261f84c498d0907da0fa4c538c1cb17b0fb469257e78c025f9ac5dc3e91a6162de35c98b6abdb0f3caf658b9a73a345ac5bc74b0f5e1ea44c78979135e1ddc22485090b4a069428258b587d2351ac49ce1310aa1f843f29893111162ce38c97b4b16317d471358af8fc21f942fa85f71c4d62b63a5885eb15717cc70458a98bfe3822c53d5011ad1628e35c9334b12f17b474b54e38f5e61fa78bc5ff1c51384e68187e10fca1ea47098ebb1c4e))) (q (ReplayFast.packedGroup 6 0x1f1c3d784d701d214fca2189cb115219d4ad289c325c227244bb883b0cca0c843f9881510260b2423e8541184254044438d6d1c1a0c4c9ec89ad085210e449a892d11b226944c2815302aa22822a0c4d71a0607543f28cef1c561ebc48380e90a7e510c4e589c325c2263ca17956d1ada387c3d881d519de1f9471580e90e6e340c39789070f8e1ebc26b853f2886272c4548675086a0f3c3d695a503ca1d749a885f72bb2380229fcac9158a0ee41e283cd1ada2e64a8094d5060a3084686959503ca56944c0895b2ada387c2fb875d2b5e3802074ccef03aa1f9471580e9078a35b41e68b9906ef0fcca6a40e999de07546868cef03aa03a47008d03120e1f947159443139622a4ad281e50e5e1f1c33a89c325c227244bb89791c4a20ec5638ac309ae19943d687f3102a0b241bb8d6d2a020f3c61094b12a9e53045cc98070ef10dde4bb87f3102a0ddc0aa8313074226b437f826704ca14fc21486fa81d3340c48381d50fca33bc7159443139622a4ad281e50e5e1f1c33a89c325c227244bb89791076135c33283210f5e1eb42ea84a31a1a1fcc40a8813059211f4a608c212a0235b418989ad085261cc21c8e0d126a24cc9ec88d90a8226940748984a9833894a58954f285e2e643bc8d6d07b64dbc17488a6a963553cc1153d98fe24f62a11c55307862dc29d7c75d296948ce24684689a37076413d4cef8bfe135c67780ad03aa1f9468d85ed1cf9346e0ea87e51a961f940ea84d70f62154caf68da099df221c2ff81d509ae1f945878d030fca075475c87291a3639644838cef134648ca677cd030e52241c0ea84d70fca1f1c3d8896912ee19dc0f28d4b0fe657c440a98b106da0f3c1f98cef069616541d84d1b920e075426b8d030fca1ebc98189bb12f2346c39485ff1a96154c6d09233a466540462b52338e9e1de41f982eb29aa2f2a68dceb90bf217cc05698731ced2ba62a98cfa949f1c8c25e490789ae346c5748d03149e1b240ea9233120e38029a8c30510424dba919ca4f03aa48cc2f78e0c9a37221c0ea84d71a061b2468d52338be6293a677c61f0f5e1ea42e1811f0b3d2ba626b8d0303aa1aec5748cef1c3d3a8e6a285531b352ba626b8d030d9207545748d1b9c4a33be2ff8a4e99db1fc4a584ae98d6e2ba452781d50a5a33b42fe8e0c99db626426b4b6b8aa6346a527c4d703aa1f947158a4f2a4d2c3e6d085531a95293e3f284d71a061b240ea88871d7126d620e834a920f17cc2fc97951ced18763b2846516d6069428345b59aee080c68c43578fda0d5a2d9c8871b3115f69a893aa83ab16d40ea436399de080c6a741d5920e07521abd51f2be10bb635d95e483ab135c2d981d506c6181c056861306ae080c68187e506421f1c67c978317e615f43ac826307d60bb46a1457d83aa0d8c26b861d0b650d8e26b87e531920d5e3f2857d120e0d5c6c0950118690d5e483857d0b66075426b87e50c0e184c30880ad149e0d5ca80989686af15f44838a4f09ae16cc0ea8607015a18443f2835718565e0c184435783aa184c3f283572a02303a1abcd0309ae1aec3e3835706c609cc1fe91ab041e4eba1b1c3571a06135c35d85b30fda19943f287c710264ebc4da89b32c824a9c9ca836317e50d5e3a88d0309ae1aec2d981d50c0e02b430087ed0cca1f943e387af0f52169c2cd84490d2e262c4c6898f2c8227544dd978317e61fb41ab9394949f135c2d981d50c0e02b430987e5180a5e0c6ac49078bfe16ca30ec6072f29175ebc18cec8afb16cc0ea87e50afa241c2eb83e5304e184c30885f31ab235dc673875909ae1fb4681936b13ae27544c789772ada18746b245d78bae241e2be85b303aa135c3f280ad0c0e17e46c045d78afa16cc3f28887304e16cc3f28b0f304915f62d981d509ae1fb468187e50f8e0fcca6a857d0c22182c0568887161e175a478d2a72739175e3ac85d70e5e348c4788ba68baf221c73a457d8afa16cc3f285d70bfe349a2ebc57d03aa18043d883f3079e0ec40ac962702ba532c38c85d729aa0734b568907246616cc26b87ed1a061f943e383ed110e5cbc211836d2b22293a2bec5d7110e1ea40ea83cf07e61ec4b1394d529960ec40ac815d0e32175c0e686012d5a241c91982b70f5e5cbc3c18423044e0db42be859f034a075430985b30c02135c3f68d030fce1f843f287c70be6508c1f6939d2b2227546ee8ea312ee1872a11d72519f115f61b681d50c2616cc30084d70fda340c3f387e50f8e1ea42d3857d102e1abc4dd89b30be64a9c9ce8d3f19f22dbc6a18731316d48ce3d787a9199a04242e1859e9d473ab46a18ea30dd2085491949078b66135c68187e50f8e241ca1185f31a32392cc63939ca847075430982b70b661f943d494b50be62b4ca748db8920f1d643f68e351a1e2e6c39788f187da0f34a5f45d78b66549c26b45b383aa1f942d986070bae17f46ff45d783aa16cc30687b10bae57b43d789068baf07542d9860d09ae080c3d7935919d516ce26b97e11a060c843e397e70b660e541f594f7110e555a2d9c5b503aa18043d885d719fe34045238a450b66336c30883f3079e33f4c4894cb2c4e05640ae802f08be529c0d288b68baf5f9c3ac85b509ae23c4681872f03aa18043f686650f8e0fb49ce94bf13ae27544c789772ada175c6af94230c2618446a694c11ab9) (q (ReplayFast.packedGroup 6 0x4f0e3af804f0092127c9e154678eae616aa14c763100e5dda9e8c48b092a13f29d5d3ab270e58729d9c3cb1765416601e971488cf122c45285890056119a81fd059207e229482e53b1862a57b29d4d3a90c16184472e53a99c76181c718539f8096013c2d2538d861e0dcc2a84e979d2e058430093b507e63a5a75bc2f7055d3a5e74b8d991d3317fc6b34059a65a016274bc87f1d2e366c6c4860b0c1a3a6274bc3fb1d2d3a666b992bb1aa9190e32191e89d2f180423e8e9727b6355274bc60108fa21d46c4860909c235ca23ec1612e3a1ee43e1847c9d2318cc0dd4003809e000a710c7230e225d72681c29d084531d618a98909237340c2fd8e20873f04048a7432f87820e7a147c9d3257e275448189d711d622a4398826106220eec3ec81e9275a31d4144832f051e0cd433c847f0486246a72fc66f045e3eba561c7551585340e681895a9c7b0f0c13083eb1c131d644e74d8b907e14e43ed97ca9a0721fc75b85ff1c4132d61e2891c938f105c9d4492382fa420a37fc6110a76248c4e383a313a61bfc43049db8a765caa4b5c49f2f0d256ec548e97126621b474c49339266362cc5d8e0931523a5c4ad87db1a05256ec548e971a06256c72f98a91d2e25ac4af83b91d223a644998d8b062248548558e3c92d7256c72f84a31d223a644998d8b0f5e03a496685e3196a05443008311077a0e749e989db12d53a46c548e90a70f1224235535d85d20b729adc79b10991d4e3fd8752a6a34b84a1744af81d2211c38d84af2f2517ae42397990bd54c8e07488470a86189c404979b3001485629b87f72fb912ae25580b50a0d3fce332980a9d2321b474b4e8b8cca1cbc9c694429a634ecc1d047a18f421772677c66b0cd21bba4e7c9cf19de1e6cabf4cefa6d61e5c4e74c3d87d24faa5d9c72b10992b263fc95e2958f1ad4357842f2aa52b0e1f3942f042a50a4162498584d233ba499c98512662b0c18a83f307612b0e56383f3196a261449993b1187a34c474582152b5a08bc5618ac917660f1c9144e8381d21aac113824b06992be61298206958f0fcc5638e83130a24ccad68ac315922ecc1d883b30f720c5438c9629196a07a41e39214958f261449993b115922be457b83f307620c54ad683b107661ec43dc831d0e221c6413c9601296a10ac0174933879e32d41e98e9715922ecc95989c3254e24cc1fa83f1273e3a62499c3cf196a0f4c74b8ac917664acc4e192a7139623ac1dc8985158624cc61e841708322b1c748887326463a62563c25f05d659147f9919a92670f4c499888907a62b1a499c98504e60edc1e78cb507a63a5c5648bb32566270c9538ac315f22bdc4398e9912d618049c389329fe705ac8e34dcf81d25752681d85f196925fe0f48f9492d725fc69846fda54e25ac29d86110dfa50e23a9c75326b92b0e5618cb5062a340c74b95ed12652b0e6818ac31d322b1e57c8af72f5e2b1a561cac31a62340c74b87d515922ecc1e4873307ca2be457b87f907da30f413993511b9e46ac9b2824905fe4aa47488ff30e96580c71e86010c22583c72f53519a621fe474b87d515922ecc1e4873315f22bdc3ab93510eae34c43fc8e970faa2b245d983c90e66397c3099602a6a305849c386012c0549e625684329587340c74b87d515922ecc1e4873307ca2be457b8ac31cbe5ebcbf896092be63a6461e86011c7a1d646e4c7f72c052b0e5618d0390da3a646818c3d07da34c2681c3e507a6589c57c8af704e656e4a4a93b10f620c740ae802f196a2b245d996ed1c12340cc188e829a070434b48954899df1dac9ad4b678e864ada564ce0925da17d472f4ac79cbe2b0ec558e96934b021c017498592b6058472f495b8bea3822499d8ab1cbd241e423975a914362c474c85a91cad1f9e0dd808d037d1f96074803d00760d423f0c5212cf91b3607483152ffa581233dd4071b9119d6074834d068a0d4a323c647250d135e9e891f283ab44dc2af927881d3135c0ea80e92a6617ec0ea45d5893e19ea267c7f30d76519cab644cd96ee154c5b341eb83d63462164cd430aa636620f5c5531aed001e11d82f111f2235444e800703d507560ea85fd059111f6b738868859303a423e82c910e6381a164c5d508fa1f9436682c901d21ea4c4f42c983aa11f416485fd0bee37d2164c1d509ae340c364847d0e5e20ec0748665059219d4264874d09461f844e588a912f24d14a6687790eee10d460b82eb0a12098c5c787070e8a0f6c26784cd09820f1494b862f21791f860ea8d030df70f14a21467588fa19d42ea8da68ceb538c07445d58bfa0752164c1d509ae340c364847d0e5e0b2407487c70f5235842ea94cd1a9a0fecbfd45d58d92268c4bb93d9301a35722a0d3d1288511f643a80e883ab03a443a80e908fa1ea43f281d51b560fecb7841d588fa1f9470582c91ad603a426b8d030fce1f843e387a92a2a307c131875b07f621cc9318e233116387439494cd0fde07544cf95d3266a1a5cbac85a71be21124bb58dfe88fb1f9470580e909ae340c2a08dff0c56189c6d58df10fe216b4ae9847c8a831f942f88e0a83ab26344c789a3137653349ec81d51b5514fe3f884510ea60bb223ec8731c4510a62fe8e0685931ec4af687e501d221d436687e50bfa17c46ff41d58c6237c2074ccef03aa343468181d50fca33bc715872f120e) (ReplayFast.packedGroup 6 0x21ec37494611ff6103c7da4b2b875614943e087ad069a2cac5e0c66b0f5a14943e0834d25f62f04bc38ea907823a2c5a74ea99d525f746034ea98f5a14943e0834d2f0e19ac97d8e8a9d433cdc7a486951e813a2e389871d30d12f0633587ad0a4a1f041a692fb03ca1c4c38e96af03fa2c44a5983b530d22cea59fc5ff1ad92cee62b83c5180d2c46b5786690cd60ba417b83051892315c62898310e5e58745884b2b8cd64bec389871d0cd219bc03280491446081c17b82e0965359c47b74b11aba25692365c66b0d963ad41d58c4d16220fdc7ed4b118cd61f04a6483c51ac91b2e1d5866b189a1f0433496af1782532443e887b1aca1ba4a3083c11fd51b1e0f48f908bb7176c74543ab8d8e19ac33782b7045e19a458883ab0eaa08547d2840f0822101c7b783f31b2a368436587d103ca260c6cd8883110e367c6c7864b295925feb29806103dd0eae58886c70cd61c4c38d871d0f821c2c5958b271aca3ad41d5897e964b3cec1b08fa292ff19ac3348ea10e3a1f0433794cb2a5e332c5e0820b12fd2c5638e87c1081e105c1d743ab880e0ed41d585f71ce52c46335866f056e08bc33496af10fa21eca3086e91f623fec10a840f178260d475746c78a4a1f04334866b0f5a1b1c5928b152d5e21f443d8bc116223abc37483dd069a0bacbc38fc4964b1b1c13183130cd619bc15b822f042a512c7d2898b0822101c95f8f6f1f4605b41d14b15862619ac3348ea11d6a0f142a091f2962319a43358ea117825e4c66546cb9f1e149438e87c10cd21c2c3d68fa3055a0d34b1446c7856e19ac363887b110a220cc2d86cb042a17f474746cb8cd619bc1178fa5080e0f147d146c78cd619bc15b822f0a4a19a4a3095e3110e21f4ab28f1f1f423e94122840f0822101c7cf8f6f1f46032c09a86cb0d8e2cec7548b3f1d761af4b3e46c78d761b1c5888b152cfa3aaa365d5e30cd219ac5928b291d423acc75a86cb2cfb0f0ca0d4f1f8cd608542fe8eb48a4b19a4335980b081a1054bf098752cfa5e041f38fdb1f4a14941c88387028a3a24abf8f1f065a3e52bc0d7e10e26107438e980b081a0b7c334866b3062313462496dd91061aec62a567dafc21f0420a871d081a0ebc334866b1b2a3594779c6bb0ddf1ae46cf88831b351496c3a87c1082a1c7420683af0e261074c0582df0cd6609cc308fdb304e61d410a866b0e26107438e980b081a0b7c3e08415075e6174bf0852528c23abc43d83892cfa0efcb044525881a19ac389841d0e3a602c16f87c1082a0ebcc13987530c23eec15e8ef3042a617453686ef0e161e5443e8eb507860efc5e08ccb2f020ac4b6e8525252d61d6bf086690cd634ec6a086bb0d7235244418d44b0c30f9cc2e5827afc21c4c20e871d3016103416f86690cd660c46268c4911061aecc13585d9aca085460357e18f82105438e840d075e1c4c20e980b05be107c377866b1f623fac7e28f8b1ff629b415d8c0717ea287c1cb83651ece3d24079937b010e5f82587cb0f1c55616eb3e8eb8b06319a43358c4d18a21ae462458279d66352410a8c54b04b4ba47a458238d723a52c06d80d1f015186af186690cd6246ca308eaea02340442428483201940468089014b01b3dbc34a8f8ab01719ac3379632b00f5fecc00d85d1c195fee2fe85fb1c555f9eaea95eaafbb1c743e086690cde1eb4bee4a6d94da2cac10a8a22acfb19a4335967caceb59d478357e183063b7abeed57907695f5e19f966caf975a247c555d582b205749bd46ef90661bba752cea52baa3342a62d4c518f15ebe6a58c69077e33a2bcdc1af07695286334866b092e5282377c2592b221bbcb62542397922e14a118b98af330f0c6748d95180e35946cf84cf1ad95e56bca8bcb078a2e12bcac3c1079a3682bc9d3ad2bf65372b8ed71d02fa05ac78256958cd219acb4a8bbcaacb19a43359564af0f19a4337824eaed72244a215629a81a58a466b540daed65032bc0c71d0e160c14156576b87920f0c63c46ef8cd219ac12c84930ddd5d767638f7105063daabadccd70bee32babaccf4f1ea60a0c762572f9ed63dcc1938f76ae3b50f47834fb58e161c74156971d1f893b3e7da8f9105063b3ab95cf951f960cac78f571d8f5a1f041a68fd91f3a3fac193828116c15c563da87ad0f1a20e2b73c24101960bd2b6ec03d0e3a1c2c15881fd01ba01f2b64c66b0cda162423556c58e361c2c25e4fe79fce20447e456c38792509ab4acbc90d762f02b44d6891ed513de27b922aacfb5b7475556299d5607a45e556098cd219acb04561d8e9e1d24626560999861ae466556058e921d346ed56018cd219ac03a80730dd948ce335866d2465578e33595e2abdb19a43359780abcb124428a55e3abc61b2435c8eb2abc719a433596c31d5151fe075947e853319a43378299049f093c10355d99f165b147b855d583d22f12ae9c0f32d9152b63f787cb0d7652b434c55b9a9be56be24a8532aadb55b44ad55adad2a3892474c25f11d1564624b8ceeaaff335466186bb1995520e07497fd290555b60568e0ca7c712549f1469da7924df434e43698bfa02041b44933815a24caaa9c0ad154d553e30f81cd2fad55261e38a3a95bf020457585fd15bd549e39f86d51251547ec588816a9ef150ca6754e99012150c9cf54e38ed2127c28354c18bde29d2a58c87b0ba1)))) (q (q (ReplayFast.packedGroup 6 0x12402682e68bb71c4c38e866b25f655ec16f42c18cd619bc34d822f0a4a10dc09d800707ca1c7433494cb14d62c541af835d1e6e260c7cf82b9189a28746248a2118ae0b0434d866b0cde08bc38e800707ca532c09d8b1506ba0d7c79b8a6b0096260c15c8bc11f450b0612087c10f5a0d1c20c8f0d25be3dbc09886bd0d72524a15ccf9f1d7a10dc09d800707ca14943da87bf0f8219a43d683e705720b0415f8da11b2a3bac0d281b303323d442f58faf0846360c1dc85da9307079421b813b000e19a43359787060a2c441f38da11aca36546cd87d113052c5634d86690cd61c7400383e5299604ec337822f0a4a3e84c308c49189a2c542358b25adba60c258ac66b0d3619bc11785251f421c7400383e5299604ecc308a6b086e19a457c83db16763f22535c0070cd619bc34d822f0a4a1f0409d87ad06a229ac7d08365199a3ce2535c525000e04ec3d687c106a219ac337869b045e0d7c1ae8ccd1e6d1a6e00383e50a4a1c4c38e87c10cd61eb434d947505be0b8c97d81b5069a0d441ed8371265a106458a888314d62c94b4a4b1594d62c54592d75d02de5d6258ad5ed178929ae7b38edf02d63e2a34dc00707ca149417b84170d35299e3bc937317651bbe7ec966f06be6092363cb850cd23654292866f04161b1c63c469b8e261c743e087ad2f860d34bc382de886f5abc09d80070a4a19a4335843710fa21ec1ee86e928c25f0c235cfd906ba3ec221bc66f2d5e19a4105813b000e1494335887d10f61ba4a308fd906ba3ec4115836f00da3ed420c9666827714943e087ad027611acb578b712f0e105c58a834d086e33a41dd8c6888d7352c09d8417162a33a42358d45060a2dc4bc383c3086d11ae09d8b15082e19ac6a0846b17ea1d543348d3b1a961cbc17485250f821eb435c8779134626844b488912b4a510c0f2834d2f5d11ae09d85250f821eb417b8b712f0e105c58a834d2f5e10de3348d3b0a4a1f043d6834d164904ee377866b1a82299c53586691a761494337813b1a961f4421b8d451106352435d87ef1fb23f14595820f045e4bec15b846b07721064a218f8b1396272409a80cb131e25dc6cb869b08ee204a21bc13b1a961bbc3358d4114ce29ac3348d3b0a4a1ed43d686b91fb23f141208b2b25f62ca423587ef083235247c5883901964c1caf28d0d086e400a595c6ef1f8a001c1f287130e3a0b7c7d882bb17e92ca63358d410e9219a469d86b9041e4bec34c846b13160ee4bb5413b8dde001c1f285250e261c7433596af10fa21ec5b88d4528c23f141758bf505be4bec7ce813b1f691bbe334866b0dde352c43e887b0dd11bbe59486cb8cd219ac44288870dd1001e00386ef110a34d436585fd1a951bbe33480070d96352c3358d490dde1ba44438b298bfa34d2235c6691a76149438e87c10e161eb42354b25a84e31a2377c66b000e35043348d3b0d763fec20384111fd6061c7c546cb8cd21c2c33587ad10fa21eca3086e91ff6101c95b446b855a0d345b896c318d104ee3348d3b2d5e0f745b881e918d1001e09d8417000d0dbe335866f049208aa16bc2d7009a0dba1d5cb291ee50dbe389871d07fa4f9416bc7c12fcd001e16b86cb02760eac29287130e3a19ac337866d07ee3a2c7e582e31f760dbc11592fb016e01ec7ca8469083200d47f78f7b08f204d4065800704fa4cb433583f71d163eec76992fb05063e5216bc13b080e11ac0a882d70d96149438e87c10cd219ac7e5836f076e0dcc6b286ef1b2911ae38e87130d9651d4292866b07ee0b7c1718f5b25f65cac1b8c03b0cde19b404680ed005d0b5e365813b05ae101c1b7c7130e3a0b7c0da8ffa85af0e5416b813b06420f8c13e86cb07561494389871d0cd619bc336840708323f2c16f8fbb1ef60dbc1b8822b25f6032c03d80772e563e5417892e9021600d447c8f3d01c623048f281151fde158c2354a3d910a221ca3046cb87560b5c62b86cb0bfa3102365c3ab05ae315c50f8a230cde17dcba58c3685af04ec1ee82d685c331240f48b4e85af0b5c292813b080e3f2a16bc3ab05c22f7cb578b6105ae04ec1dc83d318f20c4c130839b1242263c3358ccb0e261c7420b887d10f60b7c66897bf19a90b8633796af0cd2082c16b8f950a4a5cac9748f3d06c23e940da887d1ff63a9443d95e285af101c09d41b58cd619bc0cdc24d045504ee1d586cb16563f6c2928fc9164a1c743e0813b076a066ca1d95d4833714940cd87c129922f7a0cdc7c10e3a0ed47e48b250fca575209dc5251f922c943da87130f7e1c743e0866b0f5a066c79d813b069a4bec0d381b1036a3d5c2f582d705c2301c0aa8c36827704ec1fb8bde85af1f04334866f0f5a1f941a6834f266251fa0cdc13b0a4a3f243e086690cd619bc3d6804306c204ac7d1822b045e0b5c97c92fb046209347788fb7069a3fac0608a3d1986582435e9490827719ac337813b1f460fdc117413b8a4a3f2419086690cde0d8479d8ea9033601dc09d82091f253aa619085251f9219a4335866f0cda03ac7c9967704123fac03d86951fc20484235419b834e066c7bb810b2d652c96025804d16492cae59583ab0f823aa478f94c9281b503466b83c518f150361e583bd1b413c7e62b83cb17bd3ace3e08eaf29922d3c1e38bde9d5f50346d097f319ad3aa629286690cd619bcb57887d0416) (q (ReplayFast.packedGroup 6 0x1a603cc071d82063c20c8f18980f062c0c684191da12f7e00387b50f7e19ac91585a5280e2f06a0194048ddf1bbc80784d320112c9eb2b8b270ad215ac7a04b27a00e15c47a24a23964a2c5405083830e261c6c7c48f07164e140c7c184d50cd648ac7838b271f063e2438d87bf0bc6062c31f8ec714465ce428a4b2b80962caa511c7b50f7e288c54685a5165703cc4d24b2789722c9a592c38314da065c1c195e501420e0c389871b0cd22c949788500964b3e0c7c28b2507061ed43df86690cd61eb49158f8109a62cac4d280f30b423cc42b68db31b6a2cec7c5980d0d7636dcc058838967719a4336961896572c54594cf07164f062c7634b15962a0e0a592cf831f0a0284389871b0096013c4bf8f310a0250447c04b1581da2c4628a8079021129b62478514944718043da87130cd619bca028dcb000e21a4a8a8195181608bc67882151edd288638d870b09851bbe26a84d92009149632d96c487070e0c2928f232d8a1bbc0768f5d02de19847bf46ef8a4a3c8cad58f7f1446149479195ab0dde3dfa4bfc7b50f7e012c02785a092330124a8b438387061c6c3df85e90dde067c7bf46ef8a4a3c8c0c381851fbe3b544bf83db2d1d0e0e334866b0706203c37786e920062884334866b1cfd20de075937a8ddf1bbc38d870b0f1a12f2377c383106e400c43e86690cd617c42fb8e8d0d763a122edd2fd098111deba792fc87070e0c4418a2112b50e0e41b83830be2256a1c1c383200621ec41b86690cd617c42fb8e8d1d0a1ae47494383906220cc7ff8fcf2d8a04e4b2896012cd2176c2928f23007619a43358497261620ac37785330dda3ff47de84ed049a094c02384771dea3e9cb5a80c111364d1c48c836107063cfc535c32125d128f63c686e8906f1494791883703ce28861b485251e4620deb5788371efe288476a897f144705bc7ae4a21906e06147bf48378e161eb4363c419256d176e38d870b098a40043638f5d0bb21c6c3df85e30a4a3c8c01d87b50e1619ac337866d106e0124042932d005e5abc25e80eb1e7e176c50e85a509125a2a50ece2d0bfa38d241bc5251e46333436381c1082206e2363c71b0f7e178c80085251e461ed438980ed06e21b1c76a9653010e012c027939f02ce3cfc28393a10bb6501c56546cb8e361c2c26246c78e361c2c04b84c486e301241b845bb8cd619b49c345258d8e104441b8ed50072149407f87130f7e1c743e0866b0cde19b42dd804d144208bc17180850332556a2ddc5251f7a1b2c7e784111fda20dc76a8a1d01fe1f043d68fa71d160aec1ae85bb179920de0be8f7f031220da510c7130e3a19ac337819503260b8c117452594423b540be8524944310847bf969b02fe0a7c7ef4a1d8d963f3c334866f06420cac1948f971fbe0a9410549a58cde19b401c89a4859f0924167938e93071e543ba891a906f10647ef46ef8cd219ac11882450482400c7de8791092e1bb2365c41f0d8f06047bf46bd84b220dcac845db8ac619ac336856b0ae23ffcc408ffc8a4b10847bf446b8f821eb414c834f2af510de042809e85c308dc1b0821685830b9c1b782e2857302fc0658eec82771aec35c891a800f19ac33782e10bb6001c09d846b045606d403682d714d504ee17082b705720b0421b83b91d65001e2ed82e105720b0409d800707ca1494389871d0f82083c1b2835d05ce1b1c79c81a5076d176e17082b9058210dc09d800707ca1494389871d072a3abc2ed820f06ba0b7c20b8fc88bb70b0421b82b9072a1494003813b1d5e11ac1b7871305c21c741f282e307c60f942118fc903320d7c79d446b85c2001c1f287130e3a1b2c16f42e18cde0b0433482b9041604ec003866b045e176c7c7846b072a0f9c17094c48bb719bc16086690572082c09d80070a4a0d747c88a210cd629b409d800707ca1c743e09861042a0edc59395d488d719ac337822f058219a415c820b0276001c1f285250e3a1f047d08f8f06be3cdc025846b076e4ba4aea8f0d065628fa235d4c50d7a07a45c242b9858204ec00383e50a4a1f04335866f2a5e176c11794c508d6301cc2e8fa106be3cdc15c89831f1e0c9c365c4171f4511ae003813b0bb619ac337822f0a4a0f9c50f8a230dde11ac365830504ae0c0cb2893c110565b12365c007058204ec2ed852507ce1bbc335866f045e11acb3b871d0e160ab42928007027619ac33785db045e0f9c377846b05820f943e0952f298a10dc62b83bf0cd21af43978c4d0ffa1c4c38d84190d96510c62089cb1392263c4bc897717263154441883118a258749bf94cd0eee1a5c1b2835d182214242248f390a0206ccb4f46ef8bb619ac6268669000e04ec1f287c12a5e2c9435ecd9507ce31222edc00707ca0b0421b813b0a4a1c4c38e86690e1619ac337866d0bb61af417b986f2a560b7c15780b3045606d401c802f00f611a450e86ef162228f475585fd1d0d2876160813b000e14943358ccb190a28747ec900b06be11447a481211945287616086690cd62874abf4b118cd61c4c00383e50e3a0b7c0da82c10bb610dc09d85250dde28f4588985b0bfa608c7474b118a4a001c09d82c10dde10dc389870b11061e54ab284b92cc60dcc2fe8eba94d7001c1f282c10bb604ec29286690cd631e46b28d951de61bba510c2e117bd2876441960919a11af6389871d0d37) (ReplayFast.packedGroup 6 0x3fd2377c0e31f4a3ea41af93df1f423eb412a82128ddb19bc33493310072015405d836506c23e547e581d304aa52840a2821900fa3fec24486951fdd1afe470811288a7230c49e84528573032c37782b9009213fe0c0816f1e22594c7a9438388ea4efa006c3832bca003227bc6690cde5a849989424867b19a43358a3c80bb19a4335805d19dd00361c18a6d00190176b8a86ec801b288400683830972017406680cb0b7a3f04042809f030e3f8a02ec38309ee145403a80670cd24bc419e84b9001a00fcb2a805d02de0604782405d928e5b043df90112cf21ed4334866b165607bc2d096832d5e252427f85ff1c8e392c56886bf0d7601724a4c94703025a624a3c1811e5113fe334866b1bd637a4b408def1bce1ae44408dec89ef13fc2ca84f6925719a433586c90d822c1227bc4ff021e13dc006833f11ab05bc46a4837809620da27bc92b067a0e0c25c87130f8219a4385866f0f5a13dc3ca9331128e0d3227bc00d02de00343da833d0f5a20e41c184b91ece3d8427b818712363d5c3ba8f53128f027c0118b10925713fc08748d5830e3d5a27fc4ff07051e4642d82f08ddf032c0628ecc8caf15b444f45bd819a5b1a289ce050d76380a075d0152d9a402a006c38301d60cf400695e508321ed438d87bf0cd6067c0cc81930342167c9998b27083e1c2c3d692b70f6a20e42898e330bee3952289c4f70a2605ec7f5451382f63f9a27bcf631ece20447aa44858cd632fc289813b0d923312006c33d01d600341c184851dc210640c68ef0890b3bfcaf28efb090a195caf28efb02861ed438d87bf0cd21c2c28a92f10212333422c848f1dee008c0718ee30b423be4261856d25fa1924b578375090317fcbc2433d96760e0a075c00d070619a43368ee72c3229b47c5833d1ed608fc01a8049007e19ac3378f8309061204af28f8509ee3dc4aec86ef019e16f446a89491e6203ac9bd80852eba58cc7b78a6b269116f6067894b2bca3e14324851889ef1204af28f851f063e2c024803f0f6a19ac337866d0f5a0b3c7b785bd01923b1c042802f0c9203ac798841d1ee620e4408836112b634f433184f7301916f619e8f6b059e3dbc24095e51f0a3e2c7c18483047e00d4024803f0cde19b42de8ec7010a00bc07180eb1e6204b4ad8836506c23dec2068f728b7b025c51044819f163e0c2418f0709023b1c06485bd0f2204c40998f7330823e123c8c33d1ed63e2c11f8035007e50f41678f6f009219bc336808d2ba600bc79880e32b620d940d58f7a8b7b3e0c2408ec701923c1c7c58483067a3dac11f8035009200fc389871d0e163dc4aec87952eba0abc4fa85bd2ba63cc4093941a8b7b5c7476344819e0e1204099879089030124336866f007e02140178f071f060cf424080cf1ee216f416988d72ba65a5a46bcf7b1ed60b3c7b780e31e0e1efc38e87c10f5a3cc407e8365053e568c7bb8353075e234419693cd078231622dec0490cda19bc01f8085005e3c1c3df87c1252e16f407e88b9853e06347bb45bd8e261c6c33581b302425dba240cf8b067a3dac11f80351f06120c24093bf12ce22744a595e51e0e120c334866b1f0a19242ad85191c1e16f2240c669008e12023c8d5e51f091bbe7b98f8b0f6a1eb42d3881110721bba19ec33d1ee63e2c53687b50e3619a4385866f0f5a57947c2883910221bbc99884c28ddf1c4c38595d90f2a246a19ece892d560cf47bb818d1e0d197e12c93368caf1c6c38580df2c29144e3358cc7197d12069788f80880b19a43358791288100361c18405001a3d2c0d184b91f06030caf28f850c9212042898f8109a622e2289c0c30cd648ac2648b1483473d2c0bc8ec6801b1014006841903463b140c78f56834705ec0bc8ed0814f17c450e400d81420e0c389871b0cd612e4006922b266618cc281400d8706101425c800d200a3d7c0bd81751fc23c940a186ef0a290036202800d07061c6c25c87130142140432f87bf0e161eb42f480a70cae1b1c4958dbd0bee3742069c8710c71029e3df871b0bd212e438980a10a02197c3da871d0f82288c0618475034606741db85a1014e18ec289894b128e23049fc80d327c23d8c797800927bd029e0d1863910e21c4c38e866b084221b443982e3014e235c495c5fd0be2371a46bcd511ba2372c6058cf11b9a22ce1e28956814f377c2fb8dc4801b0e0c25c865f164a579400687bf0f6a166c3e087ad0bd61c6c38980a10a02029c802900713064abc46b40a7814e40342b485d91b5d029e06180d31166254431f9706801b3d8c7af8f61018624ac46b800d014e251a45cc8b901a52c967b290090972403c23a80c30cbe57948098649162b22e44c1c0c32ad5197e25c865f1305288e25c89839ec205ec20c8fe28cbf19ac264922b09a63d7c0bd865e8ddf579480384b90f6a1c4c38587ad0926402c08497d7004620e47e8809f1022260c7df465f88323f82202c0a107061c4c38d866b162a2c945118c070972140c91586ef0f6a301c59587bf0cd60e0c389871b014212e4281922b0b4a178c0f996af189a101432f8007082221a2202c7b516561efc2d281f32d5e3cac804818d1fd20a7c2028fc301421c4c38e866b1ff20b8c15f93f50bee302232fc8550cd60e0c9158b270f7e1c6c2f1865f17bd3136389871b0142140c3df85e31b5e17dc6dc4c1187d6))) (q (ReplayFast.packedGroup 6 0x2cc7a581450cd219bc14c8ee70182020c7b8933104263dac1b782d3001a02cc7c084271f16014402a80371ede60340e98013111a250c46e845501460862061c1450166003421a86690cd619bc0618f830572269414c804d009e3b9c0608f712662084cbe5980d16090ae6059814501da0b2c77380c105723dc2165c00d0166030c7c180ed1e0e157c3df821b0f6a1c6c12a81ad1f023e242f185a50ae217dc6f242b991723c1a061c1450166014c334866f0185086e0a280b300a619a4337821b05723e0c061c0c3019e3b9c7b8829906e24cc40d588d68573051405d821b03de5abc059800d086a1f0433487ad057203b4783855f06f238540c68f77054a5f2c35e83512cb2325215cc0b30cd6269414c8067009a013c5918ee7301a03042028f7084370514059800d086a19a4385866f0f5a086c16582991dce03047b8933104265f2c15c8417256d0ae610982b905a706e427282e48597086c0598f4b028a02ec00684350e361efc38e87c10e16008c07e92fd2d5e17a416983792a96125416597cb080a0f6c1564379801a3e140d985570b7637c42b68f8085a702cc01180bb25fa0b3e15282cd82f63dda165c6691cd217c42ec8e850ca63e2210dc0b31e96039c0a287bf0f8219a43378f830186033c7738f71059e0a649969331086e03f413e96af059602cc7b582cf1ede1f043d68321069a4d24468821b08123dea165d66d07565cbc63342b98cd219ac3378e9f036e0b34c064299807219bc336891883671ed43df85a1091259fa0a2c00d086a1b2a059c0570176003406280bf0572051476c8ebf04260b3c76f8ecb04aa3b5c213869501663b0c0d98ec501ce0a6422b95992d0d0a6612a8ed7001a10d438d85710ada3b7476d84ed0ca61254b6b41b3801a095476b842706e206b47608edd0ae20de44d840b3818a051415c8ed904263b7c05f8ebf059e3b2c12a8ed70d2a06cc02495d3016506ce00686690cd600f40d98b028167051406282b9017e3afc1678ecb1db2084c76f82551dae1a5438e87c10cd63b140598ed1076a35941cb81b11da506ce3398ec881670b2c01d8837028a031415c80bf1d7e0b3c7658ed904263b7c12a8ed70d2a003414c8ec90ce6100c3da87130e3a1f04334866b1da60edc6b281b3016621a46088c42859703140a28ec502d23b020a2c2b9019a05142de843700920b3c7f18fab05960b4c337866926623e64b298f27279a09f445d42d3819a051415c85bd086e3f8c0b68f60859703340a282b90b7a0b3c7d58049007202149bd80e3086e014c46882cb1e86568c10d83611fe210247e942cb80722cac41b96b28437014c1b295a2828b0ae41b780bf028a086c1658ef7001a0ae41098eff0cde19a49988ee90ce63bac34a841d1df63bfc3da86690cd61eb441c8eef10223a7210dc0bf028a0b2c77b800d0572084c77f866f0cd24cc47748673007202ec335849504363b8c1b78eeb0d2a2c144c98eef06c234da10dc495001a02fc0a282cb1dee109c15c82131dfe19bc33493311dd219cc01c80bb009605044c9807d1dde09247758695043624d4bc5421b83a6015c02a88e311b2254c10d96db06e61b42165c00d0572084c05f81451dfe19bc33493311dd219cc05d85bb09120b942728efd009e003433492bb0c820b2c59596c91dca3bec2ec85571bed0b2e01c87b50e261efc3348ee30b3e264c777836f1dd60d84b928d2a828b051412ac4e905c9051615c8145001a0124b2987bf035a2cac01c82cf042619bc33493310f6a19ac2d2965503023c047958f0b1e1a3c9433986950ae2390a0abc7f906261bfa0a2c049007202149bd82b9059e084c33786692662014405d87c1028a095405c82b705960b4c172843f01c6003438d87bf0cd63cbc79a8f371e823a840e98427277a35942f4815711b90b96335866d05c910fe04282b9007220dc04f96b285a70ae404281450072084c1694255828a00e404282b904260954169cf491ece20dc0b48f2c84ab19bc15c86692662051426484ed09d20954167800d0f6a1c4c38e87c10cd63d447a78f2f1ebe11540e981b10d2a250443483b71eb63594471800707d64ef212ac66f057219a49988213010a012401c937b01c6051426484ed09d209543e087ad0f6a1efc2f582cf087e06c4169443f801a19a43358f351d4219cc2ec8e6485a702dc0428039099213b427487c10f5a1ed43df85eb03861c4c38e886903760edc003883705a605a479242d3809200e4042937b01c60ae4167866f0cd24cc402882d302d23c32169c00d084e19ac34a84551aca24ec0ab8f9507d60fa45f64157801a00dc334866b03a619cc44681571cc909563e087ad0f6a1efc2f582b9059e014400680370e3a19a43358faf1f363d947a39009202e074c21386730d2a1154732893b036222341db81571b21084e24b8404828b0ae4042804900724dec07182cf00a6015c05d800d028a02e426484ed09d2084c7d78fa9084e15c4229811484271efc3e0811101fa038c15c805301760b4cb438113164e0d8410982551fae15c47e842d380ae230c49e816f001a3d94b8b8f5e828b19bc15c866926620214024803926f61efc3e0811101fa0b3c02a82b705a60514462816f11c63d447a786ed087d051607182b9059e012402980bb2d0e044c2b185bb0dde0d941b08fef1f964f7c12a814527c6) (q (ReplayFast.packedGroup 6 0x153637689c912ee00540f387c905961fb435b88130b4e20544e192a7139625e41ac83790e660064315837314822954524827307e21d9c369880b0a9a2962315c6ed139225dc00a81e70f920b2c3f686b71026169c1cb89c3254e272c4bc835906f21ccc00c8a35144e28b43b386d304e60fc44058a370a9b1d2c3bc983b2b9a0ba4300930d05c64cec2ce81a52bd50e5e0f3803d007e54043778aab14a6154c53d4359802a0de439982cb03ce1f243f6883d007600f4333839713ae27544e9898f12ee2244959884d07720f0c330862b137e2054409836d0696289451483590a990e5e1cb86ec8ddf1cf4acd46ed802a079c3e483790d8f1ccc1e6884c8cc328cca808a7a872f0b2c00a81e7272a0f94034806d00d601bc34992f706f21fb441e89c9072e1b043158b071556294c3b082ff0aa60b7c1398a7a872f27244bb89cb12f2263c165801503ce4e549e4875106f21ccc3e487ed102a26bc4df839706ba183426895530eee221c52c462b8cce00f401f86b70d821a34347873501d229645588a3707924e321cbc9c912ee272c4c782cb002a079c9ca83e527921804034806d00d601bc34992f70f921fb440a89af137e11241ae83ab14850de60f382cb0432279c0da8a6f0406291210cc5ff0029079e00a85ff156d005600a821903ce039c4fb41e78432005407389e706de079c4f44219802a00e401e89f903a709a43a28eb6802b005459b862b14762af4165806b007200f401f806d06f22a0442482730cc227541cb8393059e074c3b082ff2ec63b3c988821883a701b40378a6105962cb4a988b0d0cd2074c39e876726421c9425182188cc3005459b862b147619841878a608cc3005455e8b370c5628ec4bb86610772240c3e682cf2a81198600a8abd166e0de4540862b14760b2c3f687cd007a00fca6487b114c20b3c5c988170d6e62c4347866086f30e541bc4397807200fcc1d9467165a5d8c54a436f8e8200e401f84a30989005600a80fd161603f4555986d06dd079e43f85ed2aa5005616588550dda005436386ef0f2218041cb986710fe079a1cbc7cb05961fb439880fd007600e401e806d00de21f41a583970de60db43a586c92b9e551c140828321151e4637680150d8e1bbc43f82cb3162384c3c8839790fa54041cb46ef98f628a2363c0150dda00ec01e982b02021b1c5224015802a0f4c1ee86ed059607a4377479190fa28da00ac3d307ba1bb416580150ddf289c1018a24802b0f4c37680fd00da01bc00a8a6f0202259401d803d10fa442c3648a7c802b0f4c1dc87cb0072005c00a803d007e1d0437784c50946062c0ba8167208d1bbe01d8039007a1bba376c03b007200f455b87d730be28e40f486ed07720f4c53f81010ddf5a340bc90288ddb617c51c83c7156e00ec01e92c68da300e401e803f241e41f4141923e8d8f0b2c1018a6f01fa2aac0da89e72a6221f455846bd85c64d2c16e462b8c560b2a34aca8104062982330c8870cbf2c343648b2c8ca7010ca45462b94c2080ca808a808bb30bfc9b245bd8c1a519a2ddc7572c05115e3608b02859b0b34262445387ba50b221fc66527f510e64398b2c836b0f440da4437a34e0cb48e742cb859621c4165843705a5039e1ef80e6886f2b1443c85fb15fd109e1e381552d1910163ef94e085a7515c5a042cd893e14ca165c2cd05a60b2a201d03121da05ac86d43b7826a44aa1dac417167a2b14035806f10fe2bfc2e998b12f1200ec01c803d2242442481c82830bf227f41ef8b40875702dc45b91aa87032024abb42d385a60e0443a8af710da17e459b439794fa154c52c438185a654cc16682d30bf221b41bcca610aa62a021b8c28713bd0dbe176855306d329ec07e8a8085db294c07e8a6085a721d44368aa70bfa2af2166c2d305990b86397873313dd0b4e170886d07fe09cc16983b70f72627c43a8ade85c31dac1ff827300d601a4036806f24c6271ca2942d390da1dac1ff8273035a0b8c17f887515be01bc0348039007e18ac29984c6859f298451d8373166d0b365348b3d158a540451f837300da01ac1c9803b00725e2481782cd031e4492166c3d30bfe2d02165ca69158a2cf42a98a8485731f2c17642558cca265c472947284372a8c3038aa684332a543098aea83cf28fc5188607145d074e01e803f0e7a5e9c34687df0de106d617b973a81fb1f8cba340e784d21d0cb5f40c3809a0124391871705cd004633980112f1502ee3c881c68167056418e95ea8147035c24484e92dbe11a204fd54b01d25c22041c32b2275004e00980b31e62015638587ad0d8e0252009c01300a2198402a408190f6014a02bc4950b9501560a2805100aa02ec97e87130b6e004c38587ad0d8e014a02ad6af012a004a029c3690102079a028c70b0e36003421a84bc8027003421a871b0e1612f405980c31e96039c10d814500a6015c02a80bb001a1efc3e08013003a008c07e92fd00a23dc40608ee704aa3e0421382cf0106125c0da865f1ee60eac04f95a3056e244c4969297070210e428e9898813f02cc0a2821b01863d2c07380130f7e1f0407e80bb00464bf40288f7101823b9c1678f6b010606d47b781d304aa3e0413e80531ee60eac17095a311c62344462934912aa0c84aa58f84810702cc00684352f961efc38d85e90cd217fcc52405180463d2c04f82cc8027) (ReplayFast.packedGroup 6 0x1d6441e873103d2095430e803b007200f420c8417234a43f40be90628c3b126c01c803d007e481c3c9878b098116ee43e855581ce0de412f84138eb202a40e98a6123022a021f0c7cb007a1b44902867310290de61bc80a9007200f443e89a913f10de6054887d13f20de44418b3686f302a401c803d03ce269c54041e78fda0ee407380a92b020c441ed8a3a81cf02a400a8a1910fa039c0f3801501522864509874b064a27741f083d706f10f8600a80a91432039c19289dd14261d2c0f380e9007600f496883799402610c5024325807600f41f089b52e75079e07480a9002a286401d803d07724b445008a050406114c50b40e7802a02a450c80e710fa284a073c01501ce28220b5c3df2e75039e00a89ff002a02a450c80fd141e1ca43a587710fb200ec01c803d00da01bc0b589dd07be0aac174887b142e1bcc07387ed0d92551c041c327010505ae00a80a9143203f450781e910f6039e00a80a9143203f450787290ee21f64332883d007600f401f806d00de285c37987ed0d92573c33b910b243626042aa83248153104c07380a903ce05aca2382eb06f229020b5c1e70152104c00a816b1409079e00a81e70bfe28220f3c0a901ce1cac0f38a41078a06d20f3c41301ce1d2c01c803d07da0de48b582e907720aac4f1820303ce27da209c7c70fa61f442ec8aaa86f3039c395874b007200fc9ce89d712f25b643bd40a9859600540e9861d015227fc1e483788153039c16581d30c3a1cac3a580a9148a28a43fc83ed082502a607387710596074c30e82eb0b7601a400a806d061600ec01f862501524462312c2cb03a60f3430ec0e70e561d2c00a89dd13c2279c4ef87f907da1f4c1e594be8b77074c1dc8379802a17fc5048a290faa039c5d989c3254e4e74a2642cb807200f413683d12c3d06d61f5869082d7187450040e78bfe0de407386ed036a50fcc1e816a836b06d4a1f983d0c4a0fac16585ba8c4b005434442cb807200f44d341b58e6e005401e803f05961cbc5048aab0d1a06d435b8aad272a275c4c7944b14890b2e165943f146217bcc1e8a2e859700e401e87d50dde0b2c4e98891109a0ee415986248ddf00543f687f5156e22045048aa7155a546c2f7866b0eba29bcace8aa28ddb17fc558442784da5afa073c379007a00fc21387372b36039a0b5c9e90bde27b2073c01503a6039c1dc83db02d60b844ee944f0d23098c70440e7807600e401e89a90696039c4f0442786f200ec01e89f307b629641a580e78712039a1bcc5ff084e0de2344c5fd141918ae1e189ce8b7729dc2f78a72884f03a400a8a090bb22aac3e881d3288e29ba1bcc5ff06f25132209c7d530a50de600a8a292566270c953939d14110dbe39a81b48597005401c803f2fd24dac3ab9763140d086e1dc942c83cf00ec01e83b9285a4fb20e9c03b007a03a41e792d0836b00f401f974281cf03a401d8039007a039c101816b25a2278c4d48a7c82d70f6c1e789e281cf00e401e891b13ee0f6c4d44015802a17fc0f340178fee16ea00ac0e703a605840e9821b002a2c3407381b513f2079ca808a3b03d2128c01d83f1007a04048818039205260ac035801721aa2984b11816b218a43941af841321fd074e10d81e70bea2baa00ac0150fbe1762073c1e7002a0b2c41e81d306d22a0433287d701ce114c4f18a2703d229043fc830f078e040419a88ff06de228c29c8a7283a7074c53081d301ce27840e9801508a6079c1768a250fae0404213836f1495074e0e986910dde1bb40f383790fae199434482cb0ff200ec01e8261043628ec1dd81e925de18ac2aa910086f30de400a46ef8d220054377879106f30d6407e83788f230ee41659173123e0c4c3fc81e7002a20f433287d7135a14e43c8888316591e461b7887d15c51bbe34881d30ddb27e443e89f28d23074c00a869110f627e2348c2cb187a0b2c4e992bf30c51a2600a803b007a50b2330c9f901fa27ba315c9f9147645ccafd92b483a700e401e81d28c3b1fe49aa45d9807a00fc39e86908aa31424373454d8e961de2202c03d007e1012229c03b007a114a1bcc87d160d0d6601f8b0d0d122cb20f3c1e7002a0b2c0358069007a00fc036806f148a2aac07e86890fbe5be455e8ab10d1e1a4497b872b0e961adc38487110e7e279c1ac8a2925660f243ea89cb169625e41f293ce86b30b2ca808a6f04330f34c2141e7807200f40f3821906b22af4a2183b91c42587c1e689e686b321e400a421b90f6005210ccaa7002a17f443d8abc83cf0b2c4e192a703ce29143fc821927ae21644cd8a6f0eae2ac42ec8a8684332a9c300821b0c1a182c5438a9f0952150c95e81610c3a29bc55683e92729079e4428015859600540f387c906f20d6410c8a45040629bca808a2925660f240f48373061e29421cbc0e9082a5ff21acc379059600540f387c90fda20f4035803f00da1bb44e48977072e0e4c1ac8aab14a628cc1b983c90aa2205a1acc06d00d60e5c1c986ed13864b844e48977139625e41ac801506f21ccc13e82cb03ce1f243f6884b0a9a0e541018a45144a2954a6e83e50aba1adc369881314b262c43a58779039a0ba4afa455d807a00fcbb3454d807a00fc2a697668aa3240c1b9830f0aa20cc42ae8fcc8a9b0e5c37689c912ee0b2c00a81e70f921fb435b88130a9a16ac5228b931451)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a6034806f04aa08a414388750a6600e401f84c6850f02a404182d284ff0bacab94255815200541438a1f04522cc412a89fd05d60b3c13f425581520a1c0418b4104aa17f457f4255807200fc28e849f04a90b3e04180a916821cac00a8a1f0e9e4acc47689cb162625e42aa428787f621d4bdd8801050e4f6c0f485f90bde2a8a159c7fd2bad0a1e1148083165a005450c827f07f618dc438926314c22cdc1678b21050b1f3cb2342838656469213fc0a9147e21d45188083147617e45144229810602a443982d2843702a400a8a1f0d6e1aecb9e8a1083d3554c57b41e784c62b0a073c0e708ad020e436808282d71b2447440fd802a098c13089dc810702a443d808307ba0ed2041c0fd01522c4c43d8b3d0f9621f459886c90e52005450f874f00da01bc379803b03ce28fc0f489fd02d60ba420e8779134625a433b808324d20cb489741e9802a01a401e806d04fa0bac0f4830b2415079e07e80a9162621ec59e87cb10fa2cc43648729002a287c3a7803b007a0c941a589fd06da29a417587f32a8d039e36486bb163102a60f3827f10f602a410d8a3907be1d0cb5f826d14fe0ef407381e704fe21ec05483df0e865afc1368a7f07d603f4585822912361ca438c825d2e760ba410d8a390eb218944db87eb0fea2484a818b1c84ff02a40f3828301ce08a413f81e701520bac43d891a84ff079c10d80a904fe21ec51c427f8152079c13f828390f627da13fc22903ce02a413f8069002a01b4185803d03d20cd41e3920684ff03f443d8b0a8153086c0f380fd0452039c00a806b00d200e401e806d101e09fc1c980a906160a0c1e98285160e27bc51982eb06e648ec902828720e10a1611480e70f960acc14282eb2a52277a142c06d00d6203c1c98039007a28dc4f981e906e648341429064856701a4114801500da0c2c073939d13aa25dc035880f07260fb43f68c19146e27cc1b983e0815309fc10180e707da086c0f380a90e860f7cb9d96bf05d209b41598c1906d109fe0f3827f07a60bb43a1842685db09fc0f380a901ce1d6410d87ed00da08a403780fd101e1bcc1e9835900d20054185836f05da00e401e87cb0e521b24905954720f64944193837086df08a452c4359845229640f382e902d6039c17589e084ff01b4114806f03ce03f440786f30fda086c07380a9007600f4159827f05d20bac0b5866113c6277c3e586c907d61894ac683270652442a159c7ed0452039c53e82cb146d09fe0f380fd0fda086c07380a904fe0f7c159836914660b2e1de8624856701b4114806f03ce03f440786f30fda039c3ac803b0f961ca43648c190ef2551c1f589a3144e25a4041867684ff08a407380a9002a01a4036830b0566198413f89e2856701b4114806f03ce03f440786f301ce02a4159836914660facc0d42b3807a1b2460c920b07d607a4513421b83ce08a40738759015200ec01e83dd064a074c1a5836d04361fb41418a5905da27843e587290d920bacaa342838452039c05483ed040629f44f1982106d1086e0f381d3064a114c073875913ee296c53f83c13085079e07380a9007600f40f381d314c22a0413182030826086c59b41e7815228ec14181e704520054034803d00da0acc4fc830b066a552490342b381520acc59b87cf04522cb4073803d007e0dbc586873f080a1a32159c283045200540348039007a01b42ae830b056602a40348229002a01b42ae830b01ce29843fc862505962a02159c3b905660d622aec28303ce039c054803b007a43f419a9207065248142068a6107da482219ac039007a418c01d90fd083205f48d2428383ce02a41148b2d01ce1d6417482eb13f25cec1dc83d115020fac13183110c4a1e8c3cb88ff05060cd2209c41301cd101635b952514c1079e0548229165a039c00a8069007600e401e803f00da079c174830b082e1074159834b14760d6459b87ed0f9e0dbc586873f0d1a5afc35b826d15020fac31283272b190dbe3e780a92a5229821acc0a904522cb40738759007200fc2028b0d06de1ca44cf877b0a1209563a284c083cf02a41148b2d01ce00ec01c81e705d627e4b9d840708320f4454083eb28b5079e05480e706b22cdc0f38255133d079e0f380a904522cb407387590ef2155432f41e7815208a4596872d13f25cec16581e7150115563bc86b70ab90d660548229165a039c3ac888506de267c1ac8b0d0fbe0de601e803f2f4e1a3c39395c686df02a412a80e686b31ca455e8afb00d600fc03787790ef61adc35c86730a162c8454a953b15a6172c2d492568507040455e425591e22982114c0e70152005401d8039003201b41bc825510fa0d642aa8a3b0b76187414181e9161a0dbc55e8229020240ac15d84072065187643e80a90b76039c203841920ce0fb453045bb910621f4054835904aa0de4035803900de2cdc2dd8283110e2af42e998b1210d16ee054887d06b21554035803d00da0e4c167920c86b302a443e8379007600f41dc8883166e0d6451d80e925a21a521acc0a906b1095643e8255077202a401d803d0b7628ec074834b25a229841c48a8104062cda2ddc0a904aa0de41acc3212a910956073837904be1dc405485bb10fa09541ac8b0d06de187459046258622560230ec0a9166e1fb451d875914c20b3c1f6830f121d0956054887d0b7628ec073837904be) (q (ReplayFast.packedGroup 6 0x2e39f8928801308d446f88ad014a002400586be93ef051cb9349f587d655121c8c80306da0e441c78367041e1ad435782e705be035447443a3862605541d1432f82aa0cba0e5c0b1039606fa4f9c1cb039201f24f7c2eb2e0127b639e88490e4a4dbc13c96ed005d27a640e809e93cf1ae44f049e380f24d3a4f0d33526fa4dd216bc88505ad23661f688d893070fcc4c142d790fe2cd42ff8ab4845b1d1442384a32ab22612016c22d045e01ec0168468802b005416b49df802a57524eec015264512be00a84ae8007005400149cf802a5d224e6c0153089271e00a97b4875b00541d6454f802a153a4e2c0152c1d26fe00a92e2936b0054ad049a9802a57ca4d3c0152ffd269600a9764932f0054b744993802a4b0a4c2c0152e95260e00a960c85df00541774967802a4e22352c0150d491b5e00a86d6896b005425a482b802a20aa4b2c0152ccd255e00a965492ab0054b2f4951802a57fa4a5c0152b91252600a92da92830054aae493d802a520249dc015286924d600a92b8860f0054183492d802a4a9248cc015272d244e00a9384921f00549bd48f5802a4a82478c015263923a600a9308805f0054017407d802a01f232bc12d0cad236610a88d891cf2dcc1e28b8891cb300c1f683eb19c923865c986bb13652376422980491b31d4c9be96b091af23d45d941138256044a1c1c0470705004611f801091a30c54a4146ff8fee1bfa33dc63b0cf514fe3e5853e918b02b4aab48c38bfe5f8a3d2c75f0f4922e63dd809e91472124a6d405d892e017244bc717158d22363ea93b28fc319ac72f4627893e1f821c0c627070122063168d8688fb100423e48798a8a59aa1fcc3f9130921be3a5988e906f1cdcc04482f81d2539a353c0e90d4d0d36074834c86a703a41a9434f81d20d3a3f4c0e90fd1205631394e890030c141e895948fcb03a45e847dd81d255e23e3c7171e351e9624f979c8f231cdc3d24781805a5ae239ac7cf28551bbe3e795248a2b145498f46edb1622d22371c0e930c91b6e3ed95408da320fcbbc46bb8f9e577234ac7cf2a691a463e595ce8d1f211c97a46898f9e54a2330c2412c69197e14d88ba870703341c1461d91224afc18895c30df20e6a2ecc5fb158116ee59185f9155d15762fd85fd158115563ee92b68a8360eca2a934488af127c28044538fba018c027804b00ce1ea43d787808873128c1a44427900a1682209c137026a205a202c56d08150f86027804b0a8620ba1dad17b09a645f21cbc64923f507cea67960b0946186492593dd0912122c37584c70cc61d140f94379ac5a57021b8c0cb0576611c15d823511bd0d46074835086df1314261848f01ae14ca1b4c01525e50d66394872b1a710cd603a80730de10c9605b876d07fa5292176c7ed0fea39ba170c7c90fa637f2169c7c90faa2712159c81f10520262018c0330062409a04fc147013d0abe30a8e1284ab1ca43f885ad2add08a63f885ad2be1086e17b952b05ba491c45341e98e5a097c175828883a74d4461040fd82aa0e82073c0270056059a054c0d70db5020e3a2826f01360aba037c0150f721f0c9cf966b005d01b63a182ab05620764104406b881a54ba034c7672dfe58bcb7c403f8e6a1b8c494403d802a012ca0b403b86be5ada01cc261112e50ba00cc87d1c4900561148015061a0e5c3f24015807a020c1e2803d0072020c054944313864b84034801510ea29a200ac03d0072020ca2189c325c200fc4e4897700760db403680150032089c3e8942f0fe6086c40a403f807e005450b942f14b501a601f8083002a07a42fc8a45285e282201dc03b007b074c04185ff14dd00ee114803d00760d2c1ed83b9010600e407e8069045200f401d834b077201b400a8019044e00fc04180390fa219c4054806f00d6287c5008a1710e6284c379973d28865e34508406b810651441f38875269901a62a0839a807f020c054887128ad00e60e9822901d200e42ec8a7a807308a4054801500d601a401d8039003200f401f806d00de0bb4073924d162e0f6c12a822714a60d2c4d482e907ce0db41c49585160e5cf43a782b31605039e1768083045202a40358069007a00fc036806f05c2039cacd8b1713de0f0c529942f12424f4c4bc89cd05a62c2c4378b070e9e0bac19242d3adde020a073c22901d2039c2ec89ee81cf0b841768263010608a41e180e728420c34169874f05d60c944d092bf11ce0e840bc828c864b08a407480a900d601a4036806f06f221c458b42d381060f0c176833507ce50bcab093d3139a21341698aaa81cf020c1e182ed002a00640368227064a2684073833507ce50bc9e989cd109a1f241698b0a866b294c39a8a5881cf08a407480a900d601a4036806f0ee21d3c175877906f21adc58b8b0b2e7a039a192c083257e2244a17884d0f92296a176c22901d200542ec8a0e85c3020c114803d007e1c9cacd82e085a700f401f822901d21a3c35b959b0e6a020c3cd87c923e6246c49086d5131e2964a258b1883a7074c11442cfa14e0b0c8d94287a12a4434161911a84ab0a1c1144083810602a45a0822901d2176421c8083002a2864114825505d20bac4fc828787b65cea12ac083161a1dc4036806f04aa1bcc041801514321d3c0548b410452006403681d31502089c530826307ce5cf4a228b2084ab020c05488711681) (ReplayFast.packedGroup 6 0xa9c14a44798e1e5dd221bc7712faa1b2465d432d88fe11e49484327886e4394875832721d90ca6194832d226a0cac90b4b1582825c62583cb0721e50e0e88a90fb006a0e0a141d0e90506470a589d1fb215e13648fa4329865a0ca4193910696231cacafc8afa961b621cb908e9e96172c2c17584af0d922d72585cbd70d922f6a583d1d5065646ba57dc7d517650cb69089129065a4992064c0c915f50106023804095872b0c861812b21d52c0e023804322f108f6121823c95ff011402191528193032c0644afb8192033c063905a95ef09441c94aeb95d649ac8ba836124592bae575916f06ba459a575c35f06ca4892571c35f06ca46d256fc637252d293e3888a4e95a719b4a184aa381a20214551477f81961dfa563cac721e52b261ae915295632ac43bf4abd825e2af2558c0cf1561090e121823b048208e4909423d847a08e6118963f047108f611e824524152b1e874877521f1143e28793be886f10dc194832b23512b16562912f047e43fa562c23d048a442a534ca690b410ede51d83b68d4b1a94a324ac3826204bc0939156944b012451241fd83fa0e141a540c98192031406690768193414406491c8817f246497240bd817e429c05e9050957b04d409490c894cf0124068807c8eff4cbc88290b88efb192c92d40bf818a02fc80f46f58efe1bd43be471f8e561f24533470d8e1a1c7c2614ab7a8861f44a0c4ab58ece5dda099c12f02652ac606090ae955f1bc4a14807c955b28c497d835295571934325929c952b013454a404180824282553c0c1018e406a551d5150171195e0218656953f04fcb8c4a958dae00bc0eb8352950f0e2444441338266049c8b04a85825204dc86848b7832e22da540c2bb057e424a39fc73f0fbe4b3a53fc9f7097929f6303860d06c6371253dc63b108e29de421805294e7010c067948a94df0fa41f58be694db011c02291bc847329b411c8243046a489a11cca6d243a08e49214a6d846e0914120922094d73c841af8f0294d306a42cd42498492089a01dc12706be00ecb8f837a8fc75414017473b8fc61cecb54947a94c31dbc3924a5b9266381a4dcc403030626e252cc80b0b4129561f9962682ef05cc0bb9026880750dc2014009857a0022529c4d92289294608f8a26891b1ba4246922b269d292e43680529493059c93c802e948b0f0c130873326b60e6a451c0151145244e489936e948709a4334873f0e4918ae130862a94834b84953831307d22b2251fc7331c7928f6a85939c947704cc09b813921d528e638d87130a011b7e36f807c946f125cac34a35907653ea468c6ab049a2342519d41f0eea278250cc07730d51bfe0aa86fe941b1db45064817804a2862400c801102d28c60ef822a945f42bc8df82bd239128b6188831318d128461888a10902f205c5c24a2985d6079a513c1c9029d289606a807c94471f9c0b34a1f8b4218cc9194a1d87d656fa50cc023063d285e1319180942737ec5c68c9d19fd28461878cde941f0134126807c941b02dca4d4661826a1982504c0990f8a531c0b34a0784c252da3aac189030643da29cc53920ae476c0c490ee8a731d540bf85388cef1f5c33b4a0598e60fa46314a01a11244e40be91e093ff01d403d830a93e302dcb21498399e20fa46e9469b8e221c2434d4817968e0fb45b148019002205a4b4c9691b1e34d41f38c4092d325a45fe83ed19bd25a61f583e917d119eea03867a92475c2cb87816691ff01ec03b85ca8ce74a149478673243119ee5e0867b1cc520fe674830f18f1205e5b883e7169d20061f583e916891956074831507ae19523ecc75f2c711d564919130895f12bc5dd887f175e17ec5c844af96da12bc5de89f10bfa2ebc4428bb904062df42fb8983174912be2578875175d12be43685fd177512b625684ae8e6b18b44e245e58bca30f2398c67501d201dc1289709069d159635c93ac87631fc44c689772a5a1a5c2b28812803321fc00c431d863a05641d846bb87e61972348c7552fdd1a063e6951e803321ec00c886d0be255b200cc86d00321cd4c2f8cae80330f4c34180188a7343bc0c1903286670dcc3f98816803321ec43680190e6a39ac43f85f11d0d006639a886d003225a473d4019803221b439a8d290bea343200cc731003207943a183d30d024e0c207952e80331fcc1b986910e620ccc43680188667200441f8373061e1f64332832110da14e435d88ff066621f4ad648018fe60dcc40081e50e6a21b443e89fe90031cd44368801270639dc17482f72f4630da4ffc6911ced1cc64368731177a1cd44368bad107e19945e4887d178a1b245cc853911c22dc2398c73110da1cd4735887f1c2e17b4ab6473190da2804398896990fe256c2f68e288e632804398887d10da21fc3ec86651a8a0c3c1b987f31c4a5904c58949c8e631b249d688a9137625a44d1873110da001c43f95511a6a376467d8741093e228c4ff4a0190fa1cd44368e771cf61b249d688a91376554469449ff93de2fd239ad2ed10f60f4c43e868313fe21b45008e171c4a2e6471483c70e6a0dcc6864a0190f621fc43685fb2ad927fe436985f10fe32e42fd8c9693fb094c12c835093f35ddc58f458184d61602494c493085a111a46fd4c507d20fb45e748d1869a0c5c113411386be071c9fb81128c3b0efc30e48ad8bf624ca35fc3cf11a1))) (q (ReplayFast.packedGroup 6 0x47e20b811e918323044d84dd9a13e0af48a94c43a82a1412492ce9b1b1a32dc4928e8c97db1f24a5f45838b06613c99c4ab7a65a2db246bc74b11ad0ae63f782b8939b273495e4a85a9da2fb21dbc159188504be09783b6945b1cbc55b483f945a20fa4f7c72d13dd0a0e39594cc811f023c14142c18e260b02196c483065907f61ed81fc926f04bc5424233846624da4eec4a1302917563af85d491731edc45c4879902a277223ec62f08f9129e2538878967b1d3ca8149c78f964d0a4d3c80b138d269607489a68b17211c4d243ad90160eb208fc415023d03ce0df96ad01e600ba08fc58b023e38222c5c58b0832047c20383df265a16122c5cdd90b16047caf484c709222cf40294dd9823e162c6ec8e09abd2014a6ecc495167b210c0a385d3100a027caf286ca94ef2024bd549b584a6078a2c5c4190b15171624a80df0a65162e08f8b6c8b0b06dc2c281bc8a2b1ea4be9433992b62314ab640ab818202aca0582f0847b035cad7411f823e02340d581ad047a2024bdd9515017221c4a6f423d8ee232ec08f9391035a08f4444884310a20f4c1ef94f7265a02340c9877101ce059c01483390a2a126486080772ca21bc440580988a2b4cb463d4339a9be1254adc82cd016e13bc13d8514847b1dc465d811f034a06b402485c510622074040884702b6150c95d811b2b3e25544da87c50b4a11a438b81df0d5d047e20c90ab080e047a11cc2390479047e19c94150af6047c2bfc6330a0915ee2c1858b037d047e19c8771023e32ec4138635027b545443487090e2e5f3409e85d2823f0ce42bd8a770096047c079857f0e2a174c0b38491167929de2bd94df06721dc40df86351112210c42883d307be07bc2ac87c72f7115ee19c85c50af603cc2bf85591bb25d4c704457b8b8a0ce40df857b0ab23764704959714ee4ce2704c4a50e1a5d326ecc8492a451c564248714867337643b884070c661254b568631037e505465d811f0b1615fc2e988312a760ce238ac3a513be1f1219cc0f30a42127c03e850725ca1c5438987c5074a4d9c12d83392e1937ae80d818b212130b66168de98be217ec60a4c2d985a17d460b4dd98ee20204adc4c139842182c6094dd3857a41b2161d075058641a26e5c49f2e0613f26dec7b50f66301c97e4db7893e0d226dacbb705d6310258ccb190bfe17dc6d24db389a2135484c42d5a3c2063487b428385aa4c9201dd155238643a48e38283007536be37986e900e60934ad980b891cb23946d78d9f07ce35226d7c8e518a9365e7848f331eea3df41958f6c980706046014ac583022b126c8d6851b22184c3088db69b23371430a8e329b0f4db49b8854c9a83101c97481ba9a7b19b4335871b0e26620a42dc85b038d33a690191cd0eea47ea672cce5019a032c92e4ce5a39a033c8fd4cdf8bfa535a66accd502de06148274cd5a32a05e482f4c11982205ec0c39194982347840b791a097bf33546088bdf02f6434a66acc1117be43b2668d12322a21dd48a54ccba49e4a0c3ba927e998f331c8ca817521ed331e0b7818121c52cee5e48bd70eea2cea661c18702de3d625f6c6ab045e0c5c1a64bc997922fb20f0d70d063e07841564cbf91762cc265dc84f104e2222651cf8d02de3da24abc9571f15300e0c2903496db300c5b690450316434a5b6c17902ea409a5a5cb4b16da43ca642c7f70c4931ee58e8aa70eea31ec5a5c181169531ee58e8aa70eea2db45634c698e521cb425741dd804a077498043b3a5ae534c1d94c5181da059a590cd8d077a32da58ccdab0bea371a553cb21163243e205ecaa70179313697395ae9887057418d802e982306345ef81752315301e3a282970e4913fe27f8f70980706040b7818520492a9e0658aa695631c24a75477f8efe2ac2195c32b00752fb682d818f23b92fa6b1881b697772fa45dd90f297d306040b790de97bf06040c3816f21b52f6ea6985c697af2f5c0c3818f20a12f5e8e2818520e52f465eb8bd1205a060c88c4bd7a38a41440c490e88257127c3a084c2801304ac0044bd182fa05fc8394559abca5b12252c4c7004e12942ac4a25830e28925e7c17b031e4112518d2fb14620d425e4c187030a421258ecb1d030a060481647e3ac4e0c743f142c18e3a0b025e0c26b139d2ef613588f4977705d48c84bb98dae0d3a5d7d63103752e9641085029723589c01749b980ce018c2e5400986c20022121c7c10521010e43a82428083010c02045cf862e0d42023c04700864572201c4990de201dc2e7424390e2172211fc491085a258a11ec23d0486481411f924282ef26e420181772f6e434a5c2c3bd0796339a5bec07b2b1d28960c2816f2095095e12b8a2496e3127cc424b6d8316416a5aecf7702f63d2a5a7c2bb057e42925a5c185206d2c7658e90e89693026c04e8348968b00ec8f44b4185260a8c3924b3d810e131a59dcb3b030a061c8454b3ba0c2063c8f14169a26a05a48cf4b37966e061c0c0913a966f478c0c690f88e1f1c3ca7a4b358e12605a598cb35166206340c79026966b061c0c0818520612cc682a818b21d92cb620081be95872b1c0ba9196957b2af45614b25908a026431798368ed7498c3b5985090371d14261481990321e5c40d4b218302061481e4b1fae3206fa58ec18b20a12c660c59060962f1d2cb0242a7a2da49841b29222852b) (q (ReplayFast.packedGroup 6 0x2fac1f58ce0858b62b44eb88f312f21dec37c8729058a2faa340c91b0fda21644ea89d912ee224c34088110ca206040c3913685cf0ac417396e50c7f2cc417ed85f2d210b9e5b387af081e06bc77642b185ce18fc21183970bc203fc44482b110be06a417e8a1918890bf60b2842305fa0beca4a95012efa0d24b48814f2781217e158863f084622ec1738791072e03fc772862d10be2f2428588e707820f346ac485f90be38841e683c516fd1df63be8959239118fe56382e7856203fc251863f08462224646959f139e178cae2964d0dca02dc3b682e72755323621180e10c5a14cc03c8c458b2a32fa5ffc0250e7a2be231fc3f307ee18fa5e2c59516612ddeb488b308c7f05445bb429181d218fc41c94a305210ac6158842305ee05449768b76970b2e1462c4b77b00e17f42fd8aab1a1611ec6b54b4792525712158c2b1158f06bc1cb4aab8bfa17ec60f4a2f945e1df43259235057a42fa522c9b5144f06340c38ac6936b17f472149598c92472a158c0ff1112103c0d789cf04d6069c25187450bc6534415882ad2b8a5a4406e8253092e289c03e489780ea52aa42fceb9178a0f0c6cd47a59006225a173c271044a0b9a3c8cc450c92192c8f4475d955647f432492008d03246c3f6868131691cbe4da95128b1741fc821836120dd15d61758c208a6b18f432091ea8a5734642d48d0a896f1f4c3e887d519190de68ed864b24e903fe77c80fe85f309cc1f884b681ff21f4423852b072e3b94441860109461cdcbd084bd05f24b342ba85350f86152c2a4858b265a0de42788bdf021a03fcae0872f079a0f14a1188e716ee2d1c5b188d91ac91cbe39788ad161d13c6c17962c86f31cdc3af87910f4a022c1bc84f08b170be496685490a961edc3e184a30e6e14ac25e97a1108e0c1449a809b114e00bc0fc8eeb2dc22f7a17cc4a30a561cdc25e97a111063b941cb887d0bbe5af40d682f90ec23b0c98a947d137e4d64215858a85f314ac39b97a1072e06b42ef84a3097a220c772887d05f207bca3e93592496162e2fe858a8e5f2e5c1e08d6a8b17601c0c68187115a517c6d542f98a561cdcbd0839702a21804441809d1dce06bc29885fd060a108c1b6887d05f114c618284230e6e53443c18387137e20dc03e452b89461cdc2988575110614aa2bac7610b1514ae295851f0a624b349ee854b0f6e1f0c43e884717be043433a878d0d5615d4c0385fd115a2ffa2b0d2fd0972009449c45318a5614c43978561035e0da4b09472f8a5614c439b84a3108e567c2f187850f1a29143d7854b104600bc13581d903de258cb6a45618a6218040d7815f2c265cb42b08761262a2cc22b0d6130a625cb42b0867983de2cc22fcc387070a3bc22b0d61306da054428f887d060a15842fe82f9961e3c147578f010b620be22b0d613070e1e0c778453f891e122421940ff81fe10d444187372c3258c40db83e5081a103c1a6879503ca1d1c3ae853f0ac25e64a11456190be275c45486790bf2158233cc72f2a6e19e22b0cbeb095e28fc6b1453f8a7e2584a36885913aa25645ff85611bbe39546a38eb111b2314a2b0c5b10f9a15825ffcdab17fe307a624c34d274e1f0c25685e8988b4a1c32691ea97ff37c468588d91c392c3e5878eba96a30f345a84beb98922fac5ff820318893c166ce8c5308f6351a780c9610fda53fc42c4eed908e178c1cb87171dda208229fcebb1cb23aac75a8de30b5a14fa1aac3f706a93bfe3fb87f91a213bee0c291da9df305844964ef7a3da192c94648a191423bcc6f94ef5a1ea06348ef4ef38b5a16a47144ee7908e12a43168bc11db93b0e13898a0871b451c761438b871a0e2a31fd77d06990e5e31f83969dc73b9c7714ef18a6214ac03e4ee59dca192c326927c9ddb0cdc38743979dda0e5c8ff4eef908e4eea31fc63d0c8218fc8fc4eed8c96193494d4eeb83ee19d2774c3d5035e5352773c63d0c82477a772d1df0c924772771d1e10c964a023ebc7d706264852731c5f71cc53b86a3c8d8e9dbf256c056956d228e35847618e0a9d673acc6c64a458f0a2912751cea31c493b7639c939a9353080c2a98e2487fb0ff44d44edb8e3a1f044ef93789db317c42fe8eb69daf315c9f98da09dab25bc0f78cc69da7448c0be907890b75b9c065885a9d673acc74d4ed190164eba767ce951b12080c6974dd39ba60aec15f901c9ba7374c8104a819502444c15e909699e333c43098d1c9d9b34cc7468a3d187d3b2e26187850e493b266b091471c1a3b0e0da8c169d835f2465b4a458f121c924dece9b19723b0c5db485d8e663b0230ec85d13a64afc44889bd1d9218745228b589d9332dca6e8bb4937b26f46c64a2d9b1a28b46c24ec38f921ccc1888ec184c234c275fd15f019e455275ec75f0a0d031606580c520f13ade73c98cb1cf9087e16e8761044a087ca4d447f801a11fc239900a9d67080c6994eaf8f9e1f3464a4ea99c0e17fc7494617a7a6185a752c049009e1412750c7d519153a7e6c68c3f08f634ca74ed3530f2939fe39b97ec87170e2c03e4e6f8fa63a9a72fc8831cbd399696089f4924b249461f4e5f9cbe047c2ff84289cbf21ec08f8e931c8717ec7114e3d861e1b6a716cd7d07d2348a710cd9907d2350a707d32d036d310e62184c29c131cac0da4c4389425d4226ac4d509a242b24d8c6331885) (ReplayFast.packedGroup 6 0xe246248731267a5b2c08c807900e2022c29984bd17fe0d22045c08b098a2ac4263873d264e139417e408ba5fa009457c867d097a13ac0454531802e01ac49684e289f741540bc918a83c3005c496884700d60ce496687af0f861edc2a585491106124c1c48eeb291e4b14ae2802f1252078404d84c689274d045ef4017802e0a0677c805284770c2c21140178502005c0a8860100d608ec24982911cc617dc6bd8d1d07d232d2249c06b002e0a0411d81510c5a601c95182910bfe35845c782191a0108ee24981af0c02178427d823b166113ee39b84c30bf2584a11dc151262e108c17f89690475124eb998638852b1e2c2114291976a36341308d8d1d363a4c699874b138108ee14a888312b608ec249428180a60a0400b85e10e8a206c262848f05220c14316964a85232cc41558341035e108a140cb77002f014c0358017052222ec77c81af0502108a148cef9052113d62ff8e028793110474d4291802e211c0d685df0bc2021c0a8860100d6601c04e862d035206bc298821b067225a41c4842305362d0414893a7069a1dbc35b964d0daa3a7c36b869f0f020f2421a8187123a28b21a2d2c50671005e77c801683bf077c1e6831f8bfe2e3a0efcbb5078e32da00bc01703de01c408388bb108e06b42ef806b052a056c0d7842309c62224b0b831f03be0b744b4834489c7220c19c4493937a363a00bcef9002d11067498e8d1d9a1ae47424017835a180403598072d2201b431681af002e075425c924b043617fc6c68cb71ba230fc08083eb2279005e7058de7228e322c6d387d5002d01b603685ff16410f268f5915b23ce51642b68db087774bc40349332868b476c0c09130852b0d1414a83c9281d0d1665b8c7107862d6214acbb507763632140c389067107560ea85570ab644ca095cd61171e0984095423b8fda1872095d1471ac2382c645806d01571f541888d3080db382c6b083bf191501ae035806d1dc63044320863d0ef901ae036806b1dc602ac0c783448157190431e818f20b901ae036839700d61be477181871dc60b5431e818d21e901b62db884300d618e403680ab047613ec27a8829025508ee036840f047601ac05586390b6e04ac03581a9015601b42078791083a18e404386eb01b607bc17b84931b6e110429a85f10bf6380450e8d5e815701ac31c84ed0b6e0a04055823b836e33345ef40ab80da16dc035863909d6138c421863f01c2207a036c06b0b6e01b411d8ee510f602ac0d685f10bf6061c0bd8295232502ae0558281036d1df60bd919281571df47728639099221ec0d784230f2217c42fd8187031a02ac4c4829521e901b6036823bac6206a45ef420d81ba2f6a036c06b0b6e0a04211863909da13ac27184c910f606dc036820d047617c42fd82958dda37f211dd1cb23be08ec8f5420d80d618e427685b7050206dc3258187030a060484386eb226d01b6341884304a20a54036820d040e1974c24406d8d061b840364295810e037414a92fc850321f443d868307ee17c42fd985f191230b47008dfb1bee33fc3448dfc815708ec32490af015646ba11dd0b1236202ae15f823b050202aa414cb412659207e5a08bda8c9b1df4517864d0c9242c415e91c08df303b404396e502ce0fcca6a96908dd706bc31c80ed010e059c52a89190dd6153cb4894d50fb91bae275936f2dc919d63b888888b6f01ac029453594aa0c7401744938846053c49d4379a4be192c8e64345a0be192c84742b18eda0b8a07fc3eb27a901ae03592cb056201ac07f884706f222245ef84a3259a1ebc3e187b70a920d149a0970910721cc433a807102320d2425e802529dd0de603580ff108e128c2f487af0f6e2f7cb84807900e2600c29942fda43e1ad2159c5b725f90ac603592cb00d603fc5ef82b1150e59b2158c0ff00d62f7c0f08889108e128c9668745097a1ebc3db85492b8a4d0408c8c4883c3211c25185e90bce1ebc3db970900f201c4299874509d624d2035c0ff056207840358ef905661074772887b0d06617c375931706f207bc44b8a2685675b94b968b3080d7078443d8683056203fc5b386e10f5e1ec4b96841d081a3bb40358b310bc2021c1598ee50f220a741a482fd144e124cac242b3ae5a2cc4370887b0c5a47bc15942e78bf65a4a159d58900f20e4a0f0c2b101fe07847728889083a2a1c41993171489078615880ff03c25b945988a87262d078677c80ff0562211c4448389262e2cc406e83690e8a146c15981e10bbe3b8cc0385fd031a061ca3590f6858b14d477b41e18712107440f882903c21f12158c2b105ce0b14563842311761bae3a097a086f32d4c5bf83c718e50b1617383970bc2180477282b110f61a0c07f884716ce1d0c37087a90f625a4456384230f2254bc174830305ee057c31681a9029e239449d8b3105260d2439286eb086a124c3a3876f0d661d7410782fd2e262fac37c8beb058a0fac2858d5285fb1a0450285fb2d750b9e15880ff09460b9c21182fd2dca0de4316986686f3592c3a0848f09890bf60ad815f1df20b9c158887b0d06108c4bd80e105d203fc2518509108e2d9c3a182f70f5e1ec417e85e326b21804985964b091e131452482930536078c392820f0e8e2cdc16288a11dea1a041bc88e50d922fac37ccd9507ce34ea1bcc18706f11a06751891a858b1a0416288e50d92)))) (q (q (ReplayFast.packedGroup 6 0x2c6b08d8d1ae21f4c3958dc887e30ee4036979f0541002e3a297a125aa0ea498982f708460b74982820f00160fc421ccde70bfe38fa1f8c7f709ca275c4e9898f11220fc46e887531d190fc6a2184f4875330fc14fc29f18490d161e78a548557510c72d42a1877201b41c4842281ff27d496080fe853f3104605984d1415000e438800283971efc3da85f882033b4c8e640f181e22802001c8830005015e25196d48007015c207800281e31d5482f817f2075000e418887b0792000c08081cb17be051c08480f10245090e99681768397101c02b4123a6b2014a080c87b00ae0fdc1f9815101c203d41e280f78bfe358207ac07501c33a7c74d4003989a000c0a3806300ae21ec1e483f307ee101c75480f7068a0c5c07089cf01e903861f9812319a205fc6744003906a015c1f983f70792038400181b930b2012408041b18cf63352080c87b103a209c203810105fa03d40bb88472a96259c2f587bf013d04061558b350d561abc59d85e88007015c1f9887b0792101c00182fd02024b9c0f741018a6a2cec1f840038b2a015c20383f3079204040fe92c50f8603e418b89b925ce172c00184911492021c5984123887a0f1406a410180ae101c1f983f710f603de0368ea9199601d421e40f58cf6332c0eb40e180ae0fcc02581a7024658c40d884670056008c07b80f5080e21ec5dc881d104e01b42f5867b075103566b884b71b1d02e658f81bc80af220c05c843907925ab443d80d5092a03841b4849f00ae05040a381bf303213a42778a19082e040476d936e820325a4080834506961ef4121405780ae035641a83c92d5a21ec06a89c500a5035605c8d3d08720f2443d80d50282051c0df981912d2286420b81cb06960a6c29c41cb80da04047ee853909e613e45a040d581720f2443d80d50376048c07b957d00a5035605c843907925ab443d8b150fce60640e5896911fe172c2ca830b0006124406a8101068a2ee43e186a4820301b493b9171226249cc2b8810081ab0a7c15097c0817310e41e485b1037606f40a081232c62035401180b905ee2ada2d8c439082e0f2458a81bf01aa25d417b81ef0b62051c59845b185ee105c0f78bc4887320c441a84388ab706f454f81be88734b9c21c45498282172a21cc87b0792108c44184392b5e014c24a83c92d5a211c4e288ff115e172c0a081bb037e60644aa84ef0b6225a4a2d41d79c763a540eb855a888b2a040be8dd2887321ec02983c91106108c65d881d088a057c31f8079094610e42f184a30a9208fc22394850d0e130a31fc3c92d5a057c47f807d092210e2222c3c92d5a211c0dd814108890e663cf8399062252fc65c45f98f8225542f545e99c763a546978c3b1b9a236496c45b79fae3bf47e18f4700121f821d4d27f199649ec1d490bc8013030400445b1a65a0a5c2e3455b9b1239749698c3a820304046f3453188e235c425bc6151aa111c64c18ea70c2a3442222d5b7024619bc38d802311e90fc674a8e3b0c2a37321e4c5c910f602521d4c4d31b990e363e88e5a86f318f41bc437584962ab41c94355926e04cc87a431b92a217a2168c07900e214ca156c2ad0b6216a464f42ad990e16b464942918f5a1ed441c41d983b2093a140c7371d39059615d82352931058e38887190f29039642384a9177a3b72035c0170f5a1c2c95b8053002e0166336866f137e4f1a00bc06b00b221ec4ad80ad002e039443d8ef90671005e035805910f6256c056887d0d06005c2498019107a1fb40b18df51bce451c7038e030a763044c1d86650f9613ac36481510501058e43d895b00321fb4056887d0d0624b40b281632b3e00bc8a38e071c060c6cc1d87cb0d923404aba87e506e6322a140c6fd13aa0ea4aba87e5130226b4c0f8c8a80b30a0402c426b84da604a0fdc3030f8d07e642483f105ee532421182ab0e1e2cd452181da80b3016400b960b00a5075e9d48e9480b3016402941d5810e3142072cde71c1a18446fa405982a2005c035959f139e039417e8059062e0d14666972d0b2a0d3403c807103ae07ec0ec81ef088e128c2638ab10bc65b54b6b83392b8a1cbc14884e9037e04ae1fb8075b00e17fc1c68d6080b301ac07282fd002e567c0a896910a6204ac0ea8075088a01641e441018202326a02cd69116625b9402c4075888e01d433c40e582b6057c00b89cf2b3e039418b931b03ee2a54b96834c81cb005c4e7826b00d60d5425187450bc61a3c3e1888901ca07e42c09527055a0b4400240e580da222425185e30a62567c42380e500da14c41ba83c9b00e17fca3543759c1635847068d01096e3a9a072c7452d2201b4c37932101ca07547648e0a81cb586422395c508e22a7c2068969079245c493a91310bfe15ac072837486ab01b44e7826b060a1ce415681f906aa220c76f4535a3c206148444531a3c25a440c09138802f01ac00b85310a6a0fcc4294535803221ec4ad80ad10fa1a0c30081af14b6451c2758e028a6301ac249801689d71f2c364874b307655d44eb836d12f256f421144e5a5462162249c87b06710bf617e83cd078a2dea17ecbb5078236320f0d4af119d005e00b80528117022c4ad4157878a382208cce611c7e3634699815502ad022e7598e630bee35ec1018d1c802f005c0358847125a078419c84a3259a1ebc3e187b70a961524298849317be) (q (ReplayFast.packedGroup 6 0x34d208cc6c10e3d03f6620942f03ce2484baf8db4815f0fdc74d8e950e56363c1e283e51882546c65c80d51d0e075c4ad87c9015e2eca06ad443015f270c97083a880db035400583e5000603f471f8afd1d261fdc9b689d7115204ac1dc82fd00da0fdc0748eb30882038408c895b02a2200c1c481d7015e20e474289670d6e1ca41a68e0b03ca19da095c00b07ca03f47498e3f0fee4db44e992bf07ee30fca178d3281fb0f14095800b8016222207bc72b0f921d2c5d99603139627244c7897700eb1b044d785691025002ec0380d51d5203dc00580750c021d2c42c89d3257e055c71f8e8d01fa34cc1f4986302322ed43168dd113c21adc35c856681fb03dc03a81571d1a38fc00586010e9621644eb8979131e22a40368cb7124a0c441118e850fbe03f435b8d3307d2460408c861d0e0a18b4b1e8dd1249611445199273082e494a07ec60110b2274c95f89d7131e278434c8dd1041e18b48d58e6104ba03f2111c6b931461ca42b287791ba22ed417480b72ee5055e00586010e9621644e988910e560f1444685ff036a580c50582a1191503de03a80af01ab03dc6c640af800602bc7498d2f078a3a9c3ea87d11966075c74040af9dfe1804001874b10b2274c95f80d503ae02bc69983e90626618c08c8bb5262603841ec8c3e815f3bfc300874b10b20f140ab80ae83af2a1c27a4157878a274c44894431a560aac10c9313095d035677f86010e9621644e98891257e01b406a8d3307d2046430e93131d81035644685ff191502be300872b03ae06d4316829e80eb02bc134838900ea363c74d8391197101d6134838900da02bc03a8e3f1d2636346998e8d124a1d2c1f4918130860d0c3828bb5087a374451982f724a901d61348eff071201b4057807506864a8c0ab80d51b1231c439585cc82af055c1114343871e02dc506841b0ab5055e07a815684d302bc134806d0686363c1e28e9a86870bf41a18e3f1d2636346998e8d187a275c4c7844130de27446e898a31d091106220973f1d990d0e1e28d891ae235941a1986f13a235444f38d8486870ee4542931b0a9109a605782691c7e3a6c7498d8d1a663a343ff874b07d20c4c8c098432b021c145da8c3f05ee61bc21e8dd114664952134c26906850e4674a8e8f0cce1cac69a8e410ffe1f5451a85371c1909a6057807504d2362469792d91d4e1d443ea87d1308632cc74089d1176109a6057807504d20e4435b84b70fa6358403a84b70e960a821c8c0af000601d413495c501ee1d2c150812302ad0a863e9854d1a022744c218b8e84d303d45d989c904d235c46b08c711aca2844bc8426981ea3a9c6888c5f1a5a604468041578e961cac77f94bf08e2580a07ac7d31d4102be07a80af071201b40ab8e951d263624111cd2f19661f547534157871201b43b381571d3636346998eff0e964ff41f491812fb60974486839082af0e24036836d02ae34d465c8afb1392240c71e8e0c82af0e240ab86d500d25464c37924b0e7d055e1c4806d02ae1d2c77f872b297e580c29880b7083e156a057c0f50ece200c55a800309f20bf403682f704d254ac07482a105be02bc41c81c904461b7a27cc00309ea13e474a8e931b1234bc74087d11d4d13e600184f501ea13e471f8e9b1b1a34cc7058e8507d21f5a27cc00309ea1534c0384f91ae23a9c688454d8fa61f4470144f98e963bfc3958803156a2ecc25b94bf2c06272c35b85310c2225e4a5e95c52da2118427c8ee11d4e347227cc9bf313912de3a58eff0e5652fc5d996030a62272c4bc854d07331ddc17485093039055e3ea87d1196103d60ab84b7071201b427c80f500ea3a6c6c68399187d12de4b488030cd6000c27a84b707720bf403680e910721adc468931b0a923a6c57e8e9302323a140708eff108e1ca40a889671b0e4b1417495bb054115261e28a790bee273c6bd44b780ea3a6c6c68c3f1a6612dc50b41579c7638fc7208d7102ae30921ccc74f0fee5604312879b196e1cac1cc44f99d2a362461d8c85196513d640187df2bb5090e0dd81bd2c62090a279c49d290d13b60db84ed037506c631c81b08007000c2e444bd87e60f4c42943c9a5d60fcc63a81de875350bc69a400390e2000a18dc3f318e9000e43d8003300d08feb598f7680171fdc3fa8e388007220c43d8053047e128c00189b900160fcc18d423f847e000c3168c4d25ce0ea44fb814708ee131a1d4c3c90006002c316887b047e3aa425e8389189a23fc973883107520fdc9668b6d17be1f0c996841706a20b740db88c70a910ea643d82fd0c5a0ea418596f317761dcc1758bb5036a2dea25ed54b07c62f7a1c6c3eb1cca26da11fc7450946000c3168c4d14fe000c00588351062209c3168745094631341e4838d07ee0bdc21192cd16da12f4152823e871b18b42518c4d09e6206c31683c9252e0e340db44f3879213be2038bde871b128c0a085cb09222d22155c9d30bee224415541d783ae0e343cb87f711ae35c41f58c24871b075c25b872b0bee0e34b0144b78e9654fa1f8c2232b650f664e992bf02f647ca1d4c3a918750da61ec8b668017020400181ad035e18041e4862d02c2057c2f08883001621ecc03400b90f631349c892e7001607bc5988b4b1d5220c420b8aa70eea2c72005d2a3189a4e4497389b902a21d141a497a109220da44188ea907e2) (ReplayFast.packedGroup 6 0x567c2378e1908a249ec20b8419082a49648fb926f0826216a0fbc3c50006186c3fb8b170e5607dc30a937506fe580c4eb89d505ae1e643e9898f12ba567c2378e1b08a22784c4d85730af249ec36286c3082e04b420c925927ce032c8fb41f7878a1fdc0e681f707ee110407b8cf708360ea2220ccf31bad10f62fb8d4e87932214001438d87d22fba0fbc3c50e5606d45f083e903d1075e00181d703ee0e3472c85f71c6d0e3618f85f70bfe37921adc2031a1d07de0fb8d79110a395c5b58df283ef07dc18fcd771a32080c4428e5483ef07dc6b983c51a2a39bc6f641f7853e07dc157c5ff0557630c6f741f783ee0a7e2ff8d5c83ef186c0fb85ff19f907de1f487f903ed075e0eb800284ff62fc6ef421d840633d20fbc3c510064db40f489d3156a4afc4e794f3044a05443d285e683af075c0fb8885161d035630780d483ef075c59f81d7043a0d0c2ff83c507ee22143408e2918421cac3e4954283bb50bc61b41d7843a0fdc1f281d703ba07dc13f8d592d6227544bb895d13ae23cc30a8c051b3222146ce8d6b0b565444ae59303055e0d8435b8d93133a543c5c1427f98ee3564b5889d512ee22146ce8373087907de4b087f726d6274c95f8203110a3c14629817b285d07761fb83e504fe624c14f83f707ca09fc74c83e507ee09fcc4981cd0e5617fc5388d4d0c2a17dc6af861b110a10fc1bf83b9079a061c0c78b75139e417c0fb931b081e02740ee429f8fee0f949b589d3112210e474c427f8fee080c0f488851235075e0eb827f1a86339c67c8bf30c2a5ac44e9938b01aa349c30d89d512ee0a7c1e08b6f110a351c68585ab26060abcba0429f88824b5213fc3910fee52ec0f4c3c50e564db40da89d31122282a0ebc7f703ae339c67c8bf318ce18541e441d78fee075c13f8c5919c63364c4987d50e5607a213fc7f704fe1cac3a594bf036a1f545e6427f8fee318c67a8bef0c2a0e3210ec885053e0aac10e8b0f0ffe20f413f8d590eae185442c89d5063e36042fa8d6a863f25dc4ae8d9d0ffe186c6b585370f9a5444ae5835b06be3fdc4d6427f839a080c18983e91bbe1bfcb5886151cf2274c30d92bf23da618c5e383db030e49da10ec21d167e087478b86810f92154c1e28313039a1cac5d989cb1392270c4bc897725c217dc700827f1b5a186c18f89d117320984698844182a2582a10ec1cd083610fc74c85f7039a19ac395874b054218549ba837f13ae0ee41e6897909d617fc5ba8d63043a29c46af8719045910fe2ff8d688837080c18983c507d2246c9f589d3257e0e740a8817502de05e487791db20ae58c41ed8e0e85570a7c44281cd0556106c58740fd8a76055430780fd01a9106e3ff841b1ab231dc6ce87570c2a0dcc42c89d512ee10f6ae58d6a8837080c18983e91bbe334c37f96b10c2a0ef473c89d30c364afc8f6816f29e50aae14f8885055620fc20d8c791b36367c1e587d506e62ecc4e489030db635b220dc885053e0aac78b86810f92154c1e281cd0e562ecc4e589c912f225dc20d85f7192e38045c9861b063e1adcc3981f30f5e1edca5c441b8aa636b2155c3a908364dd44e98891087253c41554439911a17fc635441b85420ea61e282d31d4d0a7e442829f0752352c67381cd1a8e33e430a937513aa274c4ae8977271603546a18a651a4e186c68595112606044435b86c903761f9c69c815b13250ea614f8d4b053e0ea467343d999a6314c1e4c3bd07190ea63fb883d053e22140e68d4719f2319c9fe8d0b0bea3abc30a9375077a14dc69389d513a626b430d92bf0e063e1c0b783a0853f22141a1829f072317fc66d429fa9760f143fb872b0e960e4430a829e8723580c1bf87d31a110e3e2fb8e76868717fc686431f8e9a38a470b87f10d925e3a155c7f705a60a843ab86152c061cac74c42a18bfe353214fc5ff19d509fe753942f184109a63ab81e98c2a580a0ebc3c51709002eb6997288007002c436800281eb5d8c99985d48017000c4398003001611f4029400b8006002c4ad80ad1ac2381c6f38e0b078a1f245d989cb131e25e4029895b0fe202b48a38e070c5e5f7c70287490d824edc34b87771b4e112428484a9310901b6b698776802b24843b18b3c801721c4001c00b00060064c008003800621f4029800b2762000c43e800b0006014c1f9816125da088c1e486010c5a005471f8c9b173a36c439987d50eae3bfcb01401587e6088c316860102c20f2497681d700da005413998a080db1fdc48289d3112201b439980f51099075e18f8bb48007002c00186bb000607a40eb8de683d3000c13481e90006002c41e887b1872256c4998e03191637d468086650d9214ec470426990f6296a0f4c00b0006077e0b084bc8007002c00193b100a5000e21c8ea90006002c14f81df00a61fdc1348cb71c160fcc29b89330fb62bf43fb883d04461cd430084e513ae27544758979120607a4bf8830d0db610fcba2836d1d0a3a3436a977c83d32ed461f81e913de09fc0f286b72ef63a1214fc00b25da014a134c74b01ea1cacb0194bf0c020f94111c1612769075e43d893282af5d544e7400b8926002a095c16f0bb903f618887cf1082222a06ac15513b502be36089e080db382c44189328017138c001800b00da3a6c6c783c5015e3a3c1fb8e951d361cac1f28c412a36035465c8e8701fa))) (q (ReplayFast.packedGroup 6 0x1f04b1380210942244c2a783490e8e10d417483230bee0db62fa8e22864739d42ff8dfa85d30ba419185f706af230c71543238dfa17dc2fa89811c4e4d1470a42e985d20c0e73e85ff1c010ba63fb885913a622441748dff1cf232b41918e6885d30db44468caa83e70c0c681403d87e654bc3e087b107a2589c18e92eb25da53544428887039a5ab41db82e9122600f4c2581f2807b4a5c04e80b9037e01e403b9631007a108c14d96210de60d5c7288e310be637b21abc357068738dc6878e33184632643448e2e85d30fcca9792eb039a5ab41db87c10f721ec41e89627063a4bb4a6a8885110e612c489876f03e64a5c04e82e9017206fc48d807900ee044401e934b08460a6cb1086f30d6611241ab8ca91bf6348c1b9894c83e707cc59a42e98ede4a5c04e80b9037e01e403b8111007a4d2c21182e90536588437986b3090e0d0c1abc5f70bea622c59b434390de0d0c73d8caf1a525a8c735434390de0d0c1ab836d186a37fc65683ed12110db63958b190c2a0dfc27583cb19490d5e69385ff19fd0d0e6c88c331a4a399c1f68672863f0b2c60a428d86da523a116c72d05d6097c146421793a605ec4b641eba7d237f203acc971c5238046d683bd00e9074e1018d22804b000c43f802481fb523405240af8fda1fe468b40758fe203f2012c00310ea02bc001978300ea009400180af1b4230142d98d7703a635944428d9d0d8228f467341d38a3a127c6b587590fee2a0c310866b0eca189ca24844908ba339c11683ed1b0222143088d9d273233b2012c00310ea00920dace5503d637c2012c0af00065e0c00180af0a3a0f2403a8025036a2c3c2fa81f6804b0f2400180af00ea07344438b0f063e51b40eb86211d4a0b2c10b9873130a582c2a58663004a05442d384031326074a18fc6210eca58e475284a90cd613f4058845d045b582c11681ef097d0b5e586972285a74fc476b42af877a0f045af429f937e23d210ec6111a3107ce20b8b3083a70fac23d8f051a860d5c69c41b59cf2632473e4075800621d403a41378f92204a03ac21d000601d409b8075000602bc59f978306860f1444281f30bfe074c4e14075800601d474c81b5110a53f20dac3c51d4e52ea0abc3eb071901d605781b505ae000c057829f039a18843fb888502ae0ee41e682af139201d44ae83f730de2204c0c8b8116ea112408885370b5615da157c847087217fcb0598732b3e29c45ba89550f861edc77589be80eb0f3418f87f70c42272c4e489c3131e25dc953987726da0f9447288012d5a01d46b2866b0eca08b20abc31f0fee07343a5872b0c422eccbf289cb07ca25e4b5682af016e562c16085090ef60ba44f88156855f0c7c3fb97e507220fb42ff8bf8836b000c0da83ab0bee104c44282e0836b000c0da8885055d06d61e281cd0e961cac31087f7110a0b4cbf28bb3036a10fc1f289cb2c0e562cc0c89790a125c643bd807705d22832169c7d30f920b4c21e8d0907ee106a21fc66b0fee0f140e6874b0e561884bf28bb307ca272cb568979036a581c440958b02b6057c2308509005e1decbaa82e913e106d61e28ea70e5606d42ff8be2887b28740f443ab8e560f140da84c90756270c52085d717c9104e2fb87f7078a5f94bc18a6e87571cac1e281b52f06282a18fc7d30f9235a216bc5f70bfe357a150c7490d825db434b820f08920eaa13fc7f7185e03dc61942378fda0b2a10ec887000502be0018887015d085e633820319a507dead38e2683af2fcc1018c5282e363046d441398fda5fa206acde115d236b2057c00310ea000c0eb80af01aa394c72c8d7915b22b6c6dd8e4d162e0f1409c88851cad04e6333883b0e561f2436087ef17661c7c4e589c9131e25e44bb976d0d2e1ddcbb48813046a112c28684cb0272226c383889f11c6098c1328553042d03560578003063e02bc0eb8003110a0a7c06a891b0406345206ac3c5162e03540b881f70bfe37ba0fbc72b0f921b045d989c3254e4f244e58979131e1fd434b84d10dcd05c62ff8da281ab39241018d12815f075c05780d51d6a378c75c83c91d7605c471540d58006075c05780d5026f221434040d581aa356c6b288851b3e05c46b640d5910a04dc1e280d503e6272c4e4898f276e38a4bc883131a9107ce1e285ff17661f2471441378bfe387a06ac72b162e20ec6ed8a9b153237843fd87c90d821c7c42689cb1392263c4bc897707625db434b87772ed2204c1888313046e113406785af2dc502be0fb80af07923664c53891a815f07dc0eb8003110a03546ac8d65015e367206ac00303ae07dc4428137061209fc0f9937513c2274c360938b01aa39e20f9ce711d62035496e983a826f000c0eb81f7110a09fc10e81cd08a2185430d87f726ea278434e89d713aa1adc58686c10d8a1b0c022820f11d6257416b8b3930e626140f9873d1c4e1ebc3e1858123ee1a2c9ab8bc7030e04dcb1a81e504c25ec210ecaed1d6107de0eb83c903ee087448d85f71b8639b430a937508a227544ae8ced1bf5087658b82a11aca087421e42a18e561fdc1e285f705420ea630a82e12c050a863fb8dc501ee37020fbc3c903ae07dc6b282a11aaa3a5c48d937508a227544ae8ced1acd0a866b282a1043b2784360843e83ef000c30d87f7078a07dc48d87c9043a1d5c30a937506fe275439989770bfe) (q (ReplayFast.packedGroup 6 0x27fc9e240af910e02cc11283f32d3a51c41f9969d039a1884442821d015e334c6338ccf17ba03dc66440af8c4207341f9969d110a0874057812b25d654bc0a8830d042e30ac61a827f189d085e121891b1a86394473a8ead0f9e14ec10b4243815e090c13f8e551a320cc41428e4a84ff14ec308983913aa274c2fa938b0bba1c044d687cf1c4d090e73c8d271ce21f3cbd6421d815e0fccb568edb0eca0c8c0958ca119a6319c6678bdd195a2d7c308983907da1cb412f82eb13ae3fdc92a8b3d18324ab420b87a91982126c52a831d13d904ae057821d18562fcc61a8c4f18a614ec3089839061e1f3c4ea89d3135a4e2c380812b1f0d08761f9821d1236350c7288e7507da4e7429d861104fd08761f982ed06060f1c1758289043a0cc43088309082e286418e8243021622ec07843319caa0dcc68c430985d60f1c3ac8611287247344eb88eb030a08b210ec309082e499c10e9260861348f4920821d87da0872181c75917462f1c5b7853b0c2250e41f6827f9fee09fa176ce791a4e2eac1b983ed078e0bac1449261082e48f2112c88507e65a7473e81cd0c42221c17680b381660892176ccd71d76352c1b98eb90f9e39643f883f318ae591c75a832306da2f2c175828905da3f1c20b8fb285db0dcc1878d8b1c550a2620e8415053a0004121949703de2f4213fc69513a9085e10a83ed0ea2199c18787f7051226aca61890b0ae20daa057c7f7015d00f601082170bee000c4438885004a089418183f32d3a00f46558bd318ba32a465380f78d8228f201ec3cb007a30c413f8c22807b1f541e582ed06620c2401e86c101ee1bbc687403d87e600f4691952f07a20fb410a936724510c2648d83091a490cc67368d2106130fb4bf2422587e64d94192841705f60892181c003004a0fccb4e85f7107638dc73b8e7b1ce632bc61b87c90e921b041e5888d0e3e272417583b1175a0c34a974225a552525210bc0030042009410b83f3110e221405983232d3a4f2c01ec91b0f9200f47298c271a2a2e7c05783ed1fa900f63e4838f0bee30c45d38d2307da1d64399803c842f1cac0018021004a0fcc442969d01660c8c18182e9044a1f2442689c3254e17dc71b82171845089672b8c29193e22344e192a7317102ce1f98621039a5ab405980b7064a5dfc112815d01e6118405f4303800600840128323061217dc3e483f32d3a1cac1a1884d1392240c1818be717a6553460a43038e561f241a1884d13864a9c198939d06050cc639587c9068621344e588eb18ba2da4476822d1a3e025c39e9734861317dc18443238eca19ac9c9430987e65a743958e7b186632ac3a583cb0faa62f401e4021800621d401042e987960f345aa42898eb20fb418795093051085e9ce8d0e807b1fdca5f4021804a000c0e683f3110e221401097970646532c1e795010636097413c8277063a054401e82890bee0ba424e82171ca2246c75c853b0c1e521ca334217893a51c443782171caa2e8c72c8c2b0e5a0c24c1d89d713a60cc49b04217893a14ec30785dd042e25c45e58b4318ae25e47f989ef1d561adc4c942e985d23772144d4cb04ee09e412e9501079e03a42fb82891ca2246c75c8ddd0a76183c2799466851351c443782e9093a0a2472a8ba31cb230ac39683093076275c4e986d106634e2c3d04289893a14ec30785dd12e225cc4758ff313b260e45e58b4318ae3aac39682eb051200bc0f2962085d321bc6dc8de3152e377c5c48c0f0c221bf439682eb09d6267c3bd8dd50a12153a01ed4cb04ee09e4a8083cf110a221c01e82e906622eac73e8e7906ae39d2198c3cd17522eb45d38b9b13d61cac9ba8615005e275c2758979095e264c22186b70aa2293a01ed4cb04ee09e4a8083cf110a221c01e8331175639f46e38e7906af38d45778c350e5a0c249ba84eb13ae39a44bc89930d6e27ba01ec03d1c610cc6437833106fe0d5c5cd8acb1c66308c175871f0d6e1b244c98e2e86ff39ec5788bad186e0bac38f86b713261f721abc72b0fee0ea2198cdc515162e1c60482eb0e3e1adc36489931b7d0c8e00180252f2e0084442888706460cc49e585f706ae12741b682690c1e085a1b6ccd7078e2f2a10bc53b042e60e21abcc83078e2e22198c003004a221c44280212f2e0c8c19885f70bea37c2198c8870bee0db4bcb85f706ae14ec44286113072275c4ea89d311d6240c9c5837f093a17d42ee817502a205e47138b97045a307caf5830d192a1f3c19883731a150dfebcb8b1886470c8c1a18bab078e32b21a1c3cd07962d5a191c323193238d47198e3115f627244818d0f2a9a3792191c03d06062c6430a937513aa274c4818891064639e46568d27061e0dcc36d8dfe86471d2c395888d06fe32aa174cdc7079a2e1a134cca1078e2e8a0fcc76705c500f648d8ba71cea39dc6e187f10f921ccc1344021910a221c1f981cd04da53541e892eb2a5e0c74b1387b10f8207cc01081f905ee086c211971100921d1412881db076e244c1c984430ece278a010c1cd110a221c01e86010cb24bac0ae83f307a2589c18e92ed29aa008417483430a9e0c8c2fb8e50868717dc56b43238bee39646158d191caa32843448e4685d32b2c718854f068500861f9952f25d605740a883d1063a4bb401083b705d217dc2fa8ac085d32bbc2ff8aa4804353541e881f32a5e) (ReplayFast.packedGroup 6 0x16b4a548e1c82d70fec31d926302a718bc02940af8bfa3282034c06901ea001c01085fb192901a60038069015e03d472c8e550b6a074c01041238bf603f60fb8d6a815f001c010812301ea01a405785fb1c4e1f3c9ba89d512ee16b419980c18bf6342a057c16b004101a6057812300d203d46bb8883077a0c440038db915a22b54010863b28d63944285828f28da392c4cd89d713a625144bc92bf1a321d5c14483e9230246641ce870504ce09943bd815309b6137422780c101f90a3e3ab8311077a0a246158e511a320a3c2f88e34851f32749898ba285130fac30b91f280d3001c0108289000e008405781230bfa09fc44180070042390c00380210bf601a4c3d89d712f2263c4a2850b0eae182c70e82e908a2507c3a983f709be1bdc10780a126ba1dea034c021056661ec2fd880f05d22aec55f9313172e01a41478e14856700842fd8d6a84ff001c01085fd02d509a62fd8d6c846f579c49040af800e02ba0e9c0a707e6058456b81d2815f02bc1448020815f02bc01083f30bf6058456081d3896a4b320b5c5fb1b55048e00397fb004103d600380af8bfa0082003c00710da001c31b83fb2de21edc057863b024503966ce8bc71236314c6a38a291d6102d667394691ad502c63e78332815f000c43580b0800f03941348007015e21f409580b50792327c3168223190e31b42a98c5a816b04ac05a80f503a60f1c0b58237123635d464e8d1682d70f1c3a0849f18720fcc1e988a314aa612c105827f0be238c4717816b184509fe72292c91bdd08de2f8835b1add074e2f88b9a81eb04ac05a862d044603d431d85c930ce582c3a08419082e101c0ad815f2d22567c1cb82c52d5a00bc48785212dca5d5476a8b1d10ae0e3c2fd82eb182503d65d084cd171502d609585fb1be502be0958007014e03941a1862d015e12a43af8223108e1cdc28f94632fd6288407a95ef0e4a02d468d86d32b82560c3454007825609a4003823704fe0eec1348007046e21f4095860b04fe17ec2f88dfd0b5a074c2f885fb187221f46fb8e131bf5074e0e987cf0b5a61ec4ea89770bf60ccc67f41d383a635f213fc62d04fe0ee4c33427f8c761724316860b04fe0ab4940841923fe600c0c09691229d09fe31d85c90c5a088c30585fb30065a4413f85ad2502453c20c818123fd09fe9ac87bf0c5a2ae41bf89cf0e825d5211bc26901ca001c11b839084df17f42f88e78846f04ac305862d04460f8c11b827f0b5a09bc1578285878a2d42137c62d095204ac31d888925021d7c17680af04dd09fe2fe8cd2846f18b411183e3095204ac305863b064622243af82ed015e08dc2d6928104df2df49e889f30a6908de31697eb0751001e0728269000e04ac0ebc5fb0be23802003c007025618ec31682230b923bcc0eb98670e82582caf096910832101c20b83972d5a5b944e78b1d2eaa17ec71285751731075e31d85c9061e0f8c44480af01ea147caf795c1084255c2072c2b310fa0394159875f04d204ac182986f278639fc35b81d704de08dc181860b0fee09fc3e793d913664a9c42c875919bd09fe30587f706da17bc6bf82cb186509be13785fd066109be31d85c90c1618b49e183a90b5a404c77341d79db64e4a0c9c1d718090396159887d000e0acc134812b06ae503413f851f2786001c31d862d1dde1f642e488a104de0394142819301ea0a5cab843578ebe4e4a159c357093e09a409582b307262d6c1d883ab046f08dc1e4c5f1193108de2f88d6f184608dc71943b1893e2d6c1d583b1077717c42fd8c8887631fdc2fd85f1063f0c7c6af43ab87be5abc9c983f326be1ec45b343a98c161fdc2fe836c87270acc1c8c28902550d5e24f826902560acc1ab834316b60e442f88e3687230f7caaf83910be232ba1c8d5630c7622842e4839110820ef41888fe507261fc43d385fb27a638046108155301d0e4e73d85f51c510e462f88d82856709a431682b307be619a1c7cd730596309a1c6c5fb19250dfe3fb85fb1ad20b2c60e436d87b236721abc019068709a4159d757025509a64418268814f18ec053426984d20aca181c5fd2f8d0ace095887b051318ec029426985120acc1a1887b0c5a088c1348303174635dc7288c9d1a310d0e43d82b3051261bc9768303066332846158ad71aee0b2c142946c856721ec19882890c5a04ac111834305d222041dd82b2868717f415742b38eda18b4313958b05662204244822307c6182c31d82cd07ee27c42108534866321ec095828925da61bc174caab0fee17ec2fe8c95059635aa134c2e904d10abe19182af18ed0c8e1e383bd07962e0a187c36d079a0f2c5b0425784ae140a184c7090d15088e1f98222851321ec14441dd9b06077469443038bfa04aa176c049009e3af2144d7fb02550a163a2862d108e2f04990427f8bfa17c473e4243a24606048e64225ade62eec3ba8ac2843b08740c0816f21b108768c4817521d5085e8298181030a40ba0c1d6fd02da060c824412b800603de43f80b1800621d401ec003004a008401e83f30c420734b5683cf063a532c13c8277005e2214391871d0e321c4418a952f063654044248e83016220343538731085a10c437184fd1272149c29186f081635ab423086b50d62141c27e87b701621b94219878308460e1c9e040afa65a518a01ec021004a000c01e80ae8167))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc0718009038e232445e96870033061c0c090ca8013021c16a819b064e5d6c004807325fa0c8c58c8613003232aa004d8492ea6248c113809d050a00220cdd7530d5608c4129819b001300048ac91b7051e00248544231b092248c04e8204845f00ec003861f0cc617042e185bf2a96158c21181152ea60a74071812101a2299c478823104a2096459b822f030e060400082af305a44d48659111019e120c09483650ca508be59b80e30066066c8ed800121da45648db812706ca47742418a728337289ca78411595ee0f6201dc087000e187c33185c30b7e552c31d8563082a101c1aa975301ce61241f1829d01c6048413e829705520a940688a67157a1564118819b1b6e5474bc196f7045e19c4121832b2dd606042168abd0076071c46488cb119e22f44698383022a08cc862432b83023c0c7908f131e2a3c3c5358370848713246cb8aff2dd60cac01983b3157a00ec01ac4752df500ce019803521c9066e1188abd0c3e198c2df863b0ac6553c15b83f108d2529c0cd8ce504860bc405d88f921ee23048b1419b88d22af41d8819b08362c640c08413085b445c89f911f219e2bac1b8441b96320cac26883b38766457a195d15d23ce43c48e9832b23590ec64b1851716320ec40c0841316064534894911f065a1982209cabd0076134405d911c8763145c55e804723e20ec401d8ebf076743cc5838b4523a90d56003861f0cc6552c1e8932d136250541aa83b31632060484e43b3a16647dc8fd84d316310d561888b19030236cc529909a86232c6426a8b128597029c2ce4289864e0ea42f8801883a7246c34081d305121fb416583108267021ca6f92fc825b04cc1aa812d21850a760df81bd02425d4a0edcc3907e6076c211829d0765100e1f996ad037e1f9c99683d12a5e29543dc894087b3105414e83b303de09b4b88420b805e082c4cb8949085e1a1453043cb8eea14621e4c997045d0f1eb5682dd03c603cc4a48997085e2982022c04505760d74b7d8bf50c262f9a164c2c9230d05a6155816886670bc447c8931293210ec02291ba85b30a5c14c808526760b640f1833285b3021406882d92b5236f43dd859a877b54ac92382dc871b111405d412f825e28ec1c6403b819e033401d43b1911e526444e88bd119a04540e3915487571674027880b08ca0e3cc2c4323914e2e920abcce302ae3512157c033006a4402142c2af06460a12187c30f22b102be19483bd015d0ea664985ed19550356340850b01aa356a1cfca131abd0e7648d83910d010e4e2d280a789d2029a1c8cecf0c0e38b21c7c08706fd0e368eb8131026a43d21c0c08702ce00741bf42ad855a477a1bfd849128204840b3436d99e234d20b4c16923b9076e211829d03b607ba1add57f140a10dc63243579592455a1a1c8df1616318a199c02f127a10ca198c81111c9076e0ed952e861f432c0be9040815f0ce4188830f0a1602ba188cd670bda35f2187c91b0a16355a181d32d05ee4a5a176d0bb22e2002491442e9857e42d2164c17321d10ace40288312c9e23a42d041db83b6564a156d13702fa421a155c2ab02da05fc86f42aba32205cc879428fa39e0604892428997b2318c48d8c91198a133c65e427f800e099e1fd826589c206d205ac0b51ac907de60f8bf30aa630120efc2c91c45074e6008c1b0aa62fba0dac875149505c68ec817d2101047695b8b310f62021c1d78166818320242cf838130a902c6087810d2a960472053c4890a6501d6b1590b6804305342e540178bfa0302003c075002e001c2f885fb1bc9005e03a8017000e008443d85fb1bdd01d6010887f0005005e010886d101e001c01081df0bf635741558df2800f04ac00b802110f6001c1c64069991e35942a98c6080333224637855318b9005e010887d004221b40958007077604ac003802100d2005c28585fb1921005e43d863b0b921fc42d68609014e17ec5158c9703a63242003c02110da008443d80690256001c00b816b10f602c400c82690bf601d2058c5ad0b7a27544bb85fb016217c467f4017804221ec095863b0b9205c40da891b0bf62ae471481df1ad20ef40fb8b9507be5abc350801683ef327468441d393362764449863b09ce070c4a3801703ee0f7c0e941b5804221ec095863b0b9205c403486090b5a06d405385fb1c4a142c12a8e170d060f7c20c81f703a625f44bb80b11a1907de8a4818123f106d63f8812b0b5a008443d863b0b9205c403486090b7a27544bb85fb016206d41ef96af0d42291c00b41b5814e16f44ea89770162276444981b503a71424328816f030a060481c96e521c106d60538d070a16139c0c0914882e321f4010416b8be217ec6fe40f5a0ba062c87a4069804221b403440af9aaa35346b28bf728d23362034c12b0be201a4003812b004221ec2fd8dad02e23532053d691021a152c96640698256008400c860b187221ec003806919020ab463e8e1310fa31fa034c3f300420f4cc25812b0c7621ec2e480190c16001c03486391b4a16a41cf406983be00860038021014e02bc0538069000e008407a816b0606320c66484510c1218bc4398871199e334c02185ad0d824a54236929e82d70fec931862f0605029e003806902d6008407a80a710e211f40da416b80d2001c13f80f510e200840b581d3004221cc72141d3804217ec0108e270f9e) (q (ReplayFast.packedGroup 6 0x18cc0d481ad23de06cc057807d02ce0074066407d84fe00b444483d330920f7c0048007082e101c0158851010606a40d981ad28b62c7407388430126208c262848f088e084416e880100fa011a066c20528b62c7449e8a59067258ec374822b154e0b741a188e506e617ecb498156815f164c2c68a088107001ca2d827f111200244b7839d010602a606b81a50595020e0a2945b163a039cc24884301e6024c41184c5091e111c10882dd100201f61758c2c805b5a4420380070c3e5ab4004865b04fe00ac20a841714a200b41e880e70c3e147429482ef00fa0dfc0b3880b02425eca03ec7450126020c0ff9736805b001c004865b005a09fc0158417082a2944203861f2d5a21fc1f1884902b20e9c1d2815d13be01f4054849702ba0e941d381590a5e0bbc507825303c600bc49e96ed0e2a202c37440a9954e001c29482ef015e202c02096ed015200ba057caa714d2151449e80a9088e2ac43568040815307d4077407d800e187cb5684892c6e06fc06b84e9015201f41f884692dda36bc553804185ae00ce2ff85f72d2637ea016c00704fe00240158417163a105410b82410cb62944097840728b6187cb56863b0f521ebc2cf8a69022204840d28449017a00b413e83d102ce020c17783bd0d56094c472838d154e204487a818b207d00b600380090cb6504c43f83e302ba0e9c20b800704fe0024015865b082a2944203802c80632fcc2fb8be6805b1ebc003861f0f52167c0d28a692d5a1fa4177802d07e20b8c9158ab0805b1ebc30f87a90b3e06940908a690f621eb43d596ad05de1cf401883c70792088401640318f5a1eac3d481f5041500aeb7280dd07be0f44ba980e70242151c0148889100a397c2d0930b0b3d00a630f865b0a3a14a42ce83ab08d1002600380310066002401a8bdf25d2103c0db8e91060500260198031001202bcb0d8b31197e0a8c0648033015e586c598803101b632fc17b830105360a8c1498087081e1074004827f000e2224341811d16ce54e4015802901c6056409087a9166e5bdc11383390a2e5c0c6db86af252e5054020832d019a0ca457583a9086e318a066cabd000e158c1448019158a0334a4440af80662ddc0188033001222ec15180af0193155402940af806222ec17b830105360a8c14980db010e103c20e8033001209fc00388890d064adc3d487af0f625a4453483af023a4bc4c24833902425c0c6db82271dca1e440a788e9166e1abc057835a8067105c018c03100662cc4b488035944a2f3c27d4033806a00cc018800904fe2224427885107be210c003810d021e00a403c8077040a03249b48c428193043c03b80790de25944c1940338012001c019811f008d01c6a2d821712de0e44a868d44807702b470340338012020413f800911120f4c0188b4b000e011c19c83970bf617c428586331b4900c6004803b00622f7c029810d021e00ac014802300f201dc03892fd0d062d9c1048032808f011c039c5fb0be237ea023cbd51c0d01168c6817521dd00ee018800904fe001c20a8407007621ec25e83df265a06f40db863325d22eec10e833901aa05ac45683bb0be20dcc67f403b8012014a018c031006b00240404031810e002413f888900621a0c01a803b01ce61240998b6729be53e4b7b83492d9e208201dc3f30846053408a4035801209fc44480310d06021c00380350e862d9c0ed87a90f5e114cc24838f14d206bc97884232cba20840f98348806b002413f88890062001c0f7874100c2076c95b87a9071e06bc6814031801209fc44483b907be0f4c13f80090672075c2fd85f1073d0026003861f0cc6552c0048b31082e21fc00480c9000e187c331954b16da2cc42df85c10c7609fc20a8407042e5ab4a2d803507a2612401d87e7157a059c49e807301c603e401881130302061481140318cc6552c5b6984901ce59842e0870d141202744058047006209f458e80c9169625bc3319353098e206c3a294492dee11e458c86d9115613448de8aa70906059201dcb6d024212940b34035800e187c331954b163a085c12080c92cc22d2c4b78b6d166216fc2e0863b0ac60f8c42483a50076069455e8073013a011401a8c02808b001c30f86632cc2552c59883e310922db41d2863b0b8216fc10b803b034a01cc04e86632a9600c455e8b3116da0f8c1d38b1d042e0904a2d80c9169625bc31d9353098e512420d8b192c5e22ac26891bd05be2a9c2418044813b161ca194073963a09043f485150ce2032458e8b4b097e131c33f8aa70eea120c1e5894f12a6127ca3b86930d9d00eeaa58b1d042e09040648b4b12de001c2b189b1282a0c446018135006b071c23a84d103c10026003861f0cc6552c0048035082e2f7a01ac61f0cc616fc2e188bb081e5ab449d400990fe0022019c821293d0026003861f0cc6170c2df85c12a9618ec0048bdf198e2eecb798415080e033c10e96ad0376161409088a5265a0214533827d054a00cc09a81c7119e24fcb83818102de4372019cbbb00662c64268918f02ea43c2019d6f3043a09045dd80cf0c761324a8e8033049a0894288952105e900ce5dd96f3019e0874120803304b629b437486710a9e074401a90e521e207b4ab39706806b05d40988035231d0026003861f0cc6170413f85c30b7e552c31d8563007608bc1fb83f3081a069c0d59753157a) (ReplayFast.packedGroup 6 0x16da069c0c9110a003421a870b02620a440ce816502d6034c06f9715092e0b320b5c7b50f7e287a069c0c902620a440d0866b0cda56d451c88850e36041c22c80d282cb04c414880c9033a06843e08885000e041c0a1871b0f7e19a433580d9083221c4441834d04a6416402e82b31472067c31c4131883e03260988291020e0324076810911065942098c10701920e2498b40c9826203241488107110a4f1c02996af10ee5804b28847682b34fbc16993fe8193041c442870b278e5f5c06441078f82041c0ac800708320d3a0acc41f020d055e305860d1511041e0b2815901b6055c43887b50f5a20e406e81072d5e2214441871d150e3a2420a841d2e21059633581590f824bfc02e89fd000d056606d8157020e003421a871b1691055e442887b01f10046469892f0021054e4a38f84829f08fcb598f4b02e63c1a098c1310345043631d861f0049033e4398007021a0c6c067414592b602b4289412f8682108a067c10d000e048c5ef812d019e18a40748737256e022a096c01d025d04766618f4d02f63de2086c10d0246001c043811d062a06bc0ac80b11dd2589c05796e500c2153c3ee411d867221f408e410d90e6048c01a814f083a048c003887d029e0c1417f8153025a051407682950f0e1e3c4118157069a04342ca80631325043612781d92c4e04320abc823062e0c5413d810c825b21240964153881e053e0918035024605140d7972d084505160918b308267019c0328cee826305bc0c28ec4825f018c084410d821a60da096c8470115048e091800707ba054a091c007079e0f74045862900060476c0385fd0245045668d85cf04f5044e12082f328020dea087c3db000d04364239318820f003421a96e52d8903e69e3805281df060c15a40e3ad4a3b1c7bb81891e0d036eb328b28815302a46f540d7a3a20d848dc40d58b52345a01dc91b1c9e00ea067c5c900d5033606682c902da05fc86b40cda38a4aac88c40cb819641340c29192819705bc0bc905c80eb1f8c0ae802e80df01bc03a40bba28605f48f640b1af360eba057c26d29a5002600482a722e20d8491440859722059a004c2a706be0d748b24007801221f400390ab010902a60c281812031029e83a8185238d028e0c98c5681173b6404540938822101c01a40858012221c0294083a192443c1b29126810305c4896407d8f861682037c2bb05d1016e93082ed2489011e1ae9168808b48a492282bd217500ae835911102fa46da014c59d0b3e202c2344023926e04b2004c0092156001a004c00900460202004c00904fe008c44481c3000e00a42d3802b0c0218cc0cb84bd067205ac0eb85f1008e1fb4273850b06c500ae01480090046001c01581c90ba6125422d84911b9500ae01180090052171413f84191112072400385d30922122c015851512bd00a6004827f004622240148197008900a6003802304fe2224004841900520644022c4bd00830ce40b585fb03ae17c4a0e40298052257a015c411084209fc0c88199097a0ce40b585fb0776075c2f887ed2e06293c171831e80531ea43d7859e80470734004c27f000e0024014802b0082011401a954b01ba011497480230b3a029c0dc402381ba4ba4319930b05a2042c011854725fa01f42d04045a5d2011420381b709da08f2022d2e9008a035c05388fb05a2043a022d2e9080e06da020c02b0052002413f800717be2db406e80411cbe56bc4448633080e0f7cb984041805200ac0208b6d17be4cb41ef8052808300ac004802916da03745ef827f000e1054203821d037a06dc319858f0b2e47bc51b84bb00a6210c43d83df07a6213c97e8561102e1f141608965090a5964b958331128d00ae0148009000e187c32d802b006a2f7c97480b1036606ec0dc859d0f66202c996924901460b6c994402b800e187c0148d41000e187c0148cc716da0ee4004865b0c7621fc4428417082a101cb79812f14a208740dd97cf037a0484996808505324b5c14b82a9054a12e428e852905de12cc41683f105b216642c88469084a00ac56994e1091a0104651402b96da021441682b70972145c259932d04fa14243d587e90b8e56a4338868d0e8e1adc58c802b0196016c037835d0089016e02d8cff0bee342a02dc5ff311100ae12080bb05e20ccc47c88f700b62454493802b06ba01be8c2817521cd00ae1bd83ef0c26349c5888e2c80535a44015800904fe001c59896e501ba00a403e806f0c6606bc98595892b5e29a403385450a8e020cba9406f800e09fc0158009166200a4040800900562cc4b7280dd000e09fc014807d00de56bcc3784b9094e024c1f998492ff2069cba985470b4a222439d86e906722cdc17381d281270374b7296ad01065d4c14e81210a8e0e4a041c3b72a5d01be25c84b32dca02a403783f3070101f63d4880516ce2222037c087037e0a740908b2b14aa54bc037807c805312ccb72861f0cb61474351802907e601f2014d75301ce0484014407dad5a021c52a831d080654bc9b7802f034a4cec231821b0edd00ae015807190f600b644280528057101c004827f000e00b444483d300564ba408380ed05a2059c31987e6805709fc016888907a661244278843000e00240158407082a01f408f96611236160c038407d882a001c13f80090056085c016888907a661241ef8851109e210c20384170106))) (q (ReplayFast.packedGroup 6 0x2d2088c6c1131e25e4bb08777089214245b840b58b5a08a440c828d1a7102be67385ef30fe3372050c3fb2f761facbd4805f015e02846b286c1307e263c4dd80b50e5604dc32481a2814302bc08880a08383180c94641118c6e0fec1f3985700860b1431b83fb03ae0c4c1f3985700865eec3dc97a910e221cc20c841f038e392c5df80070b5a523c1a7926d05ae1ba4b18836122ed028631b83fb03ae0c4c1f382630e9e615c02197bb0fd65ea40e08151132a248448f88f3121a0b1c1b3836b01420dcc08881bf0832071c6648e4b150a16b491741c18c6e0fec0eb831307ce098cbdd87eb0f6e5ea4c4e81c102220dac0ec890a83830fec0eb831307ce098c3a781c101420b1c47781d9a57e071c1d18e7083af0c4c1f382630e9e596c360983f042a0544488899102222254bec81c083a746e49188645245d02be1fd93db10e209ba02fc47d000e1da431b86272f8a1004afe87b92a5e5ea43db94cb079e31d43888277015e0c741e7849f098a4ccc283804900be27743ee41d1992617fc2fd938083971224ac441c9848209143bc41c78e561f241e284d71099070e2ff818883670264ba941a9876a428a0d3c25f05d62cf20d1c74f0d8201b4c1f41a180ba61f20cfd17d24e20d8491b400b801660fa056c95b015a06220cec4950db9064e025946e83130674706886d03122e3c0cd8d61032653540034193833a38340cd83f51ac1062670583cd1c160674706819b1ac221c44ad87c9033e381c5d981930311067e8d1819d83363584003819d0d76382a0cec19b1ac2001c0ce8377171d06760cd8d61034205740ce8c17000634041f680070eb2451c55483cd033e0d1406d41a18336358418d8006833f256c3f68bec833b001c0cd95011ac1066e1ca819b191606747038d01033e383419c874b10f6382c61e821913a62e3c44881a113a21bec70141a1833e38340ce8e071a020e5419c887b1c160fa43fc81e8833f21c44368e0b1a020674703895b000653948a08c17116638120ced1a310aa0e54271419b8642001a0ccc80501e5064e425805307ea4f6a0c4c9c3254e256c0568da71a02064cab681890005064e4ad87f3015a2aa49ce988d26ea305c6fa83fd1bcd06264ad80ad07ea2aa440486bf000d060e425805282ff187c31a80ad1c1a0e54462417b8a8612b49bb417382e600f2064c7c90fda5f9202dc3ed0ff25fda004c04d00b60024501405b80de107c02d4085819202120bcc3c5078227ea0bac733109905ce0038655004905c62fb8bfa82d72d3c16741659232625401740db900a24f406d415383d6357a02cc0591235033e046882c801b0034067409d801a02720a7c00d180d052e00698a0828b0034278413b801a3baa099c00d041904c60068eca825300345924127801a0cda092c00d13d1041e00688dc81f3003445c409f801a027a079c00d120d03ae00697d081c7003498840dd801a1aa206dc00d0d4d0266006809881b30034b8440d3801a1f12064c3c5079a2e0205dc63b0c3e00f2055c1df123501d6b138074810b36741e08bc680bf0fcc18d83cf02ba021202ccd071352359a02ac24d1461014605d908c806f0efc05540338b4e0de2010c3d104d5006607981bc802732fc5ef40118e6618aa006c0550022003421a86690cd619bc009801900ca01340278133004260347c58af3160a5a2410396af0b75008600c812d0032018c03380130022174c01081530c962aa200cc013002219a43358019028a17ec00c80d310fa004c02c80528033255c008800d086a0cf4b6240138032014432d863b0a5a0044099804f009a012c00684350f6a1c4c06c86cb09ee004c069892b0aae55a44fc401388fe004c0068037202a3d24064900a803321fc02f888700a2006428e82e48033014432c80190f6a1efc2cd871b0bc6004433586690dd2333459384811be200cc4ab4019802219ac33486e90032008406981811e5903664bf80110266013c02586690cd62b345848b1b027603aa00cc0191f16034e00886690cd65a4c00886690cd63842064c5570cad0086010800c80bf003421a852480bb170472f40218aae157c7944019801a10d4b3a4011801a10d438d87c10e160174008814b0032014424a80df000e4b141c4834d117e131200cc41900230064008805d272223545ae401980ba00440a38051092a221472f85ca8023221438d87bf0e16034c2aa80530bc6014406980e300ba12544428011029e1c2c2aa8053257656243b880192dca09f45958013010e03740068037086a1c743e086690f5a59ccb4180c908e620d44188793069e08e4980941b28ba13fa00cc0e3029e2cac00c8f07024e3cc200cc1290031004606980e300a2053cb72827d1656004c02e8495110a003401b871d0e1619ac337866d310226e447f85cb00425a0c06494b3024a11cc23582132d4e255c27b87931132017cac480111286132422a8f8e81a701744428051092a397c01088ff0f8219a433780d92d5e081c06940d980ba221402884951cbe008406d80dd0f8203e4a4280d386a2001a064cf8103023c9202ec7c10192034c20f80070522017420c82530699034e06487b50f5a07c400684350e361c2c260888501921eb43da8131000e034c08381430e261c6c3df87c101b21064210887111060d34b34825320b2072cb3d859b09fa19ec74592972c62) (q (ReplayFast.packedGroup 6 0x12c03280672f7a248c1e7800710ce018403180650c5e019c02580492f7a248c075801f29aa0c2c00d92fd015e017c5eb8bc910e201f4001805f003e018c030804d0092019403385d1155e1d743268775142902be0578007017604340d7865c815f18ec03e862302e501f603e81cd009201f430f804b03725ab4096804f000e018c030806500ce0fcc49185430b4a1ee42068407069d01f6057812d00fa16e4003407d82fe01f402f801f009e007400d8049009615fc0c78167036e05a40aa8af50be22b920b4ca8d0be22a2a0aac3e5003a006c0b3812d00be007c0ca81c702aa068c2038168832b06540e3ca7914ea17b45384195803a006c0b3812d00be007c0ca8af1149a068c15585e4832b17c42fa818882ff01f400e801b0092012c40a81670c6a06e2057c07d003a006c024804b015e20540bf81672f7905fe057807d0092012c31a8b2c815f007c444807d003a006c024804b015e0fcc0c7816702fe064e0e88af082ff06e42f8817f12b502be003801d00365f3cb5686290cba059a03ec41f00c6001c05783dd10f6019c03e40af815e18a402940af803e064c057881507c22222057c19300c60184003801f00ca019c057819512460f3c99f8b0111122a1c0eb41938326018c033887b0ba5017e02f819bb0be001a085c06300c20124025806500ce06dcb56862d1245017e02f810b01760734b5640bb8c4602ea02fc05f0bb22bf202fc05f033617f453c419b8bfe17f40cd405f803e0184033853300be071c0efc3cf000d071e00f806100ce14cc0858065038e001ca6a9501150e08ea0e3c04f0092001ca6588b718e9042e031806100ca019c08581df038e001c0c7985f0aba000a0efc63b0216007400d83f302ce1864012410b8822018c00e81df021613ba0efc063003a077c1ed81d883c317c457741df880e018400d92fd0069076e1e7985f150e108a03ec12d0ba601f41a741d982122f7a0ebc805273e04b43e1834e82af055c00141d39266062200fc887003e17f40e141c787e6248a0c7c063009e012c033862907c2174c2ce401f90fa071c00f811786ee001a00fc87300c2006c97e8049038e0be450d804f003e2d0c00383f327620f3c5778a6507da063c08b8ed10be200f20c7c04d20da063c91441c7910621f443981c7168507465268ae7040629d20e3ca651506080c59c40eb87fe03aa08bc1171435070652e887b14c9045e591821514c903ae061869b01d5003e45e88db001e045a0d1cae10a162b920bfc17f14f105d657e880f00c60184026804b00ca019c59788892852219c4328aaf164605d4360923922fe4a2c1b28a6480fb013c02587b900f905d602780490a16115c54b411990fe221c5974111880a4a4a06ac049009e14145498a91009601940338a8f0de61b248c18e130a824a64c58856d2de9034e027804b00c6019c2e9859d0092183420580d3157216b455040d3b16216a456740b5959a16a455940af88225842050c74d0b4501e63fe869080db288c0dd40338066497c32091ca80d321b40024037b16203544ad400b81d21b5c069400590ea615c00180050bfa21c4439891b00be077a002c3fb2f761ea431b97a910e2615c439805f000a61bc05b800b022201b401b8a0d2fea01dc12592fb017210649d38006806f18dc1fd98572f5202dcbdd87eb0f7221c420e841708420becc0c81bd017258c40a88079069e538c98791ab04ba00dc0e880a100d101b631b887330ae0fec3b488712f525eec3d4800530de02dc088800b0fd602bc758896b0c6e21ccc2b83fb10e25ea4bdd87a930de02dc08887eb0a121d2428d94e308924ccc05982d700da1a5a057c841015e02d2088c72718d225ac28d94e326664d3a057c2a1131a268c05b80af2e5209744c340b5834634fa059c73d269d02be33387490d820a844c5898d1332268c24d857c80170014c37863707f65eec3f597a910e2017c6b2874900162e0c6ce872d0d820a844c689a307325ca2005c3fb2f52359431b97bb0fd6002c050c72b0e921f2436082a1131a263c4d189bb2a79002e1fd97bb0f6e21c4059400587f65eec3db97a910e2017c050872d016a0bac0028d65015e002c6ce80b38bde61fc6bf4005816a028431b83fb2f761ea4bd4887130ae00140598e5503823462059c2eb078602cc72481e71a2d00162fe800481670f0c175874f0e5a1f2408c871f02ea1adc36489cb138625e4970877b285e142469b940916e1001631b887307f621c4bd497bb0fd6615c02180a1016a00143a7872d0f6e017c05985ad038234fc69386c1022255f449089bb02a2204c1e0879b301d070605a83fb2f5218dc0eb81a38aa63872059c27d07820392002c2eb04fa180c2f780b307ce4a3492a85ad08420014758821503a502ce69f8d470b5a1b0492f80b3253d02d6438805f0bfa07dc62940a1b0ae010c31b83fb2f761fac3dc97a910e221cc02f80a1016a17f46028b4d1856314c42083130b5a068c00383db2a1e4934a4783852561068e6258c530d821d243748c47253e271c2b782b8816b17f45f940a187f65ea405080b50bfa34fa05ac871016a17f46a340b5b0ae0fec3b497bb0f6e1d3c02186370f721b042fe8b6f1a3229942d680b51376263c4bc81112eda5d841ac820f089216045b884ab13ba127c284829f0dea349c15d81c0816b4f643e78c6707b6) (ReplayFast.packedGroup 6 0x315a0f1c19b1b4107860cd8eb483b3066c6a141d7833637720e9c19b189d07460cd8de2838f066c75c41c183362f2a0d4c19b1b31068e0cd8e74833f066c756419d83362d320cbc19b175506560cd8bb48327066c5c1419183362f0a0c7c19b1c4506360cd8b968307066c6b5417f8c5201aa0bdc88510e2107c41a90ab00d5022e0cd808a82cb050c0b24173833619d20a6c5f702e503d607a8181030a40e20a3c19b16de17fc5b240d58c66035209dc317027504ce3dc8825069d049e843864520a902fe598840728b5009631d8619017e0092090c5c10c3e5c6a082c6332bee117c2a192bd0013057c004406f900a035a022c06f0089037e24c84970cc5036e0cd8888812b047c2e44093800e617c04a408ba9ee022a026c1210eda024c17185890b3209d402640c786da29f4694860519f500860108411083e541c995882e8043221c4398021028e01aa010c02107e64cfa010c8870e32212413683f3026609e413b804b0e4601d429f9507028e00840c8819701be167422f842b2dad01de6e982c3203d012606382f280430fcc13c827700961c8c03a853f004201243c180b080430e1c03b8315105e0d3408287890f0a2124093878d0f26008452a82071272017c13c80da828f0c540a3834f029a0d4c12880b0828f051c441819c82cb051c03541458ee20b4207ec0fd161d004e441888710e605942108883110e0034182841700261e4c53d8397028a4e4401a417980fa01b200ec01d23d6190c8f6417582d22eda0b9c5ff000905c66ec915482b3056476b416987d217920a2c78b0289049e093813282cb074cab6416182c20f14c38416196c60f34673415785fa5e5404282030c1a35641e68b728107020c0ab911306c243320abc35f06ba431a0aac4af07820f346c9415382a60f141e08bc282a72dfc1e68d988273498c0348137252e4bec3ce412f85ee04bc3ce413780d20fe494b409d8cc6027427e413186320d3205ac14d016a1742096c407037904663b891ee822360b40c0818d23b5043604b95551df5042e43880ac80eb0c7403a40db826212c4140407187e6001ca6a87dd0635016e02d8bfd0bf62fe202dc63b004a016c038887f1809016e02d8bfc80e301c430c817080e317f45fe405b97f217b48558bfa809f026c027402d8b82198a002c00500b6042a002c0db000a00b402dc86d1c0221ec0a9800580e2001c074800506d2001c002831b00b6295434187dc800b001470080eb182a33fc1f68dfd1bfe0b8409c811713a62e3444886c6800b37f400383f529962c0443a800480b703ac60a810d1c020ee41e983cf07a237fc6448b8d0faa1ccc02d8cfe821b21d41e9810a81d754040034005800a21cc07540059bf221b437688731bfe1f246f28dfb000a52a46d240ebafbe37ec0c48de50c6e369412a8df701d61adc480924b28f6042e0c18dfe81d736946fd81890dda37943f8886d1bfe04dcaef8282805b00b40a940db90ea3802062c0c5239a031c82f400b86260e6a004c0090015035e004817a81ab00240b240d38012036a03ac00900e9030e00489f2817f002477c40b580120e2a035c00900d502c60048ef0815f00245dc4093801202fa03ec009139d019e00486cc80cb00244e640638012153a030c0091349017e004899280a30024415404f8012252a026c0091291012e004893c80930024183402f801200ba023c04715c6035a023c35722b5007e028808106be011a00ec01d251a193c944401d8c8a191a00dc72d034d0026030886d00fa006c024804f00be00242828a8915ba0184032800310f6034a00dc0610092013c02f80090a0a006c54e887f0092013c02f80090a0a007c003806100fa055c1ee887b0d06035200dc06110fe007c0258b3300fa000c00d801c80970184004807d00be018c027804900ce1854025804d0006024ca58840a812701f400f80b4809b0184425811880971854030887f003b002403e805f00c6013c026804b00ce000c285801d2526174441a8831103a11440cf86b314ad019643f806180fa157401e807d0aba000c0248009009600940e68b2c803b002402f804f0092012c28581110351006e31d8049009e017c004850500fa055c56e86091539002600380af00fa01340758009062a007400d83252fe218e200ec009000e10440cb8c748037001c0048ee900ca007c030830b07e6001c004831501d602bc03e805f003e013c02497cf02c218e400d83d701621c64391850080372a1c1e784228013018400d801d25fa00240d78092801301f405780030012048c20c841502160552004c01d00ca007c03080c30616001c004985f02190026024804b025a0024211412d800e01f4057800300be018c033841f0712174477240c380c2006c00e92fd00be0fdc061869b0985007600383db025a05a40d78063003a07620b4c12d000e0f6c07580e900fa02bc001801f02162d9c4448a8702ab17f40aa412d80fa02bc00185fd000e1044057841f01d601f4001801f025a18b40aa86e11111055602f801f009a012c407887b03822cbc54b850b15d504b605780eb00fa000c096887b03c104b603e80030be2064a075c00700fa02bc001805f003e0134024804b0c5e219c0758419032e108420f886d10e231d416e8009025a05d459c412d878a5302086c17913ca0f3454140eb800e18bc03180610092)))) (q (q (ReplayFast.packedGroup 6 0xfcc1fb840f07ca00442fe80cd0e5a03bc114805b27d6275c47989792ee202846b2822510061d9400d40ef8e5a17f43a58389101e0c8413083c1247647148c087a3026a0df4115822f133e245c0e2877b0392143a066c5fd0e96051c0c98197033a1fe49f5831308f6275cac0815102da23cc03780ef019a470c9b1932d2c620d84107817080231d2c1f983f707ca044c0a382eb0022016a089c3f307ee0f949f589d3257e058c2fe811305d6618c02d41138226064a0b1c3f307ee17f40b1819330f206720b1c2eb0782016a008c011040d044ea17819c820317f40c940d98bfa03160e082eb03d50206062808102260402010c0d90b2a3ee2002c0210009036e3b880da81671dc405940738ee201ca042c771010900de3b8803682ab4ee4002401380260012006c00d0009015e02b800482a7058c002414b829600120a7d813000902c605880048283087c002413f8ee2286209ec77113fd00fe01f8004826f20dc0024131ae660012071c0e30009037606e8004825f1dc4378412b91060012083c78d000904163c2800481ff1d8400240d78a3e0012038c8730009018e44380048043001c1e794cb004231d4048831d2c4e018c0384079800e01e49d88887185901e600383f329aa0c5407483cf299631d4b138075063a1c6439180911d06035c1d680d300f201c206dc10d01b5035e08693b11bd200f2059c10d007a18ec1e794d5016628644ff85cb00d502ce08681da8157186c0bf4099908e0412032ca81050d00861e7802080b30f6c0974005800a17dc032400581560264059800510ea0162002c099000a5e5c05940ab8132221405540b3813202ae214806480f3017c2218078813317fc03240798e7a02cc19a84970bb501ce31a812a80cb01940d185f5031d01960558073000e03a40ec8079038e4ec411c82450ff206a40cd891b00de06640a8831701fe074c03281d70eae21844e992bf140e53cc0c883b901260e2429e4079908e01cc2a180e9015618a423e880929ca21e408381a9033602640e9823102a2057c18b93d51242263c03c8763134d01e60e981d900e6067c9b3821500f248c4224962481573a5c03980ab29ca074c131806903ae1d6c4048395000e035c0a881d90462265449088f3131e45040cf821500f2136416340ab80e6071c04e821b0c1a4aec0eb40738262071c0558875043611f403941318262068c09b85f1043504de42a863b007904c605593b1000d02ae055823f007902ae43880aa825721c443a812b29be18c4ad78809027904ae43a80d10c6204ac43880ad02625e940e5839682631f0c2a3854329b25d4a095c875101218c443481fb166903460688a770e2e1c244398069037a539494b887506dd034603481bd175e05dc94b8aa30f72034443881bb24c6001c1a78353027e10741ba876b026e534a086c47d036902161258153010a30640aa410380a2095a04fc41d069604c41a693a702061ef404f8317199a103c210817902fe014a081cdcf0dc604c42048c7481cb053c996403b83be363a01bc037015a00ec11d8d0919d633f40818d048013150c423857b0282174ca32800881ab0f0c42e40a78c3e06ea04ec63b0c3200f2027c5fd040d00963a294d1009e00ba00ac00b172a002c2ff8220801703940058771000e03a400a82eb18aa07c45f8874b141608644e1805b254e21241f98223062a532c12880db0e321c8c606863b039a04ac28e809c802b001c005872d0ee2029c00a8c5503e22fc43a58a0b0ff2086406d89cb1386016c31d802512f24a9c1f9831b14aa532c18e803d18661decc46815d0e32142406a8c0c814f001c0058771079e239420380db0832105c31d91c7014e00f40b781810c32466c0ea911a802b09f400580e5034e1dc406d802503da04341f980150bee28fc6bf410d81b607340f988e523b604340b7919c83e7036c01281cd000e0c6c08680150bee62f2086d245021a22ec84141ed8ee2036c0e6874f03e607b4c2183ed273a08744eb83f311d6043411641a7800e09f41e6808503e607b41f9822307da4e74a65821313ae1c6447981a72ee207d440585f10079039600587710176036a00acf1703d9002e12a839510ea256c13e87710016201c1e085fd01c9002e12a887512b60f042fe8255072a094c12f82eb0e5a09f43b881f301ca0f9c00a800a84ab21d44ad85f104aa17f423e821284ab17f410e425390ea094c4ad41a78e5a23cc0d3977103e9094e2fe81f084a34e743fc988d1865093e13183eb0eb21e8a0bec17d0b1509362fe8158832f17c40cb419b83520c4c0ec417f8c5e05fa0bdc41502f503f60cd80fc8497066cbca416183360582055c19b015505560cd815482af066c0ab408583360212122c19b315d02ee0cd80ba8487066c75b40178336005a051c19b014500c60cd8030807b066c01e40e583360392070c19b01c105660cd8158847f066c4da423d83360bf20a9c19b02a508ee0cd852a8473066c71042338336239a029c19b00a508c60cd8f1c845f066c531422b8336297a114c19b19cd089e0cd8d26844b066c6ac422183362f1a10ec19b1b39086e0cd8e928427066c73c421183363602106c19b1c55082e0cd8d328413066c74d420783362fca102c19b19f107fe0cd8d4a83ef066c6c641f583363ac20f9c19b1a8d07c60cd8c5283db066c75d41eb8336) (q (ReplayFast.packedGroup 6 0xe0958001802e002c0008019000600546668407014d005e0e680028017000c0e680030176000401a80030002001c00b83d5012e21d444280428003000c43a863b007a00646668003039a187c00c93910cc61674244861901da001c28e810900025f34075800a80030fcc07380008033000c0e6801917be00bc5b64019804a000c00a8019034a023404b88753092012c09080428033000c04b80bb000e00b401480250036021c0f780e7309200640878026803700a400180bb000e006c5ef40299662077c001809716da6124073815101522cc400a80bb000e221420b80bf021e101c20a8b1d017a0afc00c821700fe024412080a5116223f4178802905620b7435e81f900aa01ec123846918f60d4432d933a8053000c04b887511ca00a402d87c901aa0c4c018402d800614bc00181cf000621d405d8097002a00b40128042805f000c00380bb0035009e20680ae804b000c0ef83f3004e044200ac63b01ed000e049800280030004207810f0049000e0018015005e00e401b81ab265a1d140b9810f027100e600180db0006048c01d80ab005e001c074801502e6211443181b2806f000c01c80368077000c01cc03902e500de0178015000600dc1cb81732dca0fec0348073037e0514b8c4037800602b2017c003015a00ec01b8003005e048c00a839702e6101c03481bf028a0994b8c403b800602540174037800600dc0348172806f000c0568015011a06940d58003005e048c0038397058a05cc20a80cf0232011493180c1010a25bc07a8a31008e00da017c00302e6042c03480391662005403a800701d2000c0b9810d10c600544328129021601a401c8745005e2f24772850b00cd00be0018173002a2cc4034806e802b000c00a8035024605cc04a8cd5021618f40654015802a001c001802f02e60fec068806d0c6a58c40db932d0e8a0162017c0070006048c00dc10f002f0004b98401580062f7c5b68123080e00ec0de4003802a006c017810f000e000c18d8871077217f42fd8017013a063200dc01b0a86014a01dc10f2659006e00a92cd00a500560178407005e043c20b8151077221c400381df01d20e2420c8083100a047c0d086b7002a006c026803b028e0184087809e807700bc1dc803b0bfa1cb40f181ff03a208dc9d2404d8c66026405b98193092013201dc72d005e047c402800701d20ee42fe804f0452098405094cd0dce00ec10240a19342267c95f92a707420c343cf81991336181c113404f8e5a3274027899f254e4e8c3068607044a0264108404fa99a1b9c112803b8a1218ccb82401b8036070c105401b805e0ee40a8810f10e2077c050803b0e96006a01dc03b04120c4c06a87d303110056017808303be21c40a8804f002902860a3817516f5013e00380e90712068435b81df021e0ee4027809f028e01860b48100809f0184050804f13de267c12785fd045102862fe81fe80c3028402d89ef133e018413440a182d217f40ac80c50141027e2fe81c08107000c01781df10e2043c0a883b90106027c2fe819302d2070204fc5fd0bf602761068c9d0305020e00b8002808f011c041864502f901d69958074810b06b405b8075872e01be0a2859480c34a9c520939d00b500be0498007071203a40178075100a01bc030809f067603cc0294061a722001c211806100a501e666692f11252109a037c00700ea01bc0294075805e024c4388075023a04940354075805e21c40b28594805f024c02984a317be211c5988087000e056c08d807502664b9c97e813b00fa00bc2ef81af28ca02d41a5865f013901d6055959f02f602ba033c233079a0f04112405f849a0072028c41f015d01160ef83e5008a31d40034045808a02341f2962700a20012022c3e52c4e057402883e5000e0c54b1380eb1d0601e4049801302d6061c0224051800e024c01380eb07ca04340b980d30165009e0ef8063039a014405d83e52c4e01d418e8027000e31d444294d50fba1b8c100808500bd014631d83e5021a014400380670079014620a81df039a0f9421180c900a20c54003405180c6045c075813d027e0f94b1380bb0c7604341d78051101600f2028c7230e3252d435780510206198c233897481930f9407584232c4e092204ec17b0845025e43a809c810b037c0974073821e01ca036c63515be2fa2021c14d048617d407e403984ce010a014c0cd018900560e180e0801f003c47b40118256018c006400b837601b407380fb005100061f983f707f60044005824b012600e40b9809d0002005406287c91766270c97085f703b900062078407238a00045eb9753029100e61f9800b0126092c1fb840f110a082469a8c411b6a2edc6c784070e5647140c2803880170fcc074874b0016221400dc1c3047a006c0fb98430415006e442819480170fcc1fb840f07ca024c0b9840701de0324051803d013a2f5c12180970016051c0c982030441002e396800b04be59243f689d713a6361c47592bf0d6e1b04b22828b065e359404281e510160c2400d40c981b2002c1e680c881b3051c3fc809d03d20362077c015019a03240b0820300b60bac04e80d98bee2de2066c01501460bac0a38203032500461fd863b02e60fcc1fb83fb07ca10442038011049603642fe80a1838207ac0f181ff0e5a50bc0f3892103c225e4401801b01421d940e840118712) (ReplayFast.packedGroup 4 0x1c409580150006001c0af840d2b3e02ba007c023000203ac0038321016e004c07f82b7265a0b7c138800f082a005c00f8080802f4cb40008071025602b4023807d018d003e0008071025602b4009853917a203c400b802300020c3c156802b06ca08d4093856b001e012200dc00304e602340768167035a09c403e401580160004006808b0029005e0ab8160802b002c03593910005004600080108007001c0008017003600540fe80c3026e000400b80150036043c001814f01360142010c12b0159006e00b8015021e2f7a00bc0010256006c20c801680370004031801b265a005c091812c803700545b64017812600545ef40038006024c00080630036105400d8001001a001c00b801516da0c6c39187190e42039404481bd07ee045200dc001001a001c18d8017002a05dc9968089037a0fdc2068114802f0054087809317bd0056049800b002e005400d96310006000400681b92c16008200dc015000e57a400d4021a65a045c0204017800201c40058017006a001c00081310042048cb05831b011606c2010c00b000e005c01a833f068e03a40008131007e00840d892cd00ae03e45a34021800201740d08079020e131a00bc1cd000201c400380e9002e006e000831b003304ac02040178286211c0104015800201c2005c00100c5))) (q (ReplayFast.packedGroup 3 0xe5c0498007021e002c00a8009000606940d5800f0002035c067400f8002004c0aa801b001d005600580010041002600384070002004c04988b5000e043c00180092dca002c09581bf001a01dc0c5808b2c620192006c001025617f40514009800e024c0008013080e007416e824c800f00040958063000e01c402040078002024c003812b0026005403180ad0f06108c1c380b114f601c400184a32e5a005c0a580dd00124a5c59840098126000400680ad000e000c0df80b90012017a00bc0010026024c00a8423000e04ac031800d015a1e0c1c380b102a643041cb4015800606bc00080710256002c02080930002) (q (ReplayFast.packedGroup 2 0x12001c00100e2001c001800900ba024c008800b01150026001800b000204ac2e440038016000400c8007080e024c0088009000e043c000800f000606fc047810501c5000e666800301260694003810f001e5b9400880150002004ca2d80a900fa00cc15f81410019003e0498011072e0052004c093002a) (ReplayFast.packedGroup 0 0x1800107e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40611 : (runProg 6 (evenMask 217) (s40611,get4 s40611 0) p40611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h96 h102 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40611 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3026 121),Z6618,(R u1 Z4 1)⟩,⟨Z905,(R Z4194 u91 91),Z7481,Z905⟩,⟨(R u79 Z1595 79),Z5231,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2401,(R Z5767 u106 106),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z176 1),(R u128 Z3307 128),Z6836,(R u1 Z176 1)⟩,⟨Z1087,Z4414,Z7760,Z1087⟩,⟨(R u4 Z1836 4),Z5370,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2601,Z5839,Z2601,Z2601⟩⟩,⟨⟨(R u14 Z459 14),Z3564,Z7085,(R u14 Z459 14)⟩,⟨(R u96 Z1219 96),Z4672,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2026,(R (R Z5466 u91 91) u106 106),Z2026,Z2026⟩,⟨(R u53 Z2731 53),Z6102,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z3775,Z7285,(R u46 (R u14 Z665 14) 46)⟩,⟨(R Z1419 u32 32),Z5112,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2220,Z5564,Z2220,Z2220⟩,⟨(R u128 Z2890 128),Z6322,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3086,Z6722,(R u65 Z27 65)⟩,⟨Z947,Z4251,Z7576,Z947⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5276 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u79 Z2436 79),(R Z5783 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩⟩,⟨⟨Z281,Z3357,Z6910,Z281⟩,⟨Z1117,(R Z4556 u106 106),Z1117,Z1117⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5388,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2646,Z5856,Z2646,Z2646⟩⟩,⟨⟨(R u79 Z532 79),Z3594,Z7113,(R u79 Z532 79)⟩,⟨Z1288,Z4702,Z1288,Z1288⟩,⟨(R u102 Z2060 102),(R Z5483 u91 91),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2750 117),Z6136,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z740 79),Z3827,Z7359,(R u79 Z740 79)⟩,⟨Z1472,Z5162,Z1472,Z1472⟩,⟨Z2239,Z5586,Z2239,Z2239⟩,⟨(R u57 Z2926 57),Z6406,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 (R u53 Z3123 53) 57),Z6754,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z4314 u91 91),Z7640,(R u4 Z987 4)⟩,⟨(R u102 Z1739 102),Z5297,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u46 Z2458 46),Z5801,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u4 Z340 4),Z3425,Z7028,(R u4 Z340 4)⟩,⟨Z1138,(R Z4584 u106 106),Z1138,Z1138⟩,⟨(R u102 Z1973 102),Z5406,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2671,Z5958,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z581 68),Z3649,Z7140,(R u68 Z581 68)⟩,⟨Z1328,Z4730,Z1328,Z1328⟩,⟨Z2105,(R Z5502 u91 91),Z2105,Z2105⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6206,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u79 Z757 79),Z3868,Z7418,(R u79 Z757 79)⟩,⟨(R u14 Z1508 14),Z5186,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2274,Z5727,Z2274,Z2274⟩,⟨(R u121 Z2943 121),Z6470,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3237,Z6791,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R Z4362 u91 91),Z7688,(R u53 Z1032 53)⟩,⟨Z1803,(R Z5322 u91 91),Z1803,Z1803⟩,⟨(R u128 Z2500 128),Z5821,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z379 68),Z3503,Z7063,(R u68 Z379 68)⟩,⟨Z1178,Z4624,Z1178,Z1178⟩,⟨Z2004,(R Z5425 u91 91),Z2004,Z2004⟩,⟨Z2701,Z6030,Z2701,Z2701⟩⟩,⟨⟨(R u79 Z641 79),Z3725,Z7197,(R u79 Z641 79)⟩,⟨Z1349,Z5087,Z1349,Z1349⟩,⟨Z2160,(R Z5544 u106 106),Z2160,Z2160⟩,⟨(R u117 Z2836 117),Z6270,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4130 u91 91),Z7450,(R u65 Z854 65)⟩,⟨Z1544,(R Z5211 u91 91),Z1544,Z1544⟩,⟨Z2336,Z5751,Z2336,Z2336⟩,⟨(R u121 Z2976 121),Z6542,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3037 121),Z6642,(R u1 Z12 1)⟩,⟨Z914,(R Z4214 u106 106),Z7503,Z914⟩,⟨(R u96 Z1637 96),Z5260,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2406,(R Z5771 u106 106),Z2406,Z2406⟩⟩,⟨⟨(R u65 Z207 65),(R u128 Z3311 128),Z6845,(R u65 Z207 65)⟩,⟨Z1098,Z4520,Z7784,Z1098⟩,⟨(R u68 Z1851 68),(R Z5374 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2607,Z5843,Z2607,Z2607⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3572,Z7090,(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1228 96),Z4680,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2030,(R (R Z5470 u91 91) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2737 117),Z6112,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u14 Z669 14),Z3784,Z7296,(R u14 Z669 14)⟩,⟨(R u96 Z1433 96),Z5146,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2224,Z5568,Z2224,Z2224⟩,⟨(R u128 Z2899 128),Z6338,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3091 128),Z6734,(R u65 Z31 65)⟩,⟨Z966,(R Z4274 u106 106),Z7588,Z966⟩,⟨(R u1 Z1668 1),Z5282,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u79 Z2440 79),(R Z5787 u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨Z304,Z3382,Z6936,Z304⟩,⟨Z1122,(R Z4564 u106 106),Z1122,Z1122⟩,⟨(R u117 Z1911 117),Z5393,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z5861,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z551 4),Z3613,Z7122,(R u4 Z551 4)⟩,⟨Z1300,Z4707,Z1300,Z1300⟩,⟨(R u102 Z2067 102),(R Z5487 u91 91),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2754 53),Z6150,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z744 79),Z3833,Z7401,(R u79 Z744 79)⟩,⟨Z1485,Z5169,Z1485,Z1485⟩,⟨Z2243,(R Z5714 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2930 121),Z6422,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u121 (R u117 Z3149 117) 121),Z6767,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4334 u91 91),Z7645,(R u68 Z1002 68)⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨(R u46 Z2465 46),Z5808,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u4 Z347 4),Z3469,Z7042,(R u4 Z347 4)⟩,⟨Z1156,(R Z4588 u106 106),Z1156,Z1156⟩,⟨Z1977,Z5410,Z1977,Z1977⟩,⟨Z2677,Z5974,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z589 68),Z3690,Z7158,(R u68 Z589 68)⟩,⟨Z1334,(R Z5063 u106 106),Z1334,Z1334⟩,⟨(R u121 Z2126 121),(R Z5507 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),Z6226,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z3876,Z7428,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1518,Z5191,Z1518,Z1518⟩,⟨(R Z2289 u106 106),Z5731,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2947 57),Z6494,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3263,Z6806,(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R Z4366 u91 91),Z7695,(R u117 Z1053 117)⟩,⟨Z1814,(R Z5326 u91 91),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5826,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z3530,Z7070,(R u1 Z405 1)⟩,⟨Z1182,Z4641,Z1182,Z1182⟩,⟨Z2010,(R Z5430 u91 91),Z2010,Z2010⟩,⟨Z2713,Z6046,Z2713,Z2713⟩⟩,⟨⟨(R u14 Z653 14),Z3732,Z7224,(R u14 Z653 14)⟩,⟨Z1364,(R Z5094 u91 91),Z1364,Z1364⟩,⟨Z2194,(R Z5548 u106 106),Z2194,Z2194⟩,⟨(R u117 Z2846 117),Z6288,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z882,Z4158,Z7455,Z882⟩,⟨Z1566,(R Z5215 u91 91),Z1566,Z1566⟩,⟨(R Z2346 u110 110),(R Z5755 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z2998 u106 106),Z6558,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3072,Z6666,(R u1 Z17 1)⟩,⟨Z922,Z4234,Z7516,Z922⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5267,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2413,(R Z5775 u106 106),Z2413,Z2413⟩⟩,⟨⟨(R u65 Z218 65),Z3331,Z6886,(R u65 Z218 65)⟩,⟨Z1103,Z4540,Z7797,Z1103⟩,⟨(R u68 Z1859 68),(R Z5378 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2611,Z5847,Z2611,Z2611⟩⟩,⟨⟨Z493,Z3579,Z7097,Z493⟩,⟨(R u57 Z1242 57),Z4689,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2051 u38 38),(R Z5474 u91 91),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u117 Z2741 117),Z6122,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z732 79),Z3792,Z7301,(R u79 Z732 79)⟩,⟨(R u96 Z1439 96),(R Z5151 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2230,Z5572,Z2230,Z2230⟩,⟨Z2904,Z6358,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u128 Z3095 128),Z6738,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4286,Z7602,Z970⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z5792,Z2444,Z2444⟩⟩,⟨⟨(R u79 Z316 79),Z3388,Z6941,(R u79 Z316 79)⟩,⟨Z1126,(R Z4574 u106 106),Z1126,Z1126⟩,⟨(R u102 Z1951 102),Z5397,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2662,Z5866,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z560 4),Z3635,Z7128,(R u4 Z560 4)⟩,⟨Z1311,Z4718,Z1311,Z1311⟩,⟨(R u102 Z2072 102),(R Z5491 u91 91),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2760 53),Z6174,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z748 79),Z3854,Z7406,(R u79 Z748 79)⟩,⟨Z1496,Z5174,Z1496,Z1496⟩,⟨Z2254,Z5718,Z2254,Z2254⟩,⟨(R u121 Z2934 121),Z6442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 Z3199 128),Z6781,(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),(R Z4344 u91 91),Z7650,(R u68 Z1010 68)⟩,⟨Z1782,Z5309,Z1782,Z1782⟩,⟨(R Z2479 u64 64),Z5812,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z3488,Z7048,(R u68 Z361 68)⟩,⟨Z1162,Z4613,Z1162,Z1162⟩,⟨Z1982,Z5414,Z1982,Z1982⟩,⟨Z2690,Z5990,Z2690,Z2690⟩⟩,⟨⟨Z599,Z3696,Z7170,Z599⟩,⟨Z1338,Z5074,Z1338,Z1338⟩,⟨Z2140,Z5535,Z2140,Z2140⟩,⟨(R u53 Z2817 53),Z6242,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z811,Z3881,Z7435,Z811⟩,⟨(R u96 Z1528 96),(R Z5198 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2293,Z5736,Z2293,Z2293⟩,⟨(R u57 Z2951 57),Z6506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u128 (R u96 Z3297 96) 128),Z6818,(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R Z4384 u106 106),Z7720,(R u117 Z1062 117)⟩,⟨Z1818,Z5333,Z1818,Z1818⟩,⟨Z2560,Z5830,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z422 65),Z3539,Z7075,(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),Z4648,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2014,(R Z5457 u91 91),Z2014,Z2014⟩,⟨Z2717,Z6062,Z2717,Z2717⟩⟩,⟨⟨(R u14 Z657 14),Z3738,Z7248,(R u14 Z657 14)⟩,⟨Z1397,(R Z5101 u91 91),Z1397,Z1397⟩,⟨Z2207,Z5552,Z2207,Z2207⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨Z890,Z4168,Z7462,Z890⟩,⟨(R u96 Z1581 96),(R Z5219 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5759 u106 106),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u57 Z3002 57),Z6578,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3077 u64 64),Z6713,(R u65 Z22 65)⟩,⟨Z940,Z4246,Z7536,Z940⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5271 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2428,(R Z5779 u106 106),Z2428,Z2428⟩⟩,⟨⟨(R Z251 u38 38),Z3351,Z6894,(R Z251 u38 38)⟩,⟨Z1113,Z4549,Z7830,Z1113⟩,⟨(R u68 Z1864 68),Z5382,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2635,Z5851,Z2635,Z2635⟩⟩,⟨⟨(R Z518 u15 15),Z3586,Z7108,(R Z518 u15 15)⟩,⟨(R u121 Z1271 121),Z4694,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2056 u38 38),(R Z5479 u91 91),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2745 117),Z6130,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z736 79),Z3803,Z7333,(R u79 Z736 79)⟩,⟨Z1459,(R Z5156 u106 106),Z1459,Z1459⟩,⟨Z2235,Z5582,Z2235,Z2235⟩,⟨(R u57 Z2917 57),Z6378,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3102,Z6743,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4302,Z7621,(R u4 Z980 4)⟩,⟨(R Z1734 u38 38),Z5292,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2448,Z5797,Z2448,Z2448⟩⟩,⟨⟨Z330,Z3417,Z6976,Z330⟩,⟨Z1131,(R Z4580 u106 106),Z1131,Z1131⟩,⟨(R u102 Z1963 102),Z5402,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2667,Z5871,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z566 4),Z3642,Z7134,(R u4 Z566 4)⟩,⟨Z1319,Z4724,Z1319,Z1319⟩,⟨(R u57 Z2089 57),(R Z5497 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2783 117),Z6190,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z753 79),Z3861,Z7414,(R u79 Z753 79)⟩,⟨Z1500,Z5180,Z1500,Z1500⟩,⟨Z2266,Z5723,Z2266,Z2266⟩,⟨(R u121 Z2938 121),Z6456,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3232 u64 64),Z6786,(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R Z4354 u91 91),Z7670,(R u68 Z1016 68)⟩,⟨Z1790,(R Z5313 u91 91),Z1790,Z1790⟩,⟨(R u128 Z2488 128),Z5816,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u68 Z371 68),Z3495,Z7057,(R u68 Z371 68)⟩,⟨Z1174,Z4617,Z1174,Z1174⟩,⟨Z1995,(R Z5420 u91 91),Z1995,Z1995⟩,⟨Z2696,Z6006,Z2696,Z2696⟩⟩,⟨⟨(R u79 Z637 79),Z3710,Z7192,(R u79 Z637 79)⟩,⟨Z1343,Z5081,Z1343,Z1343⟩,⟨(R u46 Z2148 46),Z5540,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u53 Z2821 53),Z6256,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z843 65),Z3885,Z7441,(R u65 Z843 65)⟩,⟨Z1535,Z5204,Z1535,Z1535⟩,⟨(R u46 Z2299 46),Z5745,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2955 57),Z6526,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R u128 Z3302 128),Z6826,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z4396,Z7743,(R u117 Z1069 117)⟩,⟨(R u4 Z1828 4),Z5339,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z5835,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z430 65),Z3547,Z7080,(R u65 Z430 65)⟩,⟨Z1212,Z4664,Z1212,Z1212⟩,⟨Z2022,(R Z5462 u91 91),Z2022,Z2022⟩,⟨(R u53 Z2725 53),Z6078,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z3757,Z7272,(R u46 (R u14 Z661 14) 46)⟩,⟨Z1409,Z5107,Z1409,Z1409⟩,⟨Z2215,Z5558,Z2215,Z2215⟩,⟨(R Z2881 u64 64),Z6312,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z897,Z4182,Z7474,Z897⟩,⟨(R u96 Z1588 96),(R Z5225 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u46 Z2360 46),(R Z5763 u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3012 57),Z6590,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3027 121),Z6622,(R u1 Z7 1)⟩,⟨Z908,(R Z4196 u91 91),Z7486,Z908⟩,⟨(R u96 Z1634 96),Z5232,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2402,(R Z5768 u106 106),Z2402,Z2402⟩⟩,⟨⟨(R u1 Z186 1),(R u128 (R u96 Z3308 96) 128),Z6839,(R u1 Z186 1)⟩,⟨Z1088,Z4416,Z7766,Z1088⟩,⟨(R u4 Z1837 4),Z5371,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,Z5840,Z2602,Z2602⟩⟩,⟨⟨Z464,Z3566,Z7086,Z464⟩,⟨(R u96 Z1222 96),Z4674,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2027,(R (R Z5467 u91 91) u106 106),Z2027,Z2027⟩,⟨(R u53 Z2732 53),Z6104,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z666 14),Z3776,Z7290,(R u14 Z666 14)⟩,⟨(R Z1420 u32 32),Z5113,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2221,Z5565,Z2221,Z2221⟩,⟨Z2891,Z6326,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3087,Z6731,(R u65 Z28 65)⟩,⟨Z950,Z4252,Z7578,Z950⟩,⟨(R u96 Z1653 96),Z5277,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u79 Z2437 79),(R Z5784 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨Z291,Z3359,Z6914,Z291⟩,⟨Z1118,(R Z4558 u106 106),Z1118,Z1118⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5389,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2647,Z5858,Z2647,Z2647⟩⟩,⟨⟨(R Z543 u91 91),Z3595,Z7115,(R Z543 u91 91)⟩,⟨Z1290,Z4704,Z1290,Z1290⟩,⟨Z2061,(R Z5484 u91 91),Z2061,Z2061⟩,⟨(R u117 Z2751 117),Z6138,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z741 79),Z3828,Z7365,(R u79 Z741 79)⟩,⟨Z1473,Z5163,Z1473,Z1473⟩,⟨Z2240,(R Z5708 u106 106),Z2240,Z2240⟩,⟨(R u57 Z2927 57),Z6410,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 (R u117 Z3136 117) 121),Z6759,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4326 u91 91),Z7641,(R u4 Z989 4)⟩,⟨(R u102 Z1744 102),Z5298,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2459,Z5802,Z2459,Z2459⟩⟩,⟨⟨(R u4 Z341 4),Z3427,Z7038,(R u4 Z341 4)⟩,⟨Z1146,(R Z4585 u106 106),Z1146,Z1146⟩,⟨(R (R u102 Z1974 102) u110 110),Z5407,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2672,Z5962,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z583 68),Z3651,Z7142,(R u68 Z583 68)⟩,⟨Z1329,Z4732,Z1329,Z1329⟩,⟨(R u121 Z2121 121),(R Z5504 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),Z6210,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z758,Z3873,Z7423,Z758⟩,⟨Z1509,Z5188,Z1509,Z1509⟩,⟨Z2275,Z5728,Z2275,Z2275⟩,⟨(R u121 Z2944 121),Z6482,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u128 Z3243 128),Z6794,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z4363 u91 91),Z7690,(R u53 Z1038 53)⟩,⟨Z1805,(R Z5323 u91 91),Z1805,Z1805⟩,⟨(R Z2502 u110 110),Z5822,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z387,Z3505,Z7065,Z387⟩,⟨Z1179,Z4634,Z1179,Z1179⟩,⟨Z2005,(R Z5427 u91 91),Z2005,Z2005⟩,⟨Z2703,Z6034,Z2703,Z2703⟩⟩,⟨⟨Z644,Z3726,Z7199,Z644⟩,⟨Z1352,(R Z5088 u91 91),Z1352,Z1352⟩,⟨Z2189,(R Z5545 u106 106),Z2189,Z2189⟩,⟨(R u117 Z2843 117),Z6274,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z859,Z4134,Z7451,Z859⟩,⟨(R Z1551 u78 78),(R (R Z5212 u91 91) u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2342 u110 110),Z5752,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z2977 121),Z6546,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3039 121),Z6646,(R u1 Z13 1)⟩,⟨Z915,(R Z4216 u106 106),Z7510,Z915⟩,⟨(R u96 Z1638 96),Z5261,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2407,(R Z5772 u106 106),Z2407,Z2407⟩⟩,⟨⟨(R u65 Z208 65),Z3317,Z6846,(R u65 Z208 65)⟩,⟨Z1099,Z4524,Z7785,Z1099⟩,⟨(R u68 Z1853 68),(R Z5375 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,Z5844,Z2608,Z2608⟩⟩,⟨⟨(R Z490 u106 106),Z3574,Z7093,(R Z490 u106 106)⟩,⟨Z1231,Z4682,Z1231,Z1231⟩,⟨Z2038,(R (R Z5471 u91 91) u106 106),Z2038,Z2038⟩,⟨(R u117 Z2738 117),Z6114,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z3786,Z7297,(R u46 (R u14 Z670 14) 46)⟩,⟨Z1435,(R Z5148 u106 106),Z1435,Z1435⟩,⟨Z2225,Z5569,Z2225,Z2225⟩,⟨(R u128 Z2900 128),Z6342,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3092,Z6735,(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4276 u106 106),Z7594,(R Z967 u91 91)⟩,⟨(R u65 Z1689 65),Z5283,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R Z5788 u106 106),Z2441,Z2441⟩⟩,⟨⟨(R Z306 u15 15),Z3384,Z6937,(R Z306 u15 15)⟩,⟨Z1123,(R Z4566 u106 106),Z1123,Z1123⟩,⟨(R u117 Z1913 117),Z5394,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2659,Z5862,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z554 4),Z3620,Z7123,(R u4 Z554 4)⟩,⟨Z1302,Z4708,Z1302,Z1302⟩,⟨(R u102 Z2068 102),(R Z5488 u91 91),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2755 53),Z6158,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z745 79),Z3835,Z7402,(R u79 Z745 79)⟩,⟨Z1487,Z5170,Z1487,Z1487⟩,⟨Z2245,(R Z5715 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2931 121),Z6426,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3158,Z6769,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4338 u91 91),Z7646,(R u68 Z1004 68)⟩,⟨Z1771,Z5305,Z1771,Z1771⟩,⟨(R u46 Z2467 46),Z5809,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z351 4),Z3470,Z7043,(R u4 Z351 4)⟩,⟨Z1158,Z4592,Z1158,Z1158⟩,⟨Z1978,Z5411,Z1978,Z1978⟩,⟨Z2680,Z5978,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z590 68),Z3691,Z7160,(R u68 Z590 68)⟩,⟨Z1335,Z5066,Z1335,Z1335⟩,⟨(R u121 Z2128 121),(R Z5508 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),Z6234,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z3877,Z7429,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u14 Z1519 14),Z5192,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2290 u106 106),Z5733,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2948 57),Z6498,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u128 Z3293 128),Z6808,(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z4367 u91 91),Z7699,(R u117 Z1056 117)⟩,⟨Z1815,(R Z5330 u106 106),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5827,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3531,Z7071,(R u65 Z415 65)⟩,⟨Z1186,Z4642,Z1186,Z1186⟩,⟨Z2011,(R (R Z5454 u91 91) u106 106),Z2011,Z2011⟩,⟨Z2714,Z6050,Z2714,Z2714⟩⟩,⟨⟨(R u14 Z654 14),Z3733,Z7228,(R u14 Z654 14)⟩,⟨Z1367,(R Z5095 u91 91),Z1367,Z1367⟩,⟨Z2196,(R Z5549 u106 106),Z2196,Z2196⟩,⟨(R u117 Z2847 117),Z6294,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z885,Z4160,Z7456,Z885⟩,⟨Z1568,(R Z5216 u91 91),Z1568,Z1568⟩,⟨Z2347,(R Z5756 u106 106),Z2347,Z2347⟩,⟨Z2999,Z6562,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3073 u64 64),Z6678,(R u1 Z18 1)⟩,⟨Z926,Z4238,Z7520,Z926⟩,⟨(R u96 Z1644 96),(R Z5268 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2415,(R Z5776 u106 106),Z2415,Z2415⟩⟩,⟨⟨(R u65 Z219 65),Z3337,Z6888,(R u65 Z219 65)⟩,⟨Z1105,Z4544,Z7820,Z1105⟩,⟨(R u68 Z1860 68),(R Z5379 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,Z5848,Z2613,Z2613⟩⟩,⟨⟨(R Z514 u15 15),Z3581,Z7098,(R Z514 u15 15)⟩,⟨(R u57 Z1248 57),Z4690,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2052 u38 38),(R Z5476 u91 91),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2742 117),Z6124,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z733 79),Z3794,Z7302,(R u79 Z733 79)⟩,⟨(R Z1444 u91 91),(R Z5153 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2232,Z5575,Z2232,Z2232⟩,⟨(R u128 Z2905 128),Z6362,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u128 Z3096 128),Z6739,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4290,Z7603,(R u4 Z973 4)⟩,⟨Z1706,Z5289,Z1706,Z1706⟩,⟨(R u79 Z2445 79),Z5793,(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨(R u79 Z321 79),Z3390,Z6943,(R u79 Z321 79)⟩,⟨Z1127,(R Z4576 u106 106),Z1127,Z1127⟩,⟨(R u102 Z1954 102),Z5399,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2663,Z5867,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z561 4),Z3637,Z7129,(R u4 Z561 4)⟩,⟨Z1312,Z4720,Z1312,Z1312⟩,⟨Z2081,(R Z5492 u91 91),Z2081,Z2081⟩,⟨(R u53 Z2762 53),Z6176,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z749 79),Z3858,Z7411,(R u79 Z749 79)⟩,⟨Z1497,Z5175,Z1497,Z1497⟩,⟨Z2256,Z5719,Z2256,Z2256⟩,⟨(R u121 Z2935 121),Z6449,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3209 u110 110),Z6782,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R Z4346 u91 91),Z7653,(R u68 Z1012 68)⟩,⟨Z1787,Z5310,Z1787,Z1787⟩,⟨Z2485,Z5813,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z365 68),Z3489,Z7053,(R u68 Z365 68)⟩,⟨Z1163,Z4614,Z1163,Z1163⟩,⟨Z1984,Z5415,Z1984,Z1984⟩,⟨Z2693,Z5994,Z2693,Z2693⟩⟩,⟨⟨(R u14 Z605 14),Z3697,Z7189,(R u14 Z605 14)⟩,⟨Z1339,(R Z5078 u106 106),Z1339,Z1339⟩,⟨(R u46 Z2141 46),Z5536,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u53 Z2818 53),Z6246,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z814 1),Z3882,Z7437,(R u1 Z814 1)⟩,⟨(R u96 Z1530 96),Z5200,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2294 u106 106),Z5737,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2952 57),Z6510,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u128 (R u96 Z3299 96) 128),Z6819,(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),Z4390,Z7734,(R u117 Z1064 117)⟩,⟨(R u4 Z1822 4),Z5336,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z5831,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z424 65),Z3540,Z7076,(R u65 Z424 65)⟩,⟨(R Z1207 u32 32),Z4656,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2016,(R Z5459 u91 91),Z2016,Z2016⟩,⟨Z2718,Z6066,Z2718,Z2718⟩⟩,⟨⟨(R u14 Z658 14),Z3739,Z7250,(R u14 Z658 14)⟩,⟨Z1398,Z5104,Z1398,Z1398⟩,⟨Z2210,Z5555,Z2210,Z2210⟩,⟨Z2875,Z6306,Z2875,Z2875⟩⟩,⟨⟨Z891,Z4174,Z7466,Z891⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5220 u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u46 Z2354 46),(R Z5760 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3003 57),Z6581,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3078 u64 64),Z6716,(R u65 Z24 65)⟩,⟨Z941,Z4248,Z7544,Z941⟩,⟨(R u96 Z1649 96),(R Z5273 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u79 Z2431 79),(R Z5780 u106 106),(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u102 Z264 102),Z3352,Z6895,(R u102 Z264 102)⟩,⟨Z1114,Z4551,Z7834,Z1114⟩,⟨Z1871,Z5383,Z1871,Z1871⟩,⟨Z2637,Z5852,Z2637,Z2637⟩⟩,⟨⟨(R Z519 u15 15),Z3589,Z7109,(R Z519 u15 15)⟩,⟨(R u121 Z1279 121),Z4696,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u102 Z2057 102),(R Z5480 u91 91),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2747 117),Z6131,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z737 79),Z3806,Z7334,(R u79 Z737 79)⟩,⟨Z1469,Z5157,Z1469,Z1469⟩,⟨Z2236,Z5583,Z2236,Z2236⟩,⟨(R u57 Z2918 57),Z6390,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 (R u53 Z3110 53) 57),Z6745,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4306,Z7633,(R u4 Z982 4)⟩,⟨(R Z1735 u38 38),Z5294,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2454,Z5798,Z2454,Z2454⟩⟩,⟨⟨Z334,Z3420,Z6992,Z334⟩,⟨Z1134,(R Z4581 u106 106),Z1134,Z1134⟩,⟨(R u102 Z1966 102),Z5403,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2668,Z5872,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z574 68),Z3644,Z7135,(R u68 Z574 68)⟩,⟨Z1322,Z4725,Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R Z5498 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2784 117),Z6194,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z754 79),Z3862,Z7415,(R u79 Z754 79)⟩,⟨Z1505,Z5181,Z1505,Z1505⟩,⟨Z2267,Z5724,Z2267,Z2267⟩,⟨(R u121 Z2940 121),Z6458,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3233 u64 64),Z6787,(R u4 Z156 4)⟩,⟨Z1018,(R Z4358 u91 91),Z7673,Z1018⟩,⟨Z1796,(R Z5318 u91 91),Z1796,Z1796⟩,⟨(R u128 Z2497 128),Z5817,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3498,Z7058,(R u68 Z372 68)⟩,⟨Z1175,Z4619,Z1175,Z1175⟩,⟨Z1998,(R (R Z5421 u91 91) u106 106),Z1998,Z1998⟩,⟨Z2697,Z6010,Z2697,Z2697⟩⟩,⟨⟨(R u79 Z638 79),Z3716,Z7193,(R u79 Z638 79)⟩,⟨Z1344,Z5084,Z1344,Z1344⟩,⟨(R u46 Z2149 46),Z5541,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u53 Z2822 53),Z6258,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z845 65),Z3886,Z7444,(R u65 Z845 65)⟩,⟨(R u96 Z1537 96),Z5205,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2310,Z5746,Z2310,Z2310⟩,⟨(R u57 Z2956 57),Z6534,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R u128 (R u96 Z3303 96) 128),Z6827,(R u68 Z173 68)⟩,⟨Z1070,Z4398,Z7751,Z1070⟩,⟨(R u4 Z1831 4),(R Z5363 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2598,Z5836,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z431 65),Z3548,Z7082,(R u65 Z431 65)⟩,⟨(R u96 Z1213 96),Z4666,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2023,(R Z5463 u91 91),Z2023,Z2023⟩,⟨(R u53 Z2726 53),Z6082,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z3758,Z7275,(R u46 (R u14 Z662 14) 46)⟩,⟨(R Z1415 u32 32),Z5108,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2216,Z5559,Z2216,Z2216⟩,⟨(R Z2883 u64 64),Z6314,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z899,Z4184,Z7476,Z899⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5227,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5764 u106 106),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 Z3013 57),Z6594,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3028 121),Z6630,(R u1 Z8 1)⟩,⟨Z911,Z4198,Z7501,Z911⟩,⟨(R u96 Z1635 96),Z5233,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2403,(R Z5769 u106 106),Z2403,Z2403⟩⟩,⟨⟨(R u65 Z202 65),(R u128 (R u96 Z3309 96) 128),Z6842,(R u65 Z202 65)⟩,⟨Z1090,Z4418,Z7773,Z1090⟩,⟨(R u4 Z1838 4),Z5372,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2604,Z5841,Z2604,Z2604⟩⟩,⟨⟨Z469,Z3568,Z7087,Z469⟩,⟨(R u96 Z1223 96),Z4676,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2028,(R (R Z5468 u91 91) u106 106),Z2028,Z2028⟩,⟨(R u53 Z2735 53),Z6106,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z3778,Z7294,(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 Z1431 96),Z5114,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2222,Z5566,Z2222,Z2222⟩,⟨(R u128 Z2893 128),Z6330,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3088,Z6732,(R u65 Z29 65)⟩,⟨Z956,(R Z4254 u91 91),Z7582,Z956⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨Z2438,(R Z5785 u106 106),Z2438,Z2438⟩⟩,⟨⟨(R Z302 u15 15),Z3373,Z6933,(R Z302 u15 15)⟩,⟨Z1119,(R Z4560 u106 106),Z1119,Z1119⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5391,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2648,Z5859,Z2648,Z2648⟩⟩,⟨⟨Z546,Z3596,Z7118,Z546⟩,⟨Z1291,Z4705,Z1291,Z1291⟩,⟨Z2062,(R Z5485 u91 91),Z2062,Z2062⟩,⟨(R u117 Z2752 117),Z6142,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z742 79),Z3829,Z7399,(R u79 Z742 79)⟩,⟨Z1479,Z5166,Z1479,Z1479⟩,⟨Z2241,(R Z5709 u106 106),Z2241,Z2241⟩,⟨(R u57 Z2928 57),Z6414,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 (R u117 Z3142 117) 121),Z6764,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4330 u91 91) u106 106),Z7643,(R u4 Z990 4)⟩,⟨(R u102 Z1750 102),Z5300,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2461,Z5804,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z345 4),Z3428,Z7039,(R u4 Z345 4)⟩,⟨Z1151,(R Z4586 u106 106),Z1151,Z1151⟩,⟨(R (R u102 Z1975 102) u110 110),Z5408,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2673,Z5966,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z586 68),Z3684,Z7152,(R u68 Z586 68)⟩,⟨Z1330,(R Z5058 u91 91),Z1330,Z1330⟩,⟨(R u121 Z2123 121),(R Z5505 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6214,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u14 Z773 14),Z3874,Z7424,(R u14 Z773 14)⟩,⟨(R u14 Z1510 14),Z5189,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2276,Z5729,Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6486,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u128 Z3245 128),Z6795,(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R Z4364 u91 91),Z7691,(R u53 Z1041 53)⟩,⟨Z1808,(R Z5324 u91 91),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5823,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3527,Z7068,(R u1 Z389 1)⟩,⟨Z1180,Z4636,Z1180,Z1180⟩,⟨Z2008,(R Z5428 u91 91),Z2008,Z2008⟩,⟨Z2706,Z6038,Z2706,Z2706⟩⟩,⟨⟨Z645,Z3727,Z7217,Z645⟩,⟨Z1358,(R (R Z5092 u91 91) u106 106),Z1358,Z1358⟩,⟨Z2191,(R Z5546 u106 106),Z2191,Z2191⟩,⟨(R u117 Z2844 117),Z6282,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z864,Z4136,Z7453,Z864⟩,⟨Z1553,(R Z5213 u91 91),Z1553,Z1553⟩,⟨(R Z2344 u110 110),(R Z5753 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z2979 121),Z6549,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3050 u91 91),Z6654,(R u1 Z14 1)⟩,⟨Z916,Z4226,Z7512,Z916⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5265,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2409,(R Z5773 u106 106),Z2409,Z2409⟩⟩,⟨⟨(R u65 Z212 65),Z3319,Z6853,(R u65 Z212 65)⟩,⟨Z1100,Z4528,Z7788,Z1100⟩,⟨(R u68 Z1854 68),(R Z5376 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2609,Z5845,Z2609,Z2609⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3575,Z7095,(R (R Z491 u78 78) u106 106)⟩,⟨Z1235,Z4686,Z1235,Z1235⟩,⟨Z2040,(R (R Z5472 u91 91) u106 106),Z2040,Z2040⟩,⟨(R u117 Z2739 117),Z6118,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z3787,Z7298,(R u46 (R u14 Z671 14) 46)⟩,⟨Z1436,(R Z5149 u106 106),Z1436,Z1436⟩,⟨Z2226,Z5570,Z2226,Z2226⟩,⟨(R u128 Z2902 128),Z6344,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3093,Z6736,(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z4278,Z7599,(R Z968 u91 91)⟩,⟨(R u65 Z1694 65),Z5285,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2442 79),Z5789,(R u79 Z2442 79),(R u79 Z2442 79)⟩⟩,⟨⟨(R Z307 u15 15),Z3385,Z6939,(R Z307 u15 15)⟩,⟨Z1124,(R Z4570 u106 106),Z1124,Z1124⟩,⟨(R u117 Z1914 117),Z5395,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2660,Z5864,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z555 4),Z3632,Z7125,(R u4 Z555 4)⟩,⟨Z1305,Z4714,Z1305,Z1305⟩,⟨(R u102 Z2070 102),(R Z5489 u91 91),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2757 53),Z6162,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z746 79),Z3837,Z7404,(R u79 Z746 79)⟩,⟨Z1490,Z5171,Z1490,Z1490⟩,⟨Z2248,(R Z5716 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2932 121),Z6430,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3180 u64 64),Z6774,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4340 u91 91),Z7647,(R u68 Z1006 68)⟩,⟨Z1773,Z5306,Z1773,Z1773⟩,⟨(R u46 Z2469 46),Z5810,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u4 Z352 4),Z3471,Z7044,(R u4 Z352 4)⟩,⟨Z1160,Z4608,Z1160,Z1160⟩,⟨Z1979,Z5412,Z1979,Z1979⟩,⟨Z2681,Z5982,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z592 68),Z3692,Z7161,(R u68 Z592 68)⟩,⟨Z1336,Z5071,Z1336,Z1336⟩,⟨(R u46 Z2137 46),(R Z5532 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u53 Z2809 53),Z6236,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z3879,Z7431,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u14 Z1520 14),(R Z5193 u91 91),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2291 u106 106),Z5734,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2949 57),Z6501,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u128 (R u96 Z3294 96) 128),Z6809,(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R Z4368 u91 91),Z7700,(R u117 Z1058 117)⟩,⟨Z1816,Z5331,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5828,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3534,Z7072,(R u65 Z418 65)⟩,⟨Z1189,Z4643,Z1189,Z1189⟩,⟨Z2012,(R Z5455 u91 91),Z2012,Z2012⟩,⟨Z2715,Z6054,Z2715,Z2715⟩⟩,⟨⟨(R u14 Z655 14),Z3735,Z7238,(R u14 Z655 14)⟩,⟨Z1394,(R Z5096 u91 91),Z1394,Z1394⟩,⟨Z2198,(R Z5550 u106 106),Z2198,Z2198⟩,⟨(R u117 Z2848 117),Z6296,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z887,Z4162,Z7458,Z887⟩,⟨Z1571,(R Z5217 u91 91),Z1571,Z1571⟩,⟨(R u46 Z2349 46),(R Z5757 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3000 57),Z6570,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3074 u64 64),Z6682,(R u65 Z20 65)⟩,⟨Z935,Z4240,Z7522,Z935⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5269 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2418,(R Z5777 u106 106),Z2418,Z2418⟩⟩,⟨⟨Z225,Z3339,Z6889,Z225⟩,⟨Z1108,Z4546,Z7824,Z1108⟩,⟨(R u68 Z1862 68),(R Z5380 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2623,Z5849,Z2623,Z2623⟩⟩,⟨⟨(R Z515 u15 15),Z3583,Z7100,(R Z515 u15 15)⟩,⟨(R u121 Z1268 121),Z4691,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u38 38),(R Z5477 u91 91),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2743 117),Z6128,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z734 79),Z3799,Z7304,(R u79 Z734 79)⟩,⟨Z1447,(R Z5154 u106 106),Z1447,Z1447⟩,⟨Z2233,Z5576,Z2233,Z2233⟩,⟨Z2908,Z6366,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 Z3097 128),Z6741,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4294,Z7618,(R u4 Z976 4)⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨(R u79 Z2446 79),Z5794,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u79 Z322 79),Z3412,Z6961,(R u79 Z322 79)⟩,⟨Z1128,(R Z4577 u106 106),Z1128,Z1128⟩,⟨(R u102 Z1957 102),Z5400,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2665,Z5868,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z563 4),Z3639,Z7131,(R u4 Z563 4)⟩,⟨Z1313,Z4721,Z1313,Z1313⟩,⟨Z2083,(R Z5493 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2780 117),Z6178,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z750 79),Z3859,Z7412,(R u79 Z750 79)⟩,⟨Z1498,Z5176,Z1498,Z1498⟩,⟨Z2258,Z5720,Z2258,Z2258⟩,⟨(R u121 Z2936 121),Z6450,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3211,Z6783,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z4350 u91 91),Z7657,(R u68 Z1013 68)⟩,⟨Z1788,Z5311,Z1788,Z1788⟩,⟨(R u128 Z2486 128),Z5814,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3491,Z7054,(R u68 Z366 68)⟩,⟨Z1167,Z4615,Z1167,Z1167⟩,⟨Z1986,Z5416,Z1986,Z1986⟩,⟨Z2694,Z5998,Z2694,Z2694⟩⟩,⟨⟨(R u14 Z609 14),Z3703,Z7190,(R u14 Z609 14)⟩,⟨Z1340,Z5079,Z1340,Z1340⟩,⟨Z2145,Z5538,Z2145,Z2145⟩,⟨(R u53 Z2819 53),Z6250,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z817 1),Z3883,Z7438,(R u1 Z817 1)⟩,⟨Z1531,Z5201,Z1531,Z1531⟩,⟨Z2295,Z5741,Z2295,Z2295⟩,⟨(R u57 Z2953 57),Z6513,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u128 (R u96 Z3300 96) 128),Z6820,(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),Z4392,Z7736,(R u117 Z1065 117)⟩,⟨(R u4 Z1825 4),Z5337,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z5833,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z427 65),Z3543,Z7077,(R u65 Z427 65)⟩,⟨(R Z1208 u32 32),Z4660,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2018,(R Z5460 u91 91),Z2018,Z2018⟩,⟨(R u53 Z2721 53),Z6070,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z3741,Z7259,(R u46 (R u14 Z659 14) 46)⟩,⟨Z1403,(R Z5105 u106 106),Z1403,Z1403⟩,⟨Z2212,Z5556,Z2212,Z2212⟩,⟨Z2878,Z6308,Z2878,Z2878⟩⟩,⟨⟨Z894,Z4175,Z7468,Z894⟩,⟨(R u96 Z1583 96),(R Z5221 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z5761 u106 106),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u57 Z3010 57),Z6582,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3084 128),Z6718,(R u65 Z25 65)⟩,⟨Z942,Z4249,Z7567,Z942⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5274 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2432,(R Z5781 u106 106),Z2432,Z2432⟩⟩,⟨⟨(R u102 Z270 102),Z3353,Z6898,(R u102 Z270 102)⟩,⟨Z1115,Z4552,Z7835,Z1115⟩,⟨(R u53 Z1885 53),Z5386,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2639,Z5854,Z2639,Z2639⟩⟩,⟨⟨Z523,Z3591,Z7111,Z523⟩,⟨(R u121 Z1280 121),Z4698,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u102 Z2058 102),(R Z5481 u91 91),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2748 117),Z6133,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z738 79),Z3823,Z7353,(R u79 Z738 79)⟩,⟨Z1470,Z5158,Z1470,Z1470⟩,⟨Z2237,Z5584,Z2237,Z2237⟩,⟨(R u57 Z2920 57),Z6394,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 (R u53 Z3116 53) 57),Z6746,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4309,Z7634,(R u4 Z984 4)⟩,⟨Z1736,Z5295,Z1736,Z1736⟩,⟨(R u46 Z2455 46),Z5799,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u4 Z335 4),Z3422,Z6998,(R u4 Z335 4)⟩,⟨Z1135,(R Z4582 u106 106),Z1135,Z1135⟩,⟨(R (R u102 Z1971 102) u110 110),Z5404,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2669,Z5903,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z577 68),Z3645,Z7138,(R u68 Z577 68)⟩,⟨Z1325,Z4726,Z1325,Z1325⟩,⟨(R u57 Z2100 57),(R Z5500 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6198,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u79 Z755 79),Z3864,Z7416,(R u79 Z755 79)⟩,⟨(R u14 Z1506 14),Z5182,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2268,Z5725,Z2268,Z2268⟩,⟨(R u121 Z2941 121),Z6462,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3234 u64 64),Z6788,(R u4 Z157 4)⟩,⟨Z1023,(R Z4360 u91 91),Z7675,Z1023⟩,⟨Z1797,(R Z5319 u91 91),Z1797,Z1797⟩,⟨Z2498,Z5819,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z373 68),Z3500,Z7061,(R u68 Z373 68)⟩,⟨Z1176,Z4620,Z1176,Z1176⟩,⟨Z2001,(R Z5423 u91 91),Z2001,Z2001⟩,⟨Z2699,Z6018,Z2699,Z2699⟩⟩,⟨⟨(R u79 Z639 79),Z3719,Z7195,(R u79 Z639 79)⟩,⟨Z1346,Z5085,Z1346,Z1346⟩,⟨Z2151,(R Z5542 u106 106),Z2151,Z2151⟩,⟨(R u117 Z2833 117),Z6262,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z849 65),Z4122,Z7447,(R u65 Z849 65)⟩,⟨(R u96 Z1539 96),Z5206,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2321,Z5748,Z2321,Z2321⟩,⟨(R u121 Z2973 121),Z6536,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R u128 (R u96 Z3305 96) 128),Z6831,(R u68 Z174 68)⟩,⟨Z1076,Z4406,Z7754,Z1076⟩,⟨(R u4 Z1833 4),Z5367,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2599,Z5837,Z2599,Z2599⟩⟩,⟨⟨Z436,Z3550,Z7083,Z436⟩,⟨(R u96 Z1216 96),Z4668,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2024,(R (R Z5464 u91 91) u106 106),Z2024,Z2024⟩,⟨(R u53 Z2728 53),Z6090,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z663 14),Z3760,Z7280,(R u14 Z663 14)⟩,⟨(R Z1417 u32 32),Z5109,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2217,Z5562,Z2217,Z2217⟩,⟨(R Z2884 u64 64),Z6316,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z901,Z4186,Z7477,Z901⟩,⟨(R u79 Z1593 79),Z5228,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5765 u106 106),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 Z3014 57),Z6602,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3036 121),Z6634,(R u1 Z10 1)⟩,⟨Z913,Z4210,Z7502,Z913⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5234,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2404,(R Z5770 u106 106),Z2404,Z2404⟩⟩,⟨⟨(R u65 Z206 65),(R u128 (R u96 Z3310 96) 128),Z6843,(R u65 Z206 65)⟩,⟨Z1093,(R Z4514 u106 106),Z7782,Z1093⟩,⟨(R u68 Z1848 68),(R Z5373 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2605,Z5842,Z2605,Z2605⟩⟩,⟨⟨(R Z487 u78 78),Z3570,Z7089,(R Z487 u78 78)⟩,⟨(R u96 Z1226 96),Z4678,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2029,(R (R Z5469 u91 91) u106 106),Z2029,Z2029⟩,⟨(R u53 Z2736 53),Z6110,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z3780,Z7295,(R u46 (R u14 Z668 14) 46)⟩,⟨(R u96 Z1432 96),Z5140,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2223,Z5567,Z2223,Z2223⟩,⟨(R u128 Z2894 128),Z6337,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3090 128),Z6733,(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4258,Z7586,(R Z964 u91 91)⟩,⟨(R u1 Z1663 1),Z5281,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,(R Z5786 u106 106),Z2439,Z2439⟩⟩,⟨⟨(R Z303 u15 15),Z3375,Z6934,(R Z303 u15 15)⟩,⟨Z1121,(R Z4562 u106 106),Z1121,Z1121⟩,⟨(R u117 Z1909 117),Z5392,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z5860,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z548 4),Z3606,Z7119,(R u4 Z548 4)⟩,⟨Z1299,Z4706,Z1299,Z1299⟩,⟨Z2064,(R Z5486 u91 91),Z2064,Z2064⟩,⟨Z2753,Z6146,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z743 79),Z3830,Z7400,(R u79 Z743 79)⟩,⟨Z1481,Z5168,Z1481,Z1481⟩,⟨Z2242,(R Z5710 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2929 57),Z6418,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 (R u117 Z3148 117) 121),Z6765,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4332 u91 91) u106 106),Z7644,(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),Z5301,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2463,Z5805,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z346 4),Z3430,Z7040,(R u4 Z346 4)⟩,⟨Z1155,(R Z4587 u106 106),Z1155,Z1155⟩,⟨(R (R u102 Z1976 102) u110 110),Z5409,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2674,Z5970,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z587 68),Z3689,Z7155,(R u68 Z587 68)⟩,⟨Z1331,Z5059,Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R Z5506 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z6222,Z2806,Z2806⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3875,Z7425,(R (R Z783 u15 15) u32 32)⟩,⟨(R u14 Z1517 14),Z5190,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2278,Z5730,Z2278,Z2278⟩,⟨Z2946,Z6493,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u128 Z3247 128),Z6797,(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R Z4365 u91 91),Z7694,(R u53 Z1043 53)⟩,⟨Z1813,(R Z5325 u91 91),Z1813,Z1813⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5825,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3528,Z7069,(R u1 Z398 1)⟩,⟨Z1181,Z4640,Z1181,Z1181⟩,⟨Z2009,(R Z5429 u91 91),Z2009,Z2009⟩,⟨Z2707,Z6042,Z2707,Z2707⟩⟩,⟨⟨(R Z650 u78 78),Z3729,Z7221,(R Z650 u78 78)⟩,⟨Z1363,(R Z5093 u91 91),Z1363,Z1363⟩,⟨Z2193,(R Z5547 u106 106),Z2193,Z2193⟩,⟨(R u117 Z2845 117),Z6286,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z879,(R Z4150 u106 106),Z7454,Z879⟩,⟨Z1564,(R Z5214 u91 91),Z1564,Z1564⟩,⟨(R Z2345 u110 110),(R Z5754 u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z2981 121),Z6550,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3052,Z6662,(R u1 Z15 1)⟩,⟨Z917,Z4230,Z7514,Z917⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5266,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2412,(R Z5774 u106 106),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z213 65),Z3327,Z6875,(R u65 Z213 65)⟩,⟨Z1101,Z4532,Z7794,Z1101⟩,⟨(R u68 Z1857 68),(R Z5377 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2610,Z5846,Z2610,Z2610⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3577,Z7096,(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1239 57),Z4688,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2047,(R Z5473 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2740 117),Z6120,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z3789,Z7300,(R u46 (R u14 Z672 14) 46)⟩,⟨(R u96 Z1438 96),(R Z5150 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2228,Z5571,Z2228,Z2228⟩,⟨(R u128 Z2903 128),Z6350,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3094,Z6737,(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z4282,Z7600,(R Z969 u91 91)⟩,⟨(R u65 Z1698 65),Z5287,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2443 79),Z5790,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u79 Z315 79),Z3386,Z6940,(R u79 Z315 79)⟩,⟨Z1125,(R Z4572 u106 106),Z1125,Z1125⟩,⟨(R u117 Z1917 117),Z5396,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2661,Z5865,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z557 4),Z3633,Z7126,(R u4 Z557 4)⟩,⟨Z1310,Z4716,Z1310,Z1310⟩,⟨(R u102 Z2071 102),(R Z5490 u91 91),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2758 53),Z6170,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z747 79),Z3841,Z7405,(R u79 Z747 79)⟩,⟨Z1495,Z5172,Z1495,Z1495⟩,⟨Z2252,Z5717,Z2252,Z2252⟩,⟨(R u121 Z2933 121),Z6438,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 Z3197 128),Z6776,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4342 u91 91),Z7649,(R u68 Z1008 68)⟩,⟨Z1777,Z5308,Z1777,Z1777⟩,⟨Z2472,Z5811,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z353 4),Z3472,Z7047,(R u4 Z353 4)⟩,⟨Z1161,Z4612,Z1161,Z1161⟩,⟨Z1981,Z5413,Z1981,Z1981⟩,⟨Z2689,Z5986,Z2689,Z2689⟩⟩,⟨⟨Z595,Z3694,Z7164,Z595⟩,⟨Z1337,Z5072,Z1337,Z1337⟩,⟨Z2138,Z5534,Z2138,Z2138⟩,⟨(R u53 Z2810 53),Z6238,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u96 Z804 96),Z3880,Z7434,(R u96 Z804 96)⟩,⟨(R u96 Z1527 96),Z5194,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2292 u106 106),Z5735,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2950 57),Z6502,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R u128 Z3295 128),Z6813,(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R Z4382 u106 106),Z7715,(R u117 Z1059 117)⟩,⟨Z1817,Z5332,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5829,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3538,Z7073,(R u65 Z421 65)⟩,⟨Z1192,Z4644,Z1192,Z1192⟩,⟨Z2013,(R Z5456 u91 91),Z2013,Z2013⟩,⟨Z2716,Z6058,Z2716,Z2716⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z3737,Z7242,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1396,(R Z5100 u91 91),Z1396,Z1396⟩,⟨Z2200,Z5551,Z2200,Z2200⟩,⟨Z2857,Z6298,Z2857,Z2857⟩⟩,⟨⟨Z888,Z4166,Z7459,Z888⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5218 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u46 Z2351 46),(R Z5758 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3001 57),Z6574,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3075 u64 64),Z6702,(R u65 Z21 65)⟩,⟨Z938,Z4242,Z7525,Z938⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5270 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2423 u15 15),(R Z5778 u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨Z228,Z3341,Z6892,Z228⟩,⟨Z1110,Z4548,Z7825,Z1110⟩,⟨(R u68 Z1863 68),(R Z5381 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2634,Z5850,Z2634,Z2634⟩⟩,⟨⟨Z517,Z3585,Z7101,Z517⟩,⟨(R u121 Z1270 121),Z4692,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u38 38),(R Z5478 u91 91),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u117 Z2744 117),Z6129,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z735 79),Z3801,Z7305,(R u79 Z735 79)⟩,⟨Z1450,(R Z5155 u106 106),Z1450,Z1450⟩,⟨Z2234,Z5579,Z2234,Z2234⟩,⟨(R u57 Z2914 57),Z6370,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3098,Z6742,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4298,Z7620,(R u4 Z978 4)⟩,⟨Z1726,Z5291,Z1726,Z1726⟩,⟨(R u79 Z2447 79),Z5795,(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨(R u79 Z327 79),Z3413,Z6972,(R u79 Z327 79)⟩,⟨Z1129,(R Z4578 u106 106),Z1129,Z1129⟩,⟨(R u102 Z1962 102),Z5401,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2666,Z5869,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z564 4),Z3641,Z7132,(R u4 Z564 4)⟩,⟨Z1316,Z4722,Z1316,Z1316⟩,⟨(R u57 Z2086 57),(R Z5494 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6182,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u79 Z752 79),Z3860,Z7413,(R u79 Z752 79)⟩,⟨Z1499,Z5177,Z1499,Z1499⟩,⟨Z2264,Z5722,Z2264,Z2264⟩,⟨(R u121 Z2937 121),Z6454,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3230,Z6784,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z4352 u91 91),Z7662,(R u68 Z1015 68)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨Z2487,Z5815,Z2487,Z2487⟩⟩,⟨⟨(R u68 Z367 68),Z3493,Z7056,(R u68 Z367 68)⟩,⟨Z1172,Z4616,Z1172,Z1172⟩,⟨Z1990,Z5417,Z1990,Z1990⟩,⟨Z2695,Z6002,Z2695,Z2695⟩⟩,⟨⟨Z619,Z3708,Z7191,Z619⟩,⟨Z1342,Z5080,Z1342,Z1342⟩,⟨(R u46 Z2147 46),Z5539,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2820 53),Z6254,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z840 65),Z3884,Z7439,(R u65 Z840 65)⟩,⟨Z1533,Z5202,Z1533,Z1533⟩,⟨(R u46 Z2297 46),Z5744,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u57 Z2954 57),Z6522,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u128 Z3301 128),Z6823,(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z4394,Z7738,(R u117 Z1067 117)⟩,⟨(R u4 Z1827 4),Z5338,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z5834,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z428 65),Z3545,Z7079,(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),Z4662,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2021,(R Z5461 u91 91),Z2021,Z2021⟩,⟨(R u53 Z2724 53),Z6074,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z660 14),Z3756,Z7263,(R u14 Z660 14)⟩,⟨Z1404,Z5106,Z1404,Z1404⟩,⟨Z2213,Z5557,Z2213,Z2213⟩,⟨(R Z2880 u64 64),Z6310,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z895,Z4178,Z7471,Z895⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5224,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z5762 u106 106),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 Z3011 57),Z6589,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3085 128),Z6719,(R u65 Z26 65)⟩,⟨Z944,Z4250,Z7568,Z944⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5275 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u79 Z2434 79),(R Z5782 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R Z275 u78 78),Z3355,Z6902,(R Z275 u78 78)⟩,⟨Z1116,(R Z4554 u106 106),Z7846,Z1116⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5387,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2645,Z5855,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z526 79),Z3593,Z7112,(R u79 Z526 79)⟩,⟨(R Z1282 u91 91),Z4700,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u102 Z2059 102),(R Z5482 u91 91),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2749 117),Z6134,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z739 79),Z3826,Z7356,(R u79 Z739 79)⟩,⟨Z1471,Z5161,Z1471,Z1471⟩,⟨Z2238,Z5585,Z2238,Z2238⟩,⟨(R u57 Z2922 57),Z6402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 (R u53 Z3122 53) 57),Z6749,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z4310,Z7635,(R u4 Z986 4)⟩,⟨(R Z1738 u38 38),Z5296,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u46 Z2456 46),Z5800,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u4 Z339 4),Z3424,Z7022,(R u4 Z339 4)⟩,⟨Z1137,(R Z4583 u106 106),Z1137,Z1137⟩,⟨(R (R u102 Z1972 102) u110 110),Z5405,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2670,Z5954,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z580 68),Z3647,Z7139,(R u68 Z580 68)⟩,⟨Z1326,Z4727,Z1326,Z1326⟩,⟨(R u57 Z2102 57),(R Z5501 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2786 117),Z6202,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z756 79),Z3866,Z7417,(R u79 Z756 79)⟩,⟨Z1507,Z5185,Z1507,Z1507⟩,⟨Z2273,Z5726,Z2273,Z2273⟩,⟨(R u121 Z2942 121),Z6466,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3235 u64 64),Z6790,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z4361 u91 91),Z7679,(R u53 Z1027 53)⟩,⟨Z1802,(R Z5320 u91 91),Z1802,Z1802⟩,⟨(R u128 Z2499 128),Z5820,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z378 68),Z3501,Z7062,(R u68 Z378 68)⟩,⟨Z1177,Z4622,Z1177,Z1177⟩,⟨Z2002,(R Z5424 u91 91),Z2002,Z2002⟩,⟨Z2700,Z6022,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z640 79),Z3721,Z7196,(R u79 Z640 79)⟩,⟨Z1347,Z5086,Z1347,Z1347⟩,⟨(R u46 Z2154 46),(R Z5543 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2835 117),Z6266,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z851 65),Z4126,Z7448,(R u65 Z851 65)⟩,⟨(R u96 Z1541 96),Z5207,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2334,Z5750,Z2334,Z2334⟩,⟨(R u121 Z2974 121),Z6538,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z175,(R u128 (R u96 Z3306 96) 128),Z6834,Z175⟩,⟨Z1077,Z4410,Z7756,Z1077⟩,⟨(R u4 Z1834 4),Z5369,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,Z5838,Z2600,Z2600⟩⟩,⟨⟨Z440,Z3563,Z7084,Z440⟩,⟨(R u96 Z1217 96),Z4670,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2025,(R (R Z5465 u91 91) u106 106),Z2025,Z2025⟩,⟨(R u53 Z2729 53),Z6094,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z664 14),Z3762,Z7281,(R u14 Z664 14)⟩,⟨Z1418,Z5111,Z1418,Z1418⟩,⟨Z2219,Z5563,Z2219,Z2219⟩,⟨(R Z2885 u64 64),Z6318,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z903,Z4190,Z7480,Z903⟩,⟨Z1594,Z5229,Z1594,Z1594⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z5766 u106 106),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u57 Z3015 57),Z6610,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40611 ok40611)

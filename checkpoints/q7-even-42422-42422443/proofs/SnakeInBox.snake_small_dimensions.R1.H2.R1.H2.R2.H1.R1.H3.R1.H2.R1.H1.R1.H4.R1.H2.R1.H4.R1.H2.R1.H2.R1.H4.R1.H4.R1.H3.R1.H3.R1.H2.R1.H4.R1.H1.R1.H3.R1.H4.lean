import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s40660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 999902477677985824) (lf 90117)) (node (lf 8486285992611741450374) (lf 112159112200268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1035923579860729902) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738600452128) (lf 96763667415072) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1384601) (lf 3309887) (lf 140749300023344) (lf 1384601)) (node (lf 1433647) (lf 1135024762768031830) (lf 1433647) (lf 1433647)) (node (lf 14966939791) (lf 7896125300132025040954) (lf 14966939791) (lf 14966939791)) (node (lf 811083) (lf 7969633027961332547596) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 3375473) (lf 8191291225207982391364) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1144052852273938439) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65427317923927) (lf 9371927886321861476428) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303419314353) (lf 8117315068041846112270) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094669) (lf 95666437783598) (lf 10403094669) (lf 10403094669)) (node (lf 1548475) (lf 9298194935630231552044) (lf 1548475) (lf 1548475)) (node (lf 9224362949183415074970) (lf 9372081014206750490710) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007707) (lf 990874387567869974) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335431) (lf 3244315) (lf 999917870841004064) (lf 1335431)) (node (lf 11879653541) (lf 112159112495180) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 9297996781644673400884) (lf 14564335817) (lf 14564335817)) (node (lf 843875) (lf 792723701014855716) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 8117414170323392626744) (lf 7453250302387237781643)) (node (lf 792729753094504590) (lf 1135026961925505114) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62128917192777) (lf 8043744288718243676218) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194637) (lf 990868890009731084) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777027746147745798) (lf 3449251) (lf 1153049061244076102) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 8043591158634331406380) (lf 12013854871) (lf 12013854871)) (node (lf 135804116066455) (lf 981902372551442516) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007667) (lf 8117504219226196017166) (lf 1007667) (lf 1007667))) (node (node (lf 14966546583) (lf 1144009971924451374) (lf 14966546583) (lf 14966546583)) (node (lf 174826577149998) (lf 9297969756748374245422) (lf 174826577149998) (lf 174826577149998)) (node (lf 139103322218715) (lf 8855473106447699329120) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 8117540252421261557782) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1351813) (lf 3309863) (lf 140748494716964) (lf 1351813)) (node (lf 11745452171) (lf 119852807913479) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 98964100251700) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563297027211302) (lf 936852083230507068) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1215997189231337478) (lf 3490135) (lf 1153029269363392572) (lf 1215997189231337478)) (node (lf 11879702673) (lf 1144037459110920197) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353741) (lf 9298167921729048674362) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211047) (lf 8117414146134136815628) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893717) (lf 3473791) (lf 1153049062720471132) (lf 5972893717)) (node (lf 12416622745) (lf 918828887621337132) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865737) (lf 1135030259721961556) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007157) (lf 990873288056242196) (lf 2007157) (lf 2007157))) (node (node (lf 3422871587) (lf 1135006070465789957) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 8486421103894734667822) (lf 14161584323) (lf 14161584323)) (node (lf 1576329145255452762) (lf 1135039055815180400) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 1153061709118554334) (lf 140747823628314) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 598033) (lf 3178809) (lf 1153024869840420902) (lf 598033)) (node (lf 97318390292621) (lf 139646433132549) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 8486511179185817124916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145191) (lf 1130522267685158992) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436088337) (lf 3342687) (lf 140750642249790) (lf 5436088337)) (node (lf 12148170899) (lf 131950321795184) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 1080976068271833164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 1153042460281896972) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834265106) (lf 1080958477495304236) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124557991190806554) (lf 8265105209906579554348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 9298140915524447191126) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798679) (lf 8117414150532183326740) (lf 7986798679) (lf 7986798679))) (node (node (lf 12148088997) (lf 1008908580172857402) (lf 12148088997) (lf 12148088997)) (node (lf 12027664485213765386246) (lf 8855401021365870575662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114587351) (lf 972858890016981012) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 936845484885409824) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 118753161887776) (lf 155659)) (node (lf 3825541159) (lf 963882479503720524) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 9298239972726016966702) (lf 5973286981) (lf 5973286981)) (node (lf 123710025179345) (lf 138001326243872) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1006739467) (lf 3195205) (lf 7969930285327948841008) (lf 1006739467)) (node (lf 34637904994319) (lf 1144031961552699399) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159878) (lf 8855355991966666555450) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958125) (lf 6493920523659648335884) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 3482023) (lf 8191327254005001420868) (lf 14161240211)) (node (lf 99517816152213) (lf 7527055302971760164908) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 9298167931624653324364) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 8117360104038119899150) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832328845) (lf 963865986829303854) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 9372026947921477763116) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817037) (lf 9298167939321234718810) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056411) (lf 7969786155846221561878) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3244321) (lf 1044956066809085984) (lf 1597579)) (node (lf 15637815465) (lf 1135019265209892940) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 8043699249423435006004) (lf 6107537483) (lf 6107537483)) (node (lf 16443580581) (lf 846773493613166640) (lf 16443580581) (lf 16443580581))) (node (node (lf 9887797105876965343236) (lf 3211601) (lf 8117450199120411656248) (lf 9887797105876965343236)) (node (lf 1071952929991475342) (lf 1144034161180262490) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078722576) (lf 963872582892437562) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7315497005) (lf 7969732107153134878732) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429659287) (lf 3219847) (lf 1153040265822011472) (lf 14429659287)) (node (lf 135252279705750) (lf 9297969755648862617644) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076770979996205891734) (lf 117655797940308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 8191327224318187470862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122056126677134) (lf 918833285130780679) (lf 122056126677134) (lf 122056126677134)) (node (lf 17248526513) (lf 7896044228741662457902) (lf 17248526513) (lf 17248526513)) (node (lf 16980353243) (lf 1080987063925211232) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 1153042460952985622) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 188423) (lf 3457325) (lf 8191237164420267802660) (lf 188423)) (node (lf 1417261) (lf 123154362794068) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 8265105214304626065460) (lf 51132727140365) (lf 51132727140365)) (node (lf 1108016365787996326) (lf 999902478013808700) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1171595) (lf 3277145) (lf 8117504244514963456060) (lf 1171595)) (node (lf 11879686289) (lf 1080990361923141637) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 9298194943326812946490) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 7969876222341210996748) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 138547391594503) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 8855355984270085161004) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 1135033558256894036) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389566549) (lf 7674584206371291693076) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013887651) (lf 1144013270325116980) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 9371864819434403758126) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 138001326563388) (lf 15101321435) (lf 15101321435)) (node (lf 17249067249) (lf 8191327230915257237530) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1106053) (lf 3309881) (lf 7969930279830390702118) (lf 1106053)) (node (lf 97318390243469) (lf 981902375437156438) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 9371954894725486215220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 990910671921840216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940559) (lf 3490145) (lf 1044949469739221054) (lf 14026940559)) (node (lf 12550824099) (lf 1144046255204073477) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 8043744298613848326220) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225344864161882050265136) (lf 1153002877996924942) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1532059) (lf 1135001672419213317) (lf 1532059) (lf 1532059)) (node (lf 1126003273486385306) (lf 9298122878036193493036) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825608357357961290) (lf 1008923972329013334) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 8191237155624174780436) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628003282983) (lf 1035930177937129530) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504384708614) (lf 8265123225404600696878) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332690051161) (lf 82470016368662) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 140749299908640) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 140750642249760) (lf 548883)) (node (lf 7046766629) (lf 1008918473160097799) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 7527109350565335220276) (lf 7047159881) (lf 7047159881)) (node (lf 141302345474265) (lf 118753900298272) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9597722763) (lf 3162439) (lf 8117540266714912718896) (lf 9597722763)) (node (lf 61026049777679) (lf 1008926169741606919) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065127054) (lf 963872580610719802) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056431) (lf 7969660049559096819724) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 3424627) (lf 1153042464039993412) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 8486285994806401679404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 9298194953222417596492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445818463007429755056) (lf 8117414147233648443406) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832607381) (lf 1035923578652311557) (lf 14832607381) (lf 14832607381)) (node (lf 1548461) (lf 6862999539014284247086) (lf 1548461) (lf 1548461)) (node (lf 68725718605901) (lf 9298194960918998990938) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 1153022669743390742) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1153012775078117412) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144026464464650316) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 918833288083767348) (lf 13758980235) (lf 13758980235)) (node (lf 134156258181284) (lf 990888681689284656) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 13758472331) (lf 3375445) (lf 8117540271112959230008) (lf 13758472331)) (node (lf 62125695688721) (lf 1080987064931844192) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432081) (lf 8486484160886587736122) (lf 14027432081) (lf 14027432081)) (node (lf 16175177901) (lf 1153012773467504652) (lf 16175177901) (lf 16175177901))) (node (node (lf 1761431) (lf 3441021) (lf 1153043564356943952) (lf 1761431)) (node (lf 66524279119913) (lf 7896044227642150830124) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348821) (lf 1035947767908483156) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 1153043559927758862) (lf 2007219) (lf 2007219))) (node (node (lf 122056126677134) (lf 981883683739484212) (lf 122056126677134) (lf 122056126677134)) (node (lf 17181409464) (lf 8855274920576303972398) (lf 17181409464) (lf 17181409464)) (node (lf 16980353229) (lf 1144037459111116896) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 140747823382554) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1237127) (lf 3408175) (lf 8191291207615796346916) (lf 1237127)) (node (lf 26941055082509) (lf 131950455947348) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 9298122882434240004148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 140754334220348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3440987) (lf 8191327249606954909756) (lf 1140973581)) (node (lf 16174686353) (lf 126452763656294) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 9372026955618059157562) (lf 6107603027) (lf 6107603027)) (node (lf 1974511) (lf 7969930265536739541004) (lf 1974511) (lf 1974511))) (node (node (lf 14563877013) (lf 837764097616855084) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487963) (lf 963864884029325356) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709622509721) (lf 1144046255204073556) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549813) (lf 1153011674492731412) (lf 16980549813) (lf 16980549813))) (node (node (lf 29140078370853) (lf 918836587625283642) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868501719538221060) (lf 1035923578652622894) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1843423) (lf 972854491970469900) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 1153049058291286042) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1646727) (lf 3440955) (lf 1153042462026727462) (lf 1646727)) (node (lf 130303739076749) (lf 1035945568885194757) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989003) (lf 9371981916323250487348) (lf 14966989003) (lf 14966989003)) (node (lf 909421) (lf 1130531064315183192) (lf 909421) (lf 909421))) (node (node (lf 936845489248256140) (lf 3424615) (lf 1044953867785797694) (lf 936845489248256140)) (node (lf 31339638579221) (lf 138547391594616) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 963882478497087564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 792711602964267022) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627467) (lf 810743599364210734) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 8855419034664868462636) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 1035945570093285462) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164312) (lf 8191327227616722354196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10847144907794593103878) (lf 1135009369000722437) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 9298140893534214635566) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690018337) (lf 846761398985261082) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 972878680487821344) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 999913472794427424) (lf 1335429)) (node (lf 11342766245) (lf 1080976069681348684) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 8264979113515059462196) (lf 15638012103) (lf 15638012103)) (node (lf 1153045214564942040) (lf 138003608223776) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10403045515) (lf 3342663) (lf 1153042462697816112) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 1080983766262743130) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843418185) (lf 1080966172667183162) (lf 62127843418185) (lf 62127843418185)) (node (lf 1663147) (lf 1153006176397639692) (lf 1663147) (lf 1663147))) (node (node (lf 12147957909) (lf 3252619) (lf 8560262136579375169606) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 9371729710346070769708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 9372026965513663807564) (lf 135804653084887) (lf 135804653084887)) (node (lf 958515) (lf 140747018321934) (lf 958515) (lf 958515))) (node (node (lf 120958896783508) (lf 95666572296238) (lf 120958896783508) (lf 120958896783508)) (node (lf 139100905971885) (lf 8264952088618760306734) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718556749) (lf 9372026973210245202010) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852565098911132447113276) (lf 1153029266813255702) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 303109) (lf 3162407) (lf 1153022670682914852) (lf 303109)) (node (lf 12550774955) (lf 117656670355540) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 981883680853753908) (lf 14698504387) (lf 14698504387)) (node (lf 1892455) (lf 1130525564609478712) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 936852081955291196) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 1135030259721961477) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101206673) (lf 9371927876426256826426) (lf 15101206673) (lf 15101206673)) (node (lf 16980484301) (lf 1153018271025725452) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410071) (lf 3359103) (lf 1153042465382170712) (lf 3825410071)) (node (lf 1405189058262794264) (lf 8855274919476792344620) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426882073) (lf 1144034160575987796) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056403) (lf 7969669061156398088212) (lf 2056403) (lf 2056403))) (node (node (lf 158336117121040) (lf 1080962875541815348) (lf 158336117121040) (lf 158336117121040)) (node (lf 1597507) (lf 918829987132964910) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 9372026979807314968678) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358887647) (lf 7969840201240773361690) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 204807) (lf 3309873) (lf 8191345250811324891172) (lf 204807)) (node (lf 90673421184014633310388236) (lf 138546787287045) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301381) (lf 8855419039062914973748) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642313) (lf 17180680254) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 3244381) (lf 8560280145480326545468) (lf 2214731789)) (node (lf 3959840787) (lf 1135033558995271782) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 963882476215369804) (lf 14430134467) (lf 14430134467)) (node (lf 16040911023) (lf 8117540246923703418892) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738707987) (lf 981879285692973100) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 94566053740588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311374549144) (lf 8265123247394833252438) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147495) (lf 7969822183543728963604) (lf 8121147495) (lf 8121147495))) (node (node (lf 99517413499043) (lf 963872583899070522) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 1144009971320127534) (lf 13758931139) (lf 13758931139)) (node (lf 14967070935) (lf 137998641659924) (lf 14967070935) (lf 14967070935)) (node (lf 3195139) (lf 972868784883023904) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646725) (lf 3195197) (lf 8117414165925346115632) (lf 1646725)) (node (lf 8707655931444491223180) (lf 117655797940229) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988943) (lf 1135006070466347060) (lf 14966988943) (lf 14966988943)) (node (lf 909411) (lf 140754334482524) (lf 909411) (lf 909411))) (node (node (lf 3422724115) (lf 3391851) (lf 140753058463806) (lf 3422724115)) (node (lf 33538930286613) (lf 139646433427463) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 8486484170782192386124) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 140747018076174) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14698111123) (lf 837765192095219719) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064114732) (lf 1008900882584829996) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 122610245066907) (lf 9298239994716249522262) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543862660726840) (lf 1153049057888632852) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11745419427) (lf 1144016568860000314) (lf 11745419427) (lf 11745419427)) (node (lf 15503909063) (lf 1008901982096457774) (lf 15503909063) (lf 15503909063)) (node (lf 53332555735073) (lf 990876587061379098) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 103358254252064) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 1044938474622779424) (lf 155653)) (node (lf 1384489) (lf 112155823800327) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 9298194936729743179822) (lf 5973286983) (lf 5973286983)) (node (lf 123710025212121) (lf 138000520839200) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1646745) (lf 3350935) (lf 1153029268558086192) (lf 1646745)) (node (lf 26941189349415) (lf 1135024762163740679) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966907023) (lf 8043699252721969889338) (lf 14966907023) (lf 14966907023)) (node (lf 811051) (lf 1152999579327774732) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 3408241) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1144052852877934716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775720983) (lf 8486511192379956658252) (lf 52232775720983) (lf 52232775720983)) (node (lf 132506789224625) (lf 1153012773601722382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684845205) (lf 963865983540641797) (lf 12684845205) (lf 12684845205)) (node (lf 16980091067) (lf 9371981911925203976236) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 8486511200076538052698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007675) (lf 140747554947094) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597575) (lf 3277083) (lf 1044953867785797664) (lf 1597575)) (node (lf 12416524453) (lf 112158239719431) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 9371783757939645825076) (lf 15638077641) (lf 15638077641)) (node (lf 811075) (lf 846766896543399972) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3490125) (lf 1153024871048380472) (lf 1155085)) (node (lf 1071953480082866342) (lf 1144034160575987717) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192721) (lf 8265105217603160948794) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194605) (lf 140746883858444) (lf 7584194605) (lf 7584194605))) (node (node (lf 1252047977019793414) (lf 3473785) (lf 8117540284307098763344) (lf 1252047977019793414)) (node (lf 16577257623) (lf 8264952087519248678956) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571270) (lf 1008923970718318676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 8560226076996030562318) (lf 811091) (lf 811091))) (node (node (lf 14966546575) (lf 837768495663366196) (lf 14966546575) (lf 14966546575)) (node (lf 174830805049390) (lf 9371756733043346669614) (lf 174830805049390) (lf 174830805049390)) (node (lf 15101305051) (lf 1035951067651424352) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131196) (lf 8191327228716233981974) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1613957) (lf 3326247) (lf 7674728330355460833316) (lf 1613957)) (node (lf 12550758563) (lf 119855827861588) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 1135006070466052148) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407277777063) (lf 1130517868296405052) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11745239183) (lf 3178841) (lf 8117459208518689669180) (lf 11745239183)) (node (lf 16174686383) (lf 1144037459580928096) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556881) (lf 9371954898024021098554) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523751535) (lf 8191201122429109239820) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 3506559) (lf 1153049062854688862) (lf 3825475609)) (node (lf 1515689) (lf 7896125292435443646508) (lf 1515689) (lf 1515689)) (node (lf 66526426865689) (lf 1144037459110920276) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389599349) (lf 140747420729364) (lf 8389599349) (lf 8389599349))) (node (node (lf 11208532131) (lf 1135006071070359604) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8855355985369596788782) (lf 14161600707) (lf 14161600707)) (node (lf 1576329145255452758) (lf 1144046255204139120) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1148555360443678942) (lf 7969885237237047148570) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 335897) (lf 3211577) (lf 990883183661137958) (lf 335897)) (node (lf 95119232770189) (lf 139646903238740) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 8855446060660679245876) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 1130524466708447312) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219409) (lf 3375457) (lf 140750776483902) (lf 5436219409)) (node (lf 1532083) (lf 131950456012912) (lf 1532083) (lf 1532083)) (node (lf 48933972369429) (lf 112158239785036) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129454063665) (lf 1153043559793541132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270064576834265098) (lf 94566053412869) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 102816351084699) (lf 8486466138791496826924) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905995) (lf 9371927891819419615318) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114783975) (lf 1153024868632461332) (lf 17114783975) (lf 17114783975))) (node (node (lf 12148121765) (lf 1035930175722176517) (lf 12148121765) (lf 12148121765)) (node (lf 12027736542807803314182) (lf 963865985822670894) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1827031) (lf 1130525562193559572) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 972874282441244704) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 120952453578784) (lf 286731)) (node (lf 7046766631) (lf 981896877879017548) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1135002771931463726) (lf 7047028805) (lf 7047028805)) (node (lf 141302345490649) (lf 6644285472) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1812045835) (lf 3227973) (lf 8117504237917893689392) (lf 1812045835)) (node (lf 61027123601455) (lf 1144031962157006934) (lf 61027123601455) (lf 61027123601455)) (node (lf 999913480043151502) (lf 918836586618650682) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056429) (lf 6789068428839538032652) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 3506545) (lf 8560262135479863541828) (lf 1220629)) (node (lf 101716973625493) (lf 7895990184446622285868) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 9371954907919625748556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 1153018271159943182) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832607387) (lf 981880385204600878) (lf 14832607387) (lf 14832607387)) (node (lf 12685058221) (lf 1135001672419835948) (lf 12685058221) (lf 12685058221)) (node (lf 68725987057755) (lf 9371954915616207143002) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056379) (lf 1153018271696814102) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3277089) (lf 140752253059104) (lf 1335443)) (node (lf 15637881001) (lf 1135019264605519879) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 8265060178308352278580) (lf 1679563) (lf 1679563)) (node (lf 15637979301) (lf 96763667529776) (lf 15637979301) (lf 15637979301))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 7969930289725995352120) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1035951066443415557) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 9298122885732774887482) (lf 14027432137) (lf 14027432137)) (node (lf 1974509) (lf 8117306059743079727116) (lf 1974509) (lf 1974509))) (node (node (lf 1237139) (lf 3375485) (lf 8191345275000580702288) (lf 1237139)) (node (lf 135252279607446) (lf 9371756731943835041836) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798002144061472918) (lf 1135024762163740756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 1153040261392826382) (lf 2023669) (lf 2023669))) (node (node (lf 14899429526) (lf 98964972666932) (lf 14899429526) (lf 14899429526)) (node (lf 17248493745) (lf 8043618181331607306286) (lf 17248493745) (lf 17248493745)) (node (lf 139103322218701) (lf 9298240000213807661152) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089087) (lf 1153043560464629782) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3506477) (lf 1153029267752779812) (lf 319495)) (node (lf 26941055131661) (lf 126450682986501) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 8486466143189543338036) (lf 51132458639373) (lf 51132458639373)) (node (lf 1108013067185733798) (lf 1130525564877914172) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 11745222795) (lf 3342681) (lf 8191291220809935880252) (lf 11745222795)) (node (lf 16174686381) (lf 1080990363332509798) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 9371981919621785370682) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523735087) (lf 8191237151226128269324) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393367) (lf 783720902088310828) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 918828890037256236) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 1144040757645852756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566517) (lf 7969732111551181389844) (lf 8389566517) (lf 8389566517))) (node (node (lf 801734203301724323) (lf 1144013269854748679) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 46734412161093) (lf 963865983540953134) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 137998104789004) (lf 15101321431) (lf 15101321431)) (node (lf 17249067233) (lf 1153040262198132762) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1187975) (lf 3326265) (lf 8560226090190170095654) (lf 1187975)) (node (lf 130304007577765) (lf 981902375571374166) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 8855473082258443518004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145161) (lf 1130524467245318232) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879456909) (lf 3514795) (lf 140751447654462) (lf 11879456909)) (node (lf 12550824083) (lf 1144046255673950320) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 8265105227498765598796) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510795824) (lf 675618011578810382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1794203) (lf 1135001673023848492) (lf 1794203) (lf 1794203)) (node (lf 9224218816401005428890) (lf 9371909854331165917228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023655) (lf 1153029266679037972) (lf 2023655) (lf 2023655))) (node (node (lf 10846892702916925472774) (lf 1080966174076698682) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512067) (lf 8486484154289517969454) (lf 13490512067) (lf 13490512067)) (node (lf 53332690051153) (lf 1130517865746268182) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 846777889042399264) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 140750776483872) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1008918475777507404) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 837768492375031860) (lf 13490512069) (lf 13490512069)) (node (lf 141302345474257) (lf 138003205521440) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10403029131) (lf 3211591) (lf 8191327243009885143088) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1008926172358901850) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770662473870) (lf 981886979388637242) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958091) (lf 8191020978444014092300) (lf 1958091) (lf 1958091))) (node (node (lf 10182981044251920580612) (lf 3473779) (lf 1153043563551637572) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 8855220876281263800364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110882003) (lf 9371981929517390020684) (lf 122610110882003) (lf 122610110882003)) (node (lf 974965) (lf 8191201123528620867598) (lf 974965) (lf 974965))) (node (node (lf 14832607373) (lf 1080959577006932014) (lf 14832607373) (lf 14832607373)) (node (lf 16980091053) (lf 7527082325669036064814) (lf 16980091053) (lf 16980091053)) (node (lf 53332555767885) (lf 9371981937213971415130) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020088513050675347516) (lf 8117414151631694954518) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3227941) (lf 6936768495413189017636) (lf 1089541)) (node (lf 3959808043) (lf 1144026463994478599) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 9298077846437966217268) (lf 1663171) (lf 1663171)) (node (lf 129757942939812) (lf 140754334122032) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 11611021453) (lf 3391829) (lf 8191327247407931654200) (lf 11611021453)) (node (lf 62125695672337) (lf 123154228772960) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206729) (lf 8855419042361449857082) (lf 15101206729) (lf 15101206729)) (node (lf 2072813) (lf 6789194529629104635916) (lf 2072813) (lf 2072813))) (node (node (lf 1253401) (lf 3473789) (lf 1153049061915164752) (lf 1253401)) (node (lf 66524279119897) (lf 8043618180232095678508) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426882133) (lf 1080983764853276756) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056439) (lf 1153049057485979662) (lf 2056439) (lf 2056439))) (node (node (lf 158331889188880) (lf 981883683873701940) (lf 158331889188880) (lf 158331889188880)) (node (lf 17181409456) (lf 837765196256067630) (lf 17181409456) (lf 17181409456)) (node (lf 1135030266232520908) (lf 9372081019704308629600) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14093884496544902398014) (lf 1153011674895384602) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1368199) (lf 3457327) (lf 8117540260117842952228) (lf 1368199)) (node (lf 33538393350157) (lf 8926462036) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 9371909858729212428340) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243881) (lf 118753900298302) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214731791) (lf 3473755) (lf 8560262131081817030716) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 126452897874022) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 1135009369001230394) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 8117504218126684389388) (lf 16175194287) (lf 16175194287))) (node (node (lf 14564139161) (lf 918828890909671468) (lf 14564139161) (lf 14564139161)) (node (lf 34638576115755) (lf 981879282807242796) (lf 34638576115755) (lf 34638576115755)) (node (lf 123159866687688) (lf 138546787582036) (lf 123159866687688) (lf 123159866687688)) (node (lf 2007221) (lf 7969786154746709934100) (lf 2007221) (lf 2007221))) (node (node (lf 88253503491431971867082756) (lf 102263507550266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918762827780) (lf 1080959575597416494) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114603743) (lf 1130525561656688652) (lf 17114603743) (lf 17114603743)) (node (lf 17248952545) (lf 990882084149297184) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1187973) (lf 3473723) (lf 1153049059096592422) (lf 1187973)) (node (lf 130304812884109) (lf 1035945570965700694) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027415695) (lf 1080962874669400116) (lf 14027415695) (lf 14027415695)) (node (lf 893027) (lf 140751984681048) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3457383) (lf 140751984590910) (lf 1204243)) (node (lf 33538661834773) (lf 138547525812344) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974708232082422267924) (lf 9298122895628379537484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074417) (lf 936826793187606542) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698111115) (lf 810743599498428462) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 981879284820557868) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350219) (lf 9298194958719975735382) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543863466164280) (lf 1153040261795479572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11342766243) (lf 1135009369605242938) (lf 11342766243) (lf 11342766243)) (node (lf 14430036163) (lf 9371927869829187059758) (lf 14430036163) (lf 14430036163)) (node (lf 53332689952801) (lf 1130517866014703642) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 990893079265738784) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 1044949469739221024) (lf 1597573)) (node (lf 11879653543) (lf 1080976068271767559) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 8486340042399976734772) (lf 14027399365) (lf 14027399365)) (node (lf 1153045214564942032) (lf 138004279394336) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3375437) (lf 1153043562209460272) (lf 11476787339)) (node (lf 97318524477583) (lf 1080983766396960858) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 102262635135034) (lf 62128917192781) (lf 62128917192781)) (node (lf 1126030764565676202) (lf 792710503452639244) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 810731505810817156) (lf 3375481) (lf 1153040265150922822) (lf 810731505810817156)) (node (lf 12416606359) (lf 7527082324569524437036) (lf 12416606359) (lf 12416606359)) (node (lf 122610110881943) (lf 1135019264605880396) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 1153029266276384782) (lf 974947) (lf 974947))) (node (node (lf 120958896783500) (lf 1135002772535476270) (lf 120958896783500) (lf 120958896783500)) (node (lf 16980091061) (lf 8486313017503677579310) (lf 16980091061) (lf 16980091061)) (node (lf 12839366271999406669900) (lf 1135026961187274842) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 14020088509751603462204) (lf 8117459187627968741398) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 565253) (lf 3211559) (lf 7969840206738331500580) (lf 565253)) (node (lf 11611234443) (lf 117656804573268) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1008905279020630068) (lf 14698504331) (lf 14698504331)) (node (lf 57731273252903) (lf 103360737296444) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3359063) (lf 972880879511126076) (lf 1171471)) (node (lf 11879702701) (lf 1135030260326170720) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 8486511182484352008250) (lf 16174948497) (lf 16174948497)) (node (lf 16980484269) (lf 6936804511016068513804) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 3383707) (lf 1153043564893814872) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 837764096744439852) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287332425) (lf 1035951066443415636) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056371) (lf 1153003977911222292) (lf 2056371) (lf 2056371))) (node (node (lf 1297089471455625232) (lf 98964972961844) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 7896125293534955274286) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 1135033558257041510) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106334) (lf 8117414153830718210074) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335879) (lf 3424565) (lf 1153042461892509732) (lf 335879)) (node (lf 90673421238059478307651596) (lf 138547391594580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 981883682867068980) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 972885278296047684) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 3162463) (lf 1153042463503122492) (lf 3288473613)) (node (lf 1482931) (lf 1144040757645852677) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 981896874993287244) (lf 14430134419) (lf 14430134419)) (node (lf 2089199) (lf 8191327223218675843084) (lf 2089199) (lf 2089199))) (node (node (lf 50031738707979) (lf 1008900883457245228) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 1135001672419541036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905540248) (lf 8486484176279750525014) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 8117396136133673811988) (lf 8121147479) (lf 8121147479))) (node (node (lf 12148056227) (lf 981886982274367546) (lf 12148056227) (lf 12148056227)) (node (lf 13758963909) (lf 8043744282121173909550) (lf 13758963909) (lf 13758963909)) (node (lf 17114587355) (lf 846758100450377748) (lf 17114587355) (lf 17114587355)) (node (lf 3260675) (lf 990883183660941344) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253521) (lf 3162431) (lf 8191201142220318539824) (lf 1253521)) (node (lf 8707709976289488486540) (lf 117656670634070) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730767) (lf 1144013269855305780) (lf 16040730767) (lf 16040730767)) (node (lf 1007727) (lf 140754334498910) (lf 1007727) (lf 1007727))) (node (node (lf 1812127763) (lf 3457387) (lf 8560181070686570725444) (lf 1812127763)) (node (lf 31339638464533) (lf 139647037456504) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721043) (lf 8855419052257054507084) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303419347121) (lf 8117306060842591354894) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627467) (lf 837765197262700590) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064065580) (lf 9298167914032467279916) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9224371956933029675210) (lf 9372026971011221946454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496542763149099064) (lf 1153006177068728342) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 127005338427555) (lf 1144016568389681159) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332287299617) (lf 1130525562596212762) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 936852081955274784) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 140750105313312) (lf 90119)) (node (lf 2751782949) (lf 112159246417996) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 9371981913024715604014) (lf 7047028807) (lf 7047028807)) (node (lf 123710025212113) (lf 138001057775648) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1646761) (lf 3547567) (lf 8560181059691454447664) (lf 1646761)) (node (lf 34637904994343) (lf 1144031961552699397) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040648847) (lf 8265060181606887161914) (lf 16040648847) (lf 16040648847)) (node (lf 614443) (lf 5682263784414951669772) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 3441009) (lf 1153035866970128452) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 6641611587432091074604) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 8855446073854818779212) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419117745) (lf 7674638246268285353998) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832328853) (lf 963865986695086126) (lf 14832328853) (lf 14832328853)) (node (lf 12685107381) (lf 1080958476622889004) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 8855446081551400173658) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 1153011674626949142) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3178785) (lf 140751984590880) (lf 1204363)) (node (lf 15637749925) (lf 112159246712908) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 918833285667848244) (lf 15638143177) (lf 15638143177)) (node (lf 811043) (lf 972867686110003236) (lf 811043) (lf 811043))) (node (node (lf 42334217707533) (lf 3539277) (lf 972878680487870520) (lf 42334217707533)) (node (lf 1071953480082866318) (lf 1144034161046044762) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12396644407632368042000) (lf 8486466146488078221370) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389501005) (lf 6493992581253686394892) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253527) (lf 3506553) (lf 8191327260602071187536) (lf 1253527)) (node (lf 101167016493206) (lf 8855247897879028072492) (lf 101167016493206) (lf 101167016493206)) (node (lf 8191327264458147414166) (lf 1035945568885194836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 1153035863346249742) (lf 811059) (lf 811059))) (node (node (lf 14966513807) (lf 918833285130780677) (lf 14966513807) (lf 14966513807)) (node (lf 12685090993) (lf 7527109347266800336942) (lf 12685090993) (lf 12685090993)) (node (lf 139103053766861) (lf 9298194964217533874272) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345000124) (lf 1153040261929697302) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3375405) (lf 7969876235535350530084) (lf 1105927)) (node (lf 12550758539) (lf 123154228576340) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 1144013269855010868) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608413863) (lf 972880880249536572) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187983) (lf 3211609) (lf 1153030368875036732) (lf 1187983)) (node (lf 11879686313) (lf 1144037459110920199) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579089) (lf 8855473085556978401338) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 1153024868095590412) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 3539327) (lf 5972959257) (lf 5972959257)) (node (lf 1515673) (lf 8043699245025388494892) (lf 1515673) (lf 1515673)) (node (lf 66526963769369) (lf 1080990361923141716) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131093) (lf 6493992585651732906004) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476967587) (lf 1135006070465789959) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 918829989548884014) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 9372081028500401651824) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304359002353) (lf 7969930273233320935450) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 598057) (lf 3227961) (lf 140748628934694) (lf 598057)) (node (lf 103915460059277) (lf 139646433132551) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 1008905280631341108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257833) (lf 1130525566220091472) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956877) (lf 3408225) (lf 972891874627551294) (lf 9731956877)) (node (lf 1466531) (lf 1135039056419192944) (lf 1466531) (lf 1466531)) (node (lf 51133264076869) (lf 1135019264605585484) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577312605488510992464) (lf 1153049057351761932) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269907) (lf 94566926450732) (lf 1269907) (lf 1269907)) (node (lf 1126003273486450858) (lf 8855401020266358947884) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 52232909840411) (lf 8486511197877514797142) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783959) (lf 972858889278570516) (lf 17114783959) (lf 17114783959))) (node (node (lf 6641602578041397330052) (lf 1035930177802911802) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2089183) (lf 137998775877654) (lf 2089183) (lf 2089183)) (node (lf 3383707) (lf 990888681219162144) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 17180377120) (lf 548875)) (node (lf 3288670245) (lf 981896878013235276) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1144009971320422446) (lf 5973352521) (lf 5973352521)) (node (lf 141302345490641) (lf 138001863180320) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1812062219) (lf 3293509) (lf 8191291214212866113584) (lf 1812062219)) (node (lf 25841409253391) (lf 1008926169741606917) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074081079438) (lf 9298077849736501100602) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941707) (lf 6936642381429482881036) (lf 1941707) (lf 1941707))) (node (node (lf 46732801122323) (lf 3359091) (lf 1153040265016705092) (lf 46732801122323)) (node (lf 134702591025301) (lf 8043564137036567134252) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 8855473095452583051340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464107209818288) (lf 1153022669206519822) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684796045) (lf 981880385338818606) (lf 12684796045) (lf 12684796045)) (node (lf 1548469) (lf 1144008871808794668) (lf 1548469) (lf 1548469)) (node (lf 51133398294605) (lf 8855473103149164445786) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 7969822184643240591382) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3326241) (lf 140752387293216) (lf 1597587)) (node (lf 1400875) (lf 1135019265344110668) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 8486421107193269551156) (lf 13758980291) (lf 13758980291)) (node (lf 16443285669) (lf 882802290632196144) (lf 16443285669) (lf 16443285669))) (node (node (lf 9887797121270329483268) (lf 3260753) (lf 8191291218610912624696) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 1035951066443415559) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 9371909862027747311674) (lf 15101206733) (lf 15101206733)) (node (lf 16980517101) (lf 8191093036038052151308) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429642899) (lf 3391869) (lf 8560280156475442823248) (lf 14429642899)) (node (lf 135251876954262) (lf 7527109346167288709164) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076798001593970114710) (lf 1144031961552699476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 8191345238716696985614) (lf 2056437) (lf 2056437))) (node (node (lf 14899429518) (lf 98961684070407) (lf 14899429518) (lf 14899429518)) (node (lf 12617973936) (lf 8264979110216524578862) (lf 12617973936) (lf 12617973936)) (node (lf 15101305037) (lf 9372026976508780085344) (lf 15101305037) (lf 15101305037)) (node (lf 69826438225983) (lf 1153049058022850582) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 581639) (lf 3522861) (lf 7969930278730879074340) (lf 581639)) (node (lf 24741897609229) (lf 126452763508820) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 8855401024664405458996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1108016365720617126) (lf 1044938474623098940) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433743) (lf 3359067) (lf 1153035866433257532) (lf 1433743)) (node (lf 132503030833297) (lf 1080990363466727526) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 1080966173204283450) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1153029266142167052) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563877015) (lf 810742499852582956) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399027) (lf 9298077842039919706156) (lf 34638710399027) (lf 34638710399027)) (node (lf 103972048137830297449857048) (lf 131949449314388) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852433461) (lf 8117306064141126238228) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351717) (lf 1144013270459334708) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 981880382318870574) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 846753702403866636) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686305) (lf 1153042461221421082) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1253511) (lf 3359035) (lf 8117540261217354580006) (lf 1253511)) (node (lf 130304007577741) (lf 1008923973201428566) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1035926878395613236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145129) (lf 999917871176597592) (lf 16175145129) (lf 16175145129))) (node (node (lf 14026940557) (lf 3359079) (lf 990910671452045374) (lf 14026940557)) (node (lf 1482805) (lf 1144046255204073479) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 8486466156383682871372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 1153003977508569102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 1135001673158066220) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 8265123224305089069100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608357357895706) (lf 9371954913417183887446) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023639) (lf 1153035863748902932) (lf 2023639) (lf 2023639))) (node (node (lf 88859811084653856798556166) (lf 1080966174210916410) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 8855419035764380090414) (lf 14430052551) (lf 14430052551)) (node (lf 53332690051105) (lf 1130525562327777302) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260681) (lf 101159230963744) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 972891874627551264) (lf 1138821)) (node (lf 7046832169) (lf 1035940071326973957) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 7896044232040197341236) (lf 14027399367) (lf 14027399367)) (node (lf 141302345441489) (lf 120952923586592) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476770955) (lf 3227975) (lf 1153040263674527792) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 1035947767908483077) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 1008908577555513402) (lf 1712209) (lf 1712209)) (node (lf 1958059) (lf 1153002877862707212) (lf 1958059) (lf 1958059))) (node (node (lf 10182981059645284720644) (lf 3506547) (lf 1153049061109858372) (lf 10182981059645284720644)) (node (lf 9002839869819446395028) (lf 783720901215895596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1080976068808933452) (lf 119311441748119) (lf 119311441748119)) (node (lf 958563) (lf 1153024868229808142) (lf 958563) (lf 958563))) (node (node (lf 103364428988556) (lf 1080959577141149742) (lf 103364428988556) (lf 103364428988556)) (node (lf 2072765) (lf 7896017207143898185774) (lf 2072765) (lf 2072765)) (node (lf 68725987057749) (lf 1080983765390327898) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050675216444) (lf 1153024868766679062) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 106501) (lf 3260709) (lf 792723698531827748) (lf 106501)) (node (lf 11745468587) (lf 1144026464598868044) (lf 11745468587) (lf 11745468587)) (node (lf 1794251) (lf 9371864822732938641460) (lf 1794251) (lf 1794251)) (node (lf 134155989450916) (lf 846777891659677752) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 13758505101) (lf 3424597) (lf 1153040264211398712) (lf 13758505101)) (node (lf 11216124826914795126800) (lf 123153356161031) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948553) (lf 981886981401952314) (lf 16174948553) (lf 16174948553)) (node (lf 1941709) (lf 6936768482219049484300) (lf 1941709) (lf 1941709))) (node (node (lf 1677910037) (lf 3506557) (lf 8191345279398627213400) (lf 1677910037)) (node (lf 1405154423310975000) (lf 8264979109117012951084) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348809) (lf 119854821228628) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023635) (lf 675621310113693716) (lf 2023635) (lf 2023635))) (node (node (lf 1297089471455625232) (lf 1008905281503756340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17181376688) (lf 9297996778346138517550) (lf 17181376688) (lf 17181376688)) (node (lf 1826911) (lf 1080990362460094566) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 7969786158045244817434) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1630343) (lf 3244337) (lf 8191327236412815376420) (lf 1630343)) (node (lf 33538124849165) (lf 8053751815) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 8265123228703135580212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755017) (lf 120952923586622) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473615) (lf 3490139) (lf 1153040264479834172) (lf 3288473615)) (node (lf 1466419) (lf 1135033558256893957) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 1144016568390189114) (lf 5839151171) (lf 5839151171)) (node (lf 17114718439) (lf 8191291194421656813580) (lf 17114718439) (lf 17114718439))) (node (node (lf 972878684850667668) (lf 94566926155820) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576115739) (lf 1008900880974118956) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008925627905540248) (lf 139646433427540) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023543) (lf 1153018271562596372) (lf 2023543) (lf 2023543))) (node (node (lf 10773096719422698307588) (lf 963872583764852794) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 112713432342723) (lf 95665565368366) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070935) (lf 846754801915494414) (lf 14967070935) (lf 14967070935)) (node (lf 1157564759124345056) (lf 140748494503968) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1253509) (lf 3506491) (lf 1153022671488221232) (lf 1253509)) (node (lf 6936768500368374268044) (lf 1080981567239487574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966988999) (lf 9298239976024551850036) (lf 14966988999) (lf 14966988999)) (node (lf 893003) (lf 140754334449752) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3342697) (lf 140752253059134) (lf 1543675923)) (node (lf 29140480991253) (lf 139646433427461) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 9371909871923351961676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363505) (lf 972855590743441422) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14698373275) (lf 837765192095219717) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 9298140892434703007788) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350171) (lf 9371981935014948159574) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466033208) (lf 8191345242015231868948) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11745435815) (lf 1135009369000722439) (lf 11745435815) (lf 11745435815)) (node (lf 15503777987) (lf 8486511175887282241582) (lf 15503777987) (lf 15503777987)) (node (lf 53332555800657) (lf 972862188551864346) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 999900278654697504) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 140751447654432) (lf 1138823)) (node (lf 12416524455) (lf 1080976069815566412) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 8855274923874838855732) (lf 14564270277) (lf 14564270277)) (node (lf 1153045214564909264) (lf 17180680224) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11476885643) (lf 3391821) (lf 1153049059767681072) (lf 11476885643)) (node (lf 131403519221927) (lf 119855828107354) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395921) (lf 1135009369000935482) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941613) (lf 936825693675978764) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3408249) (lf 8191345269503022563398) (lf 1237015)) (node (lf 12416508055) (lf 810742496564248620) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 1144026463994839116) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 1153030365788028942) (lf 974931) (lf 974931))) (node (node (lf 120958896734348) (lf 1135002772669693998) (lf 120958896734348) (lf 120958896734348)) (node (lf 16980091053) (lf 8855247898978539700270) (lf 16980091053) (lf 16980091053)) (node (lf 12839492374438441812044) (lf 1144034160576233562) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 141304224653533) (lf 8117504223624242528278) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1155205) (lf 3227943) (lf 8117414159328276348964) (lf 1155205)) (node (lf 11745452195) (lf 119852807913477) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1035926877187506228) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798918) (lf 882808887701962812) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1215980696489771014) (lf 3408215) (lf 990895278289043516) (lf 1215980696489771014)) (node (lf 132503030849709) (lf 1135030259721961479) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556937) (lf 8855446063959214129210) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906480301) (lf 1153022669072302092) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 3408255) (lf 8560289170271767347292) (lf 2214797333)) (node (lf 1515701) (lf 9297996777246626889772) (lf 1515701) (lf 1515701)) (node (lf 66526963769429) (lf 1080987063388209236) (lf 66526963769429) (lf 66526963769429)) (node (lf 1728691) (lf 828743699054985236) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 98964099989511) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 8043699246124900122670) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 1144040757646000230) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153061709118619886) (lf 1153024869035114522) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 204817) (lf 3473717) (lf 8117360117232259432486) (lf 204817)) (node (lf 90673421238057828838834188) (lf 138546787287047) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 9298140896832749518900) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960348811304) (lf 972886377807675462) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5435957261) (lf 3244383) (lf 1153043563014766652) (lf 5435957261)) (node (lf 12550840499) (lf 1144040758115811430) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1008918473160163404) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 1153040261258608652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270046982567772170) (lf 1035922479140667397) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550600218) (lf 1144008871808499756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123159866572952) (lf 8855419057754612645974) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523800679) (lf 1153022669609173012) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413531813) (lf 981886982408585274) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 8265105211006091182126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827035) (lf 81370504740884) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 140748628738080) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384593) (lf 3211583) (lf 1153024870511509552) (lf 1384593)) (node (lf 8707709974640019669132) (lf 117656804851798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966939847) (lf 9372080995515052818484) (lf 14966939847) (lf 14966939847)) (node (lf 909387) (lf 639588115048153100) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3506539) (lf 1153030369411907652) (lf 10134659219)) (node (lf 64325255864341) (lf 1144052852273938437) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 981896877006602316) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057660081) (lf 1153011674090078222) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111115) (lf 918829990421299246) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 9371954890327439704108) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 1135024762164019286) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1024123) (lf 828744798566613014) (lf 1024123) (lf 1024123))) (node (node (lf 15503515811) (lf 1144016568994218042) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 140747823931418) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 972880879511109664) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 114354578505760) (lf 155655)) (node (lf 3288670247) (lf 963882479369502796) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1080959576134516782) (lf 5436416069) (lf 5436416069)) (node (lf 141302345490653) (lf 103360737280032) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 7379454317793767374980) (lf 3178821) (lf 1153030368069730352) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1144031962022789206) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 8486421110491804434490) (lf 16040845455) (lf 16040845455)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013756563) (lf 3457393) (lf 8117540277710028996676) (lf 12013756563)) (node (lf 101716973740181) (lf 6862972516317008347180) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 1008918474770874444) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818464107210014928) (lf 7969786151448175050766) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684845197) (lf 963865983540641799) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 9298239971626505338924) (lf 12685107373) (lf 12685107373)) (node (lf 53332555817045) (lf 1008926171352268890) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 1153012774138593302) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3211553) (lf 999920069864292384) (lf 1335435)) (node (lf 12416589993) (lf 1135019264605519877) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 7896125296833490157620) (lf 1663051) (lf 1663051)) (node (lf 16443580613) (lf 846767996055027750) (lf 16443580613) (lf 16443580613))) (node (node (lf 9887652990688889487364) (lf 3178833) (lf 7969876246530466807864) (lf 9887652990688889487364)) (node (lf 1071953480082833550) (lf 1144034160575987719) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12396716465226405969936) (lf 8855401027962940342330) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389500973) (lf 7231862344203410636812) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429659287) (lf 3187075) (lf 8560262142076933308496) (lf 14429659287)) (node (lf 135252279705766) (lf 810742498980167724) (lf 135252279705766) (lf 135252279705766)) (node (lf 9076798002144061571222) (lf 1080981565829988436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 8117540248023215046670) (lf 679987) (lf 679987))) (node (node (lf 10335993998) (lf 918833288956182580) (lf 10335993998) (lf 10335993998)) (node (lf 17248526521) (lf 837765193840148526) (lf 17248526521) (lf 17248526521)) (node (lf 14832853197) (lf 9371981940512506298464) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 8191345243114743496726) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 122887) (lf 3391789) (lf 8117450188125295378468) (lf 122887)) (node (lf 6862972516324592599178) (lf 123151745449991) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8043744285419708792884) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365787996358) (lf 990895278759051324) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11745222795) (lf 3227993) (lf 7969930291925018607676) (lf 11745222795)) (node (lf 132503030833321) (lf 1144037459715145824) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353737) (lf 1035930176930496570) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 140746884104204) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 126452897726469) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 8265060173910305767468) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 126451891093588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131061) (lf 7231862348601457147924) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476983971) (lf 1144013269854748677) (lf 11476983971) (lf 11476983971)) (node (lf 945866985711370435) (lf 9298077843139431333934) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15101321435) (lf 1144052852273938552) (lf 15101321435) (lf 15101321435)) (node (lf 17249067261) (lf 1153035864151556122) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 1153030367398641702) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 139647037456468) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 9298167918430513791028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 140754334384208) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456911) (lf 3440993) (lf 990906273405468734) (lf 11879456911)) (node (lf 1466515) (lf 1135039056553410672) (lf 1466515) (lf 1466515)) (node (lf 51133264076821) (lf 1144026463994544204) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577312605488510992432) (lf 7969660050658608447502) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269899) (lf 94566053412871) (lf 1269899) (lf 1269899)) (node (lf 1126003273486450842) (lf 963864886311043116) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 50033349713947) (lf 8855446079352376918102) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089207) (lf 140747420975124) (lf 2089207) (lf 2089207))) (node (node (lf 1368103) (lf 1035930175722176519) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 9371909855430677545006) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1843297) (lf 846759199962005526) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 999895880608120864) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 990899676335603744) (lf 286739)) (node (lf 3825541157) (lf 1008918473160097797) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 9372080992216517935150) (lf 7047094345) (lf 7047094345)) (node (lf 123709890961617) (lf 138002668584992) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5033385995) (lf 3342661) (lf 1153035865627951152) (lf 5033385995)) (node (lf 34637770711055) (lf 1008926172224684122) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065159822) (lf 9371864826031473524794) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941675) (lf 666609714825691148) (lf 1941675) (lf 1941675))) (node (node (lf 46732801155093) (lf 3391859) (lf 8191345268403510935620) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 8264925065921484406828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 1035940072535146572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445818464106941382832) (lf 7674692289463813898254) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832279693) (lf 1008901983103090734) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 68725718605909) (lf 1035947769116541018) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 8117396137233185439766) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597603) (lf 3178789) (lf 140753058463776) (lf 1597603)) (node (lf 3154485291) (lf 1144026463994478597) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 8855355988668131672116) (lf 14698520779) (lf 14698520779)) (node (lf 134156258181316) (lf 972874283179769904) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 11610988683) (lf 3342673) (lf 1153035866164822072) (lf 11610988683)) (node (lf 62125695688745) (lf 1080987064797626464) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948557) (lf 8265123232001670463546) (lf 16174948557) (lf 16174948557)) (node (lf 16175177933) (lf 1153011673955860492) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429642899) (lf 3416479) (lf 1153042464845299792) (lf 14429642899)) (node (lf 1515577) (lf 837764094328520748) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1008926169741606996) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 1153042460416114702) (lf 2007251) (lf 2007251))) (node (node (lf 14899396750) (lf 963869285229969460) (lf 14899396750) (lf 14899396750)) (node (lf 140750106329264) (lf 8486340039101441851438) (lf 140750106329264) (lf 140750106329264)) (node (lf 16980386013) (lf 1135030259722158176) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 972862187813208090) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1171591) (lf 3359023) (lf 8117504231320823922724) (lf 1171591)) (node (lf 33538393350181) (lf 131950321729620) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 963869284357554228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 140750105632828) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3391835) (lf 8117540273311982485564) (lf 1187857)) (node (lf 16174686377) (lf 126451891093509) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 9298239979323086733370) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 1153030365653811212) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393365) (lf 810742499986800684) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 9371864818334892130348) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 1135039055815114836) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072821) (lf 8191093040436098662420) (lf 2072821) (lf 2072821))) (node (node (lf 29140078338083) (lf 918836587491065914) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 1008901980485746734) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114603743) (lf 1130517865075179532) (lf 17114603743) (lf 17114603743)) (node (lf 17249050865) (lf 1153043560733065242) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1384583) (lf 3391803) (lf 1153040263003439142) (lf 1384583)) (node (lf 103915460010125) (lf 1008923970718318599) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 9298194940028278063156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110232232) (lf 1130525566756962392) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14027202705) (lf 3408231) (lf 999917870841004094) (lf 14027202705)) (node (lf 31339638579237) (lf 1144046255808168048) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 8855401037858544992332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 1153006176531857422) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14698111123) (lf 1144008872278605868) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 8486484153190006341676) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 8855473100950141190230) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66527500640313) (lf 8117540251321749930004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10847144904496058220550) (lf 102263507845178) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 981880384332185646) (lf 15503794375) (lf 15503794375)) (node (lf 53332690018385) (lf 137999044313114) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 936849882931986464) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 990906273405468704) (lf 1204357)) (node (lf 7046897705) (lf 1080976068271767557) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 8043618184630142189620) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976714764496) (lf 138003473989664) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3260743) (lf 8191345257408394657840) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1035947770123173978) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395977) (lf 1035930175722389562) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056395) (lf 1153003977374351372) (lf 2056395) (lf 2056395))) (node (node (lf 12147925139) (lf 3539315) (lf 1153035867104346182) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 9297942734051098345516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 9298239989218691383372) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 990869989521604622) (lf 958547) (lf 958547))) (node (node (lf 120956615032972) (lf 95666438078510) (lf 120956615032972) (lf 120956615032972)) (node (lf 12685058221) (lf 8043591159733843034158) (lf 12685058221) (lf 12685058221)) (node (lf 68725987057741) (lf 9298239996915272777818) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050138345532) (lf 140747555192854) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 172037) (lf 3309861) (lf 1153018272636338212) (lf 172037)) (node (lf 11611234467) (lf 117653516222469) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 963869282075836468) (lf 1663115) (lf 1663115)) (node (lf 134156257886372) (lf 1130517868027969592) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 13758734477) (lf 3473749) (lf 1153042463234687032) (lf 13758734477)) (node (lf 11216124826914795094032) (lf 123154362990688) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16175079633) (lf 9298140900131284402234) (lf 16175079633) (lf 16175079633)) (node (lf 1941677) (lf 7674638245168773726220) (lf 1941677) (lf 1941677))) (node (node (lf 2214797335) (lf 3539325) (lf 8560280160873489334360) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 8486340038001930223660) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769431) (lf 1135026961187029076) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 6789077440436839301140) (lf 2023603) (lf 2023603))) (node (node (lf 158336117121048) (lf 1035926877187244037) (lf 158336117121048) (lf 158336117121048)) (node (lf 140750106329264) (lf 9371783754641110941742) (lf 140750106329264) (lf 140750106329264)) (node (lf 53332690034775) (lf 9298240003512342544486) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457101795695841518534718) (lf 1153018271965249562) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 139271) (lf 3260721) (lf 1153040262869221412) (lf 139271)) (node (lf 90673421238059478307651620) (lf 9060679764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 8486484157588052852788) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500754985) (lf 122052435230782) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957263) (lf 3539291) (lf 8191345264005464424508) (lf 5435957263)) (node (lf 3959857203) (lf 1135033558861054054) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 9372080998813587701818) (lf 14698602707) (lf 14698602707)) (node (lf 1958119) (lf 1153035863212032012) (lf 1958119) (lf 1958119))) (node (node (lf 1269787) (lf 963864887183458348) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1080958476085788716) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687640) (lf 1144052852273938516) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523817079) (lf 7231952420594004721684) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773132748219717271556) (lf 963872580610506759) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490495683) (lf 1135002771931168814) (lf 13490495683) (lf 13490495683)) (node (lf 140202699612375) (lf 140754333843470) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 936839987327189024) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384581) (lf 3522875) (lf 7969840213335401267248) (lf 1384581)) (node (lf 8707709976289488486564) (lf 1080981567373705302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027382927) (lf 9372026952319524274228) (lf 14027382927) (lf 14027382927)) (node (lf 892971) (lf 1130525567025397852) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3359083) (lf 140752387293246) (lf 1812111379)) (node (lf 33538930286629) (lf 139646903238776) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400518164) (lf 8265123241897275113548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 990869989521358862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627475) (lf 837765197128482862) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 9371927868729675431980) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245066955) (lf 1080981566367072342) (lf 122610245066955) (lf 122610245066955)) (node (lf 113643491687329514818043960) (lf 1153042460818767892) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15503532199) (lf 1135009369739460666) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 8855446057362144362542) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332555800609) (lf 972862190162477082) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 140749836845088) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 990910671452045344) (lf 1204359)) (node (lf 15637749927) (lf 112158239719429) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 837768494790950964) (lf 15638012101) (lf 15638012101)) (node (lf 1153045214430691536) (lf 17181925408) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13624369291) (lf 3440973) (lf 7969840217733447778360) (lf 13624369291)) (node (lf 96218744414351) (lf 1135026961791287386) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 1144016568389894202) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389533805) (lf 972854491231813644) (lf 8389533805) (lf 8389533805))) (node (node (lf 1252013892092182534) (lf 3424633) (lf 1153042464174211142) (lf 1252013892092182534)) (node (lf 16577405079) (lf 7896017206044386557996) (lf 16577405079) (lf 16577405079)) (node (lf 118211661586583) (lf 9372081008709192351820) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 7969930266636251168782) (lf 974899) (lf 974899))) (node (node (lf 10403111055) (lf 1144009971790233646) (lf 10403111055) (lf 10403111055)) (node (lf 69823216705583) (lf 810743598491795502) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890977997) (lf 9372081016405773746266) (lf 123709890977997) (lf 123709890977997)) (node (lf 141304224522429) (lf 1153035863883120662) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1220741) (lf 3260711) (lf 1153024869706203172) (lf 1220741)) (node (lf 12550791339) (lf 119855693643860) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 1080962874132299828) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798886) (lf 891816086956720188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961448974183116652550) (lf 3424599) (lf 140750105329724) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 1135030260460388448) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579145) (lf 1008908579166224442) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 7969840193544191967244) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 3441023) (lf 1153043565162250332) (lf 3825410069)) (node (lf 12416622761) (lf 9371783753541599313964) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332377) (lf 123153356161108) (lf 53332287332377) (lf 53332287332377)) (node (lf 1126035163149123762) (lf 972858889278324756) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 2617548835) (lf 98965107179572) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8265060175009817395246) (lf 13624713411) (lf 13624713411)) (node (lf 1576312652513886294) (lf 9372081023002843512934) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 1153061709118619870) (lf 972862187813453850) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 335889) (lf 3506485) (lf 1153018272770555942) (lf 335889)) (node (lf 97318390292645) (lf 138547525812308) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 9371927873127721943092) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282196222757367775272) (lf 972891875365814352) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288604689) (lf 3318163) (lf 1153049060572987452) (lf 3288604689)) (node (lf 12148170915) (lf 1144040758250029158) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1035940071327039564) (lf 14698569875) (lf 14698569875)) (node (lf 1958063) (lf 8191345237617185357836) (lf 1958063) (lf 1958063))) (node (node (lf 1270064574753816586) (lf 1035922481221517356) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178115550791936065562) (lf 8043744281021662281772) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 981902374564741206) (lf 1794139) (lf 1794139)) (node (lf 8523800663) (lf 7969840197942238478356) (lf 8523800663) (lf 8523800663))) (node (node (lf 11611218085) (lf 1008908580038639674) (lf 11611218085) (lf 11611218085)) (node (lf 1630279) (lf 8486466139891008454702) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 1130517865612050452) (lf 17114587355) (lf 17114587355)) (node (lf 3326211) (lf 96761184387104) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646737) (lf 3244351) (lf 990888681219276848) (lf 1646737)) (node (lf 8707709976289488437388) (lf 1135024762163740677) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624729743) (lf 918836584202731578) (lf 13624729743) (lf 13624729743)) (node (lf 909355) (lf 7674485122781442850828) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 3285391) (lf 7969930296323065118788) (lf 10403094675)) (node (lf 33538661720085) (lf 1144052852743716988) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 9298140910026889052236) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419314385) (lf 7305658328797149446158) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698373275) (lf 918829990555516974) (lf 14698373275) (lf 14698373275)) (node (lf 12685107373) (lf 8855473077860397006892) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 1144031961552978006) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040507) (lf 972859988789952534) (lf 1040507) (lf 1040507))) (node (node (lf 15503581351) (lf 112155823800325) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 8855473078959908634670) (lf 4899528773) (lf 4899528773)) (node (lf 12986944728738600517664) (lf 137999715434528) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244303) (lf 990895278289027104) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p40660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b42b5867d2421493e3bf87b4a49b313c925c3f9228d49262c38c40a48f1b3c3e051bd8da246f2474c7491881233e3be8939127a1f943f0892b119e491a3f1c7e311d1491e2b6856b0cea1c5c3c8524582d24902921c5310a1949061c0917ea47f0cbc915c2ab075945fe3c5917e8aaf1a9c91587ae8aa7154c0418556a47b1db4098832ca4770aac375452b92021baa292c52b0e6a149291cc6d10d3548de490893ea46b10dc2198030a4671dfc3c891f324631dfc3ae86c70f6119063108640a45f1b5c916c3f90ed21932902c42b24091e6e35287490f3548ae8f98796a453087c10c8630a44f45843d75225868a0ec2911c7e511ee1a1a910c2c3076523563f188d4a43f24bc467521d8876486e21c8030a43310c42168030a42f1ebc8c5d18b119d485604f83c5021200c2909c8f1127d484638e87aea41f135c2ec8582a41b24cc450c909114116ae2d586b90f4d482e2e881aca4131b9c903c92d125e240a8f6d1591201213e35191ed0dce213c49d8900a40b1af48de520388521dfc8ff520189a216342b451ff927a1f8446789390fca24ac2c887910e2e15a28fcc68d23f218c41f7872b0c8d47f636191fb8efe1ec28fcc68d085610cc1ee8632a3ef1d3c3598630a3eb1db40988328a3e7477449c51f18e7a14b2478c92111e147be1198292a3db08bc1568292a2bf457c34351eb892a1baa8f4c381183d476e3db91db0525479e34388d3121223ea8f2c0b704f9478e26b876d0bb204c429647af8efe1eba8f0c4950dc9477e46691dd927624aa429c90910a50a663bf8233073e0a643db91db90a624244a051d981fa046a321c33900ce219c18cc8ff0fd90a760298643053a0802187c30f0e620c628ebc13d01ee04440db91d5900e474e494882682c7135c2be416182c600240b051d181b206ca080c10302021cfa8e7c2dd06c9473616d8328a28f1dac8a351cb807e053c04351c9838607948e3c753062547160298235046e08028e1c1c7048d470623e91bf07f611d41de8464a37f104c20a8464a37b1e2c11c869aa377054c21291b6a37310ac34d51b780a6087404351b5885e1a6a8d9c6ff099546c602a8419010d3f7e81786e3203923e61d58fde8e431c94390871f0d0e18fc47c892f11dd20c649488309123249c44844bd897a021a8d7c6dd0f7946b63c286b30e9e1e8a8d5c423010d46a63a4877f0ebe133c8d3d1a70f3224ac3f2886d121a0d643418728a34f19cc33b872906b224444908870a2f31e242e39178a34b01ec2aa51a3899e14c4285417d8dbe124a0bcc17902fa00c28d0c93b10d9467e1a2855ca33b0b941a181f3064d466e0fa82bf054d465e09281aea32b46042fe518f9276238a8c5c7e1127945ae09881b0a29345242c1516587e600c28a9c78b22a308e41bf83689adf03341524d0d8d760e4c13d4c6b8efe0e7c36582330f6a45c41ae4b7f8262149a566cdb91ade36dc5bf892b0fca233449c8d45231e1dfc6358d0d229e3634268918b1599453e3c485a7232d31ae8c7914f22b631aa8a7c42918d736340b58acc96ff35bc6db8db916fe1dfc8a98d450b2a31ac3c886a51a1931ae05b86bd0e9216543ca836f229e454463581e304fe18dc318822907b619ba8a8c36f06e633143c5816922c9453e3a485950f2a0dbc398875318d60dcc662816922d535be3a78b7f073a1aec3c28db90f5216142d4914f1a8a363446684d10fca22c448d919496ff2dfc8a88db71ade45546c6518f8b6a463a8aac5a902d61e148aa51998a6217f28cbc16b22ab177421a857e9adf2dfc8aa91511b6e35bc3f2891b116236e46a284d11a8a1d3c35991959b6a1d5c8c9c7450a7a13b48c8c77123130f24327862ea2ff0b8c1b3516d8622455e1d681cd0556095a8aad1511b6e45548ab8d8ca2ab16140b58d450b2634341ca9184a2a335bc3f2892b1b721dfc8aa4d6f9b72233449c916d1b6e45fc8c7918897ff1e2c171816906cd2b368bf918f0efe2b348c88d6f0ebe1ebc8a886bf0d9636345ff8789086a03342c1848f0926137420a83faa32345fc8c6518f8b7216ec6c68d6f22c71e240b59162a31336e48c48db6a31b04c40d55189a2fe1dfc8c4871d0ebe35bc09881ab2317055c0b58d8d0b1615aa8c4d17f0efe1ebc3658bff019a45446c6918782d606b28a8c77f0f5e19f42c59150a2ff1dfc2da85dd1b1a162c2f18d6f0ebe134c8bf5183819a06b28b6c3951b7223348a78785230636340b5918722da1ea28c3c7850d1a17742bf51858f0a1ae421787a90e5e16028c1c939119a36e43bf85b91b6a455c6a2875709a245fe3d7867d0ad1453e3bf85a91b1a16e48a7917ea3034564471517f8b0a16a42d88d8d1a1a10a42b4517d87b200c28bdc78909ae17548bcc4350af545de3c484d70baa10d42c1516b8f160dac11c8b7f22ab45ac8aa51758e961a9c1bb8792a2e71dfc3d987b50e2619c43c95171927a21be497886ea2df0b5c1ac516d8f0a1cbc21a8580a2d716546a25169883e19ba8b3c77f119a233c3f287e1125624f43c886710f5d459611c8368a2c710d426b8582a2c31a1c49e915f925e23e28aec7870f961f028adc78109a2163c2b45159927624e28abc5871a894556353879122a71d246a251518ad2453e2688d44a29b160439e836aa29716048a4c4dd09be00c28a3c6d903fe19328a2c7670f85) (ReplayFast.packedGroup 6 0x1e242c1457b8f1215ea2c0c7890b0146162d291848f4b1e143d240b9807a02e208dc03f0235079602081e487bb010c1ee43658f160d921b3c78b06cd0da63c5836886d71e2c1b551758efa45d23d4c7850f511e9e3c287a68f471e143d147a18f0a1e8298bc77d262d4c563be9314a5e71ac4979532784a6093c75747d78fae004a992c38d076d4c8e1fd83c30e7d4c8612282430e7e4c7e26c84db00614c7680290cd0bf6435298dc19d0332024c05c53198d8e18fa98bc7810f0632da98ac7810efe367a989c0550a494c46364875d0f6d0b3616692a4a61f1d743af8d7296ff17345bf530d9e320a1c832530b8d961b1c6015309886e032405053078da210ac24753058da212bc38652a58da24a923f2c77d0fc94c06119928b873e4c02496d28b12594c0e165827ea6031b2c8eec77d23b91e4e3be8792a5ff0b2c11c827890bb0c0412b885d1093242442452fda07e3d8c17d90a2a5f71b4425b84908f2b1df43ca516f846645ba97cc6d1096e1c32951c4d30b7a15aa8eec79323ba4a8a436c5bd0f5d1f963f2886ca5ef079c15152f5807e010416e8385062d4bce01e8041057a08d413c52cda59a019a978c067259a02b2977c6cf0f794bb636884b70e0d4bae3668648919b233449d88e30bf94ba636982c30e114b9e2c585b90aad4b962e8861c8ff7011c49387fb01794b8e363863ca5c34b7425452df915a23fc41547eb92321fac03352dd915e06d4441882ca5434a8403352db8296021a96cc5170a3a06ba461c8c31023249c408490f925e243c394494f86e60dd44a747ed8fda019a96bc1b525674acc40a48079252201a96ac5911a154b4e1b98b34a5a32cac1b98b3ea59f10242a652cda55e1fa2965c82903794b162c592c4a59316442c58a12a58f34bc2cc8cf6a58b16442c78cdca58703d409052c1a5824b0c684858d1a814b0e2c3858919c94b066c48cff0b2634da42ac86510a94afe6d992bd9b1216f46b551d383661fd68e987f4a577132404349119242244439448c79232231a95cc825256f249c3fd52b5836a231c959c91910514ac62c68d1ea55f24a43fa52ad86ea0dcc4a652ab8fea24a440952a9895e16ca953c3c909d94a9625d870c8fdb1fb408988ff10150c66033831911914a863f58919115520ce48c8832a53b03a4043529582a6021a949c2d1059e021a948c23106ea0d72947c2bd0da60a92940c139028e143293fd15b0e9219d43c8527b8b021a6c26f84dd0476498e11b8030a2a305a48a8487790ee221446b518fa31e23323dac7b5248a307a45fc921117d493629891388f6b1ed493d523b8d8616f43af9226a2bb03bc0434939910a21da47bc2bb07651ed63da928e91e7242447947b58f061a741ba87b5127624ac47487928ba7174c8ae47b591ee316c2ee88f718b64a5463d893902d631943da868d0d16483c62785bb1882154c298913a92731a34345816b24c523de47b929318f523de11887830d1e24e41cf8b9f11ee033494048f791ee4a7434e868f0d1210a43438621019a49fa49cc23106ea21b43c183590e3e24e491892a30f6631b436585bd249a2e7a3dad2a10f6a24e449d892b2476316c9228c1f0d6a1acc6188c790b224a423dad29318f61ed42da923b18b616f462785b918ca4a943468689246231b41fc81310912185429252a5a48a307c1cf8b9f253f04c4901c0cd035d1ed69498c7b0d86491460f877f0d1e1a2490187af0f6a4a1c3aa875f073e31b46278b9f03fe04c415183ab0655480e94e929318f648ec62d869d240649ee3598c78a4771acc93d929318f6491460f868d0d1631e4948929f164e1ac463987d50d8648ec62784d70b8a168c2bd52a3927221b43d8c77f0f621c7c1ac529fa52631ec9228c1f04620dd493d9291253e1b0c950c6ab18e54a7e495893b10da4a4c63d9245183e1dfc346868b2476313c94f871f06be055c907529f89ae24e4436929318f6491460f877f0d1a1a2c3d785b50af6160c0ab91e302621db41af852705aa184420b919f23e948ee495893b127224cc4848907252631ec9228c1f0efe1a74347868d0d121d7c3d787b10b6a16ec1cf8c65173e03343e9848f054a31cc24a923aa4f7310493d8c790b324a7635a8c30a4f71ae4618859324f54a6e47285fea533468449552978dce0aac15152958bbe1a34345868902d6160c39a87c2a5271794345868922894a463c1869d0f2e0dd4947c6b7164d4a3626985b70ad14a2e49788e4a5130e0492f52878eba1b1c3d75211919e4842942c6df0d354a0e35687cf0f454a0635f86c724ff0aa40ff8c6ca4fb12bc246527b8fa2319293cc42b08c9487620f8086a29b1b3434d514b8f16452c1b5914d05d20bac90e481d924e207293bc82b24eb0c64033514b8f161a641218245229549ce414886592322192938c425010d21a646f8868a4df134c286526d824a021a935c6af0e0d494e3619252a4d31b0c3d752678da61c3247dc8fb0d0d499636787baa4c7168c2bf521b8f161cf417482eb2436160a930c78b0b4605d42bf857d0d321cf41b647e18fc224b28ffc78108521a948ff47e58fca24ac3c9525f8f1608fc1b4525d8f9631ea92dc0cd091d494e3c088cf24a6484292cc4ad0c2d48de91b88bea4ab1af492a525784720e1c92ac0b704f5494e46687af0fca1c4c4958790a4a324ec46652118f02)) (q (ReplayFast.packedGroup 6 0x1f0636d87c0a83348d434d53578ea64d5aa0bc79123e61ecaa0ac4f1116624f2a09c4ad08564ea636b93a8a8231ad4a07c7530c5d50363408568a7ff1d2c35393fea8171a9c3c854098a661432a03c53309d950163529350a807459c908540183c618c25a4c6a716914ffe1bb8798a7fb0b741b353fb848a0da29fcc64f0c914fde1179222a39f08fc8e753f58e961e529f9c0b70d7a08d415d827aa7e319cc3c853ef926a45d29f6c7430e9235329f5c7ef1255495e1559256a7d31c8c47d53e7881e4f9607093e3a4ee06ca9f0c38d07614f7e04280810ab94f7636d87bca487133c92153db8e864cf29ecc69904f54f5e26984d11a4d4f5633c87aea7a71b6c3e153d187ea00c29e7c07b09954f3621a857aa6cf0e1c9b3537f899e4dfa9e5c1e30d6e18da9e4c07b0ab94f1e33a8790a78b10bc9d053c384620b5c1af53c18d760e743d453bf8ebe14c43d991810bfd4ef621785a70b014eee3a485310f2a24b42ff53b9916a238448884f105e21dd29dbc40f042e4a8695084a6a76b1d5c3a1939ea76724f49d8c7e10f214ebe2d887a8a75b076413b53ab89a24e529d4c3f909114e9e3a4875f0a624e969cd85fea39f0df48e753a387820f729d0c6bd016e11aa9cfd1670ad219d433e879123e61eba9cec74d12214e563a4858f2292459c2b4893d27294e6e47288e30fc245649ccc7910ce21eba9cbd1590ad24e5633e87aea727193c1ef8646a72323542b5538f8c9e14bc3b8538da3e61e4a9c5c1750702452a9c4c8b912694e1e9948934a70b10943235383912622241e75381a43e15a29bfc5330a154df6359937b8e9e1e829bcc77126ef22ec48d53758c9e1dc29b9d025202614147c153718d6a0f6c317536f921e24f29b6c8d511f94d263599348a6d71f8448e5369897218729b3c23906d54a6e8a4929aa6cb238446853638fd221040f5536184161faa9afc23f06c94d769a8856ca6b740bc812876f1fed4d663f48859056d4bfe2c692ff11d54d5e0f18310a6ab24f49a9d21f11d54d468ef8798a69f1a9c3cc534d8aa644ea8a4d21f0fc245229a5c7d90ff94d263a7862ea68f1a343d05345895a10ac2445343872a1e922d5c3950b550b0616082bf010d4d062c4842911fd4c462c49310a67f0b5c1b0533d8b2e4cee3528790a6731d0c99bc6a50b224c6499ad1df0f214cce16b8910a66310d42d0857aa65f14f42c385fca65b16c435c87a6a657145c2ad53298fc617f28ccc59523314c662698591262310a42b445cf8db6173c3dd53038eca17843df42c985920b1404352ff89da4bc645a88d0a5cf1d1429e8770a5c71a942cb9232a587135c2bd52a38a6e1dc2948c23306c14a3631786330e5a1d4c110869b04be079293fc8bf0a15122e349848aa4f70ef41fd523b91aa15a2900c28d11f547e6299877091d710a447551e5806a4bc28edc78924f547263bf923aa3831dfc8ed45578efa155a8d3c77d234d45be3be92e6a2931df493f484f855a213a5bfc789229124ee02091c8925f1b5c8fc42998d960a62494c0552381249e310931892431dfc988491f8eda2dfa48cc78322dd245e02492c2922b188497149138d624c0a486c6b125fd24263bf92a2920f1e0c94848ff8f024a32476c6bd23c923ae3c0920086bb1e0c1ae4111806e044231ec6210c79075601c81d483af00e40eb41d38072074a1e7c03b079d0f3601d83cc87a300ec1e840ab806a02aa053c035014d02a601a80a8815b00d4056412180920482091c0490245047e024811e817f011c05f40bd808e02f2060c047018107b602581ec83df012c0f741eb809607aa0f8c04b03e1045601b811487a700ec1e94113806e044a1f1c04d07c50f9602683e487c301341f043e9809a0fa21f3c04d07cd1ece3bf87b28c7f188431f4847925e211a44ec92f113922ce49788b28fdf24ec3f748bb927623b2456c93b11751f6e47f87da907f23fc41f483591fe20d242bc8ff10ad200647f8800912f23fc456489591fe225a445c919111520f648c883c902b246440a480992322022442c91911292136442884c918323ac46048b991d622e2451c8eb114523ee48488fa91eb242448348e19242247a42dc92110b522d649088b49107220c470488f9106223a46fc88311e9232e44188ca915f220c457489991062262440c8df1101216646f88589083237c420483791be20da3ecc9290fb12226494888890f324a443c481f9252207a3ebc9270fad236e49388da90f7249c43d4839924e20e2394c9170e5123f648a87288fe3244c39447ef921a1ca2343c8fd0d0d019e3f880668fd31fbc03347e78fd2019a3efc7e700cd004e3ef80128fb71f6c00947dd8fba004a3ecc7d900250d663c1835886c31e0c1b0435b8f060d6a1afc78306bd1e463be87908f331df43cc47978efa1e5a3dbc77f0f6d15b63c0856c8ae31e042b845698f0215a22b5c7810ad515be3c0856e859b1ac416652ef8f0e4bba983c4af260d4c163579304a4af1af492b51518f164542947c235251d491e3c39246a5071e1494152658f0e499214ec21b0539476601f91d88b571e142d5520f8f12483a0b1c78902c5473e3c591cea35f1e1c8d7420180a608021fdc05507f51efe3c387be8f7b1e1c3de47c18f0e1f023ddc7870f751f0e3c387c2a28b1e1c8a2457f8f1215fa2bec7890af90db63c5836c8b07) (q (ReplayFast.packedGroup 6 0x5002523c5bd0b72328a4decca10b7632ba02bc04900ae3bb218cc3190a8d26b6344862d8d1e0a92313c6b70c5d015e02b8753009a3c74313851f1e55189e8ec8ee900963c0c18e8f0d00ae18b427486271e3518b64d682fb1dfa18a4799876f14a9189e8ec8ee900ae189c799805700963c0c18e8f0d0ede29544de84e905f63c6c3168efc80af013478e80570a3f053428e805b882e156202bcef900963c0c0268f1d1bae015c28f852129a101660dd8827100e044202bcf2b2aee012c781804d1e3a015c02c805b148e2ad43228f33063a3c343b7833910ca4b2a55ac04b1e06013478e8dd700a20c8c1909323082a4b92523cf2b14de291c2998ab4aaef013478e85fb0be23c9423a8f30a3b305248ec557583860792a4cc4d329310d96174824306c955ce31b82250c5d55c635a83d90c6d55be35e827caadb03bc1d9556b87621c141d6514b82ea169c8a551818a7a1d5c8c085fea437014402781b0848b05fc90d8244aad310bc2cf857e848b05fc122836ca4371cf490d42458d32090c1228b7eaa33546448d48239002208aab3c91b0ee950163af84d32ac54c6698c8591280955969c687aeaac7162c9cf4711a5261c3e38886890e1d558635784c10e0d557e8ef856eaabb1e44aadd36b0ee11f0e2eb87c2aa7f54fc37248bb917624aaaacc93311ea1b9290dc5830876486aaabc3f90ed2148a436c75f10d955563f592caaaa705fc1b355518706511aaa7c93f11c21dc2aa6c42f241d552e3e983b4aa931d4c0f1954787160c42aa2c5e302621492aa1d1fb0cfe0d62271c85b11c2244418184e30ee955063b9953f91c22412a9ec6610d9a1c1aa9dc5510c391fc647d87f0aa7351cc8fd5537923a1dcaa9ad3a307ba0ef42915533a08e139c822553191aa24d43cb552f91ce17f2a96c2db0e7d54ae36186a109361b92a94c23106b1549e2dc9286aa4b193c15586e6a39310a48e45523895a49e2a90c1e30d6e09daa51d4a3127d547e8ac91faaa3b0b8408b8312aa3723d43735519a2b21ebaa8bc74b06e61e4a8c0d1810f5d54568f687aeaa2718ec8a054018d6e5002a88c5952a1f1d243c84da1959a3682a86d50d2a1e2d4c2c58b5aaa1f161c2ca8b74aa1b2d545b6858f16f5542e0748492a9a7534c1ee5509851e07aaa83c0d30365074e17d81d2a84f10ac36f942688df1b64151446788de1a3423352dd81c24b74252550582220cd4406c869101953a61ff83bb022653a41e65271845649c2a81c8ab094946e61ee86b523715406408811ea9ff00d406e87dea9fb036401a804901ea1fb2a7dc68f0d3211aa938c0210032054c93854f98616046aa7bc7530c6d124644c881a8917122c24854f58bf644eaa79c88f0ff153c607784caa9df1174265400f823e003c0f540ab811a02aca4453c58b4e4f12a76c6890d2611aaa75d4eb0a7a14dc5a854eb96b214c45b354278d7a509aa74c88f101d52e607b94b8a2871b8c8a154e7811a1fea904c69f2411539620287eaa3e31db409891f12479538e3b586d903fe1922a70c68d0d3209daa6fc34707590cae3a887a8864b0cac39b8324a9bb050407a94db8a0a0482a6cc42b08d502460728090820f041c39f54d781ea044aa65c0f5299553563078554a9a712b42aa54d186421cfaa67c45907b9533607b811281571ff405554cb922e532640988070225531e00480a8a98b075ca61c1ef298320e441754bb811252ea3fed2af0ff9518e0889463024152fe1738030a97b022405f54bb817a52ec3fe482181f6057c0908815104152ee95780a8a973022c05394b782be20743f947b1a2b246843d854b58f0652cc47d887312821ec2a59c71b0e4a52c68fd94afa2e20d62a56c4350bba160a8b2d31f28f2148c0969164a41348243c854ab8e9216543ca54a9826e522407d87ff102a048290ec0432439024604880b8a94f10ac2d693a0a94b529469d858b1a6152962ca858f1b05528e4708772a94316f49da549f89c21cfaa4ec5b917b5526e26984cf1a6d52663ad85370b6e142aa4bd0d1218e17cc7fe54958ce247eaa49c7810efe3672a48c7ef1235523e38f8358a91b03ec08f548b81aa034c7f05489811a02f2778c0e101ae3bc2a43c4e70225521626984cf1a71520e35387490f2552067f290910bf6422aa3fd47b28fb31ec3a68d54a8f71d143a38c44a8f34c7c29354778e7a149aa3ac233052d49ee209927aa8e7238449f5471837e074aa37d24f23021802a36c6a70f2d51ae8f98796a8d3133c27854678dae07f432654658222518e4038812a8c31b2c3db4211842249d2a2fc7430f294d3e3a4934ea8bb10a42294549a4ea1522464c7570f6515264648548a8b75164693853d1aed516629b85311a99515e3af87b2a8ab07fc19654538d4a1e5aa28c71d0cfa15a2a27c943126a493c3d986710e261e42a26c6bb0f45512e3ab9416a8931aec1c987a2a3831b2c8e0544785c60d92a22c6d70ed20fe432354438d0a0d82a20c7b30cfe1c7c1b0539589a21d5c9ca543f867a50f616d91c6a8770dcc48c54398d96493aa1bc7490f2950d63a887a2a8670cbc19451af8ece46baa18c759122150be3a8838f0f4550b61728200a85708d413d5429846a0a92a13c2350d35509606c80aca8471d9c9ee542186e62e725a4c6a51691507e268856aa83b078c18b53fd870a4ff2a0dd18b0ad9) (ReplayFast.packedGroup 6 0x178c8b242e18efe0b82b1dc13d2c7557ee09e95faab970374ae551b9882646e2183c14f060d568609e95a0a537161c94d54d3882a534aa82c13f2a094eee2ca93baa77f16ec9df53218f164c82991c055264523b61cb88ecac9b051cb2656438822590aaf1c0fb2bc557563ab95d4879b03641e656798bda575a963c533258d291e09b81b4937b291c4de40ab81a202aaa7ec13729f959de0a19506a96719e4a5945ab8fa216aa97fc4d125fd213e362884ea3af00dc8eb493b843224eab27c13b2c9d045609f8114aa8f0cf4aa355b3827e56cab3ac0d7291159ce06b80bcab73102cadc54db8276536aac9c2052b250b1e35882c6ace304f408941d3841e074ab37c5cd2a754da62e89368a293163c8a4566d883a1562931c6b524c558ae1cd962aab831824ae055b5886a56d2a38c20528e14b9635992e4a9f3053ca7c553d8d5654f2a33c76b28cd52f606894bca917035ca454ef181c63bc25a4c69f16914fce1c893f2a663171c99849278eba249a48bc135122d24563ae891480af011c02b53cb8ea64f2a8b0c6df019a0aa2170c62122c248c216fc2e105bd498e2d892e482df02dc21791db08da1a6c0b7817307b2498aa15c2bd285559ae1ce87a6acd324e449b8794accf46841ac56658cd64dc2476c75303c623b4ab8823b046e00c41708117062d598e2d492caa86b10bc2d3857e87330e64a1a5661abda191a43bc87706bd5976b2e8d410d3a1d3cb3083930f524a0c69e86a10b623372b30d65d1a821d3c5aa86a31a7a0e54941565d8d3e34f4b2e965f9a861ef636787c90ece1ef2b2ec6a716aa1a7c69e9151192a34fc3ab954918760b5c1b9965b073e2f3c947c0cd251d596e33886772961552616d833d2a9159663b5864cacaf10942ae5295844e4a52b2ac22103c9594e20680e30fbd59462108558ac9f141407d8120ac9b1dbc19c564b8ed2192aa07d40f03c959261059647837e0752a79c5e30a4902b6032805f015a53cc1e756458dbe1232a43c0f70282521ab21c217028e1faab20c6b10e1558fe34a869909250006000800302bd1fd63fa91d0822b0bec08a563d8b0a066ab1dc4eb2b4158e6344869504ed58de15c963590ae20aab07c0ed2c1d46ae22d95ec813f08a48d5409d813e027434d563381de08a438182d285bf0b7c01847fb8ff606d2a67c3bd299d58c6368842b0d5e1a6ab17c6a508521644226562d8eca4bbab15c5b1065558a690386eaaa8f0b6caa342a7a56e204405e8009023d0a8615386950541589e3628296ac4b18843609222ac472edc8a38ccaa5971acc9655621928a493ab0fc6b508d55876171935eac370cf48e656198e620ca2b0bc69f2a2d57563a19564a587176496147bf8bbe1efaacbc0f52b2d573e20395d4a9af04d4a6b55cbab9e572ab0ac7c925dd584e1ee95ed077e12228dcc3bd237158463558630ac1f116c05c560d88b60f72083c109020d582e22496098112034405456078d6a18c2b02c2630d35580e0df81eaac0306d4a73d4e7104955feabf80a8abff105c04355c7826e571aafec43d2bcd1fe63fc92cd915e129213fc08b01ba4b34af4427584ea1a3c13f55fb81120184957880701520f2c08955f989220f92afbc817112a0f82afac5fb037557ce1dd83e0abe3054caf7c4250ab155f6abe81b2abb7576c08855ed877a104c1ee55eb883a1552af4c0dd088e02a2af3c08b0151575e09e95d6abcb1d942f093d2ab9f22ac4548885255e573c20083e0abc704dc96b8120abc308ac0435597826a5324acb54bb81a252eaaefc08901a202f2aeec6ab0e1149ce0d992730671576e40388270365576606993e2abaf03d4ad055d58776574e28483e0aba308948d847fb8ff620921e6d2af1112112c1e695cf801a02a2a72c04d29c9573600a801d010d572e20084a4901b203408a55c9889602a2ae3c04927c546ce48788ef0c810c36211861323650c1e08d8307061a1cfaae2d27b2b871b5c3244097827a533204ac095012e1a6aae0c421029a146c2aa55bf851e02faabac2192ae956f641481b2ab7701f404280b900520f723f6c0370fd956e61dd863b07c511ee239847b0d3556de21086150995224e1ff83bb07c20f344448892a58f1d6c26787450eea246c456850ea58b1d0c3c952c1a58a4b02958d2b11b3d4b0696092c70b2a165c66d52c5a58a4b02adac5dd0af5121623f84850d35115e0768457012e02e2ad9c0f705f60442ad8c02f07ea0802ad7c0810106191433755ad8fd221a64348334842300e409d804908220842ad5c13701f64b5c08f51a580fe4692ad4c4350b01569e10281bf03ad569611582230c61532e09a94caab47037caaa55a1836a475408951ab81de46aaacfc03b081249d2a67c41b299d567604680bea953034ca54559b85f204fc0885599826a565e07a811eab2b10842ae48639062218c19a47a3873a1aec3e787a2ab270bfca385591808200f413e558fa4ea1dbc433833aab1b036404580a6ab1705442ae558982a6105c2ae5587902e0482a77d4ef104d56164508450ab0704844618546ab03036404580a72aff1fd40da557daa022092abdc137024155e6062848eaaef16dc269856aa9df4abc05342c7858e08ac38454d1883603b422d84caa80303b4a7752658f8a4992972c39d25971d3c3d44dd78db617948a24ab58d861d5c8fd4a558ea6)))) (q (q (ReplayFast.packedGroup 6 0x1b2c8fd5725ae4a1602be0d69517b95efe3b592eaaf7b086410057bb8d864822a8fd51f12555ee62da9286aa8721c4aa14729a9661ca448889392a8724fcaa157b7a4625bec49e54b38d0652cab34d66912315ed686a90c109d23d8a9caccaf19824e5466156838da65a0abd9c41d0ab95ec60949656af5f21bcb8b57ad8ece1efa1c2c38522955eae330870aaf53177cbd3c16b28695e9621793bd2e4b137426f97250d355e8e35784af29b15e861ef91471b495e7e257979d885611a2bcdc2bd046a49529d0c4af08564e82bccc5f92111519607a813528c95e5e2f293d2af2b5d246c15793823a1432963c11d065e4b1abc8c2db02320d0418954918eb652448fc578f892a122abc6c4cd2e3d5e2e3a786b30c6d5c0e2689702adcf010c0208636ad8b5b14b735789af0e360a8c7d18f11d55e1e3279444a54f1d1445a88e10ef61dd4327871d254e18bab7bc4cf2ded400e3b79002ae43168c2e4857d0e6a1cf4bad921b2e420c9abc2c4cf28115076155941caf07070c13c57818c9e47e2441c8a10899004e4418012aeff1dac193577d835a47640488194aef71984a7154318c4250c2bbcc53323f25dde8c484ecaeeb13c47fe90c701c2016239cc7392c614c863b69320aee72954380941caee305a49fe576f8b32163c680576d8e7a52b2bb5c16b0b465c9ab67c5d12d9d5da636b8646aecf0514ac057658e921df4bb1c4cf27f15d86341872506b15d7e21a857eaebb125430b55258fae1fca280c501122107ee0fd9524aeb700f401f8196a83f163ca0f5759881e5552b5dc58f2d755d5e20787eaaeab1cbc2c05753aaea0c9aba8c40f09495b3e25696ceae9f04fc278574d8c2e0664297971eae970d5448857498c9e538aba3c05300aa193241fc1eb107e205ab84c1c12e12594ab6cc6c12db15d160ab971aae8724c43ca57419026207c0ae573f88521142b9ec1c304015cee36086510eb218fab9cc6b70c655cde24f80d90dd619f42285735a57206d2b99c13725b955fe04580d92afd5196a32811e80b303dc09e8058ae6300dc01d84f4ae5f22ac44583ceae5b19443ac8772966f2cc4a228b36ae571ad43195729975251145d753f98c424fe20e5c2e503955c9e21a85c70afd217e45c885eae4b090411e8030ae4710d492d572183f25a32a91c3c92a455c7e08584f0accb1d4cb32571d818603c2936c1ad0356030c93655a589ae1cfaa2ec58d28b950761cb8753279629540f1941d26ae569420f82750166472ab8dc5cd23195c6601783d92d395c5e0ab835ea3f31d148fc5715aaea5c4e172923cae231dac8a395ed07f20fd4b4e949f80560b94a4f570f8ed6192ab60c7452d81501e2679406ae1b1d14b8656fb8e8a5beab86c85b11c20c0c273877aae171a141af5709907207aab83c1ff064d58ae35c962aae0b448c2238ed8a3f31d6c8fc51698c6218dc11495ed228e45a2ab4c5c902d655a243bc877214d5c0eb7990a6ae0314cc6bc53f98ec22442149c85311ea0a4c37381e727f15bfe28f848aadfb079c1978326adf718843ac96a4adf3134436282330f061a8485391e70e361c94b7956f78a6613c2b7ac0ff02355bce3c188d111ae244449c868306c1138e3a284e2ade310741ee50a78b1a5b427adc39702325b727abd0a71eae3d6a8f3c58d0852479ab77c68d0d3209f2b6bc42b2dad5bb6020803d04e91b7636e9144add7110437556e7a9ee5b9c31843c187825b9aa04c75b28115ba69e58a552dcf107c1ee56e5895a5362a0ec753283946d635791b4adc703ac05c51e7a3ce5b42b70c5331b015b7e0ec827ca14f3d6c27384eb214d3d5e7ab84e51eb15b762d680b703395b6e468856eadb3194437356d7895a123a8bec75322f95b5639a8582ada723d437556d189a210a42b756cf8856496ab66c6892d971a4c23256c98d8a1b9ab63c19d01d64c6a8bec6b50c5e45f431856c583b600c2b57d69d2d5e0f721dfc3bf07b94b369668066ad8718c431a8413077a1ad41ee56c18eb614cc3ba56bf82a2046ab5ec05507ee00c2a2ac21d04014e162ac805b270911be0ff846ea1531daca2a4f5ba1623d6c27490a8ad7713442b756b980a2013c0d743c5878a1382b5bc1f905415ad61ee95730cde18bab59c559029a054c19256afad3a021420f96aea45348a410056b184020c92b57c1e50c615ab60b48366ad571d6436086510c7e4ddc3b956a98d46096ab53c46708d6010c90c56a58f02134448756a3a4525a8631891690c6d5a7e2e89182a2fb076c8be569d8c6e55cc0f2569b8eae1d7c694525b8dbe496a9c0c86d09a616f49c0893cad330b2c358870cad2f410412a8ec6a75b08dc9d6569583fe1daca7183270c9e0cbc3b955258db20a8ca928648ad27193c3735691818a122ab47c0b70335072e11e81f903955a362e4968b8b465a240bc857d0afe137c21d8030ad13137421c857aa6cf10bc05b86bd08d9136e3b5813107f24ea4296946709b648d2261c2dd26cd12f626184bcad0f528c55a52978db2538c0ff864f252d5a169c69667925619fcb335683846a1ac434d54a7895a529a8dec6b1086a46f29aec4290b224d72b40c6c50d963542b3fc77f0d9608cc1cf88fb10e6234c1b087270add5506aa086e6acfb213449b538da71a47ea95dc4c7257559eea8b9299287554a616b83712a5146ce31091b2a2cb) (q (ReplayFast.packedGroup 6 0x14cc0b581612e16169c7df97f3126222d447084f12d820cbc5568c1927720bec17c94ad103e3912556c8e12d820cbc3a28533099e22d4278816b0eae1df41cf8b9906e60b5c9dc82fb295a600c40fce250e7a1cd41c8975282c30d6c56087572812154c7b28b0f23ae133cc0a853302d6157c3be87450502603c2d38aad07423064642887d2fe6207c49881611bea4ee2556c533099e1df43a294352fe624c445a88e12e6213c427696c123f204fc1e5864f042e538c630837305ae4ee4a1898031ce6384455683a92b4638ba630cc612a0a03e4bb25435899e1df43a28c2b06e60b5c3ca893111c250c48fc8d03ae92340a8ebd8150e8a328c624839f06e605ac5ee8795126224ac47091592fa6475a9e3c73d297e10e42c151d78eae4a1cbb697c09f7f32141cf8bbe961f3d94a04855315820d6c6eb874505da50d426785331f7e0e3419e816b07620eb43ea86f50df61c1416582c323ae169c9e38b0f073e3214a1f97f3021624c445a84f0a78f1e547dc93892ee9475e0b58789033602548a796e29f7f375c16d835b0f1216141c6833d02d6066c1d883ad01d61f5437a86fb05960b0c04a80b9277a46d43978247038a0c427b2d4090aa62b043ab835b0efa1d14b5698172d0a133c2998e53278e16d40b58fbf201206ac8ec8f6523ae4ee4498893f292b52543c8568599463124c09837305ae1a94b4297f2b02f0d6cc0ac5852e15604e6518c4919d60dcc16b816b277a133439456ad9bae50242a98ac10eae1df43a282ed071a0cf4a1a84cf0a6643cc72990bb214a1f54b568b0f0d9647ec49f88b511c224448fc8217301e161427880f92a09603e1ad970b82d65fb2587cbad06ea2c3c16583acad5b0b0c1d65435ae16328a9e3c7570efa1d148768e53282e1ecc2d386a5127e4ee4615538f8762466e8cd83aca34f1d142a183330ee9434e0b9843b0b052b16a22938f2aad2b061ad8dd7158205d46614ac19bae50246b6875b0a66133c2a991a715822b143be874521a631a41b982d70f2a24cc4988849116a2384488980309e213b4b6091f90d064f1aa19c2172a0950261ad93958bb2458a8d3cdd706b616142cc8d0b085e469c6b6939518d205aca1a85810b6a1cf439a9409126245d45be83912d1d502626788bf11c25024a1996c0a72b375c8d38d6d0a66154c86951a98d2a49528d3c35b0b0a45ea8cdc2c30fa90d6e922835a8c831b1c3204b3587025ab2271d1972336021a1adcdd706b6138c9ca8cc289c72cd41ad8dd70e8a46a426891a70eae4ed42da85bd2e1631241b982d709c61ca40ab839f2f2b06b40668bdcae170e3419e83ad07621f5416582c316c22f74945c37504621a9c94551a789a2154c3be8dd70e8a2b145608d6d0a661d6c8698c692e160dcc16b8795234e24cc4988357109222d44709803122213c427696c123f24f1e1c886731c2204fc17d840b06622df4ad18256a1a72b04562838d067a0eb41d887d505961c04ab58b7d06ea3ff484f90d3218e49060a1821727cd46a659a835b0efa375c3a28d8b1ab2133c9208c5506e60b5c3ca9795235149066eb8d8b071a0cf41d683b10faa0b0c9e3839f17d12cd61ad877d1bae1d142c78caf1b1635643ab84cf166a31541b982d724821ca4bcac931073e23849fc8be92f2a47e259acdd70b1e362c1c6833d075a0ec43ea82c317d20e7c59a53c79b162fa43ab86cb23f624f43f097fd2a922db259acdd70b1e362c5f487570d9647ec49e87e12ffa5524a86435b8eda375c3a285e30262586c0d581af02ae603c1ad970b0eae4f1c4ef8c19018a604cbf993ff0f221e546428b350d3a1a7c1b780b7197a244c36882cb095e5e7c3159640b0271344098876d0efa1d14498892b24a25aec34087ef27720b5429791f5065a53cc1a283ed236d4f1e9e3893d09c60334c068b98ae17330c2718c68a78f487c3f093c72d75138e1b982d70f2a24ac92891a12e165aea1adc77d0e8a32bc6c58c550eae0dcc16b8795126224ac8d0835b06be0e7c341823117d2138c5b6832f30230e4415d83acb01f163c6578d8b18aa1d5c1b982d7248224ac8d0980f0cfe0d7a920c2d706e64b04a8b91752481603e9609159234247ec1af839f04622fa49f9950cb01b0e7cbe15241acb654341cf93f317d105d60ba9240a8670474a19580b8a4e5624296580985ae08cc1af47c38ece1f0ac03c75b0a66133c45f88e10a164e4c8fc5805a3b20652c01c745099e14cc3ad8e4512216006328972d247e1b9abffc5a726cd5ff61ba9482acd30dccb3453eb85ae4faca8b57fb97f65fe611a82bb08dd5fde10d82d2afeb1db426b81310bb2149abf9c599267552fe17294beafe31a6421c843b2b2200c2be0d7c11ac95fb621a97ecafdf1ab43e287a0afdb17742bf41638bb2058ab62d6e72d89175e26b85d70b055fae0ba9176862f010401f8316afd316a48bd57e7abda5a723e1c5db27a51d963b287c2afcb1b1c17057e3a6aa1ecabf0c93526755f6e36697daafbf49440ab90a6a42f485c47557dd8cc25112bedc6612cc218babecc0cd05415f5e6858d8b17fa5f54b888da6afab13443c087452862234447597d38b6a460abe8c8d511d544467bb913909d24442be7c5a50f515f36488921f28195f2e36884af0e151ca63bf8728af930e245ff57c78b7a4eaabe2d2b701814e564de9394af87) (ReplayFast.packedGroup 6 0x136c18694448e5305841898395259616a439447ad82c235b41898a0f0f5929bebe48c84941f0e5496585b10b0a1d3c35996e725062ac465e8d052aa20b8c9af842926422fdc6b386cb27011eb61898161072a1eb40ba85a92e1a32f23d6c3130e53491465743139ada29bc1cf8a8d06261eb4bfd858502c216c43a2875715222e6416b86c30dc20e543c2874f0d6646b4b738a0f0d4210a490b93810b6a1ca4556898f17ba2fd409883f909b606bca7980e92b6d2ab62da8aad2ff25c42556d29f1ac91ca621484d10eae1dfc3a28da728620d5c3944a6faff616146b6877f0eae1d14546831309a205843d68a9117320b5c55a893f12221a0449e921f0ad216d42b781570d864e0445a973103562ab40988a6e97331b0c1ca92cb0b0a16c46158429242e4e042da8c49026206ac0d78157019a2e641cf96f895232a3454883128f5b2a343d68312951b45540b04a11872a05ac8c2432b87360caa507ca911ada1eb436184d102c20e5496585850b620d2c3ab877f0e8a30ac5078a1105ae2ab47df8a8d065e318c49f88e12862340c3b94c638f5e21b42da929f19d52a360b0874f25061acc54683ac955b0b5c26887570efe1d1455a893f127a2384488921f234e1a0431186251c1615bc0db815902b62ab2548cd6d0f5a1b0c2688161072a4b2c2c285b10e9e1acc3ab874505b60cf4aa4943f021606141d682ab1522318c6c192170b6a4bc455a839f23ea5e52978c941127e23d445a86e7231213d26c1d1f519d5318e26887450a6650544364a918d461a845a347ad89a235b40b08395259616142d8874f25061d5c3bf87451a0a10a45488c6305ae360c1cf8bf725e219e43d69537922223442b452f18852485c9c085b5253e359a6c1d7032fc6055c2da85bd035604c46b34a9182c24b2c2c2874f250613443a282db067a50fc8fa810b1ace14cc2de862f89e24bc42b44313862635b4a9b8d850d8605841ca87570e8a4b2c2d88cf70d4218bc1cf8be915220eb41978d830ee6248c48d88f522b21b943d784950b6a45a606686df24b61a641524d838c9e1944a718d8295230584359874f151b0aec8b496552aea08f48b0462faa6e36140b08395259616c467b86a1062631546b686c30eae1d1455a8941127e23d447091a70c5e133c6ac8a8d156a24fc470894111ea1b0c3ab83ad30020cbc6c197872d0d2a3615586e730025e22317cab5127a21bca948b6d128223d449f82d70d862a4454687570efe243ca188d832ff22fa43178e2b055e0ac4b3096870cb255547055661865e0eb2317c6a105561b9c3758e0b0cb6196424f93e2862735b4a9b8d8502c21d14b158cf70d420e5416d8751067a0c4c36186b3259606141d682ab2cc6250449f88f511c21b9cc00864f1b061b5c317876b2cc1598e3618757156a1ebc1cf85b523062fa2a9bd76d02c1369e3bf8da6a54f0be4b604da78c421b1c3f84d6d82c20e54b3196850e8a0584be48cc32eda36b43c183951b161344bba8c6905ae369c2a98d6d0a661d6c3a786b3259654dc2c285b117fa342c11986c508521a843f88e451ca60d3c8538df511a2061495382f91bc1369eb428d8b02c25f24661976d1b5a1e0c5618ac70eda04c4bfd85b11a161a84a9b8bfd04661b14bea815702ce479c3108da70bc60fe42969467263d5f562f181aaaa6f5a140b097c91986362cbba8c6905ae1d14bb68dad072a5f541188b7d2ff20aec6d383ad0eb21944b7d832f2a6d5f56b4281612f92330c2d88d0b1b165dd463482d72faa055c0c4887706e22df411a82bb1a195f560b086b30e9e0a046858d8b0f0a5f5cbea97f91b4d5fee0b097c1872a4b2abd2d1f52f43178cc05577589a25a143a281612f92330cbb68dad0f060e54b1582db067a1d4468591f506260c441d6858d0d424d5c2a98d6d021607341558b7d0a661d6c2788231116e22c445c884924a2095c853834f06a2394c47e576d872a5d4e3e791acae1b1ab43e787a6ad5b0b6c19e8326ad0b0584a1ac7670f8e4f72a04d6fd2e594f8619e93e0a71f24f44379528a4ff198438452418da61e2435797a4a3af0d141da4ab987220b2c1d9472991a2429a0b0c1610e52375c6d9924519820e7c5fd8ab91ecb05ac712c5dd23052ae60b087291bae36cc9228cc1073e2fec55c8c6705ae1d5c3bf87451b1213447128d6b0a6616f47b2893f117e50c4bd0850a9ecb16f443692870d8636940668dab03fe38be16182a09c4b05840988d8909a21ca455c8c671bae36cc3ab877f0e8a0b5c1cf8bfb1bd2389449f893d122250c490f86811b4a15c42b481ff29c60d3c192864f065e5c32712d287249636926f4c5b524053186171838126bd1ca60b08729248a3302394cc6102c22ae463382d71bae36cc3ab877f0e8a154c6b584cf0a661ca4729837112222dec49f91fb24621b2cbfd8da498c3058455c8c6705ae375c6d987570efe1d1427c93950262362426897b70e5236941b88b7b2ff22fec36591fb127e238448891a71c1637a40db8b0fa566048a55ed27f127d2ae60b08ab92ee2330255cc161071a0cf416d8dd71b662af455c91f5271e0eb41d885531ad62fec3ea8533073e55ac38090a52012439492090f09583169c8bd4aad8fb620aa1adc69504f505861ad817502c1207e355862e82c350242a98ac10eae0d6c3be87451eca2c3cc0a91d7099e))) (q (ReplayFast.packedGroup 6 0x107431a58db8eda04c419489e913ca178c1f681af018a0d1404358d9819a178cc6bc131035d6356066848ca7631d1434f858f276247e2c69d1f928e621b2c68c4d72661003e40a883d001d633e0da98cda5665662c65d0951eaa13a484158c9a02240942748f42b18f134427658c58cd60f72c61c64f0c65630621584af08c94db63c0934109a64db2935c4af0da249aa942c23f25095f8646a97e0aa4323d443942bd846a0af41cb9520b17f10a447d58bda3ee55d432443d5885a0f52b8cc6b52e3146d63c491b4ac9b085cb2654058b7250122efc7c90bbd5eae35597aaa9630e2ca5851798b4645e2320c75d0c815fce3a497f2af3f1abcbcf57238bba5c8ac4bc6ad312d62ee8d88087009e122a9dcc747277162ce1a398b2b0930aecc2446ef8d42126c45088f53172094c37758b98852162422848f7872223da923c58f0b3233ea2efc5df248d15f62d7816b0b9215f2b35c6bb2cd562de268858f281a1e643398675122223448ad536785964d9aab0c4c12ac162d62578488b167089418758b1872a4cb2c57c6db0ba562b63399516b1570dc45c758518fc661429e6c5db279962a63e49246ae6f037cb9b4751873616bc3a858a78b5e5c0ac52c6b90655621629e8745121e6212c51c8e3265d628602680490a1d627e45a88e11a05627626884cf1ac5626e35996e6a6cf495434a9366a3535bb43c485a7235162663308632b12f1f3ca1755578b8a135c21a917b2aae183c9d453c980fe4f22c4ac0cd02f9624e2c98d1eb1232e0c52a8c70b10f1f44c43553f8d821944a9f53478c9e4d1ac47c6c10dc96236438835eb11702dc13a57778d661d3c29e8745116a2384bbb58898792193c9a453038f964c0aa9fd53f25cd621e2d7937aa4b3172c92c58858fde24744589777aeee4b9ac41c16b0351518e07a9462b10308cc1ac538f82ae4e3ac1ac769306961fe69785371a41510e437921f288561f629b8d2ab0f7031407858798da21232c3bc0cd034d61d63919310b0e7178c8c1587189361a84375586f8d861b92c36c0d927c561ae3508b4caf571b34bd558698b16165c5a258678b2a2c72c32d39b0bf9525648e891b0fc24564a4a5863892a17f2a0cc6d12831160e21a8582ab0704ecac158298fa660a2a21d4430ae161860b58198b04b079c15056cb8fa66092ab0c61b0c3e1734ab096cb0ab1617ec238bceb0bb1e0c365823311f51d463a887a4b007600c438585ba88a33e2c2cc5e32aad615e391856730ab1e0c11886a311f5614e06f93e2b0a3126c2fe584f896e61362e8861aad97054c1d855618d5e1304212841d2d9655829aad3550f6d612e04896e3086e123ac18c4b7306160be2d1917b305d0e6635d8398b09308d413b5847819a0aec36f9428b08b14dc2fe584388221faac20c38d174160fe161954ab07b24e44a2887511aa134c2de87b7307719f42b85829898260a2c18c5a3306160e62dc9310b06f5bcc2b7583587f214b2c19c6d10d5e12bc38383a90e154d1e35687cf25d115f62be857f0e5e4d1ac18c5c70c3560be2d185c902d609ac30c8151033160b613581530c3160ae240869ab0531abc507426b8c32594430d425f84be09ac34d582781fe5afac12c2cb0d624be2b37c5cd2cde18742a7929287e3199c3b486cd07e2191ac11c16b2e4d504e2e59412b043055cb4f581f82ce031c0d6574d82ca04b40d5538fae9a066c24a938eb02f02c40b3819aaebb1dc4372852f2eb910c6058843108d5486635a9219302e00c2c0ec6d7091160063609800b037194448a58198b4645eac0bc3d908c9340e3a28d02a6a74d4c45e56c58d561d4cb62538dacb64e32c0ac22f055a0962be7c01f2f9d5b562ed84352daa1efac09c6b10e114d9e357839105964d9c384527f8d9a49fac07c7c92605547e0dc8e1ca6434c8433986792a3e1e428d4d1a902dd4d9e2d380b726ce18ac489580390b60c02bfdd6bd0c995f8e3a793aeadef1d14b7b57d78d3e1e42be7c06d02355f3611391caa75f1ae49d7579580f60b4abc4d21f09a215bc34096a487ab12fc1ea8464aef31aa48f3577587e60f1abb4c051009e069ab8ac043007a11b2a58c2bb29614e3e0518450951b189470581b982b2056c0dc45a5a71e2ad22bdc42f0b4a2a34397857aae2316a4b81c3952e195b460a69656ad0b0e548d647db8c46189470881b98fb606e2a06c93112562444928940c837320ac0dbc1b700ba06e2b31c64f0d564ba2b30c16b295907ee11e81faa7634ec448e555186ee4e3293fc6ab24fd52c611a9520a9234fe4498541584620dd4bfe929906b14c863be890f122224f44989494a5e3194431e431382621db4397873106254a7e3ab9268a4cf1d3c31b97152d392426484918ba31621b28c8c6c310d946263c087af127e5f3449e518585ae3efe3a284cf2921360e8b88ab49adb57b46b2c76b2ed1340e267977898c70b5c1824bf791c222d43a2919109ed2fd68ec81aa97330cbc1da4aada3b20c92548c39f15692a3635c97ce94df1b343b59806941f0b0c93347298a66133c3a288b511c21ca427949e185ae1d5c3d6c39f0d9608cca584729a31247e2189d80b23e905860b097c90e5235b43d686c30eae058418997fb0b62161453792170b6a1a842af83950e8a27844ef89bd235a04c40d581af02ae0314b6888d311a223d447098011976) (q (ReplayFast.packedGroup 6 0x1d5455b8ab30d2a25145fc914703fe08f412083f72ff652fc09790a8928b1a643ae8da30ebe35a438f839f0d9648b46d496671272251492785b52751599e118952906b231941b783750ea64a0c6d7522d873e1a543ae8da30ebe35a4b33922cacb71a543ae8da30ebe35a43aa8ab71566596c5fc914703fe08f412083f72d7a52fc097832cacb71d746d1875f1ad21b0c3aa839f055a596cb33c1e72f0e213ab2dc6a32d5a1924632864f2a52548437352c3899e35a42688d87084e4b0a9c6d65b271a599c3c9592fa28e07fc24182a0b25b64346d885311afd0c563a98041007e0c52c95c4b12af164a616d8cc6b24f10a48af589f8d56627ac5ac42b3169622e1cb988ab24b327c1ba8b5cb2471f4c30e52a38eb64a8aa15c6b128555d3e2a1974f0ef564860e28246b23f11940c98468b23b1b0431f537f8eb64dfa8f0d1e124b5646e1cf91fab2331b44244591786de642a434c25d01b6095a300c8690c02037c06c825a90d3038c06e825a903321a440c59118e821cc43979910b22b1d043989694b2274b7c2535397a4a24e5aab0c5ad2ac164468fa832f0eea643e297891f3219641e1cf9906b21b14f40b052e1828a0384970590b867a0ec2c84c3f309112b162e58ac4b20f08cc8e059058d861b2c5e951818d964602c81d44503e56406a718be4b1ff24c4a8856918bc65a42c7ec2c331f70cf41d658f9a3e6493aa34c53128d163de1cf924eaac31f4cab0548fa49e1ecc33f948eb1eb1a6423f82a8b1e70aac15258f18b16163c69f58ef8b1e164467158eb899e63aac76c5d1091563ae29884ecb1d320d443358e78b46186ac72c5311af9638e2ee913aaf8f1d7cbe358638d86493ab13c22f055a589a3dfc5cf0f7d24b649691988f7f1efc6c358598b5a436ac1cc4f101c260d607b97ef827a576a9e8c6d703fa123c24480c927a15f7e3ea93e0af631cbcb7ec16b277918fe49888e1126623cc3ac87410e621cac31f96fd0ee52b163a0872f15895e3e0989834ae4f055cb4655b5ae46184cada56b58d3e54429d4d4450dfe4ea2b48d44530b25ec4c1a568da14e5a268ef97f2abc31cc43959706a9471cbcb30544f806e00ec27b53dd8e622cd29d2c3f30a594dee9b597f2a6f35fcc49597df2d3d26b606689aca69b0cf41618c86924f1d649bc8926a66b1b4c161870aa663146c2a952558eb21a7c328955c91771a7cb9d88bb0f2148de39593dc99970f7c0f38640998f0cf48fa4cbba46e5e12658c75729464a7a652c33d190d325e8ef8570990f0e341d64baf872a4eba508d29f093646524f4c5950e9214f43ab93a493cb0e44165925493c71a942c4871d0e264cd498847cd8b1247fca2787b311aa1c74c1c47c591ca238c90f915930721c743d945a1884657820f9cc9713c61f1465d81f30b56321a0f9c1f3198d15f6361938083e707cc65287c51976278c5d7857d19621634359874f1a06247490f8a108afb10f43e28cbb13c627944f485c90b425a242be87cd0d661d3cb5a807f01065a340b5832b25ca009c01580b90236065a662c435312915f63e28cbb0afa278a5d7c1f30f8a32ec4f18baf196217242d093310e7a1cd4c7087d104d52ebe458925103e632943e28cbb142323ac2de972693cf16a49bd47c583e632945088cc50da21f142da85e50bba332c658875f09a64d0421485892702234492886cb117e238c5d780cd13ce142c2fe83df092a635434c82c30549279e0f989e7194949962fe83df2f1d1f1650885e713c607cc6528cc70a6e1f1466585bb24ca32c464b85530b2616a489a526583e632943e28ccb0b76331c3ad853714224d04214858911a24e0445f86cb24de2ebc08e92028f8b07cc6528cc70a6e33144f185e70f8a499439597ef2d2232c42db934cad2316a44f14cc583e63294662986311c645646649690b0c72844662849b03e6329464b85310b2617f42dd96919bae332a664c5bb18371d7c9344a1193c6321c5088ccb0f8e62c2508ca1122b2278c64386b903e632942dd875f0f5e49a43658cc5095e2ebc3e78a0e9423321c4f18c971836161c5088cb0983707cc6528c970a62133c47188b113c61ae460d84ed079216c46648cb10b6e17f424a92789993278c2d886b903e63294bd4842f199611942dd98629837278c3a6962b1835278e66489e32d2232ec2ca8c9693c73324b488cbb03e632944f189e78a62325a4f1ccc92d2232ec6eb8ccb03e632943af85bb13ce278cc7185fd0bfe125407098e51236331c3a187710eea103c10b814327c5639666496911976375c66581f3194a1d7c2dd925122b21ebc33e86cb11fe2ebcb918cb0b1c74e6c3a18cc6ad235a44b93d8af1995174e36785d2ad2307cc652875f192e5a44be38cb0ad23325cab48c870b325fcc49888b511c2168c0f98ca5086a172464b89e513d25c9cada968902f21cbc39e8735233a6384b4884b30c2e016c66384890d12340ab48c3fb010e12e4b4858e1824a0d1419453378b7a4cdac6fd15924d163762dc93aab1b716e490b52718b7247c69279149127907ce09885e313ca27a40f991f1247a0fcc17382e531b507ce098876d0bc627944f49271043a07cc8fa873d05ce14b41f998db806206c60648167036149c6c6c81310eda178c10082e50386636c292852d0e5e1db409882e50652054c2f189e513d206bc062808724e2) (ReplayFast.packedGroup 6 0x279e1ba8231073e2516365871883c7279cc238c07124237044a28c73248a3334bb58d95087a10a435285d103c6617449997f31a99078e5718ae10c4236d40f193cb14aa5ba436b86630cca0464af6921d0866542cb09494592423704bb58d95128a16444f3d4a71a2925169228ccd124237043a59847180e0e7cb3449218b5e5f02483c22705a5212e35395508fcb164499d47bb8e6a1cf4c7047b7a7da1e523d2d16f05450d8692787b324621b2c3af8db5180e492c6bb43538b7a134cc1e944306c224f433f87b6857b10541fd42a385460af46d742a385460d4a2bcc75d0f6d138e39a85790f75113e0fe965885c305ac2d489e7072a1a34baa87a485470af46d782a32eda36a2151cdd71b621b0c69f844f1ad20a8c46a9245197e2adc55987e51a0e10a447590a70d4216d40ab987317f208cc1cf82e109c51f9615e8daf0f7f0e54bf1466789a24e72271cda307f2519c36b9691263e115621b80c90925113e6eb8db10b7a0af46d782a311aa113c6d487cf31622512227cdd71b621b0c436893f0ebe134c15e8daf248a32fc3c18395089e1a042148d072c564ebc63287412665113e6eb8db10d860af46d793810b0a4b2a1ccc7e506bd0af66eb82bc86fb115433a844e859b1a942c8973e83c70e440f193cb14aa0c3cc59841f0692021c16480b304e90af615e86a716f21a94683869d059a36a46d89245197e2adc165837d18ca1d2c1c8979b23522fe46c3839f31e259a21becab7156623b215ec2bd248a1efc65f42bd859a36a46d89245197e0af41cf8bf92ef6368c1cc837d0f250e663ae86c7248a32fc1cf8bf90da60b0c499892b22b21ebc2da8399045a35ba1ccc6c70c42491465f839f17f21b4c3c18ab7156623ec213925b019a12d425d84e2857b36c415e86c71b461b2c5fc82cd2ef636a215ec2cd1b5236c49228cbf0e3208cc1188bf916f20af4495915924620e6215ed245197e08c45bc823317f2545c15e42cd9b621e3437087d5059a199c5bc4719a3ba241c38c94ae8ccf491465f8375109624f43f086669097491465f837504621b0c34f8907073e212c5fc4907a3f61c4c8ee484ba48a32fc1ba82310d861a7c55b8ab3109624cc49588f52342241c6d1876b29c6451c94b81ff0832596cb56926918ca16d416b835f02ae1994936490791e6491465f86c3156e2acc31092870b6a6154213925b312a11dc1ef8415232e190416098249097491465f961727c231921b6d89519964582166cdb10d3e491465f82cd18ca0dcc3a5930106d90b366d886c30d3e2adc16d82cd126623d435b8a550c9e507437342cd956e2acc4768d072fe634fa151d245197e0a8c6d782cd0f7f0dcc632837510950b363df8b79054636bc1668da9126a491465f9617235d1efe1518daf126a199ea418d3e85470a8c63282cd286a36a46d886c312860b6c6638d6910da0d4e8aa8d868547199c16694352d0a36a46d886c306a6250c43a9245197e1efc5bc952906e20e7c1af8bf902ae0a8cbe987ae8f7f0b34a1a8db11b52250c9228cbf1a7e1d343df86210e36368c8fe839f2ff22fe23dfcd3f0f7e199c1668da9286a36c43618353248a32fc3c186a10d0e10a46c385a922f64b0c6b4875f11f9199ea1a83951b620d4c9228cbf0f0608b4341823304622fe45bc82bb0d7609dc69f915503c6361c63284d10e9a23f43ae8399aff2368a1a9d245197e0b5c6328353069a199c6d88907073236ba483d245197e0d4c1a6835105ae319443a8907109755245bc4353859a248438c893506a61e4c6d74399871e1f1c8d6435387324fbc5bc9245197e0d4c166892105ae31943a982d510960e3c19e916ca7df491465f82d7235f552463249219b521a8c34f86a116f236bc3dfd2631a0d0e663338db1126a0b346d487190e1236bc3e38935059a36a438c87091b5e199c1cc8db08e131a7c3c94399859a36a49228cbf235e2fe436282330ece0b5c63287250f060e645bc86a30d0e1c24b158d068e1310a43df46678e3e0b346d4894323f90af615e8c64859b0b34bfd97872d0a36bc16693ef18ca0e3491042cd97f25e1c4a18875248a32fc3de8db10d960e7c1668d870cce599c55c8b788ccf491465f82d50e3e0b5c3db8c650b7a0cf48fa8d68859b491465f87bd1b620e7c3658233128621d449a8783059a2de4a94966718ca1c64392871f312e1edc6d785b50d4e0dd448386870f32055c21385850afd0b369228cbf2f0e0b2c16682d718ca0ebe19e838b075d0b369228cbf0f7a36c41cf86cb2f0e250c43a929102ae0b346d186210eba24842da8583248a32fc3c1872f099a512447e8d3f0e9236ba166c2cb0d621ef46d8978712862adc55986cd0e12199c33491771ad21d7c3db82cd0b6a021c09281aaaf0f250c43a9245197e1f243e78db11b5e5e1c5fc839f2f8650ec389871f18ca4a2cc4082db067a2de41b79356af0f5e1cbfdd84716f15e1e3e78daf126a491465f97fd1a7d0df63a48d3e86db611c5fc42e985ae50ec1b9874b3005090e174824306d90b8e1718753067a0df418856bd87b211b2ad2c43d0b654ea68ac925109a616f4c1d886ca73f1b0cab2522d89a616f43af939ea4030a4490049459a7e23ac68346958f125692151c75d1b46451ca7184190db207fc3af8d69156e2acc34a82a307560b0409483248d2b1d746d1875f1ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x94484f83ab20ed2a3e01f803d00823d4c7b78f4b1d2209442ca896f07262bfa539c9c900820bec1ca90530b2a2bfa536c36f062e64f44e4837112dd28e601e8043147128fe06698f09473164cb8291069443626c4f94a078eb21944973431585b60c52374c64f0c691b762da86dd3262021c5038a63140e64c40438a210dd228fc2de8a38948b033436f82a505421a640ff82bc8dd3033400d85b52e46331424a83fb0ed6538c0ff864f22c20a841168235047e0aac38196ad1472274c4d58955149e16ec16b83710d861a8c52286e92d3e5ebc4814a698b5e1f449a14a07940e28860988de894171cf4854495b92de16ec4ad4a0794d264c40438041008616d436e989b14162a1c5038a810d6a5b9c31994f70c9e26bc2ac8a7b144229cc33786c725e618fc8ba89569443626c54086b52dce29ec020804329ee26bc396863303fe1984af080cd2d9e509c15087d5321a255c1d2837721a9282ec988087313629a402080430b6a29b42dd85bd151e1b640ff9161019a15646d7868f047e5b5c15096e729ee273c5058a291442269c39795e106e656d429983a521a92a3e97d8dae94db00f402080430b6a1b7451886b52dce18cc57b8a6d2f3e19ba536c731228e578485483df258d29a6c988087003616d421e8a69086a5c8c15e94e30cc2132c0b5969e94d3626c2da86dd019a2a3c5438a69150216342dc874914da4beca7181ff0cc2193c15097bb14e92a3ec4d85b50dba2a3c57f8aa50b6e2b0c97d94e30cc2193c57b93b115d52a3e066989b0b6a16ec2de8a8f153e16643a492fb29c607fc330864f05422a64bddc2ab2f754bee066801b0082010c1fd82bd25f61a343378632a6f74dec8fc5255b21a4952c9fc76d0ea60b6c34a459f807a010c2cf593d85765bb2c4dc74f313564ee2d7966ab2730b6c19e8314b26f0e74c9b43178ea60b6c18b5937846a1aecac8593585ae4f4ac99c053009e1a6434982a8b2630154029804f0b6a63c636f963f05515fde07397f6b16702141f782008b9f1d9c2e758aba8e65b02a4ac7570e9252543b9583d89d6565ac1dd17b258157e64088120abef57e448b486390c6569a02ec05d00c257da1e9c59107a557deafb8120907f20fc08f5825900e600e41381b6837b037c0de57fb880249d2be9c40524e95e6e19e91d8af0f08ac90e573fae6a5672ac1c0fb2b055c5617691d8ad3b08ac8e55463826a518ab33c8411005596e2b085091041584e1ba8798abff133c27a47fd8112577c3fe80a68ff31fe4b0455d181b2578a5a3cb4d30d22d1aa52d4a51b4a35242c38d90aafb04dc07d957ca667204499955678e0a53c2aa8c4210ab5542e2f68a46a9cf0544aca54af8a8e64342a554a18116036c053549f923a1dc2a2cc13f041e0bec19a53ef81ee4fbaa21c4f9122d507607081b490c3218419a53ef827a04429f6c6e7240e1c229e9c31513914e7606980bf26974adc999c82503654b569618cd7315631f2968d4e72ced4b0e968837706ea308a94ed1fb1b6549f6979896ea4cf087c10042b98426037c15c52618b2a165c673524d8b12367a909c2fb2a09483e01c820f2aa947ee8fd858b25a947ee6c585971a01477616b83730601452e8a582a2a35f03648b6c13d0365452e0b08d429b8717342924dc188424aec2ae4db588424a726d8d287242619026d7c161054536a6815912f0be644fa6d1d02b227217ec8974d95818a06ba6c3c161148935de0b48d689adf17e42fb91289ad304c4bea4d678eae16e42c38745321a4e5cab34d4db21a1dd269fc395275e0f7268ac4d32941341e35287430ca2556499d4ccd8e864952665c07100da1552663c4952c8932fe3688055009e10ac93e46d58daa1d8cba34cbd80da01c42ac44718da21a34238870698e7105c2108488857b496c15e989498cb1b4421a85dd0911301e02095d0970b2e142dd85bd1b092e166b385b91ab92b8602880550a59167e2cf84ad08cd2ade57085b5156e2e140bf85b524360914603917714e9301e2da817f243609142dd9261155d2fe69a580bc970b2b84668976b197a16ec9ca8ca696f31db4172873e95c705ac9074ae182d616d4a56873527a52ade6688aef15d609123fdc0890ff52ace02a95fe8f6f1a6434797148ecb1654926457b8702452a1b0c6bb0f51078e1b08d95272a078c1b085dd1b29078e6eb8dc303c635dc2dd83611b2a179c6a6855328b21d943db91350b2634541ca857a8f6f078c6eb8dc30b7651643b283610b5236523b2c1e30bce1f5489d45d78bae1a4c3b2436195c22acc6e181e30b721edc55b8d4d0b62345447588d512864a1c6da83610f0a157c1cf8c070ed65fe48a381ff2bda5ab4359874f2d3a499c017949e956f5f043db4ab3a86a1ede0f187b70b7216dc6e195e51aed1ede0f18dc10b16179c55b8c7315c62e146eb8dc30faa491466683730f6e0e7c5594ae3956e31cc6e081e30b164ffc49592510e962b8c6038dd71b8650149088d7702ae61ca571c3770d4e1d2c6eb8dc326022b869228ccc956f37046eb8ab71b851ede6e1836123e61eda559c8f7180d078e15181e3315e370a0f1c2a31566301c0f196cf1a29078e1518ab3180e24846e09245199a078c5c2837504625dac6ca8591156e31cc16b93ff12564684c10835e956f64a46a697c71aed2ace4908dc103c62e143539245199a) (q (ReplayFast.packedGroup 6 0x587418b90588b8b01dc03a807300f21b7418a82790eae1dfc94f87af061a293c56586790c9e1dac0ff903b24965ab44f58a75230a26e2186c0410086538c56586ab0c650bd613c8033062a01d4039807700f20bd44aa92f3327a293c1b786c30d3e1b74aea42f585ea0e04b0e82f580660bd41b7993d12a20c5c95642f5862a00cc13c87430eae01d4039807700f21b7417a830d0d861a7cab2430d807a0104186823525e60aec5398a18861b00cc18a82790eae4eac3a1803d0086254c4ac8961085e1abcc14846908da361cc8684950b0a619217ac07700ea01cc03c86dd062a00cc13c86a52baa1b0c36382f512c25dec4af42f5862a1b1c36192f32ff22b2a13cc03d00820bd44b2823505761adc13c42f580ea01cc03b80790dba00cc3538a530e920c5417a8793125645649438ad12ef6078c60d924b14f50bd61b78377062e26ea019c30d05ea00ccc9b8953007e00f41ca85b103390c3617a8033007a0104514896b046a1af415d827885eb626c52d8af1006628a417a89f30702626c52d8af1006628a417a961d13e50bd6c9c89c3062a01d4039807700f208c41b882d70dba0bd449e886f06be055c18a807700ea01cc03c86dd05ea24fc470893d0eae1dfc01f803d061a2b5c0cb94e30b5a193c9738aba861b1d14b7d9431153e13349de42f5807a010c94f979f15c9093618b89a68067626c01940a58f9e0e54910403380ea01cc01f804300ee01e452d8af10dba28e417a85331502172c0198a9f0b46029427284e71ed1029601f80431eea13a4887403395e2296c17a85430a82171403b807500e601e436e830d0e8a0c54268842911d6234446a8943253e2b94979896b0d520294126803303d764e44e14033a5e625ac4a483150efe0a040198041008607440e787df0d565dec41c863315ae07ac32786c70e4250c217ac07700ea01cc03c86dd061a296c5788745087a0c543bf8069002e005400d8a6d153e1344475858d11a2235445a894309e24a7c57296c52ef6270c56b82f5286129b651c85c500ee01d403980790dba010c536844b08923a448868ea922253a4674891090c1a43fa748c6150c164402536ca390b8a01dc03a807300f21b741868a5b15e21d14748896b04a209542d18a6d0ab2172c89f90970752435a748c3150eae010402192f315ca4a7c49f88e10d6e630c3b84a6d807e00f40219135220e444430697049473171403b807500e601e436e830d062a2bc452d843d1b5e1574c86859314222b94979896b04a228e42d985dd0586424a51cc593007e010c51c91110e0a42422e2c07700ea01cc03c86dd15e2296c21e803d0b8a36bc2ae990d0b263b6c76c85dd0b65171603b807500e601e436e8af114b600fc01e80430b8a14cc54085cb1d2613a476545c580ee01d403980790dba296c5788745007a010c5368ec91d964bfc2ac85c5153d29b603b807500e601e436e8a5b007e00f45368eab0b1a13ac54f8e911d2617142ac4eab80ea00f403c8edf1db23aa62e5855894db00f45368edb0c0e3b72536c03d0c22180c771430d95e2296c21e831500ea01cc020804300ee01e436e8a6d1d5236bc2ae990d0b263aac8228a1120ae111c572904d0d560c343194ea980ee01d403980790dba01040218ea91eae3aae01f80411d56112c7a684e920a53aae01f8041008654cc7a34ea980ee01d403980790dba01040218ea92092181c8254ea99d5200fc02084471d56181482684e91e913aae01f804120aa13a47a74ea98082010c301860f2092111c8284a6d80ea00fc01e8041008601e47438ea71d5a13a42758ea914da3aaa82cd1750f260dd44d1504f885216449c05047a2b221b2821cee5222a111c899503b847e07fc8b04f5f8e3a49a27acc5b9253d3d5e7ab904720b2111c304904e9eaf0104021844b0892412430490429ea714dc3ad87749bd31a7c3cb4a8f8d4a4d72539c6bd04f10c566eb831505da0cf45394a6d8c06157218acdd714c62bdc6308a6d13f227241ca8aff06de0c5403b807500e601e436e8745151e2b7436c876b2ef62bac3848931300e492c5434a8f95ee01040218a8f0c9e194431986ab15d52a3e57f82d715ee1d143c1807700ea01cc03c86dd0eb262dc55286391bd219bc57b87590e8a2a3c49888e10ee260c4c864de98082010c31a86330d562bacc8e870894db31846eb89f9062e29b46f48585327a25bcc4d823113920b5c57f93ff1d7f24ac8d0835f02ae3afa6f4c03f007a067218acde9062a3afe01f803d032937a61b7831500ee01d4039807918c2375c36e8a6315ee1d144fc8281007e0e9c6f48a73072a2bfc5478933126a21243f18ebf24fa1f4c11894150d4e2b0c2ae990d0b2a17fc30083a310f620940d9813d1e97050c7ac4ebf95ee1d141b783a714e62bfc547892b24a201dc03a807300f21b743ea975b0b5a168c51888eb15492a3e8ba870924fa2baa539c9c905b64f4a18acdd714c62bdc3a28c6113f2055c18a87d114da1f4c57f8aeb0d3e1c24499892b11e623d48d08a73074e0ea4547835f1bd30b54c9a4a8f807a0104116867f04624a5c4b78add04f25cec34492f694e729b418b993d13924f0c4b743159bae2bdc531990d00ea01e42ae8ac318c227e401f804314da37a41d383a903163d5c547831514e537a601f803d00820c5c81d8ebf1ebe64f44e4896f05f6) (ReplayFast.packedGroup 6 0x1b2c3bf804100861b9c375864f0f6e18cc18b8a290d6e111c220896b1c5a4fda486c01500ea2b9435086a3145225acb76824d061a27ca18bc31714b61d0448d88b10dce1bac32786510f6e2b5c51484470892501c5628a80862f010402196e70c6a1a74b4941eb802a01d45728017002a251418b8391121a07ac156896a862f005401f803d008209d44b582ad1d123ad417f8316928b00fc01e804107520eac18789c3128a3a3417b8e8a928b0bfc17d8eba83d7005401e83a71d660bec0f5490d802a00fc01e83a91d123a3c156839f12d60dfe1bf89f28b3f0c54236c38113e501d603a801508da24341b88a2100ea11b4486836f0b3e005c01e80410f9e252c4a2917f2d2e253417f8eaf1faa04f48e88825102256647c2831d20620a3c0cf8efc929b00fc01e80411ea2095474a494b807e010417b82f91ea1251601f804120720bfc7ae490d88da0dbc2cf989725065c343988585121a268c1b780170d9645fc0ab8d772aa626bc48489b0921b11b42cf87cf00ea005c01e8041073e5a5a2cfc46d06de00542cf8317862e270a2cfc01508da0dbc03a8371128a27ca236c017002a64e4c4d89c315e21d5c13c831585ae1eb203ac03d008201d44898015062901d600a807512d62bc400a803d00820c3448689f2861b1d5c1b78017002a1eb416b8397138501d61ce839b06de005c4a6838312a20b5c3d6875712c9005e01980153136266a00ac03300ea005c1268015129629cc4b8830d22e9005600b807512c20054361846d055a167c2c292090c9e1ede02080432e55167e34f803d0086119c3db84950dd6240c3f0870906de511a236c01500ea005c4b0846d127a1f84beb87090b0a0dbc3db944688db005403a8017049a1eac236895912aa255c60d859f12b525566bb801688db01d400b824d12aa5f1c6bb8956802f01d44b080150d3e26044bb993908da005c4a8446d802a01d44b086c307221af434f803d0082010c13a96ef055611b42348585092a58a4beb498b86e61ba24bbc03312ee64e44b84977806600544bb9617126623d403a898112961af434f86c3007a0104021898505561bac24a846907225bba4c2c3912dd92606019898b130225dcbfe830d92622384019898100ea010402186b5061a18cc4cb864f0eae64448fc8984931701d44b080150d3e1b0c0208043055a64e482c893311ea1ad44bed6930c6525863a0830c928b00fc01e81690329093601e804104720dfcab74075a48a00cc03a897d13025fcc4959159049a265c3ab896085c70e44169424d802a00cc4c097f31256456455a899680eb0b8c00a869f007e00f4126993900ea0e7c374967b06de26ac4da8acb032a5c9c4d84075849a0b8c4e989df00ea2754be3976b13b501d64e997f3126223843a4971b02ae5a344ed80750eae27ba374c39f1289093600a869f04990b8e00a869f00664914171897d049b273c1cf89452cf60dbc12642e3802a1b0c17192450dd233240198993130a04c401997d502ae05acb46898a932764e400a869f0d86126c92286e92fe624cc47a86eb055a1d24155803d0082264c4a8839104e9264e00a869f007a01041cf8945002e0dbc13a46e9802a1a7c019898113a60e7c4a2967b06de0c5c4d542e38d3e01040218941127a23d43f096b51402126c99e86e50e821ba203cc597093644ba034c4750c8d006e3af82e2802b26e403c80330082010c50c80150d5618cc55d89ab14a626044aa86370c9e29348ba86cb0c7d005e9569300802b264c21e8069002e005400d96c4949f1d5c3ba4a19807a01041c8891293d71d7c2dd9564932701e44c989b980f2293a4a2c2331289269e1ba8718932700f4021979f14010b8e2dd87ae80f301e417149498702511a03cc94900f21d5c3ae8ad112a71aac55d4949807a010c49e886f0fc25fccbcf9939006625f44d38a7b22ea273c8a8895280f301e44a48993073e00f4021979f248a273a4a4c033007a010c4a44993806600f402197c312935e7c4be407992c25f0c4a44075806601d400c807700f235dc09884d72fea27bcc87855d0eea555c19796b092c325844a4d7f3125649444988599006625244c593ab2f8e429c2da898502ae46324a4d939006625c44cb877f00ea01e44a485a30aba36bcc8697f5130a133c2dd85dd1cda4ee24b0c6cb073e1ebc2da924512c2276c4a4816b0b4606ac6d781310b7627524b0d7f3125649442dc97c7214e36bcba289d485c764e44dc8961143200cc4c982e31256468453d89eb1262238402080430d6a078c319864f23f235dc53a49618d4a0b8c49591a10066264c3658a7b13d645444b0837703c6575455b8a991aee5f1c53a4a7b873e50ea171d7f31432078c3ab874905c6258453d8a9931ba529c55742e38066264c020928b22ea27ac17189b8959700fc01e85a303392aee0208043313129ee02197fe870f0e1cb764a738ea64bd2536d68911d528e62c787490d4a4d4447549bba4d2257e8f997d6929305acbad472182620c9236ec94111ea61ba2e2c51d0aa90c56c4d896a861b010402186b50c6d0bd636186e684f349144f94033862a01d4039807700f21b7417a892b22b24a1c03b807500e601e436e8279062a00cc17a892b22b24a7c49888e10e861d5c2e2830d0c9e1dc4355977b149a643416187d325f10bd601982f50d4e09e43a1879306de))) (q (ReplayFast.packedGroup 6 0x5416f4e89802a4a520b7c01502dd38b600a938a82f300540bc409f802a027a710c01522c9369e00a94789b0f005498f42c1802a0b026bbc01526350b2600a82c89acf005490a4cc5802a476a5bfc01525252bfe00a9234925f00544974af7802a2dfa578c015236d2bae00a91ba95cb00548d84031802a00c2043c015010d2b867628251207d2b761e284e10786122256bd8f90e112b4600a842122b92b2e09c811e83bf116c0ef95ba958b179c6b34ac3881a4b8255dc77d316d2ade3509736932701344c946678f02199a557c0d92a150d4e3af8352954b1b0cc6947c58b721f123e6c5b90f990c362c4830c953f1e2c9424a998e964772543c6a72c252a063a2940694eb10acc954a738dbe63d245dc7431175268e2dd89a2822304d40884a6381ee566a52dc3ff2be5028621b80a085370a6cbfb4a53840a580a526c5dd198928c6069959c94531364bba43d58d5e0f52510c7532f2128663a9954694031d4ca8e43118ea60c42396c72d0e5e1cac18349f9857e07d415049f38eb254fa4f7c6b52351277e3c0940c93b71d746d349d58d565dca4e9c78123cd273ec86987e93931d2cb3449c38d1a5fc24dcc6ab2fb526d60b5972093631d5cb4349af877a534a4d5c5b92ac5268e2ca93a6933f59cc2f99734822303d4088499b8c52265e322932293270384bfd4985888e0e1a4c0c13501ea14241f095868cef005402a8731297e5b0c11d957486b31f8443782d72a2e19dc1ac497d92fa162c2c38a5e92fb290c2ca8aa092ef1a24346848c92e313ac07a813529d125be223900e92d705140a1877492cb014c0278051064a0eac15049618bea40624add8b116052566b5a91f31991255e243982a92ab0a14103800e92a700dcc294951a56a52ba4a6c75323b1252e00a94bf2479168600a85a0928b1424af1490d81a65cfa400cebd1dca1dbc76e43e19002225405e800d07c123a61dd83ff07a11ede314873e8ddb0544b36463f82a25eca2cfc0d901c23b5a2b1c07f00fa19ba27bc325285a0ca2277c7570eba363a236c7430e9234d2234c7430e9623a2220c4212acd0e1e06c95e686ff101c20790fa862f0a241439062861f3c2478082851e2d0c3624d93410b6e4944471984485e704ec09c90b084f3005439b873d15c25dd4018424db21a36bc2988ca8819704ec09040a18482032c050423989ee1c5c277407790ea24e446a89370ade19d43cb40438306069a020c01500a24b6a01fc7490b1e4d44b5d4015b272005201ecf3321f20a3c83940338d3211a200cc74b2fad005603b8019313600546eb8aff15d608e44fc9617002a375c53180150066375c4cf823913f208cc499885300322bac01e896f055a1b1403b82f31586626c57f892b234217441b982d706be055c0d680bb052a079cb8d8a8712625d9456e975b0b461b5c3b58649154a193c9d88af6807b00f41558984807b00546eb823913f201dc00c8aeb0d6e0054c4d8aff0d3e0dcc020989b002a2bfc3a5803f007a1e642c283910339010649988f53136005457f869f0066267c3628041008625f211cc0150032375c575989b15fe1a7c03b874b0066267c362827904722b0c179896f049a28c499e849b2c510bcec4d801515fe1a7c019899f0d8a45d449988f50dd61b9c24d864f0f6e28c213cc0150066267c15582ad070e25ba11cc0151bae00f40218239146212b421586b508d108e66eb989b002a2bfc01f803d07022b2c0ca8a632e4e2a920f5d80731fd01de00a89c92f2e00543b389c880eb134c2b7401983d601d400a80330032010402180770f7a1aac4a986332dce298c1008add0c9e00543de8af704721b24398872b31362bfc3a5836f064e0e9c1d292f91586165431f87948473005401987bd133d07ae00a81ea80eb005403a81eb8f7a272203ac7bd00ea010402181eb288e1a3c31b41eb807a0104489801512de626c57f837713f20b5c00a8033133e08bcc4d8aff14c607ac75f934e83d7626c00a8aff0b2a163c5618acb154901d601e80411226626c00a8033007e006403b873100ea1ef457f896f06ee4f744fc82d714c6254c1008add03d616140ce41eb802a626c57f934f12625d9491e8a8680eb1cac00a9615139101ce83e8eb904aa40da00bc75b26d90056c4d9939002a270c11c81eb00ea2b9400b86cb0f561dfc0198073007e00f4020807715e21d5c3a3830d12d60b4c11786a31c4240dc7a28ea504f21f54819831705e624144818901159624448af9159153e158c94f430d802a2bc411c807515ca005c365803d0082010c1878ab512821adc47a86330c9e1b9c37686a1092a454451489f308d20c34b77430f802a110213cc041002a40d41cf846c8473005403a8ae50472005a0f5c01500ea2b9400b81eb04730aac13c41eb83d6005400b803d15e21d5c11c8eb9061e25ac12a907d3272167c4e1430f802a2bc4b76830d06fd08e60398075006601dc1698757002a2b9400b804100861adc9e586370c66270c3a0864f22a224320f5c01500ea2b9400b803300e600fc020804300ee07ac16983a907560c3c4e18af10eae1d1c35b86332b22193c11c890d93e60e7c18a82f72d0d11061cf915113e507ae00a807515ca005c0f58279855a26144b541eb83d6005403a8ae5002e1eac57887d5062e24048ac8ab5073e09e218bc90d0eae005403a8ae5002e) (q (ReplayFast.packedGroup 6 0x47dc31b96a10e72631244ec76d0e7a0b94c05922906490f661b982d7295624ac8d083d906bd11560ed922884330864b9e43d982ae06aa084c76b114a16e42db85b50dae22dc08483ef07ea0f646bd86c508aa33d424d86a113aa2dac8a88cad046622746c08a150c925ab43278c530dca481ca8b4a158ed61b5cba389b703fa07dc04380c5035e06b40958167006122762db85b916d64544656876b0dae5d1c2da83f5136e0fbc1648cf50d42126c2148589150a2a241c98a15113a240c372864f2bda4d2244ec4290b121e0490f889d22be62e439186230c4a15bc04594a102b2549250ac7810dd6240c90f915f0e4638ac714834f0add27562da876b0dae5d1c45b810907ea26dc36283ef045e0ab4350849b085216242db85b90b6a1e043758903243e22743f0915f089a1c8c38a83c90ade4cec0ab8d810e9e1acc0d69573018a021a22ac5b502120fd41f786d714ea1dacba389b7010e07dc332864887b3115408483f507de1dac36b974707b219a404389b7824a63844a3c1b11d5919a625d957888ff025405c445583ee19a4bdf444f847602bc0b3930887b304243b586d72e8e11fc33092eb03fa2bfc0958165035104266b286610212359436b9659043e11543b59747089e10ac53a84890846021cc708ead07b20f1a227c5e71aca1b5cb2c821f08aa113c3b59747128e03144ae848908663ab4c7089918cc6021a4aec4230995251e249848b15fe108c0958d950995042636b844f116e1dacba3855f0212124c6b383c5025606a2084c8b70dae1cf44a38add025604240d54947818a359436b9659043e1dacba3842331c2021a45bc76b0dae5d1c4a348a58b7216dc2da88a50ed61b5cba388b717ce251e91783f9026207f422a8d870a5922de3b586d72e8e538c8a381ff24960fd452280cd22c229cc2478241013e3ab4c7048a5980a63646ba489f8db6451242fd27b09191e8e15696c88f331e04c5f45ab8d3e51ac66442dd8e960b721bec6a506f909663a4858f04b213d69c497d688a703ac169439b895a16b430d43858d56172c25b92ed25f219aca9d8b7e86fb00d401d84290b22114a16ec039006e0dcc631423f85ba2a5411f915515a90b7611f8ad505ba292c2c3858d155616ac50a42dd847e2b541be8a150b620e140f982dd136e0b5c01c803725960dbc52584d10e9a5cc442f830486fb0b744db8035007610a41be8453113e22d41cd84f50e9a292a27ad73114950e6e2688a4a86fb08fc56a86a10d522b244ae836b8e9e1e8a16ec23f15aa251c01a803b2c560e6c16e8a1508524b2c2d78aab06d60df4229849b0d522b244ae82db13a90dae1b58a4a870b454411f8ad5071200d401d895d070a26dc52584d10e9a5cc445b88a10e9e4ebc50a84290d52114a1c2c95d047e2b54b158a150d52292c11f8ad5006a00ecb158a150852114c1b5c89f116a09643a28ace85bb08fc8d68ad484b31344b98423f806a00ec12c836b142a1a9411f8f01152908fe525843506d628543528259047e2b243688035007200ec01b874905ba1e6449989311142212445a885b06fa114c27a95ff092a1a143938a7104ba0c142ea895d136e1224af693ca86d708fc56484af070a2a541b586a7278a25721b5ca4b0e920dac11f8ac90da200ec1c28a95236a08b412c8035007200dc3cc8933126224ac42488b52342097427a95ff12ba1c9c53891bd22ee5c5c0f9436b870a0dac54a4385870a292a261c58527410e1612c87490b1e1344b9888b52e85096611f8ac90da2096454a8a4b070a257444d8a15240a07cc1b984c3136d226e3a4858f09a25cc445b88a1006a00ec352945c89870b2c36884af016e622cb20862b2f3d0e16525874904b22a542c784d12e6222d4498940a86d7292c16ec5990b2a2854ab48aaa84b30b7412c895c85bb08fc56491bd03e60dccaa489b684b30dd40ba81f2847f096450a8a4b2fe624c445a89331142096450a823f152a00d401d80370e92166427a837d099a126c8bc8aaa84b31a7c12c81f305ba25741b583731d7e26da1b5c6e104b207cc7648a950f121a7c16e895d284e2b6c4c842dd806a00e41ba8f0884b309648a8895c84b309644998f170e125f5c1c28ecb1529096678b88f5109210ac34f86b5153e264436282dd12ba495c34f86eb092a292c12c93c515290966268858f2e624e2412c42dd806a00e4c0a42599e2e5f5a11fc6e11d9207cc34f8035007200ec2c8842908a6226c45288a124a221344998f450fca0dbc38b874b0ade26dc0ab82dd09860dac4ae822d047e096415689909d97163c5254ec995923b2c7644f458f263c5e3a48a4a9d971a7c01a803b1d9628542c8842908a6228449997f314953b26564869f006a00e47648991308e2574784c23104ba2124499948314953c062c884290f2e48342294ecb928e0dcc1ba89b711da2572764c69f15b7375c3748ada9d7f251c4764385928e0ddc1ba89b7070a07ca6dad59305fe20d44058110802b00546da4dc1802a3702559c015156515ee00a857a9d7b00549e84711802a1c4275dc01531753ad600a94189d670054b374eaf802a4862122c01504893ab600a94be9d5700549e34ea9802a5c92752c01524813a4e00a968a870b00541c24e91802a45f2747c0152d8d3a3600a926c897b005425e44db802a136a745c015257523b600a88ec85bf) (ReplayFast.packedGroup 6 0x42c3c487870e76390c8e382f91bfd2b562f98dcf01b21e242f3927d0f0a37cc56a95a52bcd2b5609e91d28b8b0bf413f85e71cca17ec2a98e6e85fb09fc09e923509f2171473280e10bf617e47378e770a3a37b407a82fd1c960be4aed42fd81ea04f40c9818b1ba637ec04581211042518c40982fd255e201c4c28ad525fe044a2e2c4f90f121e142f385f10be649f4730851d1bd645f4a31881305f24abc72181930316373c6f985b301b257f213fd2351c3e1e243c3873b0bce383c70c92570bd6385c2e2827f01ba038c6e58e030312063c0c983ab1bde376470491c71c0a298c17c8805102237fc27c851d122e37926ffcc472091171620b81331bfe17146f24dff826a562c6ec427f882e09fc9458de484ff486420b8e0f04fe37fc20796571c3537fe0248dff1bb2063c0c285551b9637bc27c94ff01f657e26ffc049006e1f7c348c8112886155213fd21902a605447028dd90092383c3c386910d161e143ea8e7b0e16519401b82fb05f237fc70481930316372c6f7862b04fe383273dc3a91cf6382290cc4170f0e1e142ae81531c0a084c10b8e032432386a949c41725171474942c14d0ab549f62f985ed1cc549b602693e2a4331c043ea4e7b85f24862733c34f03e5387e7338e1f0be639ea13fc40704fd495e70c85ef1c25490606e87df256e577a91ac6910d2e1222184c75306121cfa914c2692dc5483e0a1920ea44705345595221842e5d5a1f3c50529b612441f34b95982a314c1cf8b94a43304d440c9598a42b4fec0184ac589a22b1253acdaf1a791da62688a748a531da429452138b72506c567400b850e002a570c20f042640da039c073264e2b827bac2331ee9483654a91889e1f034c787520992d64f8a324c64928cd481e07589068c930fbc0fe80870c9208ac19352058d4223d4450844d31121b928f3c7530ed654b28efc74b25c547762c7941f23be4d3a4d3c231134d279e35389e6a3b71e0424d84290dd6240c90f987522bd00560278014a37b1004ae9426384c646ee0e281e4918703ec2069583321a230a8dbc217006e04fca724141828205140a38f3ca36b1a4434b848ca363015420c969c894b101cb9784a4a353103c253518f8bf65d9a8c2c0e108922abc412882710224abca63957aa2fb03d4abd51658efa4faa8aec0812f2945160158025048d444e2988cc90b764652888c6df31a9293621a8a4d295a0f0c15e510f8b7a23aa7ebc59322212db67798fd7050e3f825b0c7ab16be2d845b6510997ba16f45f44b5fa21216e42dd8b5ea2132ddc2db8b6aa20f23d4a954fc78bf63f1a880ccad0b6e32e287dc5fb1ed942be0738086a1533fdc85a85fb215d427e21586d7091941de02880530649418e47185fea0b3014c10f8086a0a304c427b4b618b7a2d82826c4b90966021a825c68d0d12013c02a8492988f412c2dc85bb188d412e62a85bd189141266348c5f0b6e314a822d4f5226140ee03f808505a53f467db8fc70dc63f4281cc5f30be244a281ac3eb00613a9e01d8039006a3a9a819caab03e515e649f8578a0630d44488478f8cea1c5c3c7856889fb1d4c534435d84660e7c1ae43678eb623c447094310c7a13f43b8417785d605dc1b34d4d8e8a353280cd18f265d403e1568c0c9eeb1b149114f69ada62502508c59314213d5e1c881949ea3020c9e74f4f9d464044223901c9e9b25dc3864f498d42126cc474f478d4a54c49a04f45857a1a6457f81f922c12c865908375182d257e4af8cc89e2f5d1c5694f098b7616e46b04f018b7616f46c44a4583fe2912765c5b71b393b263b6876b24f53afe2c08103023538ae045815c9acf0364abe4d47844e088c13a4c6381ee484a4aac9552b79301601a80db24e92b7609d84030a0a52ba565c1bb25662b2a56dc6a111ea5bac47d48c38276152c46180ca95ab0374af34acf8eae16e43d7435986e60d62564c5a927812aae26b85d52f1d2a7e07087750ee225ac9db4a958cfa19e4a9b4a8581f6057a53ac3830b724e4241fc3830b725f4205fc5b907061ecc92788d528a1003e16d83108017081c00787ff017e0024005883e94e70544af54a7181f6140c0904a4b81a25cd4a5e4a458dae59641fa80cd0552090411e8ead006204ac85448a5873e51821c4c22106210e0e1c483830b72250c46485791a52351c92786cb24962f521c4c5b91286515a1c1c5b91286493c36587b30ebe229449a8389070623242bc9753142b29146dd48a5928616e4464986303c50e2693886712a210e0e49a836f295622940ab85b9128623242bc8875291e1ecc927875f070629c40f943838b722324944838907064c2a452c5b9114a28541c08a7287130e245254a73928623242bc81f30f66493c3af8a7194e21b2c5d94a15914a16e44a188c9142a16e446487b3249e1d7c3659245176629c69258ca894971b2c522cd7d2496302a50ac8a50b72250ca1c85b9142a15e63638578942b07ccb0e8c00914b16e44a18875288222924ead14703fe0b0c5078477054122962dc8943249d227e1b98157007d22760a395ac8e7310a43f285912abd04262da889f02110f66085832f238d04262dc85b70b6a229414081091aea49140f9823307b118de36886ad0f9e1c1a1ecd92918e249140f981310eda179c6a583d91b7e1e143a786b3113a47d491e873f068648a426c81c3038e)))) (q (q (ReplayFast.packedGroup 6 0x4abc88bc827235d42167078f79027a00dc9708e0d2242445c84785f32109448689991210be6572a88bc2150dc649b488b53eb904a209c40892af298e04827d6cfdf09f23f447d68f05826e03ec78253dda55e0e1a955c9172556579a9ecc0fb2af53aae8698eaaa7a70ab459f53d19d5a0ca29b3c0d30369267e070899e95af1b0c56b47f988021fe23fdc13d0ff52b0e2fd8ac29ccb04f473247698b0e1da2334c6d10cd129c60a28a708f4704dc091429f8d461e8a04dc09b053d373e09e8dcea517106cb065255840a591a88ac6d13169110630a8440945310cc51442938d8a0a4a33bc2db0ced42de3a2974e9d671f4c759416f8d6e05ba82dc74524a91fe606e87f8a0231e04bbc47fb81b21fea683c6c11a0d3ece1c893669d531e2475444db8bc6136a74cce9904a23eca6efd0b71eee3f34631905a87a71cec1944163a22a054c1e9818302c606341d383952cae1574210841d08ce4a2a449d013112640421e9d11502a64f44b2b855d2b120ff4210841d22823de47ef8037027a377c0db8daf22f60e544138d2f1a82441444483d29bbf45042fc8dcb1bbe445c06f821524d94f461d39114a79f4edc5e78bd70b162f329e5c38d23b13e6e0268f9a952725f45248abf0b1e2a4a9e3d3a32bda14b289ed12b212e1b8c89e53c58e861c2288ac3b52bca1b8488a52d9a5b24f062f1848aa22b0e543ea5105a22a44148414a85811a2a129dbd3b70b0e16545f853b797d2163c5fd53a7a9763cca9c8c0b725814e2e77c94bb1d454d762fc941c891310acb668488a10b421496e53519dee52ec750534f9e12367a8a1d1312286426a798cf3129763b8a770cee11e5d474e36f91d296c32d845af8b7c853f0a7c8e1534ba3fa47b68f682f499ef342c67b85bd19d506eeb1a81baa13f3ab4bbf4f8f828604dc7c7485fa13e217a9a1c747254525be4b78ea0a65732bc2c88cc0a64f5454375485f885653b442f8466a6474bfcaaa531f885200fa7aec13d02863d7298dc42108cd4c2e0c383b2a61316b42a9530182a6155297fc0d301b23a0a97dc5970b122fc297bcbfb17d216445df52f5831a0eca882c6e322094bce215964495771d2455d427b8d7a09ea7c8c13702863e427d6cfad1f161b8c7cf4df3816a066a6f5cdf31bd54bb61349738a51716cc9454ee1a9763b82975ca13145a162455052e38b122dd2509ca13157e164454952e19d723b943718ed69ef33de47aa52db81ee58ea7bccf790dc63db2963c2271c3d4aee10993e2a5174b048a0d12f21321b8c8a0507fa1323d542759082a0bb4a2ca1143178842132a187c317061e417483f4fdf9fbe3fa27a3c58b1e8d4ae621a842b0b65002e09c800a8127024c05c40338d1e00ca95ac5750b653e6e0248f9aa42b0d940bb9214a0bb0a3c82e52ad846e2bda94ac2df238d4a2e3e58552a4e70214939527d80fe01ec2ac527381021562842c401081e421279ccf39202d495e1148e1e862f0c5c1874e3984c209b434d46898d1a4f621adc68906b538163a3890f293d1dee7028e388ef31de4389877aa46b2bfc24650d98dc6436290ccc331852162c61551d584e258128e9c2a50d32123289bcb8b06e62cea896c037027a4f8a88cd16d23aa025a857c39105920eb2849c197012206b2845c69f0d4661aa824c69f2ab23cf63a587089dff050c9394047809a012c0238efe9e6b0e441d64e0d9c1a412271cce391e6a04e479e4e0d81be3832824ce0d01c6036c74e4e87806e00e401a8e86a08b105c9955039885612327a5c08d01793ce67f286e320513cde070975886ff03840da882910561fac4c9837e9be7037c6f94f0f81c23c3a1b1c38106c606626f5cdeb1be53c16999957a9c0b04f47024b0f826e2c3c0d94deb81c637aa778d1d12572577a19dc20f05f60cea775c83103ad39be0248e6e9d6f014c10d80869d37140c73fc5052136120c8434e7d83423eda73dc5f30bf6424a73bd039208908f6347823d046a503a737c0471dd5171610b85c49ccb05047a54e4bb2665912721c0892ce537ee0708dfa9c7304fc09e81351ef938de20383d09c3f013c85749859f6e3ae44c290829c37573405c4e19a136140c7c54e0f9c1e44cc20291169c1f103c20091209c1b383406c80e11d6d383674d80dd1fc105f657f817c9c13382470680dd01ae39f2706ce9d01a23bca704c0d901c2034c73f4e05828604dc79b4e03809e03940434dfb81a63c926f9d48b1de23c126f7cdef2f3242426f7c5fb0bee422a6f6cded206d1a2e20d868a9bdb569c82f4dcb8bf2423a34bc69f0e864fb2345c0ed1b9511ae345869708d51b6636c9746901b2c545848b0d0e861ce219dc13f101a0cea6f5c0d51de5379633786d5010d378e20091188827015420980869bbf44cc2fc91409bb337642fc85fb226d376689685f7224d255609b89549ba75f1441240bda69602f26e7c137028a3ce26e5d5cd2c1d2b5602697d28b8b1044ac742fd8d5e630213fc7890f0a179c91a827f05fa17142f885f324fa39846ef818f030a105c0a885b30aaa373c6f9843d09f214741c38deb0fee03ec40a957a8b8b0bf413f92350bce39946f185fb1cde105cac542fd84fe48d42f382fd0b8a39942fd95891cdd17162f385f10be6562473042fd84fe0bf471c85f31c6d0bf613f85e705fa17142f9927d1b96064c0c58ad49b97) (q (ReplayFast.packedGroup 6 0x604b7180931bde0eb46f5807d2582373c3ea8deb1bde401c368912529d6093c6e983df1df626b4bec870b03ce193c3228db1067a07cc61e837118dd3bee7d094bf2b620a2401881c31df5374e6f58def200e474c2468fa1297e2bfc0e182891df5373e80f8f271b9e06cc1448dd2901b0a2c4068b1685170e7c1458b3324262cea836c1a30342531c23a819d20da03bc96092e3289755aca6952e38756089c8e583fd07c141b61d990230fa92d1ec3492e3168d408ea2583ac9a8f41b46a394609f3b0bcc70481b3104a4adc81185fb1f3a0a9c7905023a046577c7935451a04e1fd476f4d47a0da5144a7080ef016e06742558d4729a51fd63fa94249d0303640698e80a9c302dca4083aca8a341b4a7a906d28a253c420a83fd2e164b0423c81a129a60eac1f0d02b22723cbc7d4911f028a034c0d9850507c220aaa69c7d50761514683693a18faa0eca836d70b0596534c2f48def02ca06840d186d12742611c80383ad28a237acb2092c11f4241b4246841921cd41b6a7081c315fd3e8618794bf203e3e844aa906ca9a7512cab55481833a03fca694f099e1252046ff83732201450e25a9142a5230e7c9484d478302351c8e55481937a3c241b98dfea0d31d24a4f5015a02a43d274ec5f50bee3a726f7cdef290253fc7f04b6d96da37bc2fb9069050e3c7aa7fc5f51fc51b7636e9862a8c31f546b7500b96720ddc60e5007a8c2402c2fa85f7200d3b4ea40901b04a63b4c75050298ea654b280dd02304a6406a811ced11d3e17e476c501b9bde3f8a6eccdd9203640a42fa9022a9ef1cacb0c54f58faa17aa05ec0d3017953a61568bd8a9a70674a7c8274a4c34984c498d568b8b051c2e254c781da024a7bfc1391efd52fea5f853d0a622f8aa5fcbd50a6e2f2aa50d03b29e10c462828b0e8393648412381c906213aa63698ea8a93f1d5c29e9864a9170dcc18a43c7883610541e35479a1ce0eb2a35c37506ee304aa33c6f528ad518680590e50bf24022a2bc2d128ad331636884350d62331237fc6ff0e060edaa28c0b301e1512e25a84bb21cf0d141a18086987b07cc1b98c3d185a31b49bd8c4aa01743b487385fb2015511e3a1944aa8870dcc1ba8b1aa3171d5ca8c877292c307cc4c58bc08ae31b0c8c585708bd317a44b054418d862422a1dc49b0b26444a891d441224544aea21912aa83b046c6bb5125b25a34b429b85311aa92b5e3a58ad69b4750ec86d4d6f9ade368a2f5c5eb22493e3eb2e941c85e73e3c1798f80a257433c7ff85f121ad448e8678fff0bf643224b0c961225617c42f9912292c3407c81385ef202d17a62f48960a8875144a2144c5898a12fc043540f838a0884a075441a88e17dc2fc90c69da717ec769513b846e00c2895d12b0bf644d2892d02b227217c489f5015a1e617dc8064d6f9ade40942fa901c92c344944b090208bd7510489d45e98bd217b42f59014a24b17dc2fc9124a8bb034c7a554578df611fa9a7c0ed08fd44ee81685f722753c26784934f1b0151462f485ed1ff9511e7fe85f51ff5510e80085f721a14d3e2db934ea88317a42f69024a87743542fb90049e033c046d95439937a330a91cc6b12471470634686930e190ae63ab91c083770ae406f81ba9b0b361469a858919c536162c3859319f934166d58d850b223412906c5b90b0e4832a16d52922e22322906c4d12419509e6d793fb192a59746a1941d8dd22f3a995d32b19094bee97d8bbd0b162f1aa0cc6a72831506e21284210e155066118839889271b442495415884a1084387531b883a4c6aa06c13103ea0c92a03c34307694fee6d78d40a7ef1db48e653a78e8e1d1462147f9888e1fe2991c9392c414c36027805509154b860fe80308c5f13443175071a23e544c83852b397a6279c5ab4947928e0ca23c7c7970f1e1e52955c74b18754a963bf875d26de4a1a929c6a50dd1450e25d8086a2671abcbe546698cd21a3495243f387e64452898d16d080e644a890d39711c53eb68b888a49e63333c1cf8c089dcb161c6cb41638b1634ca023c04707221b840b180cd1dc9011e02392d89dcb457481d855c9b5336a4772901d0bda44c2772c5eb0bf240b2743c69f24a5146e34f96291bd1011e02395950dc2058c2f1839124064572023cfad22421b840b1842129e2146c0a6805115a2088410180ef1d6e027c28e818707520e9421e8183033e3a1c0238ee11e623b949c585ed1eba44cc2029322a243062c7d6c13102c60e941c886e11f5a61cc8ae4fad884203bc7bdceb706493cee986828505123c0a2ebc4012bed058e0b1818b25c2175a3bdc2a302c233722ebc1630326058c2eb9177072a16ca2ebc5d72cae054c2128f3b2b161dea79dd6d10bad3a5e959917c9d0b17cc0da477b887a1dec27c8e851fd23a8c06d8fac9d0b3a147c58eb91f6e03647824e8581be3a5c74281b29d2f037c79d8f7b1d2e4484af34e85904a204448b812127d603ec7425085a2ee16ca7d6cf431d463ec49558f828baf175c2f1842102c615740a6879f831606aa2ebd08502c6064c09886e102c63eb43cf87d50b66062c2eb508582c6064c9d3929302c64b8428d8191228610f427c90851fbd4e9e0b1819325c24e9a9f6d5df1e154e9e0b18fad831638347d652e18dc2058c3cf95e50fa949b648b83e1102d3b969d38ee4a2673b3ca5d8f1ca243) (ReplayFast.packedGroup 6 0x60450c8577075a0ec419281552dc60b040fc83e1206a4bca23ec16702ca068c922819d17fa18b437082cf08fa0cf45f4462da48a3624737447d864a0f4cab58e6b08fa2bfc7cd81c3001e2c8c3164bfda7420eb4370833d06862fa642f8b231bd528660c0857707a60c941d696e301d6086c2158e6b05a515de19e8b231b5e3e4cacb8f6088773eec7888f4b1ffd02c61b98d4718925f1c62a40af815e611c129824f0162066c21d81a50aee4e841348a1910b12f761d5902b227205146e94859a3b206622bbc2cb075a0a8c18e830f17fa2f745fd8d1517d110ee0cd9847034e121c2408577059663ec21d4577834e611c9d08b471c720eac73c443ba2a236bc6a39426816316d40d081a301620fae9f0833d10b20eb2058c0b122a23a72058c2cb075a520416583ad06860d146d786d122a206040598dd92c822b946a383ea815f05ac2bb80af033602c49d0842f087518b68678fff21424324787862d207902be0b58e2d0b6a02ba737cb23198b1f5486d462d881a483a2bbc24f198a05ac0cd8e2d2b5215dc3164deba19e3ffc56190c8998b05ac662425384a645fc6f5443b88765b8a6f5c253033616d412785dd1cde37ac74ed7df1c1137ae9608deb05fb14ac17e80cd284d39be9c8819a81631e240cd81990b021cd426f84dd0f763afc9f0833d001e5ab41d681c3006202c4a3387d48c5b1b446d7914b27f614ac64a8f8f1d4a3aa416180910c5902bead484dd09be066c1278cc5015e00c470481d9867a07640074e6b875a0ec41928e6305861bd48e1869a9cc70eb437d83b084a7094c2da824f02d205ac96097a31cc532be6578cc10b1e3252731cd891c1134167fc90bb158642e2174c39f05d10d4e6608c671b660b5c1cf835295af4a749958c1925ee341416b839f06a60dcc56b4c6999860dcc6344d898faa642a129c5b5049e05a4129816b03464e446c492c12fbe14ac17e4d89849e4e4459192c11c120bf621586d105fa123493d97ab0586509a1a9cd8906a635aa60ccc6718aa164490c4b239646398c1bb92d29647319c60c83751645398e5bd83711981385e13483ac9c13452c6d793fb08d25a6c53a965d1a8e4e7a295cdaf27f632541ba8b5484a7055c127849502d637ac9608253055636bc6978d231a86597469e93a90d8614aa6f9d65d192a350461d8d471bdf1d2c16b83989bd73764ab54d479a8232541b98c3a837b06f406f963692df04ec4b749ad939e34d2127d2cb049d25be0a38f7c9007050c09b8f8c849f200c2f585e9049e0eaca25424f900617ac2f4824f033603b41d68d4721cd216616587d4901b0b444064803900626b40d2824f0332066c0a4885912de35bc5b687d51b4703ac37a880d0596515a4b7c19922fe052423a809f289635941d5831d20e240546d18e671f992166127970b135a0664401819b01d605240d288591ade4b0440687d49253034c9684859af36512a401d70b135a093c1d6814b076606940cd831d0faa0a843708dd91bde37ac4b78929061e11ac0608803256e216441282b700c6081c0d98fda88d711ac793492992524bea4b7cdf312dd376607684b521cd2db670b8b6d1cc5374e7978fcd28ba40aa6e7d1391f52141488f49ad849e26b40d54d47896a1f524d6c24f0336069cc3b8479090e12046b789ad07562d1a61ec0e12af92db62fd8e6a968f0324072917f064a086c1e98e392dc60b4c04d963087a71ccc1e949ad849e069c23c8d6f0192066c0728199075a053c5a389ad01712d1e12781a708f2121c0cd80e5075a35bc87387d50cd659024d6c7d512df0bf4bc39132925337bc5b685f90bea3bd41438fd891271bf4165934e90bf12d425d91ca88d73c842fd8ef6851726f4880424f851617ac12785e907c312bc3ea428b849e068c14583e1087a5e8c3ea8ee087c3068c0d08181016a0f846b787d508561b44357848d237e51e41d5815510190f860d181a108ea12bc3ea9139223e100c1f043eb9ec23c448678fff21863e4c069840305e71414936428bae16068c1278d4705160bcca7694fb08ce11ac8dc885e85e75e8c0ce84b10956094c3ea97cd07610aa6aba91bb22c10a2e21581a30342059c0b485b5030202d41458d6f22460bcc1d58155101a3dec81d92f30dbe0f7c8df83ef07d61a3ca52929505524b540f38db0901b10ac36882fd059e104c24642f39ade1f546b7842b0da244cc37c848d0cc224a2145c181034211d425794d10faa10f414585f731924dcc449428b9f4a446c7b989712219094e25793a0849f05a41278d470bd2531c14582f3225617acb85880d033e11dc4b78253135a1c1414d8a3f294126b684b90910be23f924b7cb5f204e44d47d3911d01b20c42406c24f1a8e17a4a63828b05e644ac2f5970b101a094c4b787050fa925be1d69097067a3c22406cb5f204e44d479680d9028a0224a7781b285e73b7c76c85f11d410a2eb8592c0849f351c0ab970b02d206840d1906d1ade093c704828b07564b041798f9d1fe6405c7509351203e3bdc737840d12de00d4aef87ff248248841078dd90c563f4a145c19d224635bc1d680f1135a3b4c3ea833d25aa37bc80386d1051646c4355870a8e2f04dc0d9428ba3a61234213880d05161c5c5868b17280a2c2a4d6cdef168e406c1298e9c849f5c2c6a3906d200e448c6b781a3034205940b381690b6a))) (q (ReplayFast.packedGroup 6 0x3f2a00ec027003a009411d8eb48f435d543d04ee183c6516c7704de39e4e41e24b7c40f081a378a401c96f10063dfc7f842758c5609d2793d0d9219105ee90a817b00613c863ab95390ee93c4e6448d19073e2f0a788c20b15a9071e39e8d87038e48f2787c76d27a13c265b982ad17dd3c069e98bb6852f1b2c14b4efb8806102487e41c7838e5e0a77bc64524cd3b063b684f68a03525c2808ec084e756248f1426584ca09cc34d4ee58062361c9d24da78a4a01546d34ee182c234f276fc1310eda1c1a76cc5ef1fc539967328ed9224e102c87f473b8e7619142b14e65881a3b7a0a0ce6502823b824b7c14512dd3b4e3b68ed29dc33fc409f81431e7d3b7e203840f22153b66204841122053b4e098947723e93b462fd88c28633103418c45018be217bc7fd44fb89f61402761d39720c53b0686585fb20013afe2fe8771092a193c99a4ea9873e4c8cc404ea1855a146a4efc4d30b6e277a74ec401254139e6a748b5c9cef4ee449f4e6f8c9e37ac0f94e6b96ca2f846bc89e7194d124e0278055092515c626985709c734a1c6764e098ec21d6c6de4e0582ae1ce26f9c7430e96313a6f5c76b1aca570c1fa92e09bb31d0cbeb4dd38e8631ec3a58dc69b4703749664d898db207ca67bc6c319ed096e35182ad045e096a6c1c23104662c4a6b5c621254935669bb972c9a8f08cc1cf94b499ef1d7c2de9354998b53b4233927b268932be0bc8af699471d0c3b84c698eae1d7c65446d98ed61b62522c42900e918f636086512e7618f40f383df147d1b6636c8a4498ab30d4aa48b4e98930f245404c19a3e6517a5fec7572f852fd616b8e0497d35e7c93d911490fb1f6443e44d58c4613544884285ae760a14b6c4a8f8e962a3a122d455065905fe0bf921b04892f7686a8f950a0643725b0ca451e892d1e2ee8b22875f0b2c1d74b23858603348b489f9232e450a56bc6510d2d245634f87430d861c24ab28933126223cc470891495870e7c6c1835c922b194448a84ff0ee12a163a5916494331d2495549ad834e11e40d549478e86556ca2f44658d1a1192150c31d0541224e1cf8fad1231208e0519584901b235449a8de88e2322948b892908e0f5ae44a3400b81aa002a349c6d1261a1a3463987108d1b1a34349870688e311c4c3c47f5a0ee4f42127d025049e3f2a3d3d2ff01a23be239dc4192b5e41620b1c1630b2a3b92399cff31e820bec7e947038e0614f4c724703b0fa354a316c2b50c591bde64d8537192118b666c853d19e1058e0b18d4e8aef31fc2cb8c9c8a97152c29e8531189d152e61b85371881057e2a5815e8a9b3f1c7d8454b9cee0bf20afce772049001e336866b010d0016002800702bd14ae20d93a28957022c0468e82890f3ec42f88fce89031a34349870a88fb1ab43d3443b8da257721f0c41f20b10d6e077870312b90d4e1ad964085fb40b42f7901c85d348a413480272ca90ad629b853119c50abe37b889284a72a144119488849f3e946b38edc837b1e2421a92ad247106ee0758e3908fd046607080df211102c606c80e11da102be96580af22fe05a4057c24f015e046405882b4815f02bc12781bd055e06ec12942b5815e5d7a157c0af01622fd40cc41bd837a093c29541bd849e02bc058975f033602dc21d40b182d602c412781199b5e06f2058c119016202bc12782af04a6093c058852a855f14ac0ddd8fd284d0466058816b02ae093c5918119287237fc5b082d704620d7c49c8937037645d46d941bba2ea4af208cc119049e02c459180af21a240040dd8e0884a71f5486e41bb8dc212bc56190ca8233093c0588b2302d6055c0578119287237fc5b082d704620d7c49c893703764ffc95f41bb82d64b0208ccb2302ae435c80081b7104a4adc995929d164631ac97b80cd1e26034c06040b1816206ec05b819d02321af405b94d9095612c4164808703ba622a0ddc16b015e093c96083e1308e06ea0decd231a8616f469741bba872452c17e9109073e43b2058c165049205ac0ab80af049e06ec21e80b727e6067408d8133016250e46ff81bd05ae094c7ff87f51d81094e9e78353046637cc2c78d591b161d7c3d640b1a8a202c480087f51d8502c66a38caf276e0d4c0588c688377093c6d781ba841b13fc201854a837b37fca1c847d04a506ee0b58157015e093c15781bb287233dcc2381bd219e33147ff86e105962b0c81190c8837b4a7497b925306a506ee86b90d120024a749958c19028a06ecc238ad6837706dc415885704921b84165907b01be06ec0de82b5041a0ba41a942af84a60abca1c8dff08fb0dcc78042af88fa409c89a82af036e20ac42b8829118e051412486e10596425c06f81bb037a0ad4032821506a615343a18c690d96462a23ed32b18320dcc1a9984725ed10ee96083e1a26a0bf6151914b1b5e4fec4d68d151a450abe3ea913e84a735ac6518373189102be96580ae82ab0abcad140af815e094c127924502aa06645fe82fd034a0f841618bdd29a50f8612780af02aa094c922819917fa0bf40d2819b07c20cf49038dd91646433c7ff8f0f028a10ea1f0c24f015e0554129924503322ff417e8125034a066c1d8944b0faa20345bf8da32dc61ccc39d91b5004e62cc19342fd83364914c3b81a708f2121c2408091168e0bf49034155a48a02bc129824f0342068c0b2816708fa) (q (ReplayFast.packedGroup 6 0x32d4299937b0ca25b0432781f3059b0cbc16643518d3e336c64983511a421734c9498d7123e04c43b6971b1872026439e8d87065a262c0fc8bcc86a328f4520875f06a22f3469a836706bb1b646984351873e5f0c49e87e108da5f5a141c5a30b5a16146808d390e925fcc49888e105061734c6b891f02621db4b8d80990e7a361c1968d9d1ff607f46c942838b4616b46808d39313a358cbf9893111c222fc2e88d9d0a661d6c9bd96c10ca2193c19782cd1b2507061418d6480ef16b445d8607146d004e2d68585248a004c0e0835119c23224268849f19de1734c9498d7123e04c43b6971b185e026439e832d02ae0dcc6d3807706ba07e45e143518cca5f1cb4681572e36329c1a8969f17c10d463a484d10d4a0e7c0f1968d0dd21d5c1a893208ccb1c1c693849f9a2a078a0e0cd190d4a10a46a88cd1093e07046bd449fb2525c6c44f8c76838334643528d510e9213445748aed19a2179cbf9968d03c624c40ac815b0a661d6c9bd88b511c21f6cb7b8775150a50ca009d2450026070434f85850b5a127c3a487911256456449988f32f8e1994c6c869f0b0a1e4449888e1126623d42d6969f0db233c40c5980119d9199634f86650b9a64a4c6b891f02621db4b8d80990e7a361c292832d07be079c0fe864112c230b2332cbbb19020e7c55a8cf0893f17446718d1519b2635c7699545018a0fb487341c18026161436192450b4616bc98a84291efa413c24f84d111365a340ab97f31256456449985b50d3e5c6c0d581ad0256049433289912d3e032406281c093230e7cc2e871b23f907063a4898717c607044c88bde8ccb1d244eb8ca9019203140e0899103e5127e361904f0bce1c1c24f86d90cc91c1ec94891f2e3611a470246658d3e32445e58d29073e1d0c9d98ab4802716b42c280130e0e339c2e8981f1a3a199467a891f02621db439e88fb9b0e07e41964707a6f21a7c2f3858514c23fcc6aa8791125649443838d2d0632247c0988a0b1a951c1e214982100e9004e2c285ad248a1a7c0098ce71792323c11985d11a3a199467a99292e3630d40ab8dee8ccb1a7c3a487911262238445f84d10a661d6cb6093b1199a0cbc3278d13059b35943b5828387be0fd4287811d0e0d004e2c285a30b5e4c5492285e7050629b4b4685b502ae5c6c0d581ad0256049416686130cca5fcc499968d14da0964214869f17ce32b454486c5046605640ad88fb0b86188c31280128ccb5fcc495893114da16d4b46842913f605640ad8d25018a03243324d2591c222fc45a825909a25bdc299875b2d824ec4c5087db042e4ee4a8246658d3e303411996251b7a37ac33186651d7527ee12c874909a210a44fd8cd503824ec40648e6e9a0f0884073954905a50b36bf9892b234224cc4508a6d0b6a5a340ab81ab0bce4f8430e91d9092a0b34b1780a307923d5cc6492c3036e2094413887b255e56347508bb717460e8ca944283885216142d185af262a491434f8c9f17b25a0411982831fe61e446ac892b02ae58940d581ad1a9604ac09280c5019226464c88dea850716d430385cd27c2327c6228d2d0e960a0a4c8c665132128de0b481ab0702454c9fe977c857f17449b4969f240618740c584b307620ecc15f804091771e2c0b48381166a454c94483b107661cdc39e82eb240e0c1c0ca449f946e34a418c8d2485070dcc98c41c1a67624c447088b5126623d449586a50ca222ec66694312e5a341cb1296d9216e07041048541093e0a0c9b14ea18d8a3a8280ec221209938162668e04a0371b0c8f844c7b07e131c50750178c9e1944c815015aba23ae2219c5d108662d82264d9052701131e26484c721cd401e119933e81c7238434f87490d825b6445d8ccd2e5a1944103804b0a821b94071889ca00347ccc314fffaa420a7a7fdd40911753fe61ef8fce9fe71d0c3a48d549fcb1b0c3638db69fc70cbcb964439805200bc21c8af69fb763a4a2c417b86ca05ea7ecd1f317f93f4e16183b486331d0cbeb893111c224cc47a869f199a22ec68396d92e5a012c103849f06313566214869f0efa5f5c39c93e9126514e66ac8fce86cf1d0cbeb893111c224cc47a869f0efa1b043288ccd1176341cb6c972d06ce14e410497089f9f1d647e74319828e0c627e7c6c125e13f36310865117e93f1ea7181f29f7711a4beb4fadae02078a7d0c7570ee53e766e396e11aad3c3e83b8f0e8ae316f42b84def86e637ba6a3c6cb1a8d3aa63658ea888e311c42454f9b8bce4492508c53d14213aae39e8eaa959704dc565416f8f1205ba3d3c0a30f4d1ff606887fc9f2704c49fb407f810a01fa4aac0df12a93e3e30794e683b30e2c0ec4f7f8e864e9a7bec59123fe49a438984290e3a5f842b446498dae19227bdc6a123b525460a289509d7b014c75e4a958cf646224dbc06d136d19ee33d8a94933710644cd4953827a254a0b7c5a702dd0b8e83b909e80ff01fc17143e788060f9a4d3c6a7134d0e163e9838498c7083c6314f6f81de10847444a1394264bac964859714193d862d680909e9701c403584ca9e8b154c0574f41a39a003c192876b2f79115619e86ab0ea6003cb0d83250ed6115279fc33d001d39ae7358d7a891b0534949955109193cb68e098789e4f43ac2fd90f29d6b0864192485584260adc42a8334848b0914194454da0a60bec7b740278a9a) (ReplayFast.packedGroup 6 0x34024ebc4f50ebe1d0426797c10b0a16bc2d48daf0b765db44eb9269127e250c369977719f9275e29885bb099e1d7c0f18a1b142e33ec3a286d314164e5c4928a9f31451d064eb84f5140e16ec1ca875f19c2625c94197032e2230943a0858519b6134c9228a9505ae31fa503cce30a6e16ec1ca875f24d2250c8aa92cb19b6161444d49d792421dea369c5310b0e226a34ecd6500aa37aa154c2a92aea0884bec44f58d3a13d467987d10da613d4679869d0b5e1744066919704d51b4e5dd86d319de281c6138cf113ae491464049d79bae33d427a8cf30d3a0e7c2d289d6940f13d467987510d39275ec9d8b428da713d467998a70d3913d634e85d10d3a13d43e998af19ea282492293e119022ae46788c2728861d5c18a8b23177513d6678869d315e491464089d719d233bc50487430da6281c2978a3d184e126466c810b09a2163c27a84f0947b33bc34e98af248a32043698cf50d3e28244c58bbb2d3e496c0b28432940f01dc30b46d38d3a62bc67a86c30d3e12543698c2706e6262c8248a4117751b4e34e8a09071a288419e83ad203a3cfa34ec69d286a33d4675869d19e2491464086d312820e544eb8ce90b7228f45dd839f140e33bc3e79897157242fc61383711685281e34e8cf119d6281c6768a7f0c9e35941f783f50e9e34fc9a44a7f91f63362503c93f11c2281c66c4a3d91ea23cc9228c8119e2611c06686d9168633b431086c7014a33bc35198550ca2606c213986f07be331a369c6d30d961b1c5dd86d919d91a766758cf3147a309c9228c811bae33d434e8cef0d3e585c4c5892b177645644eb86d919d2549c67646d3959e275c674469da48a32046eb8cf519e628f4613837305ae1d2c5048cf10eae1eb45dd86d3058629fc49e87e12a2e45d43ca869d168616141c89811285650a40578343068a506c7014a7f94122c8c36c85b51c712906327865129c633b251eca3d1bae33d251ec38d19e61eac51e8bbb2ee232044f3990b067a2d0c3ea82cb1e6928f63d5838d32160cf48cd4a0b89a227ee2dc8ec293af375c67a85dd141205aca5684392fda137c5b085850b522eec67986cb073e269c4e48b432dd2309a4b0c76b1d69247e9438da0921345e42d184df0f76046cc3048fb8eae2324460d47325cd227e3ac8fcc913723543f188c12aee17fc2fe8c3d24dd1f6e16d93568f2716dc26992430a62161ca3284f08e7724245b24707acce52f2332c6a70f2519063af886d0b7a134c55e456f8ed6570a171d0e703ee0b8a11dc23b2275150e25695ec827704ec07a891709ce53222a0c54f0aa22dfa287c7432ab91326212868d18e5127e0a6851f0ab26464212868c89330e34a1f448f8da2123a1b3c6b51a050d46b468d54859b45644c842bf8e620c9a149caff321200c2141d46b165e0dcc58e4155b00a06aa04cd8af00ef168c2d793150026491403b8d9f1b2e32dc36185a30b5e16b467f8d370b0a02646b0815506ce2fc204cc5cd3252635c48f81310eda5c6c62e8099099a1cf46c38525065a366c3a682d707be079c0fe8757236636420aac39f099e1d7c6cd8745156a14cc4a0893f2012394c45088f5116a2adc9dc89112dee0b64bf740778b5e004c03b8d4f09a216b468b8429248a333c6e2858502aa64a4166971b18ea3cc40ab81e30e9a0b5c2b787572de505562d7801300ee353c9228ccf0b5a345c6e28d790b7a443c3af88d5128622941b38c0880ef0d9c2d6828300ee491400985ad0b5e179c2c282bf02aa32345e38cf31a360e7c2de853321de181c879415588521a841a88cf7150629fc6558be51afa08cc3a28ab52fca5be44a08d7302b2056cc2e876b0fb6382c2a0854302aa1b5c14943518d864e04655839f17c90afe6728d2b0852132203bd2450026168c2d793150b5a335c6ab84d10506360403b82bf18fa371c7ce875b1f9a1b646df42bfa7c2181c15f42838b9a635c48f81310eda5c6c04c872f0e7a361c292832d2bda1cec0e1863480ef16bc60782330d8a16b468f86a10852355c26885a3262a179c6c0807718fa1d3416b82830c26371c7ce875b1f9a1fc43118e531c22397c0db8499104a22441f18e5d2bda396c2238dd10312064c6fa834f1c890a0e16b85af1aae1d346c082330d8a16b468f86a1085213445808afd0b464c542f38dc71f3a1d6c3f88e11036e20944148811050637d40ac815b0fb50a0e3ad874d09a216140ab818b030a0624bc483b11bc2374445e891d065e043cacc80d90a1e1ddc32d94e480ef4f841c6833d1e7e50fc3038c87030a341c0d640138506004c2d18d9900ee32cc2d68cfb1a660d445f6836786ce0b362e682cd123d0d9e2e882be86a30e7c0f18fd92fe50a0e009924505050b3639e876d0262607c47d42838b4616b42c2828306a21d24beb8933125623cc8ac82cd0b9a635c48f81310eda5c6c04c873d1b0e149419683df03ce07e40fe864109de07cc5f5839f23f90b362c285ad0b460d443a497d71256456449888e1117e0d9c1668ce919fa306c55a85b5073e0afc5de42cd8b0a1d24beb892b22b224c447088bf0b460b343328d5f093e4a7a332c5850e925f5c49591591836127e2da82bfa4060afc09586130866496a166c2cd1abe2a445ed42cd899e1d7c60d91fd0b6a0e7c5f7853326f61944b60864f059a2faa1b3cc831942133c3af8c1b0b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6147db405d9fd2038409b85e7319e3d52006d0991fd2003402e860901e6425484185cb08ea0efc8438f550a0a04ea079c00d1fd204dc84c85e70c12425427280f31e16034caeb81b51eaa209c1e68eb903020756ad58fb681e711e4006cfe9026e012484c85e72136186430d800d03aa3c2c07480f3210600ec1298f5502a206040c180151d72080c06c8aaf08965554413840b07fe4abc84e9087284a301c0394253826e609408940f383aa3c2c12985e701e6150e0db8e971ea9094e2848ad681e707547858137213205440c080151d72080c01a80d9155e20ac2a190870a122b549f580f32139075609b909903aa209495b82532bbe3ae2129d099026e0754412881101a606047aa9679122e41fc28491ab210d01767f481372132423c30d935d104a209c40892af00ba3edc0d18f0b2c163ae40c095991ea901767f4908f01c2179cad5400d9fd23edc84c86092136179c2b0800d128a094c84384771e15003607d813701a63c2c23b90870a12596c006805c8b0352dc05443bf883642642fb8aed1d72116c0c08fb708ea421c20185052b0613d42cc858d27460efc2c0937d1ac1099684c81450bee03640da8827079a420c4128811006a022c37f8f8b01f6536c13246ff8dfe05140da8825256e20a484081a500ae3c2caaa95bf20be0c7483a964315c218ac84e43cd881213941e64abda616426484a85f7028a3ae406c81b5104a4adc55e8add1d722af484a8aed828a42642fb80d9036a209495b847927d92ba6185807295bb18649f68829118e067c7c58add15af11dc8434abda12a051484c85f701b206d441392af211e187c206960b12a23c2c0d1819f1c312826210860922da1a46348882492bb0384069908f002a3c2a417c4470c56420a3f9c0e101a6423c23c8f0a8dff100c132c475210d08a622d841b077e38cc076845b083608a491c823723aa40dc132907d2d06604c124927f0cda499c82f9255105e4adc37f921d1c0601447858f8b1b6a3d540c08fe91f6e034ca4446ff9c6603b422d82291c66475481b826520fa604c12487f31eaa36d47c5814b0dfd1fce71982653026053c37f42298d5611fa0eac5ed26cd03ce21e8229045641d41129037043e417c07990830886112c8478eb90fe60754418980283ab024412481bf12ba074c7aa40f3887a0754079495d81220634124907d05ee51c20eac229045641d41129037010201f40378585106a20dc405800703aa25747aa82fb2b6604447db819f1f152576114822b01025bc4016932502350756114822b20ea050c11290370072087c82f804b040601f484a8a0912ba423c20680e10fd103ce114822b20ea089481b821f20be06fc101808100fa07540eb824905da0bec0488f5501e63ae23f9c5ed08f2426a079cabd04a2107c051804f24ae5e1c0398fe920ea060c0a18fb723b2046c7c5802d01e60f74a80843d0fe60e1a55ec0a31faa036455e8073206e060c74c957d23b23e1255ec2292f9e4872541c757280529fe87d8f72949317ec8594a418be617c485548dd9dc63a8c2f88edc8f3716643cd454791ba236c46388250a8e1b6e03081b489c71b6cb6a84e3279928f61b983751609286e05b8f5694332864590837706e62cca50cccb716ea0dc462e4a17884218542ae411381ea13ac0894a098c3e11e430c42578d4e1994b3e825683f7014498941619b5e02960529245192902960528c3b05b6058419e91f5071a4f841d682ab03f6348c69e965d1492375c6a18f450faa1b0c17a85a91202411c69741fb814a30ec19e82db23ea0e341d693e102c234f4524864f03f60a8c6eb86511e8a1f5469d85b10f0a538c9a491e720764e8a0fdc0a52a9230ea0b0d65f02c2029461d81fb179e279caa48b5483f702949a68c3a82c3350405298971875029605281612d0a35020b0c1fb1a7a0bb40b08d43014a0d2cb2e878d14320dcc15194270eae545c7e98931065e2384b31877283f705846a180a505ae5974b428d4106e6262ca8b8bcf125628241514161a84602960528dd71a860bb416b834b2cba1f3c6a08a1906e6545ca1389311256216c8ac827716aa08c41cc81572ef6460cbdc8d3a814b375c6a18d3d02c20dc45aa82a30eae02948ac91fd073e617a052cdd702c20dcc6a082a30e8e0dc45aa836f1a7a350cb2e890112360294c008bcf1a760e7c55a89410d8629248aa926325ca34bc66e858508524e049028d23092a136a0b0cdd71a8634f436182ed05ae59740b0839f179e281c1ca82a30e8e1d5c504890112360294c008d3b0ed6645494b914703f64ebc34797e6941345648d0929f0b6a460c0ab835f0462611c5aa4a079bae1f520b0cdd71a861b0cb2e8a071a82545c38c83591256240c0b04a079bae350c16b82a30e8e1d5c2d287ad2a862d545e788e1014905861198bcf045a1b0cb2e915924624a5c69d40a582c20294bfc98111a7a3f8c69d42778722604415d82350d6e0cbc13b81cd15311dee3608ad68ad7275c2b5943519cd15ae4eb856b286a34722b5c5af0ef616a44eb84f5141216dc503408f8eb6490c3c08745099e487c459808f0ad21e4c16b8681121d023e267921f116615ac2b496f7011e03ecba09598941313d42d7877b056a16a42c289d7140e1d6c3698925099e1d3c35997772326234447388b10ad617fc2fe88ad094655f49214a07a86a) (q (ReplayFast.packedGroup 6 0x18fc0da8827255e4bd44c240e581ca0b1c7db40e582a23fa40748f8b026e00340728eb92ba255fc27c844714e6420a072c0e91f1604ec7858fe900ba03947018ab3083a421c84185092b9e03ce24893d881d304ec7858fe900ba069484d820d1eaa0524074895d002a423c2f980f321320d5c0728e031566107484390830776110c252435782763c2c0d2909b033e3edc1068f5501d23fa40a4805d002a423c2f980f321323ae42248387255e600a074c13b1e16069484d819f1f6e3fa40069095028a17c41ab80e9211e10341dc8eb92afe254421e844709fe420caf6908687734254074908f081a0d5c09d8f0b034a426c7f485f1041a3d54027800d031e254427c87c1031a02ba074c35702763c2c0d2909b1fd217c41068f550292013c02e800d01d2021c1fe8415210e13fc4a8435782763c2c0d2909b1fd217c40a2820d1eaa05240cf8fb7009e017406780e101b2021c8478eb9082a106c0c790872106426427f856109ca151c2df420d82763c2c0d2909b1fd208341ab83b9212a17c40db43b99fd201740a6895c86af08348b68fe8841b3fa409e810b02763c2c0d2909b033e3edc00688271052201c463809706ae4254c6585f1290e643484c820d210e57b421e84612afe3ae21abc13b1e16067c7db8fe9100e025c0d2909b00ba00340a68015211e17cc6d741bf832641fa09dc13b1f6e06fc163c183076506fe09d8fb7037e3e2c0d0909b1fd23d541d9818b030e426475c85ed0ff506fe05d811d035e3fa409b81bf02763edc06981b3104e4abc1da83b30306054c0c581871eaa282484c8eb92c16423a0dfc13b1f6e3fa455e81891d72022484a8145017904ee09d8157017642040d3828f20be0c741da413b9fd228c409d8f8b026e4adc4129506827706fc7f48a31256e2094069831d027508a62018950837f3fa40698a3104521ffc16392b7104a20cc0df82ed1bd90b1e95b8825058e3fa2114cfe914624adc41280d304520b1e8b68f5484533fa451892b7104a034c0df830b2cee41d20dfcfe923b21c5c7c5413ba0ea050c0d94085826e5232040c5030bde230a02ecb9900b901f696b917c80bb080c040807d010a41d457882230456417c84e8fe900ba06fc09d8229210e0d5c21e83b908c20b1c84143b9a11e038481b803920be012c00683b886af423c070822b037e088c81b803900fa02140408af120be012c101800d06ae0ee684c8dcb2aaa04dc0a2813d1f1642547aa80fd0c7e1cb431a4357840606247db8357027a063c7aa435781c200e402587e70fbe20c495b96751e1602440c7819304923d54ac9907c845341d4115805d037e088c81b803900fa02140408af120be012c7f4813b211e03841018229001a55542f985fb2136425428b93008453003409b814504510b1e1dd93832b7104ee83a822b00ba0844111808500fa00347f4813b0996117c319426583023eda09dc2230456420c0df9037007201f4042808115e2417c025909d0406003498286d1058e024c09d80911f6e3c2ca4487ff110a1facadc8137028a421c114cf8b25264252108c00d29a21b4411441bfa13a0034207840b211e420c21d94d080bb41d47f48eb901b2088c81b803900fa02140408af120be06fc025822b213a080c006908104ca3c2c1088f8b034a067c84d8fb70772425402e83bf027a3d5431f908306ae1fdc41997152b4d0176207840500b90efe06c905f00964f8a1dcc145082217c4aaa4211840601f4042808115e208ac111903720be06fc7f48eb92102099478580d9213a04dc1dc90950422205c091948d0a063edc0d1909a877304dc75c80d90456427403e808501022bc482f8223040600341dc8f550d2206ca1dcd0370072012c006863f2106102c93a87e7102e20c4a4696491f6e060c03943579d72022c06c958d2b9201cc0c8909884cb036482f80892b7e1ffc41e950884a70514c21415d94b6421a02ecad7211d003602e8fe9001a3e2c09e8f5527c2476202ec00d1f1601747db8fe90bce067c7859367104a4adcaef930b1d7101767f4800d1f16057484a814d0bce01741298f0b280e0052129c0d32c01017602e8fe92132423c9ae8825256e038430d800d1f1652240d28f0a82bb3fa42f3805d001a3e2c29786190fe606d4414886502ba3d5430f8149034206947db90811e1609944868eb9051e03b482f831d20ea593484e81cf884641620aec52f00ba42640068f8b0bce139c7f486190fe6568407b8e7c80bb01747f4413b81b2034c75c80911e1501762d6800d1f16179c02e819f1f6e42040798f55006e04f407b83b306de064c75c80d901165604abf8059036a568435488250e9a20740ae835705ae0ed4197885d03a2073c09d804b063a417a09dc1b5104e55543ec83fd07960ee41ee908281e706441d9405d9e1601747db80f30276423c30281ac8277063c75c800d1f1647640c8808d0276180c84d899f02861ff457490748277125475c800d1f1601442f39095013205148c7870f2afe20bc03940f39e1601747db80d30bce3d5409e960080bb062c1d9400d801a0174847860f212a181484d85031fd2179c2a18185031e40547db405d80ba00340c78eb900ba3fa40708137001a179c0da8825104e2044957813b2bd202a4841843d2bda421c129909b128a03ca129c00d030a180c7db964f212904ee006808b01e7) (ReplayFast.packedGroup 6 0x16c4108836f275e1cac39787310f8e3d14132c1312f4908460ea8c790276316c13285b9042109960ea8c790bce16c44df87c7072a3d142f190d684231f1c63d41d583aa0dd459382110276316c2c585910546529c6184211842208a66eb8c7a842307541ba8b270276316c1149847173e0e7c10885b90546529c3e98c3103c610a43528fbb12660b3449542298d96611c5cf42118276316c8f88c4083ab375c09d8c5b04220a8c2c5878d18f61f542dc81d5186212bc2158229173e1ba41cf8ea90cea0e0c393923a84530a8c09d8c5b18f616e43da82c3266a5f6488881e70c8a0f7c6d88c6c83ab04ec62d8211054631ec0ea84290d4a3d1c6a38c4f30e62e7a108c7d30f9631ec0ea81e30d3e1ba4b4f8b9e83ab055c0ea8157054608440f182290f9231ea114c13b18b608a42da81570b16233c6359287173e095636c8c6c8453055c09d8c5b137e0754151821103c61f2463d85b918d62c8c5cf42118276316c151858b0f1a1b846f487d512564944abb95e5189d07563e587d318f6078c34f86e9173e0754b678c3083ab04ec62d968d188104ee0ea82a324ba26fc0ea82a30b4638b460f813b18f2084461886a512120dbc1d386e9136a2e7a108c1d52ad20a8a0eac5e7027631e44df816b03aa5ea42d3857b2a9a31ec3ea8f45183e3a941c8820d973e279c59341d58bce04ec503813b18f230c43e48c7b02ba05d460f415d82d605740dfd177189d0576352859702d6179c3be84f90ebe16ec2ee85831882154c2a58469099a5fcc7e48e6d282e5d2c498413b8f9e078c2d487b50f8e1f441ca8c7b05461ea462097b11862126c2c9911322f6313a09cc7b5310d04562238da281d3026430b40a19e4e403204ac095014103962148570815b1a9498f409785fe4fba040c08101d23c52040cef906de015478e80531e060144776802100de04dc07280811dfa079412481151d064bfcbe78ee9033a04e478d83bb0276082c10380ad1e66003421e84471e4a025c1ad860f1e5504ee02a8f1d1e360ffc12480511dda04dc036807100ae4794a7e844709d23c94795860f0ab904e602a8f1d00a63c0c02b862b1e66082c20291e5087a04e208ac0e501023bf4037802103ca014c78180b704d2003410380df022a0144776813700aa3c7402b803702723c6c1ff93e28273008c03883dc810303940288eed026e015478e80531e0601b40378039040a04e478d813b2f9e3ba46da80810492202c34589931e4904ee0298f0301ca01447768e8304aa36d408a413980a63c0c102803900a23bb409b80551e3a015c1ff81391d064bfc12a91e50fce36d422592af1dd23cbcac681851ddd04e609c8ee901ca5f3a09cc0531e06081401c80511dda04dc02a8f1d00da01ac03780711b6a0204124880b1c36264c21e8f2508ba25c479740e581ca0cf478640e99df2039478680531e06014477683a51e32255400640e580a23bb409d80e901ca518c77440e581d204ec02980511e060824776813901ca060477c8eef10324f62072ce83006a04ec02a8f1d0f4e057420283ff1e663c6c31580e51df90576074805300a23c0c1048eed0272015cad640e9865e008403782ed02ba3bf40f280e904de09a41db40e980de0bb4010815d1dfa079409d805300a23c0c1048eed0272015478e80571d0600d40df8ee9122e0be440b8f1504ce003406d8c0515aa0ffc0748f32837f0bb4be7415d82760144776813905f60bdc7748f15031a060c0c88ef91d064bfc7778f2f0956578c9ec8821102616249ee413b80a23bb402a8f1d0a0a3cac27c8cbc822b5f3c77440e580a63c0c10280511dda04e40728ee92f9e0bb443140e585f6518a04bc4230406025c10382051e1a003477e80ef00823bb428280e509d203a63158f1a81cb108c077804129963bb204bc4031df204f43d3803500ae08243f38831012e13a478d862b1dfa0becad3409780ae1e9c77c813d006a1f9c44492751016045477e862b11d23c6a040c2ff022101f6025936080bb63348b640159036204446588250db652ba006c13b1e1601f48478477002a42540748f8b02763c2c0408fb70346426c2818fe90be2017475c80d9001a08a4843408182763c2c03e908f1fd2017475c80d9002a42540748f8b026e03ec23b90872666536a03ec015212a03a47c5813b1e163fa4006807d1f6e3b440408e7e80fb005484a840d1fd217ec02e8eb901b203a47c5813b1e1600340d1909b0a06254202ec07d002a42547f480e91f1604dc04b8811104a017409d8f0b012e205c44a821108ee0574841409781d23e2c7f4891727b209947aa407d81d23e2c00a909502763a6c785405da11e0384afa401582763c2c03e8fe9002a423c2f9909b03463edc07080e92afa3e2a00acfe901d23e2c09b813b1e16017400a815102a63d5483a80f52b32204c4088807104a566c8d7907d1d72084484181930226426203ec0e91f1604ec785805d00fa423c00a815102a63d54acc80e91f163d5407a90751fd2204c4088807104a566c83e80e501b23ae410881871f6e06fc04b40e581d23e2c5238fe880fb3fa40748f8b026e03840728f5500fa03a47c580e51eaa03d47f480e1159641d40a981d5213604dc0068509210e06d420b869083ab03a47c58fe901c204ec78581a303a903967f480e101d23e2c09b813b1e160034072909b0346))) (q (ReplayFast.packedGroup 6 0x63b42ee86c51e7627f45638aa9001a08cc7bd82d3297628d405b8ec7051e3ac2148c04f051a01549e098ed08c201b4038855b058e013c040805500a60a44147839f20ce41bc28289d885230b1c02a804f201a438c8798dfb06210a3602282c7261a013c036805500e263b42ee93c1131e5da44c6898902ae51042c2855b1add07962f2930c808b01540278e4a80430b1c146802103ca011402a804f30f21a644a4804f00aa61e4c9984350ae20a444fe897b0d964f0482789d88523013c02a987932661b447a6930d0b6a0a4457d93c126722a2a148c39f05964f84bb48973129e055c54741e58042079402a804f197e61e451a993312fe0e7c23089d083cb0b1c0224021858e0084022c76725dd0086146877d058e0154029804f004232fcc3c8a35084e10d4c9986a51552268457d87430fca020472c9065240224ca010c6e1058e0154011804f00e2020487590e3080200847b38491087a0a441ee90e08043008417682c721d601548718401009e020406b805320ca01447cb828d0dc2011401b8981026a044487b880510164adc44b8f1124ea522425484a721f2081c7e08597087a1a9400690f5288e1bcc2ba84fe80430b1c875805521c61004027808101ae014c83280511f2e0a343708045004201bca9e97cf1ece00dc09a8543094e3a744548207040a4abc00690412c1207941348ec68a87015487180511f2e1004027808101ae260487b86e10a861ffc455948909523f042cb87cd21ea15d454b91df1365150e35280511f2e04d401b805320ca011440487eb00fa0444a6b82090e961664a4a923315a5124606b84a7114e22a495b92af291258247e081811d8d0a46221844721ea063c763428d858e0a340298051072a4a0c395873106590a360278055261a61e4c99899d051a150c2f28b02851b013c02a9879086a2a843c09933133a109c65f8a2d0da24c342da808100a639648328291051a5a644b686a90d0e23542484543873e11844fb44ff953a28948ff92870f661d5478b4491945a2a844758a5e88bf50bc0108023235a4df43a7839d0b625aba1e6d5a72982294a187c59901490b1e98685e509fe0b1c3c687d5061e0b1c27f930d0b6a1f2457d82a300aa013c65f9879144a10d454e91ff13c61ebc36583cd13310c3e16384ff061e1e34503430f858e13fc9868cbf079a1f2418783ab20ed0f36029804f1c5d0c3e3c685b5009e01440d3815702d6284c1878743146a2a0c506430f8f1a014402781a702d6284c0ab87430b6a014c99d892b24a20f3495a830e879b2684908898c858f13fc98682c70a86117c23083cc88bf2afc036806b00a6013c037807115ce1f5436a87b91bca2b642a386511e4641ac874828f08bd0f364fb87c9157e16d458183cd12ca2b644ce8621250e24fc4a187e30922160e0b5976889232a8445a839f0eae1e0c2488a5f12fa14f450584d10ed24cbc9dc98388a871f3c2a14571955227741cf898c8a871f1c3df930d09fe150c2da80550046013c038839507ba4b2c9a491550b0a193cbb481570ae236bc2bd8a3515520c349e08a8a8af74a7c3ab88c08ae3299c0528a43140a1b0c21492128a871f1c55885b515de1d5c3df8a1d2f8216142d48a9b14a223ac268977711a10b1e2a18af3058e078a2b0c2d71d510b1e27f82a3261a1f1c2b88afb0d8617742b08a9d0b1210a41634571893615861ca97e31449151e02a804f093640e451645438f9e2bca27fc055009e63b2271c6d72cb112463a1874514bd11860b4976888bf25944ce443b809e0144c414417882e295c29b8a3a882f64342988a7c879b015402983cb8d9a59621dfd3870f2d0ee60cd982703390e6e3ab954f15690d5e1c68f3e85ff03b405c424d849a1bda17bd5292c5604e216fc5370b6e4d042c488d124a222fc471926529310b362f98ed884ab12b46624229a95636ba108c75305be1cfa106c58b13bd07563279728837f333c63a8371170d06f631e88f1120a03340de96d9045a63ca0dec6210d82194431e88ef11e2457c482842723c105763a69762803b1ac43c4801d037904ee21a816b0bba2bda09cc13b18f204e4b42413b827206fc62d813b0b925e9c8bc85a3305e05ac61884df0c320dbc620861b0afe1a942cc96bf0f3612542138197104624ca09dc1bf18b604ec7b28b9e827705740df8c5b02720754618813b2f5a31ea09dc2a303c6165c36281bf18b604ec49e87e11f7504ee9228c1f073e493c0b5813a83ab05740f186c5054606fc62d9245183e04e42d384e3158231ec627875f3236078c49e87e12d6a31020aec2a3037e316c9228c1f027226fc2ef8c7b02d605746188fb31d4a08320dfc229248a307c0ea82a304222e7c1cf86cb037d08461088c31248a307c0ea82a30b1616e49f98b2706ea51b44959159250e0952108d245183e075415185b902721ed43e68f7d23fe0e7c0f19287173e275463641d598825f1c62785cd04220754618421182720e6a0eacc41248a307cbe38c4f137e10a4352968d2fe6055c499892b2d3e45645cf8991070a078a0dfd271188104ee2dd81be827304ec09c8bff183d04ee8f481398422075463c813b18b604e492482a28423075463c82110fa20a8a108c13b18b60844618842903aa31e43e387cf18f6078c24d86c3058f4814133c5b911a625047af85688423179c0ea8c79137e) (q (ReplayFast.packedGroup 6 0x131c6494805a48a324c26387ffa48a324c2d798af1a720fac3fdc7d30c0d1fae5e687198b761faa27dc5bb254651cc94344c786ba0d366eb8d3880ef1f4c6998d3509861d5c3e88d370e861eac26387710a5e01dc3e98d330fa234dc69a87430986131c3ab869f0d860d2c1a68d312ff21dac0ff8b532d5a51ac33295d5126616d447a975c898f1a7c491891d11ea1f8417a96170e120aac61c836f31f50d363ab87430d3e1b0c3b98771065e0d34bae98010b6a0dbcaea434d8c421d0c3bf89051206240447887e122b25cec3848ab5253e079c1a684fb064a04c469044c38c9e1944a718d3087d70ebc69b83eb1a661a7c9f08c3905ae1d2c1b988f716a608c4c10839887d70ebc35584c6875f34dc5e683af0fa6279c6998b530d3e262caa48c38875f08cc365839f075e34cc34f898b0e32645c61c43af873e34d45fe89e7127a2d4c1ac83af18710d7669b835d179a0fac26186e887d734dc1ae8bcd13ce2d4c3d5836f06e60fac61c435d9a6e0d741ba837316a652c461c435d86ba130e69b86a709862d4a1aecd37014a11b41ae89eb0fd51fce3a589ea86bb1b1c1ae44c3898624ac8d0893110b634dcaa48c3922a2324c53d827717991faec6c8d20898734dc3f5845f18721d2c79e8795098634ca3f5cd372582514c66d47cd8b9622da3e0c7470eae212a3dcc13725ae048a3dac14d0bc91ea636598f68f4f0dc44494547a28e5a541fa85468c0f181c309c6130c2203a23d0c6572aa91d9ead18f370dd51d963ad820c842308cc6f7401f803e084200ec01f003904ee00f813a81d3007c0744013803e004a263c01f098d08ee00f823a85c7007c1714433803e10ca149c01f0525150600f85408133007c04c4077803e01da21cc01f087105ee00f817a8eab007c7b74751803e48d2396c01f1e89071e00f81c68dff007c77246f7803e32ba379c01f168d1b6e00f8b22800f007c00346d5803e5f32367c01f10bd02be00f80ae898b007c26246ad803e439a354c01f28f11a4600f8eaa8d0f007cb534649803e42ba31fc01f0c9105f600f817c8c7b007c8264385803e0e12306c01f2f0d17d600f894a8bcb007c56845a1803e16822e7c01f2d39172600f8dc08b7f007c4f74583803e3aca2b8c01f1d5d156e00f96c48a8f007c7564543803e270a27fc01f1d49136e00f8e928997007c74844bd803e3a32249c01f0979124600f84da88c3007c745445f803e23b221dc01f1d1105be00f816e885f007c7164179803e05e204fc01f013d105e00f921c87bb007c71043cb803e361a160c01f05810b2600f82c88623007c5bf42df803e2bfa166c01f15ed0b1e00f91ca8063007c0184087803e021a148c5f70bea3bca146ce7b211107ee73d908c83cb290452490ac81033e947c185fb1f3d01c629b875b113501be9a0849b119901b67f382cd1fc1013e367869a808b1b0c993401f803e1744b5c40218b761eac664891e803f013c00f8021092a058420b858300da1d7c2dd80451486134c0388054808b007c0b0804f082e160c036875f004212540378a9d31ba161c579911303c65c0c35687cf0b620112037c06f00e31614be08a9280df1d140108495003e16ec02984cf0ebe17f4011911311ce238c36588e1272e26343b88aa1268e2a6a036c04f003e008424a8a3b14fa29ac26885870eae01ae2dc8055a24217f2029c7490b2a527a027c5e3009e635a028cf691569008e8ca87ae803f008400f80230c1a5ae2011c02100a212bc011405180a2013c6eb8afb158e007c010806d1e9628d4249843515520b7c5458a1703f501466eb8afb0b6a2b1c00f8021092a015402880230f9e2c0c3a18cbf146a4cf42cb89350fc617f4297853729e62a2a011cdd7003e0084035807109961efc3ea401f803e173c00f806f0042007c02986090c0a2c0c5338081146a16642e680231515020601084ad003d014e5818a67003e00840278051087606a455481572d1a12b451a401f9bae007a022c45f0b65008e02a80511b9d007e563802316060114533801f01022a2a00fcac7003e2aa40118b030b160114029806d03ca595c89c41e58a5e178c0fd405380aa014cb25907115bd01160f2828d139a008c581801f15522b1c010849500d601c42658aef08b21a7c53395110e9224cc47a9411008a193cc478ade851b2b1c00f8aa900462c0c01084950e96011456f81e515de1a7c53389f315f5079600f802325520082022c05500a60f2c563858b004212540298aef245e5f5c54589351f3616dc994402380424df42d88f4b0d5a117a00fcac7004201b400f802300e201142ea81e5095e28d41468b030d5a16a4a1783dd14ce332c08d8fd6851b00840f284af146a01142ea8a8b0b6a2b1c24a8a67125a5fca0f2c0450baa008403580710996256c2d38a8b158e299c040c5310b2a332c89c4045886a008403580710926412c265842f0b4e2b1c560816b15161e845338ccb0eca2c0a010c1e500420b1c0228aef010201bc5738a51261a172c53b85c72f8e2a6a040c1e5004201141639685261a16d45738ab115de015423097690b0627b40ab8a9b0b16233c94380bf1b420e7c8a3899480df01b4035801f072a16bc3a898b12cd65072022c2c7009e02040298051008a0a341488f97051e3e1a022c045058e079498685b5009e0204010806b00aa014c03789a108c2) (ReplayFast.packedGroup 6 0xcac567436b83fe0d862d882648657086403b894100061b0c35d926325ca07fc2c284c704f908661b0832b00061aec13e8219142215ec327865124c6616c4eb41c78bc6071a10cc6bb310e1eac2da8219038e26f210cd8470d7609f42dd85b5310e64343a2875700061b0c3d582650b0a071c5ed839f2f860c54790893f05f21d3c5fb41c78d76621c132844f308e0e743b68131116e5d340d586ff0312071c8ce82e504320c9a1b0c32b0e8a000c35d8c17310e09f4c8683610b6a311cc2388b7172e315c1cf865107350d860018a1124c630a2195c0030d760cac1b084d10e8a1d5c361877f310e09f4c868acf241a161c2dc8a0b00aa24fc16c84a3116a5fbc27843618eae000c36186bb04fa636c9318c10865713443a2875700061b0c3bf86bb310e09f4c868acf241a161c49f87252771000e35d800304fb621c0b0424d8796093210cd1c5043209f20f2c1e51fe23fbc2f78ff480070dac001408f915a023a0eec33f03ba003a153c785065640a4a1e85852f1909363b690288233179cc86883f0a62357a058c5e70499000e6eb80028023179c00840038bce0e4c2b3800300232e146cc85b71af5000e1b085b10ace177ca2d85e70aa60e4c2c2915103c60e7435d82490f1a1e14c2385d30caa01240588119026e0a9c23c8483034637dc7dc8df51f8a3f0c24e8497161e1c5c3ad8507104a209c448881110f2047c1bd8379000600445fa93e30cae0f8a153c137023a069c0c281891d021c5c4128811054e566477341199f5e06240d18e9f0ffa3bd2058c11d02ae069c4d68957016240247fe834f193233448c08bb0816355f405882610231195632a80771b3232cc5f68d5d19761ea232ad3d7262223544a186551aa264145674655a622234447088bf116a5e146bd87570e9e464a2efc9d71a31174e81090d121de3c4c2e981ab1f9204741a78c99194e5e149a98cb28ba706140c48f711db646bc3fe88251e5220440cf95991f45159e2f383611ad206240e391f530221c8479a873d05ca0b14b488200838f059c098876d2f421aec39781c7075651221b0c5e704cb0e7439683610e621cbc395826487270e742d4917b0e590406080811a8563193c34e41ff83fe375c67341ff99c60ac45dc8393239e31fc0ff96ad0ed6337cc948cd9067a1d5c01198110e822d046728375122907fe67182b117721d5c3bf802303ce07fc66f973b11e224fc36f9847253e2d042da86a303790e4e6718c2505622ee41c9807731b2008c3618cd90e8246442de8ce5127a1a7c3f095d52c2e0dbcb0e8c7e87270ac47b28bb88563338c1c98ce50562193c2b38a551682279cbb88c7e8acf008c1c98ce50d3e1b0c61285df0f82262c5a0915118fd0e4e35997c90acd0ac6158839318fe0e7c0118ce3156a250447a829f2a922d021c9d7710563338c0118c250bbe174c63f865516820ac43ab8819072633922b3d8870acd19567ff95288ba7008c8a88b410d460ab49a5875719c50ac615886548697193c52a42b180460d2c672839f0d86269c5a0869f1316552461241e98eba0e7cbe1894111ea23cc34f898b0e8619447e7973b2db20e6c4d881e90562100c44e434b86965f2463f434b8046338c66f865106960e7c55a894111ea0a7c5a08393872646b43e885678ace0292011cce12eda008a27dc32f0761008e2e98ce709f62ee401185df873e1952011cce10ec6337c01184fb1772174c6738ce319ca1b243a189ff14062ff449f88e10bbe0b2c5a089e70cab491463f45df8eb21f4c806896b0bce0034aa580df065e3c843b984110f41174e67085d3004513ee67083eb004733946718743014a1d8c66f875919c2177c67386c70fd6336431685bb09f64a1c32a8657127e24f44a188e10fc21f8c01185850e5a0dbc1c886651681008e3a189ff1406008c2ff80e124111fae3b18cdf0d8e33943a180a50eb24e5403b92c10b722b3ca019167127a055c3f0878f28162d048a98c7f32520dcc61245df8bbe1f242d992c12c5a154c31691388ec733843f58ce3100a339c3ab8763184a492c5dc92450ada31fc3d3889316820dcc55c87cf19c92016c078763900a339c3b19614900b338c3a08ce519b21d6c6128805014a20245a08819a2a25fe463f948b177120263a386a706ee45d44f589310d9623845dc9749254520163e984b72a791fae67087530ed626e22b6c5b5116d159e3f58c7f184a338c3a382d70eae1d3c3a09155072a01dc94192cb0b7233842c2929f152a24f490f886f0262159c1cf98d91771159e2dc85670ada1ffe0ab97d48acf1a142b3933e8fd764a43a047198b12131e214849b2409130e1ba823104ad0fae25b85d131b25a7c92d8165086501de1d784c700ee62bc69c4077875e491403b8c92875f0e541a6c34d06bb130c9228c9306ba01de1d7807707d5130e96584c316a61c6469982cb100a1f3c1d94719901234e469a87ff014a1c649228c93156a4a7c1cf87ea8e33201438c87ff1a6a202469c8c390b62336c35080a50e8e250449f88f511c254acc00864f1a62205e6b693488e33130caa48b52898720144048d391a6a1ffc05288171a661b0c38c8c391032250447a85b119b654acc3884c3055a2f3240cccc93252348238cc757248a324c16b83710f5a2f3438c84c3253e16c44a0910719b5205eba98804901350d440244c7a48a)))) (q (q (ReplayFast.packedGroup 6 0x13e428e8e3f080a0f92184c30906fe381a184c33f1c6a05346e482030426082410b820f1c52389c7268e230bca0c8419191d90c5610941848e411c7a021c70f851501d646946ea899b1b9a179c3fc8e3e86ff476419f8e35029a018c6e486250c420bb41bf883903de389c19190290a2a0cd44328829036e06cc2f380e10bbe15521bfc33f05da38d40318860867f0534031831d0262476471386ed067e0c2c025927d1c7a2acc71195f10aa6594401d82050bce39041bf8e0680c7189431080631c0e04f40a181371bb638d46f3831d23b2389ca61862505da0c2c2f045ef89f21bb22f0c1d71c45177e2108e408ba759fc1cf87230e2a1c6c39298368b8f1dac173873e80a30e7c15680508b7f55540a2813724dd151e360954088df11bc120854682f705dc0bd408f923a023c48d45afa5be06ca087c10f0a7e13c22d1cf0119a115fe9228cd08af7079c2fa4507a4962f621cdc6e101d10a461488f1f0bf23bd2091c5e70d8610a4091839a876f16e424d804487434ebc0ff43678b0a62946c241ebac562f1208ac4070229048e2c4858d014900660918bb5174e00640f58ba4824750d426d401983522eb42c983a100321d4c0918ba9176614dc1db93db1762614449a41eb974e06a426d80190ea62eb4b158bb50b2a0d9c0f544db874200643a9812317522ecc0d48bad0a6e1d6c4bc8975176e136c5d89897176a1d0c28387af0ce22e9c1db89e900a62a7c9b595108a0f136c5d88bb30032625c5da874303522eb40918ba9280a141c5d544db976606a45d683a102462ea43ad926909b62e9c4a186d317550e860d48bad02462ea42dd83a083d71ef45d8401980322eac0f587c3176d00660f58bb71722048c5d48bb303522eb43ad85b7286a2ed42c58ba70da61ef449a8019176107ae5d98b910e8e048c5d481a9175a07ac5d59405176a0e54bb68bb1061a5f8c5d241eb89b62ec42bd81eb03e515ee26d8bb12e222ed40d48bad02462ea42dd8507250d136e0d48bad02462ea4664893d0fc245545da96b5174d07ae0d48bad02462ea42dd8bb303d624fc5378ba683d75c445da86cd0ed606a45d68123175216ec5d9875b0f5e19c45d385bb03d5115e2c5878e83532e9c0d48457176a048c5d48bb309b62e942cc97f3126222d4b7b85678216126226dc457176a06a43a984db17620d9c2c7956917550d9e5d9812317521d0cbeb8931116a23841b344db83520e3422b8bb50ea60edcab08ba4876f2ecc09183b71751115e27e81a8876f1664bf9989f12610caeb609365221d06a60d487cb0fa22edc5da83b706562eaa1dbc1a90fa6171c3099822835317440d441d58b1e34520d4c123175206a40ea8bab0b7a0e866eb8bb683ab639c26d85a30c3200acb5f816b0afe065c0cc839108ad06a65c881d503522ed2195c12317525f1c5d341a9974e06a42d685a3174a29b45d541a9974e048c5d48bb30c3209ac0a881a9072260bcb6e8bab26722e920d4c61902a2053430d8b0706ee43740d4819702ae05ac8ee8baa8353061c0d484ad0121075609185af038e629c1ca8619305a0ee49398453076d048e0ea8bb7024650d45da41d582462ed40ea970302462ed419585af17590cae0ea832b0d8e5f740f9432b82462ed45d987570b6216a45d38ba531b62eaa0eac1d506561f340f9432b83aa2ec45d38123176a63445d585cb17661d14195852f2a8a0f7c29c832f1da50cae5d987450ca218843ab8771124e24740f396a505aa48f20eacbb317622eb40ea86390ca22e9c2bd85b50b722eac19582732fe907565d68bb3176213e40f997291556193c5d585b90af62e9a091c4f91766159c5d8869f02462eb45d385952a22416c49888e107422edc3ab81d525cd0e865d9856717622e9c0918bad0b2a416c0f985e1116d048e5d38bb30b7e1d5c2f3856717621a7c3a184f930322eac2c78791126224ac470925122b22ad4c9481312e360e845c8815710fe21ec8d390a7102a20945d28123036e16b47c045bfa6062eda2b3c567070a2eb22b3c567301e2eda2b3cbb30eae4e545d598dd174d141e49e87e1174e2ecc9ed8ba50e861654a55940b06de2c1c16585be898f163ca87449d8d42126c4f9439d89a616f46b5432b82623b4c9ef8ec0846f643479041c7aa92071a10cc2372dbd071e8a8800380061aec10c832b038e0dac3a7926325ca2b2468085850b5e1a846c5849b1b3a27cc6c997f917e61b141c986e50c9e205a1c9d90d1b16241448588b511c21f8c68185fd0ada358a1b5d15500ed071e195821906d6071c93181fe838f355400186bb04fa0c340e38d2c86d74b942d8836b0656086400186bb04fa3474c238c0d0d8a1c644699341038e35fa1b5c6bb0726621c00186a106d50e4e195800325ca16c40e3856a86d7058424d89f306c3042480c432b8f8e0e7491b944c84cb178c45b42198656086435d8265196a09f464d80030f56179c1b5836119150dae2c386c308520e6a132c21902720cac00186c307260584132836b085216241cdc71904cd0dae0b085b905ae0dac3a684d11ad605843d5839b073e0d8468797f917890e6e3d5876902ae0e6c0e389d687370e742d8968e86d71eac1b5426580ee000c0b087ab04ca16142d88cfd0936444c0e38d5e87271aecc43421984320cae3d586bb310e0e4a10cc21900ee000c36186bb04fa) (q (ReplayFast.packedGroup 6 0x384206800b1c7a01046f38063036a2094448805f1c7e57b421e92dc80bf188c310850507c9002e311805f00163914204831b079e376c082805f0016391418d8ddb0c4610241e884e51c8e381c0208de7030a37c407d862107ce38fc23b84751baa392428194a88017002c70340619c6a075c711400b810a39040208de70016376c07a805f0c46019c2f3860f1c8e13acb1d806107a1019e0428e410842019c8cf8e3480cf002c6ed80411bce019cc1e8e4680cf188c02f814b1b9a019c21e83cf07fe38fc0428e410016376c0208de701ea073a033c0d9010a39040208de70016376c07a803b00ce0ffc71f81cf88ee3754afd91168297021472084210076018c0c4940108ba37c40a5806707fe38fc23b945d1ba9052e3688dc901be034c7148dd50dfa11cc0dd40678082379c02480632576019c71440859c0e188c02f8407079e111c6e6800b1bb638dc2758e4701c201046f381891be245b441288110109002e02f862302a2002c726840b079e044c08240678882393a005c1510076002c0338e41013e38a40a58e351c0e084c0208de701be571a0e1c1851be1052e0338e410c46017c00583cf02a216847c780ed1c8e112c6e64113942e393a033c62300be002c03383ce820b3904033c447088637340c78e468017019420383ff1c8238fc0338151013e38a421280411bce04142e790591c6a002c71341058c4a18840768dcd020a389c143870703d9041632284bb0ac5017e7038887102201046f3805f1bb6044c08280851be1044e7038889104e010438b8de681d7188c31083e280bf381c0758e451112209c8b68e07111e203c44688370082379c031805f01be03640708e291b9a39043aa8111022638d41768e4703ae11741748e2281d7381c447880f0082379c0758ddb01ea13a4b38410581b206046e640eb8076221c70381051be2381c44588d91112231441380411bce018c34086730e4603ac0c281811c8e37342fb844b155e16742cd92cf192e4b12082c8110082379c02486250c464f6407d8a710a0a1f5c7248e3f011a120c6ea40eb910e00ec0208de70092189431184e51c8e06146f880fb0fae022c0c78dcc80cf11dc6ea404180c60c2472280671c4e073c0a58e3b020a38f402082030416081c7268e29082e027c07380eb1c82381c6ea8dcd0bf60a3c525404183e2376c01b81051c7a073c0a580671c4e012c1848e4500c61894311862103de210c4208899040a088c1048e290082390420687e9019e104c0e14041883603bc0204209839e081411186250c42019c71381ef107220940f88ddb006e041471e804b0612391403196531c82106c0208e0701da46bc6e642058c4a18840338e2703de20ec41881051c7a073c0a583091c8a388c92a8249040a10342088e411c9a027c1158e290d1609446e642058c4a18840338e2703de20ec4188e2324aa073c0f8884311be21046ed8037020a38f40a5804b00c61fa4067860d1c9a197415985de83e3073c0338e270c4a188407e91d929f20bb47118205298904160e780671c4e04146ed80fd043e0814a7c8e22820b0c2472284091c76019c71380630c4a18842748105111a223c420880f03e20a3c6ea819f06fd073e0338e270612391431286211c6a08240f7883b11120a746ed81cf1c7a0c6e2048104839f38d40338e270412189431081ef107620c414e8ddb03ae388c1848e451086237c0e785f483af189417d81d6853b0c247228e350c4a18840338e27041207bc42188df039e393410f8e3d23b218ac007421f8c4a18840338e2703de20ec444883900960c2472280630c4600ec20487df07a21394723818f1c0e03646e641cf8c421dbc10b84110cbd070e1f18e3e80cf0c7471a83091c8a018c31080671c9a1dbc10b84110cbe237c4358338820b188c27483d080cf04c4082831d1c6a0c8c1908dc90c4a019c39f90290c5247647118ddb05f63f6c0eb406786460c846e4872f0386019c71f8419132d070e0e18e4101c2381a0e1c0cf024a073a033c3091c8a100c0268105063a38d4031862500ce38f4315800f1c46476401c8ddb0fce0bec775406786123914201804d00c6188c310803b2b3e019c4338899111e0f941e8853309d20cdcb8a8dda820b087c18e8e3506460c841848e451b92017c2f0820f042604147118e29038618ac14e8e3d0262266c19f893b0292027c18d866b05361d4219fc25f0a860f1218dc623013e021c72080eb1c0e37342fd844709490c260a683090636389c18e8e350bc2085c28a95ef1c990c6e1848dc904120814105833f1c6a388c726876d0a2a0c6c3db433f8412082c71a95f11c990c261848ddb006e053403186250c420cfc713804b03de20e44128e070c26195c6ea80d30fbe0ff42aa85e700c64d9a32bc6131c0e1894310833f1c4e07bc41c8825029a018c0d28e490cae390421085550bce06da32bc0e11d09195621094d48c271894310833f1c4e07bc42188990c4613e428e83e91c7d0cfe7038309063a38d46ed814d0c26195471e841d0cae45b4412882911222194a2c8e23067e17d232bc14d0ab119560a683091bb600dc0988655009a147c71f46558c26018caf793e308163932309c0e101be3904714821b0bc917d63158e4c8bc337241048217041e389c7268e2306420c8c3db45df9c520eac727437fa99a37c219fc6230c42) (ReplayFast.packedGroup 6 0x20948028073014e46bc76240a7831260ec86d4073a65a40149e4831708fa062476280d900c700dc7ca800900ba3d8a02cd57b102220948d74009806e3e5480280631f7a00242f380852b550026802800900b2018c7de807321b6063c76280a721aa4c7401b8f950196141423a90c48197036401b8f051f29029e06c80372b563e52039c07321a9018e02c90d5200a018c0c290db00e717dc0b04063830a401404285e700b2002401b8f95026e187c23c8f15036a209495b81812bbe3b1202cc0a7218210740399005010a179c0a880371f2a01640318fbc80b3029c860841d00e605442ac80090c12433430190db03023b142249005010a179c27c8058814f00240398609219a180c86d90050bce110c20380372e663e52039c16102a2401403990db0bf2034a039c553200a00dc7ca81851f7a04dc27c93d91026063c9578ec501160e1c410843d0abe46b42d94009a00a437400485f30bda17c486690db1f1e4352004c00902c1016601b8f95026e06d4af193eb1f7a06047624009a00a021402c8151006e3e5486e8137036a20944138811255e01cc27c8509218a56ac08f8fbd001206140c090db0c363b14ae489af218101ce01b8f9500e6401202cc0371f2a40145ee805900e702143dc4059806e2f7486a900521ba00dc7ca813700b2005486680cb27b200247de81850302436c7628aaf01b2209c9f58951255e10f42258411014e430486f862b06b601ca04fc421250900de0989005006e437404f85f30bda17c486690db21aa053432a409f82c2027c86a851f013e435408290cd218a10040269005010a053409885592cda109486090df007603b4aaa8143027a428c7b180fd129a53e431a40ed842e082c0764105813e43540a681312ca103b608290a2810b038404290cc813f00dc2978161013e1872033c0d900ce3b12069d5952199027e30c84b70131021606f80d901a641f47628f15095a021202cc0e1081a254201bd005006e016486a931d076206847de90bf08f2051478a808d273a0a3c0824059806e179c9984037806e431428f900500b206847de90bf006e431403290d5028a06d441292b709063c5404695bf0209016680290a3028600dc862806503423ef40da8825256e120ca448f14806f0444851809f03423ef40768f63200a04f401b814d009a019402c81b525fa209441492b7236e570486f90cd084a08942009675010e4aec78a80e720f9044604f80ed1ec6401409e80370bc601940da882b2be2437c7888105863a4182076c1a11f7a069485f8f1501da0c748ec906105da0c2c14783cd207d03b680289292145027e802806521aa051407681490342069485f8fbd036a3c544128829121a4adc4328289051e59d483e9061219a0c7404f90a32c9a437a076d0d5200a05140328f6303423ef40da8827100e521c86d90d50806401403290d5028a06d4415889702c203b404c90cd0dc212a2079c6e1013103b6302816081d7037c95d40d181321862044c3b3010b0244728808480cf394407080df01a6433483e8f1500ce0244042c26104da11ea033c0d31e2a0384866845d21b617b423c90dc80cb038406990cd08f23c52030c459013253c202fce0107523872020c6e11ea100e676495c4801701046f3805f1bb603d401c8e45001638f4030862107ce38fc04291ab1b9900e603080391baa022471f80411bce017c6ed86230c4211e4724850907d2226440d8916807301946e680411bce017c6ed80f500720124033408980ca3734042c0411bce017c6ed80f50072018402484771baa019e06880890109019602f8ddb0082379c03288991036245c030800b1c7a46ac71f80411bce13e42848e490c12154a032c00b1c7a01848d58e3f251600a40328e4d080a03aa032c061001638f4b07824901da017c6ed80411bce18ac7118065106a202c08882fb1c6a054c2d0406580be376c312925503a6389c5758e3480bf017c0a8811300c1017e030800b1c7a01046f38e4500ca03cc6e680671c8e533c71f840300be2264703881b27b2070a079c06500c2002c71e80411bce46ac0c08e3f1c0e37c420180f300bd03ee07f819a80cf019c2fb8e0680cf381c03280411bce03643dc406580c201046f385030a0a392423a8e3e8073002c71e8061006e376c01c8e23006a37340328e4501da116c310823f083601046f391ab03be14ac3158e3f058e14a472685051c6a1dbc53c406581da106c0a881df010d018e08295e280c3390470380e100ce39140058e3d0082379c031862301f639242f980651bb603d40da8825104e20ac44888111062225c8de957b1c7e13e403040659c82381c07d8e4900ca37340a5800b1c7a019c722841d0082379c0a881851c8e04148c240fb80ca37347208e0701c2002c71e80671c8a01046f3806301f6180c723844926ba4fac2f7819c81f7052c70380671c8a39040b085f91c8e06146ed855300ce391472080411bce13e428b80fb1c7d01967208e070296002c71e81891c8e17e40338e450302376c0208de701ea0384031935d104a209c41588111062225cabd84f9039e38fc030d5ed087a4b74ba880651c9a18acaf880608297052c6f841cf9c82381c031935d104a2244311862108020f8a0a5ce070082379c61e8e40820b13e42ac40fb8c4618842eb406780ce381a042c6250c462fe2033ce410bf6))) (q (ReplayFast.packedGroup 6 0x32ea1a87bf2d0a1f3c68c839525960514c9480ca828b1efc61a87bf072a4b2cb4287cf1a3207fc01d8921321a05143c1915501963404268889f04ca344a0a2d2450f7e323a01dc03b2fd200ecb4287c7044900eeb4287cf03c61f4415187c7292600ec0a281eb0456071c1ca839f16e62fbc35187bf19fa126cc6c8d5f0b761d7c6648045128224fc15588f5075a54ac19e864f0272538c16b8d8f02ba01da0f5c145007649140f587bf1916275c1cf98d9178907aeb4287cf03c605143e881230545051601d92452d0a1f3c0f187d105461f1c66a8d9d038e1efc5c68d1d0d46126c21485891aaa05141a790a711a62284377988908990516b4287c70fa20a8c3e781e3248a36743df8d1d072a071c5c68d55093605140058cd5046209946de86c1202202560ab8d6880775a143e39493248a1f3c0f187d1054600ec66a8d9d038e2e343df8d1d0936355404a81458b1235fc7cd8119a68216dc4664095885208c435180951b7a18843609625202224040ab987130e6403a04ad445245e193c0f3884f2496303201dd245007602543df8cfc812b071cb4287cf03c61f4415185b930c6250447a838311aa1b0c04a84d10b0e15a433a81190dce1b9424a8395028a5a143e882a30ed2055c2c3838309a21f3c0f185b930c624f443788b903d604e4a94874d169616c435c9279079207c427641ebad0a1f3c0f1962b1696275c156987303d5046608c8095072a0514b4287d105461f3c0f186c30b0e16e41c188d509a215a433a9863128223d437584a30c9e1a043b48157127a21bc49f88b90fc6056412085ff04960b5ca9486670ebe35a45b3424bafde08e41e4934884835a143e882a30f9e078c251849530c624f443785fb11f207c4a9481392c56287c51189d70b8a178c7fa41f18a5e5a143e882a3169653ac2d885e30bd10466b4287d1054602542c383830f9e078c2dc9863127a21bc3f186c3042a1b8c2fe946f082214fc06f8395028a04640d9896312ce49da0a2d7e319150466a948139036658ac4148a1f1446094a04ad6850f9e078c3e882a30b72618c5ac893d10de326c17b81fe80775a143e781e30d861f4415186a1093602542dc838303e210a43e2883f0b121b7446a88a30076102c9c0826708a215a42fe946f11ea028c39180d9028a61c43cc82ab042a08b412585491a1a259a04ad6850f9e078c3e882a309361a8436187850456071c1ca8b730482618c36e8941127a250c32788f510de1f8cc3895291e1204e41b3835d0bfa046435991f70dbe02540ed824c84830a8c2da85bb1abe09048fe88b709dd0906361894111ea61c4c6c8f08847f0a8c8fe9863017e332427785b5116e357a115d2451969089ea1f813882fb032437f412d825a1b7c0be82a50a3a148412083dc844b16a417083950fa21cb210fc6f10df21a6a105c349068e021a0c0c1810b765272104c2270711027604e925a840f08541039072840b13442dc8587272e246c4588745321a2b14973808909e2085c16b82d92a0907c621485890936220c13341ef8eba26aa0f6c8710aca0d7a0efc931127e4e620ecc8b1116a4564498939883af163c2c881fe83a716642c88076839f0614057414f829e5bd20e1c6af083a109423241b5a0063ff20c7d29d23f6493468f41518b2216641a6401f831e06d40a88311083a0b3c2f282d115660b2c2a981c307521bd437d848b24f246d4c3c8a290a32144c23f8437003e0ee20e1c151059e1794188842505a22acc238418f82a20c4421282cf0bca18dc0e18151031e0c4420e979e838706d42a98185210906d60a88311084a0b3c2f282d115661f4c238404f8f0e013a0c0cbf30b6e2f9a0a5c7d500110526148846a826b1a9c6f74121895a6132046c08d028a4e72038c9350b6e01c208fc75f09a64e5c49587970ce219d49c041138e8624fc49e88e10fc24f6c54f41118b9a0342087c60f0131041677d910d07fe446a07ec373001103d67ae93e2809701340259066802b0e2c00a40ed8e9a043a069c7831ee9032e2d8856a813b6364219408585ca021204ac09d0129029e3c18bf481131e0490640858ed618fa039c2df04f1019e0ca92b5033901960ec8f4080c71cac15f4059a9c62e0201bc757073e3064be140159e7e0cf470b4009806e3e540048f63026a03d402c90d500c64014042806700ca2f7400a957a80c70164031931d00e63c5402c90d5006e3e540048f63014e022417990c48113018c02c90d508ea0222053c06300b243540048f63006e3e5429a853b299501ce02c90d500c601cc044d0dd0be24012039c06300b211e498e406380b2435401b8f9500123d8c03190c500e62054a6e407380123d8c01b8f95026a20a40da900480c7016486a80091ec6018c03984e721b65ed4af6843d08b243342069503006e3e540048f63102a245a039c0371f2a0024a658f6280c700dc7ca80091ec6565c02c90d50a660a8c02c90d5006e3e5428290c500123d8cbda84e730b257b202cc059200a02142f380371f2a00247b18135319d016602c90cd200a03840314059806e3e540048f63026a01647de8073200a065422e808928ba3c52039c0590012066202cc55309f200247b180371f2a4014a65807300b23b140c4845b21b613ac8604059806e3e540048f6301ea0162039c55309f200dc7ca80091ec603d409a81211022) (q (ReplayFast.packedGroup 6 0x5432281c003293513f6001930e89d7000c98b44e980064c52273c0031381139600189c489c3000c3ea44a980062c02252c00315f9123e0018a2a8917000c52e447d80062fc223dc003180511ce0018ba088e3000c5f2446b80062e2a232c0031a3511760018d7c88b7000c6694459800636aa228c003195511360018c208897000c4fa4449800627c2221c0031b3511060018cb6886f000c6b0443380063642210c00318e9106e0018d56882f000c5eb44118006319a206c0031b49102e0018db28813000c6604407800636ea201c00318150ffe0018dc687f7000c68443e980062fea1f3c003181d0f960018d7287bb000c6c043d18006335a1e7c0031b7d0f360018d788797000c60443c58006347a1e0c0031b890ede0018b8e875f000c4b443a18006333a1cac0031b3d0e4e0018d96871f000c6db438b800631f21c4c00318a10e0e0018c5c86ff000c594436b800631ba1b3c0030b650d860018d1686bb000c5e3435b800633fa1a6c00318650d1e0018c8c867f000c68843398006289a19bc00316990c8e0018b168643000c5b4431b80062dea189c00316790c360018b868617000c6a943098006353a17bc0031a910bce0018d2a85e3000c62142e980062d6a172c00319390b860018a58854b12d4247428d85ae1df449f893d12221f84c5641f986de1d0c51c82a522b64cbc27a83c9084e125435a991e818f1d5c102406da47a07e41e58167018e45aa010c06d004217c4146406f8b0e14c42db806e803722f445f921f127e23fc33e801a80930134024851085b30fecb1f42cd83e61f3465542c7845e212456d825a83db1e0c310875d13b635ac48881ec857f33244a1875f0b721b4a159c15731190a9e3bf915927aa1fba152d90d0b0e631a047c5b7011d0a7682a82fb1ee10a3e3ac828e8007248400142918e520bc40ae428f8ca2151a0dac1b51fd506a632786511f8e06a2144c23105ae5d141af428792821a8ca8d427d84f21f4c00641078056009408382cc84f3181c00642678556130a130c429271e5a32129c54f0aa2021a126c3b1258e0eca125c603013108ae19e82db0ed65c1a10cc26908a507ee81d855883e30b5c3a3891083d70e5c0eec1dd1eb61af405b849304321a1a09ac2310269073e50084ca8307000ca52414585a658c4048412381c2036476a40cbb24603a201dc183039d00860fd8fe6802f045c0ca4003a48a0e54ba980cb0042000c0918c1d1826058400b803b1eb224fc3ab858709a25dda091c7bf00065d4c0658161002e00ec9658585024632240ff86c303d5048e01d87472ea6058400b80cb0b721d5c214822b193264340448ac505e218ba001c03b002e1d5c0b080cb040a0084ba98003002e00ec2dc87570e9e4b2c9d7858503fe048c61f874705ae0c5454a8bd331b24f5a001c003002e0514091874f0741032e1b5874f250607c4010800300761d1400b81610eae1eac8aa8cb318b22dc416b83710f5a2fb4c6c86d9170a35740658acc83e300ec00b87570f5607c41258baf0b621cb418999110b6a637c48d424b80424554001803b002e1d5c4eb8c2919062d141b8831531b22ef20f8c01702c200ec50886a1093627cca1d86c300421eac001915503e226f45af8d5b00a21b640c041f18b6a04c445b86c303e62dbc901805117d500860b08021325258ac00b89d709361a8401d838f0d86455419e943d02161d4c3ab87ab27c20eb439682ab0b0a1e7437583b7120a01dc4e78bf6804345541c7833d287a042cb1598970076005c0b0875703e2008410281ff0b1210a4c948d2727021b1cc8286d91a8900861c7833d287a042cc4b803b002e33ec03b8593004264a46ae41f199323224c868593004207c4653993f196508ae0918016844b161c0f840218eae16ecb7b88b11172456445689250f5e00848d192e70d7e1dac9c941f18e8a1d5c2dc808909a22b1416a9397065e471c458971e83d7643401441c7808e154a014c7470eae1dfc2dc84d1159e00a473b40cb899e35aa014c7230e4a2a5200bc1c7002e50d4065924500761acc8aa827d03d6126c0148b5d06c22dda014c03b248a032ca1a86b304fa0e5400b849b22aa071c0f581f1259616140148225193e31141d783710456002c125852f07f25512125c22b0852327c084849b0d4217f447180d30a0d089606580170d6609f424d803b248a50d40e3915503d600a4112836118bd089601d9245019650d40148017038e4554359827d04960b5c112424b893607ac0f8843d197208ac80c9445245e16d4aba978f07825e2a112c6b3310e00ec92280cb286a09f41ca8017093645540e381eb03e24b2c2c280290f060dc400582250ed61d3c35983930dae62f43278fbf053e358c9258bf2802f00a4a1a80cb248a00eca3d976d19a231dc6a881c7072a0b5c5c4823106e2002c359915504fa366443b801702ae09066b48d7a8053625ca1a80290ea629a46d6838f019600ec96591550b0a35446cc84990e8a6434214810b0c5e64a40084029871e50fc06584fd02c2126c01d8117038e0e3ca1a92450f0a1acc8aa81eb03e264a47cd822b075e358c3a2833d23ce1dac15384e1117200a449297810d3908ae24d830d06c234b2112c49b06c107c66a583611b2507ae24d86a10c42194436089f31e92327c5ae807712061e0c1189926828b326461f837116ad) (ReplayFast.packedGroup 6 0x1944009400fa2ba40ec2ac85e70ba2039c04c80d101de18f425683ab07523adc110800f155a3a3a074c96b1e6d039e1ec85d101d2457481d855925b2039c14d89070e410f661ec843b075205842e885830196613c0c5849f03550cc63a3833103a2217222ec48d034d10ee1ec8161084f0b4436885d10fa6032c264843b07610f6625b8160878f01c4a2f436d80365262183c5950e92076427842c78e2a4fc215ed6f707b25b0213cc359127a0dcca47929922e507ee391871d244d05de2c6830a81db45dc0b740dd82ee1e2c0b48b3503321cdc39e8306802709246eb82bd248a004c3bf86c5055a1b8403e81390152037412d80ed073e54a4a598873058e214ca5d947481db491422d8c9b01da05bc4ac97c702370a8c081d76b196903b615686c5248a116c8ba89331256456442980a901ba096c3bf822f04ca04c43b681f30c424a1c16385b52976635cba6829502fa079cb8940dd81522114424855d126645d422d40a986ee0dc422d407d867a0b6cc94838d06ae28849f083ad041213843fd903b08a6021c2ac819b01de185c0d089612c35004e6eb82bd055a0ffc9228cd500260db41ab40139bae0ffc15e924519aa0dd457a822f0d8a0ab435181391e7a37bc499893102ae212442988f5116a096c14f86eb0146022c06e8495081e004c15198711a3a02a4a5d8d69229e1ad4a6c87f7052a05bca428d550b0a03b403e4013857a375c1ff8249248a33541ba81391e7a24cc47a829f055a1b1435186eb081e212412d80dd014624c442d947d098607441178def02ae0b5c57c8af50dc25c6c0b78013032e042c181832f0c8604cc09c83ff0efa35548ec811b02ba53dc1e981030b8e36f2009c24b002609e40d5814d03f50db67f981cd09850af66eb82bd248a136a15ecdd7181a100c361837504620db449591591266212435183c302721d2c6f78157078e0a8c4f5816f02620af40d543c7ae3605bc8c8976b17dd0f0e19e838d22ae0d5a1b6c40322ea04e4bb88bd52ffa006215ecdd7181a1b0c201924500320dd42f185dd0ba205bc5f782a30ebe45ba11ec38d027105be22e92451952375c6bf816f13ce2f8c15e89330db208f215ec16f0ada1174a418d28847b05bc9228ca91bae35fc25e81e30d8635c43109855084e23cc3ae845d13ce2f8c2b680cd13f208f42ee85d10f4a357a11ec2bd24b60db4c4a83c3078e1a3c93d866f047a18ca25ec4bd0fa60a8c22e816f1bae35fc9228ca913ce2f8c2b6977b1ae21b1c3ae916f0de6357a25ec45d02de375c6bf92451952279c5f182310d4e15b400486ab05860e3450792e924fe04e46f984230cda35c46f786c70eba055cab285b5097905be5b38dd71afe15b49228ca908ba148409c816f03c61a7cb0b86e90b6505be22e81391be649146548dd71afe11742b6816f09ea1a9437495170b672f8c498885b04ed05be6eb8d7f248a32a40b7839f27e62f8a0b7d2451952375c6bf845d05ae15b49c6875d1ae21b34bbd816f17c634a46af858f139115b69228ca908ba0dcc1ba856c8b630e3400440fd872203f409c456d8a4204e22aec233073e1b2c3d84521aa922d9a249d21f0fc2115a1c2c2c107690d1e65982d718b10a1629094bf227101d62148591101a01d20f0cdd7191e0d1c64587570e860e14249828503c25594353839116590e161b781e1870a078427a85d90ab907862498dd7191e0d1c0f08c8919161d5c14287af127a1f8449f88e10e860e143c4856d0a6e1dd419783b102d60eb473182cb05a21bd4596847f2c7a502a2d1d56b1cc60eb40b587891c4a06b4368801d18ca612c24280c9039205522b6c1e119120e1464287d3305d0a161c28dd7191e16d42ae84f50b760a122aed163070b320c0f08c891bae323c2ae85bd0b7213d41c28c848abb320c0ff84d1068e163c6eb8c8f276a322a249cdd7191e1b2c3638d8909b507860ff8dd7191e0d1c0f084f512b25f1c6418285aed632120f0c347050a16142c781e0850b0d1c3a48dd7191e1a7cbeb893311e623d424987cd03e648ccc6c8019050a322a249cc85068e1d246eb8c8f0bc622dc0f9875d08624e5464144318b72162c4dd41e1a2f6320a0edc6b5287e288479f811703b6078424984310ae104be1c69245067a003c0e682db072a32e403b83ad0e920aac261935716ed00b63fd84e0804b00b4012812f0fe91206368855d2cae1204639430f8a7e342c187840a87f332b41e883f90b6232e21fcc56d191e13441e8858f0e865f5c49888b509e2042c4959251126623d466681f30d3e1b8480b941319860fe4084924b0dce507c2d18157143515b61e8858f199a07cc2b68a6c8b632b046478599199a40ca1fcc6c50d8207cc1fc96228b5363bc67e859900ed168636a82cb1aed14a61fb8528828b039c110826904c605122cec42502a6021a166c5e30bd506ee37a86fb0375000e00182cc8297000c0a5459b80064ac202cc00300b1019e00180668b13000c95c41bf800606fa2bbc003143115ae0018dd28acb000c7f2456380063eb22aac0031f3915260018e6a8a8f000c3814543800615da0b1c00302c514fe00192608a77000c9d0453580063dfa295c0031e61148600193ce831f000c0c7451d80064ad228cc0032115145e00191368a2b000c50a451380064b52288c0033201142600198408a0f000c96045058006))))) (q (q (q (ReplayFast.packedGroup 6 0x3d49e58f9081471bac33d8587083501c63ad82d70462241448188bf10de211c937835f1ace5aa201ac39100b20a1c04f80ef06de178c2ee803516fa2e345bb8b6b0e86162c0388708806b027c2ee85e301de016414383850b6a0ea41d282ab06de00d4151816f1b3a004c1c0838d0b16124c10d8f47019a33542b5813911ca213411884c32d5218040e880a329764e2c77f8f0c806b027c2ee85e300b20a1c07785b505560dbc3bd87430e1224c445f88e1006a0c6c199875b03f208341c08cb886670e04661431b870232b20fcc71f0e4e14dc951850b0702193c1ef8d6503e500d61b780ef00b20a1c3a18709126a027c2ee85e30b6a0ea41d282ab071a058401a871f05ae314c62f85370b16226a01ac74308a6055c2f184c304620dbc38485dd006a1d0c629876518bd00d61b787430e1224cc42496a90146073449a87e31256494449888b50ef617742f185b503a200d46b181f91a5900d649888e10e8617742f1875b0a6e4a8c10687750c9e19646c98aa70666359449780350dae120c22e4287813e03bc1b781e31b5a0f043a18391171219942f185dd1af636642c5807080b3027c02c85e302c2027c1c880ef03c60a1c2ee87430eae16d41b7838102c6517c4959159250e1ebc6d086cb0db21524a028bec850f0e4404f85b5079a0c341c0838d0742108416b942d0e8e14ac0e5c5dd0db20e4c1ce838e80b3027c1d483a506de0e441c0838d070e178c36185b500b21a7caea846280b31b0c2da82ab08ae1ebc4a088f5050e072c235831306fe194418a80590645072e36185b508ae1ebc4a088f505560a1c18d98710d461bac24a83e908ca004c15486df019a4bcc36c842b039649ec35a928c87d30aac2da86c308ae1ebc4a088f5050e0c6c1f484510bba110415f82e487d30aac36184570f5e250447a82870ca20c6cc38884904625aa4a5d800f29c60f9429b80cd0aa63caa18dc2a30636104420486510f4e1034a7183e8850f0a1c17a86a306350e1e2da82ab06de193c2f18475050e0a8c18d8387253d0a1e143929f128224fc47a88e105ea1a8c190934306fd0a1e235828702dd11d6361869f0d2e118e15181390fe605ba22bc71f0ebe13f42288ea90a210f0e0ae8308870b1a7c3518391076d03be1d49422806b200401a935a813f027c0778552813f027c0d5816107520f0a04fc0ef02c20ea41c2809f0787062c2f5409f813e062c6d44385824a115c07783a9074a0f0c1c282c9001d0f0e1e181ac806b00d4c36445782c20ea4188842f8da212d4264815e8787033403f40ef82c203bc15dc18b231903be1d485eb07220aec6d493df01de0b4c3da920285770ea416782bb0356049c3da96570d250aee1d282bb05860b3c45b8ec08577058416783a9031617ac0a685c91b51080e1908b3106e62c7a0eec45106420dc41c441718b724a6a0b6c76b0c8d03fe2a3816081fb0ffc07e8b8d0d4e08c40b883ff01fa2e341ba80310b6103f601894b101fa0ffa018c3ff006233546aa80ff02da3474bf9893110b607745c6839105763cd4197833d02722a640e686b7309107760188cd507fe0dd41188d5502da3474bf98933109203fc3e981e30d3e0f0c0b8c171027105b607f93f3171a00c466a83ff02da04e43e981e30d3e08c40b8d8211bdd05b60188cd507fe03fc9f98b8d06ea3fcc332893310921f4c0f1869f07fe0dd411883c281ff0ffc3e981e30d3e00b40188cd5181a004c5c6839102da3474b6e80b70336055c07f821103ba04e20b6c7d303c6004c5c6816d2a9204e20b6cd5507fe5fcc49987d303c600c40098b8d072230343628cd504661a7c1b9800b0f325dac6ce403187fe1f4c0168381085e078c6ce846302ae05b40b88457239e4d7c1b2873100624544b8c820288af1f4c22b81e288c70e0492f8457802645445c6445386ea506221dc6ad07690a1e361828719910e1e35191ec86a31dfc2dd815d0af10cee3bf875f26de3322142c5cd035509c6267807684c757b43b68525083a4f1a130d24f23e247fc0ff4223967609e409c421b91ae24dc22b420386a234720c1cc2b03fe5ad46174105a0025ad205ec5b5012f1a943a484d104c10186bf987e500ed015e2ca858b00ed00f6812813d225203840d98825256e00f402b8f2b00c259d40134061831235ba02bc03d1ade015c0c4802680af00f4812813d225203840d98827100e39d46b7815f306a298c04b82ed216a415c111826300ae118c4ab4057812209c44ab403da04a04f489480e10366209c9578825103a042c76e803d087a015c01380f7306a38ac1b8958c80af35bc0af85e70a3900f681291291ee604f476e8ef11e5603840d98827255e057c1c381a3004d003e6eb800f09c205848ae903b0ab20ec401e821b05363adc22980ef02be35bc85485dd06ce10f41c6819103164e2caba8141004e29fca2e8c631df900f66eb800f09c20ec40b0915d20761564192803d02be35bc2ee81a1034a0d9c013843d0322064c2558141271602f479585fb1e4900f61928dd7001e13841d8816122ba40ec2ac963329e203bc2b7843d05a6080c110803d28020184753805711ba06440c58141035a11dc025810530da4d6c7fb8fd51e86632419d405788f211d402b938b020a064497f80f4807b375c27083b102c217ac23c85dd03420a1401e838d23b2377c28281630306) (q (ReplayFast.packedGroup 6 0x5fc127801b00ab110423e8577062a0e0a00dc01b24de01544fd80e10802644c38b417f87fe106c1ca84a50a2651fc047875b1ffa2a7c86341278a0603fc2758161024e0f441ff841b072a1d143ad937f117a487c45985692dee1a04085890f287e05ee16b838a824f093c28588bf127e006c220821908f9048e2578dd70d5e0b2c1619115260e09fc280815f07be121406483ab0392144c2bb836d0151019e25785a70b5a1abc3b685e307e635a44db9115082607e2027c16107ba093c21b82f302de0814228403d803e0b2c161803d006a179c26080e6807b007cab0803d0f7a1cb201ec01f007a55840b0981705a2013c18881270d5a3c3a027c2c3059e0fc402783ab00e1013e25f81c31add00f600f9561302e00f435782cb05860b3c168802f07aa10b41238311009e1cb4093876d0d5a0f4c8a684f6807b007c165838106ca5dc459a817b2caa1cc4ab8401fa48a048c12b816104be0b2c168801f00ce05fc6bb819506ce15cc3c485d90376154c98e8291007a3dca0bfc067003e048c12b816104be0b2c16881a10bb20d9c28382e30336088c37a817e8343019c12b82d480cf007c12b825f059606b4048819b02aa09ec1b3401f8246095c0b080670f56097c16582d1012605ac0b38367043a3a3c17183ab003e17a4c9483b8803f1eac10e82c3059e068c0d0801f0eda47d476087f50e7a14a20bfc01f0df608ba091c123096a0c42091c25f0e0a55ac12b816105a2020c2d083670f120ae4110406780ce048c2da817f04be0b2c0b581ad0122055413dc33d0b4508861d8842f0d59048e03385b504be62a40918257043b0d9c396412384be0b2c091816106ce0b9c74787052e9a17a4c9496be82470b3c3e9854101964894230406784f613e4c0782a302c2019c38286f50df608741b3825f05963a3c29f82d10246088c00f91230442066c117cb6d08fd088616582c302d2068422a85128247097c1658e8f05a209fc81385e908fe048c587801f0336067c7d3421d80ce0eac12f97eb0bb2168a033c25f05ce019c10e82210d1a2b8a033c06702c20b9c8bd825f0762603c165815f263a15d48bf828680cf0b9c26b878904be0ec416882af05de019c3568415045d0bbe16786ce85cf097c1d8816105a20d9c2d084b505c5088e12f82cb04450b8e12f82cb1d1e35bc6d4801f0447024411142a384f6097c16787d3244a11842c1427b84be09ec15184b7084d0a8e12f855305461cb41b382e3075617740bf85a285c7097c2a982a30e5a0d9c0b082cb05a20ec416a842f02fe082c28942d584be154c151872d0bba0d9a15cc25f059e1b3c15780668547058412f82d10f9262a41d885db06ce35bc25a85a085230584a7580ff06ea02c2143c33d0a2509ee12f80090e0a1f243e9872d02c2154c1b385dd0a01097e01a82578bce0f62127c7570ebe12f2122c74d061508ee98c8a391a5908be292831f0a45088e0d1819a84431d54ab5421d859e0b442ce8701076108663af85bb114902a605482188437508426d40a9815204e210cc5170271083e110821883f30624bce836683a30ec401a83b480db0b6c7c981310eda48f4036821d068206bc296852701862aca0a3c23b04f503d637084e081df097ca0740a38286051c810402b85ce00ac3b688b70489027e370802c80d315bc1fa83ef05c62b9202cc1f703fa1a7404382df08463af201bc391061900d601b80a30702016401a82c3013e16d41b7806908060e342b0813880d30b0c16585b500d22c541c6839f044501a616185b50752279c1c6813922ea24ac8ac928700d2300201bc38d00b21d5c0b080a3006a0b0c165809f0b6a0ea41d282ab06de00dc077823101ea142416b85e30efe0b0c2da81d1250e01a423d41d1858611c449f806908f6057420b40f58eae0c543d48ea9073e24fc39382d5057222fc8fa81e707120c9429b979281df0dfc4498322806f1d5c07780f5062a619c01b40f58e86178c58594050bba2c32077c5b50d4e575436385e313ce1d0c2ee80ef280a01a45f540ef80d22f7a051c38100b200d404f83a9074a0dbc1c685e30586006436585b518d21ebc49f877f01460b0c00c86cb0b6a31a43d7893d0fc20b2c0b084692956199459740a391c222fc2da845b0812113422887470a6e1dd4355806903e60b94bc28291023a53da02cc381071a016401a82c3059603bc04f83a905560dbc2b580a319aa2cfc1998c2300321994117893104ae23842f1831b0eb614dc3ba82ef00d2327cbb281f28147027c2f1809f01de00d4165816100b215ac2da83a9074a0aac1b785531f36409485a8143014604e459589cb138e314c62286a709861d6c2ca83bf041e4f9c28740a38752154c16580ef0ad61df404f836f05ae028c5b58b5d00d208a426794911705028e16b83a5075242d415584c308a60bec0ab8f73031a4f2c127405981de027c1ff80a300b101a633086cd0ed601a4a9e40a3881614dc051405981de00d404f83a9014613e402c85531ce5028e2f183dc80e31db482840598bba03bc1ff875b07020f441c6838b05ae1d1c205839509a64db405383c50c9e60ca01ac0ef013e16d41d483a5055601641438385006a102c1ff85e30bba0f741ca853700e2071c812407187020f441c6838b05ae134c3ad853707220edc1b7823106621d1c25284a900e2028c25184a127ca) (ReplayFast.packedGroup 6 0x4eec8cc8601047644c2033c01f00da31dc1b9806680db552403699291af501b6036977119a101b6007801f171216543a48a871262007c3a4800f0b2a22d42b39468806f007c01b97f90435019ea55800e80871b645f0403982ae114a007c161001e00e4c57801f0b1e16143a4976b248e32cc6cc81e3008631641b989e12d9e2fb2021c01f071a0d5c19e81cd075a280415581eb09862dc2007c06d02c200e402180670c0e62bcbb585d1001e0e441c680a102624f2c0568157212502b600f8b490e9202b416b8def08a619fc5b8873b1711028600f8b490356480c0ab8d831bde02b2007c5d12ed6019c30398af003e00540ab80a12406003c51080ad06e64fd485e892b1e264684b46980917d902b600f8c2f2d1a3162007c5d10c0e00540508d952406059cc57800f0c2e02b4061833d00c9030ec5785d1002a059c05092031b2a02b40b281572ed6078c00f83b901860d0c2ce86ad0d3a153c0638d1919f6075427a40c7803e5fccb4689311aba0d1cbb28d8c818706bc6ca9203075a0f4c19294f7028a09b402c96a2815b02e403e83b8801f17440d78d95240612ccadb84770d520b243568525001d02862e881250262067c04c84b309721aa416482c10d5a003a04cd6ff0c2d00560d681ab03360664048801523b101b60b080390086019c303806c80ff1734c6b940d1da6030c129406daad262bc00f87490ba212b4b6794a70c2e14bc03f8931125622d40368d9909a213b435a952280ff078c00f945f00fa00da036c1e30eae62bc00f9159234260345898bed00fa0dd40ea8b9d05122f82033c60703c662bc00f87490efa33443ab80672ad232cc26881d5194e4964a0994a70a5e07cc59c8621281624c49dc99291839019e0f181e1315e334400f87492ed632cc26881d50e725d14653404382c2078c01c801f2ed6019c3ab807f196607549d58ca70b6a04442a8806d008501fe0b080390ba2010c03f81250f3e489203fc5ad03c65dac033801f27c21744068852f0eae1d24036855901320dbc0c59437126223843ba832f076a5a7c03f4099803e00241d88373065e3164626832b185d01b6c6b971b0a9e062c1264043a05606dc4128811008609ac27c81310f463ea2021c12523ae0d1491283251f520e4414d959900863dda033d76b315e3344c5793e118ee0b5c00f837303c61d243be8d9909a2019c2d6824b021e026468c80ad0f36055c498971b035650c493e812b024a147c6dc808505be6072033c1e3315e007c03381572e3635ec3ad8abb0b6a09ac068814d0355019ec57801f015a048468c40398f165dc459a915118c205a445d83810e621cdc1b4860701ba0eb41b1915d020100de805837306ea2c9200fc1e3248a0e8401c8459006e0e4c00f83092bca031c1e04039803e172c01c403d8b9a01b201cc01f03c662bc1e0803707266364c949245116e14ac21083a1071e0c2416b97b6806f4e5400f402d8ba206aa00fc02d08b20f346eb83c10ebe007c0f380a1079600f492283a10a562294c83893d055621bc01b8157200e32942104037879a00b422c8dd707821d7c01e80a10796007c0f3924507420a6405d920a805b0f346eb83c10ebe007c0f380a10796179c2dd8039072605d41d09907055600b421087a7006e14ea01cc3cd007214c41844039879a157c6eb83c10b7602841e586cb0ebe078c56780ef128500b62f38dd709c24f8200fc067079a007c2dd803d08b1007e1e6875f01420f2c00f9771067a0e8418488a5099e158c49f88bf0a1a0474192401f8842007c05083cb079a00b492283a0805b1d7c3bf88a505ae0f0c49f401f879a1d7c3d580a107960e3c3b596ad084249141d082d711261c441b781bf02ae007c398802d0cc65c3c01c8626805b048c1a286ad059202cc1d9802d0335048e19281250c91007e1e6875f01420f2c1c7876b248a0e84452893f117e0cb408e801f03c503be0b1889a81430f34050833d04560e3c3b093e10612375c1e084e10aca00f44da8393242e5b3c1b040a1a48a0e8421082d71bae0f0405086d9071e03341e6839d0396461c1c940a188421d3418440679bae0f02027c4e1117500f62de976b0725007ebc283088037375c01e9245003e16b40b082c3095e013c033801b014202c4a5f839f1f35028600f803d0b5a154c0b08035095e4c743808ffd0142431a00dc01f007a16b40278553003649140b080350b4e0b2c148812307561c0409380a11c2603bc2bb851302e20a0a077c2cb058600f4922801f2c62451425785ad0b121b4401a86af01dd049e165801f007a169c2d6803502c2491400d81230e020eac02782910aa612bc2c486d10b0a1abc1618e612c62451409380ef86ae28840e481c501de0c440648751316600e2093c5770a2602a414185b920d1048e1d893e1065e15dc28980a9158a0a0a050c01f007a16b4070855324d60eac05088af105a06cc099880302820c44b3291d8814349ac1d584af087a1b8425391a907fa25bc7328e7106220ef401c8ec92c62049433b832880cf007c01e85ad0aa649140b08035087a0b2c37080a11a0a0eac3808291214a402487290f1028603842d791a8809f007c01e82cf05a2019a00dc01f007a16142d685a7248a12bc6eb858902c200d421e82cb05860b3c16886e100ce154c07f804f0a06048c2da8127009a0f7cc3c81a508aa))) (q (ReplayFast.packedGroup 6 0x1eac361846501ea1d5c3a380ef06de0c541ae81d1065e0a148c581958b76065427a42858c9e1944a71833e81df00ec1a680c708ca1d1c3ab87ab01ea0fec07784f5032a49a449f88e107620cbc658972d0c9e511419f4195818e0fec2dc819481df1d5c29b8cc9127e238427d87748077031c1fd87ab0efe49141c6849903c207fc232875701de14f43a2835b327e13d42a985bb099e00ec14280f502964a7c7398fcb206224fa142c38d046b0cf40dec01b0759031e06384f52ed60d6c2de81bd08ca0a1494f8235127e0d3447081ff069647e2142c291050908d62328747248a078416b8285037a08d406384f52ed60d6c26985bd0ebe1dfc361929f054e35ac49f8901067e07c43399296850b0d7406384f50ebe5dac1ad85bd248a0784452893d10de24fc1cf81bd0bce123c19c877f08ca0794aa4834c83cb134c16b874703e2401c26a8a8c837b031c27a976b06b616f492281e10ebe1eac19b81bd06ba1e9c1a693e100fa048a0dec0c709ea1d7c3bf84650db20a442e886df067e14640de40c7a48a0784c6c835d073e64a41a680c7026211941428a9102ae072649e886f200d031e09885cd018e006c091834506860ecc14281c90316186a0cad39506b5028e0ca8f610331008600d81e50042084c051935884130824a6f430982de16ec765411f8036047a183d76f02a207fa181d11906050bfe0ab918284df065c0cc826f05fd0bee1ba8b5885df11a43ca42a18036043a0d3c2a1034d0bae234879085cf058402b854682ef16a4221817708c90b8e0f085930a850b663428398854b1a6415282d881b7036c06f8ea285ab1d0c3a3844c85a73e0c7d585f11f490b467bc810e859f004c23542cb876e0ab41f341c382d2070a163c64f021d0b0e3a496b5271251a20b9d1770baa05cc37f42c1b156464215cc127095a03d2007c42f001d083e370820e849f093c007401b8036003a03ec6e100f90abe240800e83071b840c142a5854a003a063c0c7001d034637080d0843f087c007414b8dc2052a151d6cb001d0446370811085374a3c007429187d6003a00ec01d001d0a36537800e85173cb400742878dc222ea13fcebf001d09ee5f4800e84e71b6c0074007800e003a135c353001d097e262800e84af1b8429d42538cd2003a126d41b001d092ea0a800e848f44cc00742438dc20c5a120c6e122b908ee88a800e845f1b84b504225af7e003a111d611001d088640f800e843727940074219afba003a0fcd7ab001d07be2ad800e83d713fc00741e39372003a0efd77b001d0756bcf800e83975e8c00741c988c2003a0e2d641001d070e97c800e837f244c00741bba60a003a0d1c6e10cdd0686335800e82ff1b4400741758d62003a0b8c6af001d05a6355800e82c71b8416941458976003a099c4b5001d049e257800e82471f4c00741218e1a003a08fc70b001d043e387800e820f1d1c3a18472805314f4014410180262c5207cc74b051903be29e822481bb179c14540c78036552a061c789020d02febb7859a804b1db401240ad8ebe3822052c5b70da502862c88d58809f161c50540238d42472200fc783113d00461398552801f003c00885d102d22cd40d6824305d6032451b85ad095a15c2007c00f1932003c0508d510046007c0f187573252636461f948b17a5008e0078c99003e078c3a180a10022013c0078d511a4e4cdc01194a72d9e4aca050d8af00230284af280108143004400780a51aa202849228c988143003c00f80a106e664a461f40a1809e16e4007801f092624f4c6c87a917a500466eb801080cf162c1b983c68023003c6a8800f009e007c53a858b002248b4693401194ea013c2af8011003e162c007874b0142019cbb88d271932008c08f837508be2d5a050c713009e007c3a591ff250e1ebc6d086cb01421b645ce40a18e261ebc365800f04562f4a036c3910761019e0078c3e809f013c9ca800f00ed013e00780772ed6013c6eb84e10aa63b84c71404f801e349cbb581610b76375c6a8400f9bae003a01bc53128ca03e492197ef117e0384a97400f803e003c2ca874900ce00dc26785310b76268c3af83072736077c8cc88bf01c20174286404383be1df4153891112560b1a01bc04f272a013cc9492450086003c00f80670bce1d24036837318b213442dc914903de24f46d087a9006d01b6027800f003e019c2f38749196613440f782651b41013e021800f003e019c2f38749009e2e146ae84d1229207bc49e8da100da31341b99245194d01b6922822b194e1ea45f0404f8086007c0278c4d06e605d4653404f80860dbc00785e7067a13841d8404380864e54021806d001e179c1c8804f02d638942a4404380da019c00f800f295624ac8ac85950bce02845c28d5d0702010a050c067003e003ca55892b24a202b42ae80a131b22fb2050c13100ce003c050801e815b04c4922801f001e52ac4959251196602862dc87ff283d01b600785e70295010e94380bf194e36841cf804280cf15fc0368c77003e003c2f3837300ce0e440a5406780da31dc16b801f0e922e2422981570482007c007874900da31dc16b8b8908a6055c03389310bce1df40ae8da10142177421a9661087206b43dd80c9018a021437b40a1803e1d240338931116a003c2ca98eb28d213e411886a7126a1f8c499884900da31dc1b980111b32) (q (ReplayFast.packedGroup 6 0x3f7c1d9800d01be06340c382d125b63f42072c47101ca11f20bdc0e5000d05d6a53800682b30e5c3ed4137888221b4228411984b22982042cbeb0dd207ca03ac69f2d9e001c2c88797125610a43be80852d3e1b64c6c822d02ae589403a8d74810b1744042969e8217125425681d70a35031e9228018817f121c7e54085a40645840b2809d03ea049431e405992b201da01ec3dd07fe1d6c01e84350f1200dc0bf85e707a21e0cb3085dd0e5e133439a84dd09be0c3c20d816903c61a6c1e782a50c420324c4281ef02f500f61ee8037000e0e549a0925111c6234445f84d30b6e179c0c783ff0a6e1d6c02c85ff0a1a125c070813711c2063c25284a900364f8c01e8367212100f610a80eb0ef100de6eb8037017e0f7401e800702d659842ee841b0f7606b406280c90276021406383ce807b00f400340bf802200dc2f38dd7021603d405f410b806e375c0038aab079e106c063c49d07fd02fe2f383670599004601b85e71bae02fc02380f5018e0044ab682428023179c003849b01ea0c3c897801106cd031e01b85e71bae02fc02380f5076102fe01b806f8bce154a02cc5e7000e0e540c78118807b0e54037841a806f375c205803d0d8a00dc1f3403d800e375c205803d00b25c6c20d83d107ce08ccbb583950d42055c4e986210f9a0f3a02ccdd707a200f41f3823308160f7402c8157018e0e2c20d82d72ed60e5400380bf214e21dc46888b511c20ffc95396f680b3375c1ee803d07a2001c1f382330816019c1c582d708165dac1ca84d308521e0c35083ff0e8e1d6c3f88621079e1dac2e8802d0dae06b406280c90256049402c80690c9902ce31286232a3e37f2045c6250c4637e40dc8e1480cf4f8419e838d06ae01f43fd8f35041e066a01ecdd7081600de01b803d2d3e375c20d83dd2ed60e54003815700ce429a01bcdd70816375c00398212ed60e543508037214e106a033c8d1116a375c00386a1006e126420d83ff021602fcb7b403791ae24e41e8838b006e0edc28993c2806f234447088d311ea23dcbfc839100620f3c3a39800800f00dc0038dd7078900ee0b585dd0db22932003cdd7007600dc685800700ce0e340ff830f0e925ad449888b5325213d4a34810b287d019e92281e10076001c01b8c350e960b5c0458391169e114c0ab80b300ce00ec01b8007248a30d40f08d0b2c2e022c1c88b4f01660b5c3a5845302ae3894680820d0ec21b6468940b3806e0e445a7803517920ab407a800c811700ec92281e1006e30d41b9814b000f001c92281e0800f00dc00d800705ae329461a4007806e00ec00381131869019ec3984f4800f00dc68e874b06e60bb401d8067169e001c498830f05dd001e00d8f35068a0cbc0ba8391006e342c42d88e106023d4c0e684f5037e58e405986ad000e0934b9c95ed2a89019e1b9803704621d2c22986651262238442d88b5126621240ab86a71a3a00ec685816900ce34048bb84f52546193c04581cd0c6607fc1878c4881170c1412e886901ee022c2c040efa9ee0c94aba822280cf00dc68e803b1a16019c6b484f4807700ec01fc1230036070a01dc69f006e62bc92281e12ed6340468e874300760dcc16b80ef09ea5c6c0ff815705b200fa077c037315e49140f0803b2c2e24ac8d0893105ae0dcc68e87430d3e5dac6808a2f1466179c3be84d30eb6135448886830c4a5d840058def0722056c0ac8b4f0fba1f644408827074606dc02fc2ad00bd014e1d48e00807700dc61a8d1d0e860e3419e8357039a315491584c2806f491401b803b067a0e341d8812300a61eac063d54900f900ee01b805303c200ec07780c706e60b5c7548bc52ed61d5c5de93ab03fd031e01b80c701de07840298b9300760e7c365826081df00ec2348053006e0784bb580ef185204e45c989a9134a16f44f384f516361f3415181e9185903be01b976b00a6078401d837305ae03bc1c880090016048c34f96170dd224c45de8bc50eae199c0ff40ef83c20b5c01b976b00a600ec0778bbd161216f4229974509e903be01d837313ce27845a54053806e5a7c06685d102ca06bc04e812513f218f201bc03731b20784029803702620e7c5df80ef0b6a16e40d5816b177903be01d81e100a60e7c3d5811317260dcc01b80ef127a4a1c1328bc081df1f8411481fe806f13d43af803b0f560784089846903fe05843168595099e268c2dd80ef03b213c416b803682270cf49f0838d32521cb404f81bc81df1d243af84cf0b76010a029c0ef007607840ca82790272232449e87e10eae30ac4d289a903fe060c02940ef81de64a427a405380a627a429e8112832b05842da80ef09ea078401d85b9116e0654918893d06b24e54c948c28832b4e5467c40ef81de16ec0b040ef8ebe078401d87b304f224fc49e8943116a22fc3f087e303fe1d24267804902c20ad411489590b2a46649df946906de513c089810b044d031ebb58c288077031cc6c8285127a21bc92281e106ba0e7c01d834d200e055c6b480c7850a24fc0ca803b069a03bc23280c707f649140f082d709ea0a441ae839f03fe0d44146833e852311943ab803b069a1d1c06383fb0a6e0a1449f88e10ee2193c92281e105ae1dfca71833f02ba07fa142c19501de006c92281e10f524a1c1ae833f325e09ca0cac0c7032a0fea077d24503c200ec1a680c707f6) (ReplayFast.packedGroup 6 0x155cc39969a812b055c0b0806f12b2406c0b7839f069e052c1c89873020101be04a92451676004c03781611936256408dd8d902dd01be04a806f000e491459d96cf002501be9228c9b00de11a404a80a90e1224ac9288b3b0026072465a811b1ef9072604a8b3b1eca004a037c06f1935046e2da8cb505fe429a037d929022601bc0b74095aa92046c8a88469039205844af816f05d6001c8a78cb50b72025474342eb823607240b080f50d3e0bac49988f507221b0cc3882ab0765072634f811b05d624c445a8933114245441c8976b196a529c00380971935046e8a880fb000e165c2c8811a833b318414081a905ea48fc7d0419b8a5e03ca05ed7f31256494449888b5126622842cc80bd11d503f607e820e82a35dac03b4107861607a417282f10b4a0ba2030d24500320e44083869f08d2529c003815100c224cc49888a111ea22d4470819b00ee2e5c5f781fd06e61d5cc00800b010a2a143e684cf17b5066e2e88469248a00642f3837d03364cdc04b8bd517960c6445b8bd0812f1744b46809702ae03cc04f8d6900220ec20cdc14d0406025c1b9809f0011041e9228019080611cc20b847d020e0b5c0ba814f89a2100c0f087570d86491400c87830b1a10a490b857d0b6a11c445b8d6908f6055ca1896da828f072455a40fb816e0e442c2814701f606720a3c0b7072216140a3819b033a006ca539549029e0c3a0a3c6bd016e161434496bd028d0c3e07a83b08233375c08c40759bae01d201ecdd70079019e6eb80668227375c08943099bae0c22183cdd7060d0b2e6eb82ca861b375c73c42b99bae0ae20a5cdd70295095e6eb8256813f375c04f40f59bae03d2018cdd700610c166eb9924843b375c10e40fd9bae03f2180cdd707f101f66eb807c825f375c09741819bae060206ecdd701b90bb66eb8ff285bf375c2aa42d99bae1cb2168cdd71e0102b66eb80ac859b375c7cd40af9bae02ba15acdd717290a966eb8dfe8547375c5af42a19bae144a148cdd731210a166eb948484db375c27442699bae2a9a130cdd7154509766eb89ca84b3375c59f42559bae12a2126cdd70949090e6eb8a64845f375c656422d9bae35d2114cdd717cd089e6eb8c52842b375c544420f9bae3352106cdd71b39081e6eb8dbc8407375c5d142019bae32e20ffcdd718bd07f66eb8bf283eb375c6b141ef9bae364a0f4cdd70835078e6eb83fe83c3375c1f341dd9bae0f720eccdd707a1075e6eb83ce8387375c1db41bf9bae0e520decdd7071506e66eb8c70836f375c61141a39bae2caa0cbcdd7171906566eb8b18831f375c5bb418d9bae2daa0c4cdd7170506166eb8d548307375c62241779bae2d720b6cdd7193d058e6eb8d2c82a7375c6a5414d9bae2f6206cc0d923a2209c95795fd06cd048ebd38006803b05ac2ee801c820711cc156837e81cb08c4119832281330774101837706ea3052049c5530ba2024c066920324e649f40a692232ca263b2049c55320ba004404c839100da184430a805b0126019c0cf80648127154c008809900da184479a83910772024c20e842525d9024e2a98011013201b4308861500b60e4405c819f29ee059479a83b904da09a416285d1012608ba05cc859005902662a9801101460e3404c40a38bce0ec41d6861501cd02662a985d1002249cc93e8163076a184430a805b019202640a692232796067c2ac8197083a122405c40998aa60044939927d02c60ed4308861500b603242e8802d02ca061c04c94f70d3a095419282012aea00bcb788634813349cc2a985d1084a068c049d6b303fa0b7c75e405b8ba202640d7404daed6154a008c011009a048c2a9404d8022054caf89651054100460a995f120ba004432a855300b64c2404f966d0bce001c049818503123d3c0db859f104a224495b804d1eda3b5c02e95df1f3e067c792404d8b3e410c70780a31d9e3b3474a804d077644b432983e28147111c7218f6b1e3601740cf8f988127154c82e8011013e57c40a9865500b6180c14381ab063a0c7c32580931fbe40bc8068fdd1f62404c1d2863b1cce0022049d05d0022027c0a9805b0aa657c432a860327c206ac18e804b23b2383cb36809304fa3de4103895281274f840d591d9035a0e940aa92ed0145004619e801080df5f1c081401182a659440088559083a5b3402d905d2be214bc922816d012601bc1ee83ff07160f4420d83cf099e007a037c15300b659440088559083a1224049815300b657c4b2880110ab21074b66816d09fa1b0c922931b016e154c197852f0b6a182c3d7806f127e02a44708535149d024e0a98559248a004498d80b7083a016cb288553065e14bc2348093091216d4305806f0152293ca39929e8127054c02d96510022156420e9245263602dc2a9905d0a2601bc305848880df054c2ac841d2ca200440c183a5001100460a995f1065e14bc003806f0aa649f4b28805b031a182c1d583a72ed60cf41dc9245002a055c04981771e72378c0db8825104e236c43c913d00223eec498892b11c249448ac80e50b8229142e140e588d2293c0b7813923220dcc65a401184924914003801106f60de416b98471aca039427e929122e260320bbd245000e0cbc29781d302ee00443ab85350d861dd47909847123603948ac839f026d06360a99651309a154a0c1d5f1220a119c03795f12282)))) (q (q (ReplayFast.packedGroup 6 0x491400880471262238449988f50e861a7c1c6833d06ae00c403e9801075a073401a82670311011e34f93c51bb2011c150812f098e0c12023d54901f6001c2c882012a2e07fa01cc62510fa0e8a01ac011001a4914bb5820102da5b3cb4f9727000d005e04f80b2802300444959159002e464400480350ca2193c498885b001a49143a180470502538c0d4806531b2312c13b969f05ae00e45b14047801a01940048011125645640238a91001a5dac0308009002224ac8ac80471522005c8c880350ca2193c0258b0b288a2c42025c00d002224ac8d0800922b24a7c0238a91147a00d4328864f0b6a012c144971b2e9a2e6c0b3869c80970024008892b22b22a4400b9191006a196c32c8ab5234224c4470893311ea1d5c361800d248a179c34f82b51796260c4c382d72786163c8d3866702ae1d9c70e809f0115011e00480350ca2193c006924503e6012c0048011001a24ac8ac929f0b6a1b0c34f893311ea491401a81a90c9e005c8c88651166e0ab43758495073607cc3b584910dae35949c283f5136d005e01a864f002e011c52a807c808f005c19e800d071a0eb41558357039a002401a8651002224c4470893311ea5dac3a1869f04560674c0884c316dd005e0238017001200d4328864f002224ac8ac929f0b6a468400692452ed61a7c04280590dd22e5c0308b0d2786055c2b78d65005a06b40fb83ef024a031404340598d3e002401a8651001a491400b976b010a01dc32780111256456494f85b51262238445f80590f9a328202cc76b0eae14cc26796c1065e0702023c017001200d4328864f002224ac8d0893110b60034922976b0502538c0d48c5704ee2dbcc1093c2802f005c01ac009002224ac8ac929f0b6a24c4470893311ea1d5c361800d0e861a7cbae85850069005e006869f002224c447080090e8624cc47a836f2ed624ac8ac9801002e49142bb804703e6193c025c44f0d3a0594095802c808f0dcc5488c572ff22e5a00bc017006a193c52a8017001a5dac03b8009002224cc47a87431262238434f836f300222d4018992905b60af46ad4035801200444959159253e16d449888e1126623d43ab86c3001a1d0c34f850f03365d7200bc00d2ed60dbc00480111256456494f85b51262238449988f50eae1b0c3a1869f0b0a074cbae80070c9e605c00b4031845601f2008c0091bb20034bb5801103a6001a008c0091bb203ec2c293c506de0034922976b095a00442bb858f050500462f396cf01ce17441cd842b190e016cb0f801129be0d242a78e02802f1d4c0e793710996082c0b280b5002d003600680f5076603d40e8832f008e0aac008800d001200c43ab86c301ea05843a1869f015e16146ec89bb126616d447a91eb02bd003600480f50062074419787570d8605843a1869f06de00d49e295d5001a24c42da88e11f42293c6a686590cb614bc2a285f105fa17ac0c58193032202fc0d581ad01b63d0c07b831d08ee012c3f64047806203d40b08009008e0ec402c891d12361f848ac8dd9253e16142da8da907661d542f5405982c200c400487430eae10c45278d4d0a5e5fd403b404782c200c400486c301ea1a7c1b780472baa16d415d85ea808b06341568228806303d4018803517320024018836f278a24c4470924502c21d0c7a9804502da64341804045801200c41b793c5126223843a1972d02c23d4c0e380f5006a00341c88045061a058c9258152808b00241b793c5126223843a1972d126a1f8c42d88b501ea00d40068161321a16546a687792272409438e86e30316064c06f84f10bfa3f2c76e8109306a52e41288a98806303d4922816100121d0c34f814b0762016419782a100620924c8695110b2a333449888e11ea61de4180864f06e60a44a228226808303ec0034031850e060c1b9816c80130104022800902720e34018805981ea4f82018c0310ba20ec400880d080130104922820f06e6016401880fd0012004c1c8819680b30104022816f00b2083426982ed248a083c16b877d0d3e545c49893f9040e0dcc0a58391032e1b640094059aed603d40b0816b008a05bc0209245041e1a7c3be8185059a154ca888595204a44e47e5893312620b0c2d388a111ea03dc09e85dd000e2adc02e97ef28ba057c16982d702ba3cac0e8831d040e11dc2714045b1b201040229245041e004c0cb839102960dcc02c40458082491401880fd0222004c2a8854f032e0e4416483b280830114020976b00de1b0c34f807900cb0e3416d82090932045c9f0809f067a28842e8863d00b60e6c04e80a300ca067c033407982de1d7c234813913160b5ca8b8373126255942de807717de5d9436c8d8e808b0104bb5806f0d3e0114c2399290272262c0304045808a0166c948138808b01bc34f898b31b20402020c04102d603b40208161012a001c24d859700de1a7c2dd875f12b2257c2d5804508d20dbc17d82ab0d6e4eb4227813a8083058404a80070b2e03d41b3807920560104aca91390bd617c42f18f7d00b205ba04ac16100de025456096fd0b4e05bc26682d90ebe332407c823c812b0584037869f00ae02542dc830908da1e444959159047e0e7cc6c8bee812b058402b806f012a11b403b895f137604140b784ef073e492c5f7409581ea01bc7438157012a07241c8800906e6117c09c41c980de1b0c5ac82fb0026) (q (ReplayFast.packedGroup 6 0xe7c0a3404b8016012600482f2806b00b4005800d0eae005c2f3877f001216f48c884d3127e24f445f886f009200d4025839f05c20794aa482f08097491400482e4806b00348c8893f11c2250447a802d002e4914361800900fa00d416a8313149e1a8c156852f0dd612542e8839a806b002400680170bce464449f893d10de00d41cf84d30eae16f445f8049128223d442986c309ce0dfc08186a300a20a7cb1386590cb6035c2df8fed11f2403201ac39f09a61d5c2de88bf00921dfc3d383af03c900b60058009082d002e00b976b00121d1401680c708fa1344023847132525c6c239806105ae0c8c0a78371000e1ad401a800a808f0b0400640358b5a061cb72400b802e16b416b800901ca01f400687570efe0114005804703e20acc0cc402d8e8a005c922800d0d8600d403e802d073e3c8429785330072026409885cd1b8606bc23b80ca80730034548893d10de0e7c00b800912322b0cba28388805b00d40168745002e4914004831300721a8c156828f03e617443e684ad0126032a023c5ad2dea02e2022c08300f609043544035805a005c01a94a700731d140068757002e49143618009000e0cac90b84510b6a04c41318003036228a42bd96aa806b00b43a28017001a1b0c1cf8a9104663c844a0852f01e605d435087990b1a3952016c745001a005c922976b0d860024220839f13623c84328853308661f3421b4017801a1b0c004816101ea49140168757006a074419780451a9a2b1401c8923072223dc47a8257055661c4003914f002d011601680f5248a00d4004800d03a20cbc089853502c20b941cf84171eca01dc2dc8cb10c9e1944a7182f6807303d492280350012003401681d1065e044c3ab81611a9a2b1448d9159199200dc02a816b22ee11441cf8470806f3d94c6c8436806b00d401680f5248a003436180090226074429a8107065e08da01ac02d001a2ad449f88e11282214c3ab80f5248a1b0c004839100da23dc1978d4d05ca122c170841702260d1412b900d0a6a0b2415589b112d60ff4a3a865b2bb100b607a92450012116c0168403046600341cf82cf0722004c185816104ae0aac01a8007229e03ec05b8443047e3b1c3b4894110a602ac14b4035801200b4167839104ae03d4922845b001a100c1cf806d0616058424d943b107e43ac0b784430eaa5fd2016c00906160584006802d000e50ec08d402d81ea4914004845b11ee11ac11886a305020c2c0b0800d022604e405482d70e9a052c0e3802d0886134415f81ed0a2900b607a8161001a002456096fd02de03fc2668e730675005e2208011873e11f2006c009001a06f40f19245006e076416b81e9002204c456081bf09a2005c0eb801f2df614bcc8688ef1ff2370a00bc265002300240f4800d037a49140ec82d70f0600dc0f1874703ba0b7c3ad84cf0022453c0df94a702c203d42a980a51ce623f2008c009001a06f40f481dd099e49140ec81e305be007c0eb876b0eb600dc35a82d70f061d1c12a824d03860a8435182310022193c32c865b29c6078416586c50ade079c0fb95750c6618c41e483db0e6263840438559019e02d400b88511206247414a86eb2d82469c05d8495065e4f8c078935b075206d200bc8b3121e13cc8968e10802300240e1800d037a07a40ee84cf248a07640f182df003e075c8fc892311ea0a7c36c81e0801b00241c69771006e044c2d681da801300340328009001a5dac016984700c1002601a802d07220024006976b248a0044023892b0d3e529c1838007085200e40698017001500e601a802d07220024006976b248a00440238931116a24cc450809702d9005e01a800d2ed600b4a5380070852004408c86c50722002492280471256179c3a1869f0466034c1b980a1030609740ab8017017900d6004800d2ed649140088047126623d43a1893111c21a7c01683913002080409781ef03fe5fe41b981fd001608440ab8d6903ea1d6c1428a84805b0024006976b248a0044023892b234224c4470893311ea179c3a1869f0efa012c150802d04d2080413081ff031e0b5c14481f50eb601dc142976523f2469c48881ef0c9e196432d86790016538c3b3805f03f900b600692450022012c15080092ed6011c49988f51262179c3be802d02da00d40db82590b1e134416880c71d420a7c24a85d101ce405c1cd827d045e14bc718875b277100b60088119001a491402582a100125dac023892b234224c4470893311ea179c3a1869f00b200b4121814d02ee060c18686c504660a7c16b821105121bac198815730ae058c3ad8a8501d2002c02980b2805b01640258009001a5dac9228011008e24c43a1869f0efa13442e88039032a068c16b82112862055c0c48d69005a06b40c6812b01920ac49d84039801a17442c7805900220464922804b05420024bb580471256468449988f5126200e402288b70512038c0dc4045801a174402c92450022012c15080092ed6011c49988f50d3e08a411380450d8a0a7c10896d90216193c0ab822d073600b428f8d64807313442c7800d248a004402582a100125dac023892b234224c447088bf116a24cc42485e70e861a7c3be875b276214cc54096f72d82196cc50813f00b6080c16b93c32a522a1408684d502b600e202dc25b022a3a8202cc00d248a004402582a100e9012e004800d2ed6) (ReplayFast.packedGroup 6 0x52404687328027004407f8161248a02c4089854b06e611a41778665002a53aa007c5b50226004cbd3816b035a003c0aa80350121003e00785b5002605ac0d6869107220e9c001800f248a044c3c49661086a1cbc39a8327013655d410f82228027000c007924502260584009801f0b6a00f400882cd05da154c15280dd06e60b5c0188391074e00bc0ab81ab035a04949e580c50192009c2f490b10a9a049c13740278006004400d819306ce075413d823b048e0f8403440138022003c0098391006a009c10e401382c2491408985bb0b6a004404c8037007a004a01bc00302c2491408985b90b76004412780370712114418a84708027058492281130b7216ec008803900ee2d4435380128073000c0b09245022616ec00880990b6a09cc0018011049e05842dd816f28be24c447092e70c9e22d40898535008200e4b3040418006058492281130022093c15280dd062a060201cc00302c200440b7853d0e5e133427683c9044100ce1c88027001d00be008816101ba114c151402b853a42ca013c2b90006006c10d80b704d609d40194011800604c43b6801b0bc6004401598d71b2a05f4017919d136e021c1f68133055e5512007c003001e006c1da80410006006c007804502c200e403d80c530f6094c1458193208a35ba007c003008a006c0dd800702fe05841258133001e043c6b78121083e10640c5819312ee009c70681a5010255f47a740458006006c1d94041828a1ab201ec5970246015a01cc003003610ea01ac003003900c60018161225614040938366804712540e2401f83d2007ca518022805b000c0b4817f0266068408f4023803e008c0169245003e5dac0b08023009a00f2016c0032ed610d40bf87890eda135c2ea91770d2a2de406190d302f201cc0b9829307ae04a4aca9534804b000c2d38ac12ed6072c0c382d88047453c00fc003037e008c0b0858703c6643400d801f03ba13440bf81690432075c012864f023e051409986ad325204c479a80ee804b078c3ac86210e8a49140ec80a725ce06f448e849911665c7a011c003007d007e001801f007e058200fc01f0e8a078a00fc5e709f2154c0df85870a62179c268826d003e001c1b393411cd2234445a88bf03c61d6c922879303e2076200fc003037e161c0b8801f024e05fc93c83c931d622e449281e32f02047a00fc01f071a06f400f819303220dbc0df85870a62179c268826d248a0e440ec81e303860b5c3ad808f00460504052887511fa4f0c6e880d91c21008e001801b065e0d141a183a70eee097c163401f800606fc2c3801b075a078c197808f2d81005e0018234802303342f18011035d00562cb8040802705ac2da81ad019a30dc5e5898b19210046b5b812c801b179c2fe8585015d002e2af850309a20bca004c0b509625c72001c009001a005cbb592450006116c221800b002211ac0098403073e08cc2e894a7000e10a4bf284070f9a05bc2de8e570045004e00480030022611c23540118012000c00b976b0886003400998d92d3e5b3c0b7815702f5002e00b800900061a843518007294e11aa001c00d0eae005c922976b0d860024005832f0022000c220801530223cd423e82ab073e2a444a0893f10a6552435b91ef0706079c18a872100c60be43948436802b005c0328017248a0024bb5800308820044005832f001a1d5c1c1805500fe10dc29984cf003d000e008800b065e00343ab80170d8600d40018aa50b7a46443279217127e001c45f9785023a0c94a7b94a72aea581a001c0350022002c197800d0eae005c922976b0d860024012839130220184a538f3500da001c162809f0d42163421492170b6a00540ab85d308a2000c31c8070804b009401a801109a21d14005832f002e49140068009005a00c403f84510642026416b86a3046207b436c83e48063005c006800908e2031c19181310eda173476f82d701ca1a8c1b884d903da14b41fb847a805b00d4005832f002e49140048281005a1144098876d0b9a1c8476f94f72aea00bc26c852d1dee5b0a016c281004a00d4008800b001a1d5c00b924505ae0e7c5488039127e0dbc17c80990cce0114b8d96f51bb9009601a800b065e005c004802d071204c43b685cd1dbe00940d8802f0dfd00b60048017248a00d42268011001a1d5c3618aa50a6616f432786510c82485c1b583df000e538cb8794a708e6079c08199068023002c1978009008e004417b82f102b200c2008c049005a005c922976b001a1b0c004804b00a224fc55a9191002204da028c04b0092003400b92452ed6179c0048053232224f4437805080a7054400b40518eae1dfc172848b05c201dc20b839f03c9012e02380090db20bda024c02d0091011e310802d001a1d5c00b92452ed61dfc00482e500ee0bcc8c884d3127e07c403282f0805b002c19780170012014403f84168017002401a802d00160bdc29a804680171b64005402d805a002c0048745008e1b64c6c83e4808f002c00686512d5614e465881e707be16d451f403580ca005a016c017005a019429a402d802e019400b976b0012140c0059245001a00b4172807705e20b5c2de8d6b19625d2417b402d802e5dac004850300164914299804708820e0c00fc01f0db210ca005c0172ed6002c0168051009600d403b4051802e4914006800932525c6c17882e502ae))) (q (ReplayFast.packedGroup 5 0x49140b0802708821144224844b0016161c052804f00d6249454f4027800600840008015000a001c0128011003e093c004800f02c20b5c1028437099e35ac153843312364dd4a714025800600940f540218006000400a8005000e004400f824f248a0584185845b05ae02248a78442802b14d41228138800b000c0088001003e093c9228161000a04e422682f1040a00ec1c14005800a005400ed24505ca0b5c00882f3003a1334b308502803b000c008801f049e003c00d8d6b054e0bdc48d846e802b000c0028011003e093c3bf8009001e49140b08593003a114426780150e4a4ee449f928703be07ca00ec0030022007c127816105ae081400a803b086d00560018011003e093c004800f02c2133c15388e3123605a413f40058006004400f800f248a0c2c22d816f099e0b5c6b581df080d0006000800500270e44008803304390016001801d000300040b08597000e453c02b400188d24914008816100024cf4177800706de0a0c04c82a105b25f1c2d385768003000c007800902c224d43f185fd092a17fc49888e1117e216c2348011003600040028013002a1d6c3ac81f904590056001893110b622fc470800902c2003c49a87e30bfe17f40008469000a004c24a8011003605bc0fc80ac80270384234800f00220584009813902de06140cb92432afa04d2009c0e10012003c0088ca30eea25ac10b840f036620a4432833505ba4f94a72821526fe090a002c00902c2003c49a87e30bfe17f40708931117e22d49228011041e05b4117875b28d201749214001800624ac8ac800f248a004412792870f5e1b2c0008d8900310006001800f0022093c49591590f5e1b2c33c86710cfe1ecc0048161126a1f8c2ff85fd01c2468449888e110b611a42a9801b002605ac01381430366209495b80c10002010c542835510aa3ed2000c00301c2050c0d9882b10ae209440e801b065e0eb41b7816b0abe1254004800f0022154c0b084cd0e4e4ef41af80072afa00040028497002a008407581a51e0d009e0018011049e11a49228a4f027205bc05482d71bde2a1426783028027000c0078011049e24ac8ac87af0cf219c449888e108d20024009832f149e04e40b78a85245a09c200ac00300363e247c68213056d004e001800908d2003c0b089350fc617f424a892b22b24a1c008824f0f5e1afc00d83ad06de000c008824f003605a40fc811f0c9e251c0b7922d1b1d0026001800f0022154c922801b02c203fc16680b1049e044c2a5846904f20b5c1cf94bf002624ac8ac82a70f5e133433f86712cc20a6c0668def05ce0aa44fc815730ee069c09291d9005a021c004814506ce) (q (ReplayFast.packedGroup 4 0x24fc10b88bf051a4dfc940836b080a18ecad6990701aa0a62003c003000a000400a8011003e093c004800f0aa6491400d81610026001c1728417004222941c8893f128623843f18771001a193c0bf8022800f000c009800500020054008801f049e1dfc004800f248a006c0b0800708a2006426786cb0f5e24fc470828d0ee207cc32786212772091c17140078006004c005800500020054008801f049e0024007855300360b5c0038471099e35ac153847b12361dc43ba864f065e08941d68f352aea5c2c2ee81910055001e00180130016000400a8011003e093c3bf8009001e05841cf89e1114a1b2c119836f127e250c79082d9116a1f8c17c85850b4e17f411c84f1000e10fc22281fa8027000c0028001002a004400f824f0efe00240078553248a0584185845b02de100c16b84cf114a224c38882a7127e0dbc47188bf122200349218c3d1c21002e001800500020054008801f049e003c92281610026015400580210112007416b845a8043007c17284170f4e0ba200ec0030022093c9228161040a161c00c86cb0051002e00180110002007c1279245003a0582002c00300020054008801f049e49140b08005000e00940058383003b04e4226820505e1002e0008015004200740018021000200540028007004a004400f824f0012) (ReplayFast.packedGroup 1 0x1803f00020e3400b400180060024007924500220584000801f049e0054002800702720e2422684e709ca0bc423984cf073e229436588fb1e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40660 : (runProg 6 (evenMask 217) (s40660,get4 s40660 0) p40660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s40660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R Z7450 u80 80),(R u1 Z4 1)⟩,⟨Z966,(R Z4474 u106 106),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z5304 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2478 u64 64),(R Z6301 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3611,(R (R Z7659 u64 64) u95 95),(R u68 Z171 68)⟩,⟨Z1129,Z4614,Z1129,Z1129⟩,⟨(R u103 Z2018 103),Z5523,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2731 53),Z6726,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3826,Z7805,(R u65 Z421 65)⟩,⟨Z1310,Z4731,Z1310,Z1310⟩,⟨Z2195,Z5686,Z2195,Z2195⟩,⟨Z2903,Z6967,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z683 78),(R Z4214 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5185,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2346,Z5816,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7198 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,(R Z7480 u80 80),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4502 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z5338,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6353,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3675,Z7693,Z225⟩,⟨(R Z1176 u95 95),Z4644,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2047,Z5551,Z2047,Z2047⟩,⟨(R u53 Z2756 53),(R Z6789 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3861,(R Z7832 u64 64),(R Z515 u15 15)⟩,⟨(R u91 Z1381 91),Z5080,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2235,(R Z5753 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2925 57),Z7023,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4252,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5206,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2377,Z5843,Z2377,Z2377⟩,⟨Z3205,Z7283,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,(R (R Z7538 u64 64) u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4559 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,(R (R Z5379 u106 106) u124 124),Z1928,Z1928⟩,⟨Z2639,Z6545,Z2639,Z2639⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3722,(R Z7747 u64 64),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1216 96),Z4669,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2070,Z5570,Z2070,Z2070⟩,⟨(R u53 Z2807 53),Z6844,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3884,(R Z7851 u64 64),(R u4 Z561 4)⟩,⟨(R u91 Z1423 91),(R Z5128 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2256,(R Z5772 u106 106),Z2256,Z2256⟩,⟨Z2946,(R Z7078 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z825 1),Z4305,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z5253,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z5869 u124 124),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R Z3261 u95 95),(R (R Z7369 u64 64) u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3581,(R Z7596 u64 64),(R u4 Z154 4)⟩,⟨Z1105,(R Z4585 u106 106),Z1105,Z1105⟩,⟨Z1968,Z5398,Z1968,Z1968⟩,⟨(R u114 Z2693 114),Z6656,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3757,(R (R Z7775 u64 64) u95 95),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z4710 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),(R Z5668 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,(R Z6880 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4174,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1473,Z5158,Z1473,Z1473⟩,⟨Z2299,Z5794,Z2299,Z2299⟩,⟨(R u57 Z3013 57),Z7133,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u114 Z905 114),Z4396,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1787 u39 39),Z5281,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2444 103),Z6149,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3331,(R Z7428 u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R (R Z7456 u80 80) u95 95),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z4480,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5308,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2485,(R Z6312 u80 80),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z176 1),Z3633,Z7673,(R u1 Z176 1)⟩,⟨Z1137,Z4619,Z1137,Z1137⟩,⟨(R u103 Z2024 103),Z5528,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2737 117),Z6736,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3830,Z7809,(R u65 Z431 65)⟩,⟨Z1322,Z5061,Z1322,Z1322⟩,⟨Z2207,Z5691,Z2207,Z2207⟩,⟨Z2907,Z6978,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z687 78),Z4220,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),Z5189,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2350,Z5821,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7233,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,(R Z7484 u80 80),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z4506,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z5355,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2601 114),Z6453,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R Z250 u14 14),Z3690,Z7708,(R Z250 u14 14)⟩,⟨(R Z1181 u95 95),Z4648,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2055 u39 39),(R Z5556 u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2763 53),Z6801,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3868,(R Z7836 u64 64),(R u91 Z529 91)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5086,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2239,(R (R Z5758 u106 106) u124 124),Z2239,Z2239⟩,⟨(R u57 Z2929 57),Z7028,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4267,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1647 96),Z5226,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u78 Z2384 78),(R Z5847 u124 124),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,(R Z7289 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,Z7543,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z4564 u106 106),Z1076,Z1076⟩,⟨Z1939,Z5383,Z1939,Z1939⟩,⟨(R Z2661 u113 113),Z6557,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3729,Z7755,(R u103 (R u79 Z322 79) 103)⟩,⟨(R u96 Z1222 96),Z4693,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2076,Z5579,Z2076,Z2076⟩,⟨(R u53 Z2819 53),Z6858,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3967,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1432 96),Z5134,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2266,(R Z5781 u106 106),Z2266,Z2266⟩,⟨(R u57 Z2952 57),Z7089,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5257,Z1712,Z1712⟩,⟨(R u79 Z2431 79),Z5914,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u96 Z3299 96),Z7389,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3586,Z7618,(R u68 Z159 68)⟩,⟨Z1114,Z4590,Z1114,Z1114⟩,⟨Z1973,Z5402,Z1973,Z1973⟩,⟨Z2699,Z6673,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z367 68),Z3762,(R Z7785 u95 95),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z4717,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z5672,Z2151,Z2151⟩,⟨Z2882,(R Z6900 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4181,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1497 u95 95),Z5163,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2316,(R Z5799 u124 124),Z2316,Z2316⟩,⟨(R u121 Z3039 121),Z7149,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z924,Z4404,Z924,Z924⟩,⟨(R Z1791 u39 39),Z5285,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2455,(R Z6197 u95 95),Z2455,Z2455⟩,⟨Z3352,(R (R Z7433 u64 64) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R (R Z7467 u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),Z4487,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5328,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2492,(R Z6329 u80 80),Z2492,Z2492⟩⟩,⟨⟨(R u65 Z202 65),Z3642,Z7678,(R u65 Z202 65)⟩,⟨Z1148,Z4623,Z1148,Z1148⟩,⟨(R u103 Z2028 103),(R Z5542 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2743 117),Z6743,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3837,(R Z7814 u64 64),(R Z461 u14 14)⟩,⟨Z1336,Z5068,Z1336,Z1336⟩,⟨Z2215,Z5700,Z2215,Z2215⟩,⟨Z2911,Z6997,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z697 78),Z4233,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5194,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2356,Z5830,Z2356,Z2356⟩,⟨(R Z3179 u64 64),(R Z7247 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7500 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4510,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),(R Z5360 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6477,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u78 Z263 78),Z3707,Z7723,(R u78 Z263 78)⟩,⟨Z1192,Z4660,Z1192,Z1192⟩,⟨(R u103 Z2060 103),Z5561,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2783 117),(R Z6817 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3876,(R Z7841 u64 64),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1409,Z5106,Z1409,Z1409⟩,⟨Z2243,(R Z5763 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2934 121),(R Z7035 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4282,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5231,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u78 Z2394 78),(R Z5851 u124 124),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3233 u64 64),(R (R Z7306 u64 64) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3538,Z7554,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4576 u106 106),Z1088,Z1088⟩,⟨Z1948,Z5388,Z1948,Z1948⟩,⟨Z2671,(R Z6568 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3737,Z7760,(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z4698 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2089 57),Z5583,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6869,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4134,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1453,(R Z5148 u106 106),Z1453,Z1453⟩,⟨Z2275,(R Z5785 u106 106),Z2275,Z2275⟩,⟨(R u121 Z2979 121),(R Z7094 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z875,Z4376,Z875,Z875⟩,⟨(R Z1736 u50 50),(R Z5272 u106 106),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6009,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R u96 Z3306 96),(R Z7397 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,(R Z7629 u64 64),(R u68 Z163 68)⟩,⟨Z1121,Z4601,Z1121,Z1121⟩,⟨(R u103 Z2005 103),Z5411,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2721 53),Z6684,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3787,(R Z7789 u95 95),(R Z384 u80 80)⟩,⟨Z1291,(R Z4722 u124 124),Z1291,Z1291⟩,⟨Z2159,(R Z5677 u124 124),Z2159,Z2159⟩,⟨Z2890,(R Z6934 u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z633 78),Z4190,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1505,Z5168,Z1505,Z1505⟩,⟨Z2321,(R Z5808 u124 124),Z2321,Z2321⟩,⟨(R Z3073 u64 64),Z7164,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z943 u27 27),Z4413,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1799,Z5290,Z1799,Z1799⟩,⟨Z2461,Z6253,Z2461,Z2461⟩,⟨Z3359,(R Z7439 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,(R Z7476 u80 80),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4498,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5333,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2503 u80 80),(R Z6340 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩⟩,⟨⟨(R u65 Z212 65),Z3651,(R Z7684 u64 64),(R u65 Z212 65)⟩,⟨Z1155,Z4634,Z1155,Z1155⟩,⟨Z2042,(R Z5547 u106 106),Z2042,Z2042⟩,⟨(R u117 Z2751 117),(R Z6778 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3854,Z7825,(R u78 Z478 78)⟩,⟨Z1340,Z5072,Z1340,Z1340⟩,⟨Z2221,Z5704,Z2221,Z2221⟩,⟨(R u57 Z2918 57),(R (R Z7008 u64 64) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4244 u124 124),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1544,Z5201,Z1544,Z1544⟩,⟨Z2365,Z5834,Z2365,Z2365⟩,⟨Z3183,(R Z7271 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,(R Z7521 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4554 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R Z5374 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2613,Z6524,Z2613,Z2613⟩⟩,⟨⟨Z277,Z3713,(R Z7735 u95 95),Z277⟩,⟨(R Z1208 u32 32),Z4665,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2065 103),Z5565,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2787 117),(R Z6828 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3880,(R Z7845 u64 64),(R u4 Z554 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5111,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2252,(R Z5767 u106 106),Z2252,Z2252⟩,⟨(R u121 Z2940 121),Z7048,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4298,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1659,(R Z5248 u106 106),Z1659,Z1659⟩,⟨Z2404,Z5865,Z2404,Z2404⟩,⟨Z3245,Z7357,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3550,Z7561,(R u4 Z145 4)⟩,⟨Z1099,(R Z4581 u106 106),Z1099,Z1099⟩,⟨Z1961,Z5393,Z1961,Z1961⟩,⟨Z2683,(R (R Z6597 u64 64) u95 95),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z345 4),Z3745,Z7764,(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),Z4704,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),(R Z5663 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2845 117),Z6874,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,⟨Z1469,(R (R Z5154 u106 106) u124 124),Z1469,Z1469⟩,⟨(R (R Z2292 u106 106) u124 124),Z5789,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),Z7123,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z895,Z4388,Z895,Z895⟩,⟨(R u114 Z1744 114),(R Z5276 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u79 Z2440 79),(R Z6112 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3319,(R Z7418 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3599,Z7648,(R u68 Z167 68)⟩,⟨Z1125,(R Z4609 u124 124),Z1125,Z1125⟩,⟨(R u103 Z2012 103),(R Z5415 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2726 53),(R Z6700 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3803,(R (R Z7796 u64 64) u95 95),(R u1 Z395 1)⟩,⟨Z1300,(R Z4727 u124 124),Z1300,Z1300⟩,⟨Z2189,Z5682,Z2189,Z2189⟩,⟨Z2896,(R (R Z6945 u64 64) u80 80),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z638 79),Z4199,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5175 u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2334,Z5812,Z2334,Z2334⟩,⟨(R Z3077 u64 64),(R Z7172 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u91 Z954 91),Z4418,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u103 Z1808 103),(R Z5295 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2469,Z6277,Z2469,Z2469⟩,⟨Z3380,(R (R Z7444 u80 80) u95 95),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R Z7451 u80 80),(R u1 Z5 1)⟩,⟨Z970,(R Z4475 u106 106),Z970,Z970⟩,⟨(R u4 Z1827 4),Z5305,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2481,(R Z6304 u80 80),Z2481,Z2481⟩⟩,⟨⟨(R u68 Z172 68),Z3613,(R Z7666 u64 64),(R u68 Z172 68)⟩,⟨Z1130,Z4615,Z1130,Z1130⟩,⟨(R u103 Z2021 103),Z5524,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2732 53),(R Z6730 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3827,Z7806,(R u65 Z422 65)⟩,⟨Z1311,Z4732,Z1311,Z1311⟩,⟨Z2196,Z5688,Z2196,Z2196⟩,⟨Z2904,(R Z6970 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z684 78),Z4217,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1530 96),Z5186,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2347,Z5818,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7201 u64 64) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3446,(R Z7481 u80 80),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4503 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z5339,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6361,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3677,(R Z7696 u64 64),Z228⟩,⟨(R Z1177 u95 95),Z4645,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2050,Z5552,Z2050,Z2050⟩,⟨(R u53 Z2757 53),(R (R Z6792 u64 64) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3862,Z7833,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1387 91),Z5081,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2236,(R Z5754 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2926 57),Z7025,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4258,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5207,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u78 Z2378 78),(R Z5844 u124 124),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3206,Z7284,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,Z7540,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4560 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,(R Z5380 u106 106),Z1935,Z1935⟩,⟨Z2646,Z6548,Z2646,Z2646⟩⟩,⟨⟨(R u79 Z315 79),Z3725,Z7750,(R u79 Z315 79)⟩,⟨(R u96 Z1217 96),Z4670,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2071,Z5571,Z2071,Z2071⟩,⟨(R u53 Z2808 53),Z6845,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3885,(R Z7852 u64 64),(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5129,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2258,(R Z5773 u106 106),Z2258,Z2258⟩,⟨(R u57 Z2947 57),(R (R Z7081 u64 64) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5870 u124 124),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R Z3263 u95 95),Z7378,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3582,(R Z7601 u95 95),(R u4 Z155 4)⟩,⟨Z1108,(R Z4586 u106 106),Z1108,Z1108⟩,⟨Z1970,Z5399,Z1970,Z1970⟩,⟨(R u114 Z2695 114),Z6660,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3758,(R (R Z7781 u64 64) u95 95),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4712 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2140,(R (R Z5669 u106 106) u124 124),Z2140,Z2140⟩,⟨Z2878,(R Z6882 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4177 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1490,Z5160,Z1490,Z1490⟩,⟨Z2306,Z5795,Z2306,Z2306⟩,⟨(R u121 Z3036 121),(R Z7136 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u114 Z908 114),Z4401,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1788 u39 39),(R Z5282 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6160,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3337,(R Z7429 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R (R Z7457 u80 80) u95 95),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z4482,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R Z5310 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2486,(R (R Z6313 u80 80) u95 95),Z2486,Z2486⟩⟩,⟨⟨(R u1 Z180 1),Z3635,Z7674,(R u1 Z180 1)⟩,⟨Z1138,Z4620,Z1138,Z1138⟩,⟨(R u103 Z2025 103),(R Z5529 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2739 117),Z6737,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z440,Z3831,Z7810,Z440⟩,⟨Z1328,Z5064,Z1328,Z1328⟩,⟨Z2210,Z5692,Z2210,Z2210⟩,⟨Z2908,(R Z6981 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z688 78),Z4222,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1537 96),(R Z5190 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2351,Z5822,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R (R Z7485 u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z4507,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5356,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u114 Z2602 114),(R Z6457 u95 95),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z251,Z3691,Z7718,Z251⟩,⟨Z1182,Z4653,Z1182,Z1182⟩,⟨(R u103 Z2057 103),Z5557,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6802,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3873,Z7837,(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5087,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2240,(R Z5759 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2930 121),(R Z7030 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),(R Z4274 u106 106),(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u96 Z1650 96),Z5227,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2388,Z5848,Z2388,Z2388⟩,⟨Z3211,(R Z7291 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3533,(R Z7545 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,(R Z4569 u106 106),Z1079,Z1079⟩,⟨Z1942,Z5385,Z1942,Z1942⟩,⟨(R Z2663 u113 113),Z6560,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u103 Z323 103),Z3732,Z7756,(R u103 Z323 103)⟩,⟨(R u96 Z1223 96),Z4694,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2082,Z5580,Z2082,Z2082⟩,⟨(R u53 Z2821 53),Z6860,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4122,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5135 u124 124),Z1447,Z1447⟩,⟨Z2267,(R Z5782 u106 106),Z2267,Z2267⟩,⟨(R u57 Z2953 57),Z7090,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z859 u113 113),Z4311,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1723,(R Z5268 u106 106),Z1723,Z1723⟩,⟨(R u103 Z2432 103),(R Z5972 u80 80),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u96 Z3300 96),(R Z7391 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3587,Z7621,(R u68 Z160 68)⟩,⟨Z1115,Z4592,Z1115,Z1115⟩,⟨Z1974,Z5408,Z1974,Z1974⟩,⟨(R u114 Z2704 114),Z6676,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u68 Z372 68),Z3763,(R (R Z7786 u64 64) u95 95),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z4718,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z5673,Z2154,Z2154⟩,⟨(R Z2883 u64 64),(R Z6902 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4182,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1498,Z5164,Z1498,Z1498⟩,⟨Z2318,Z5800,Z2318,Z2318⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7151 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z938 u27 27),Z4406,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z1792 103),Z5287,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2456,Z6212,Z2456,Z2456⟩,⟨Z3353,(R Z7434 u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R (R Z7473 u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z4488,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z5330 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2494,(R Z6332 u80 80),Z2494,Z2494⟩⟩,⟨⟨(R u65 Z206 65),Z3644,Z7679,(R u65 Z206 65)⟩,⟨Z1151,Z4624,Z1151,Z1151⟩,⟨(R u103 Z2029 103),(R Z5543 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2744 117),Z6745,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3839,(R Z7816 u64 64),(R Z462 u14 14)⟩,⟨Z1337,Z5069,Z1337,Z1337⟩,⟨Z2216,Z5701,Z2216,Z2216⟩,⟨(R u57 Z2914 57),Z6998,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4238,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1541 96),Z5196,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2359,Z5831,Z2359,Z2359⟩,⟨(R Z3180 u64 64),Z7253,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7502,Z35⟩,⟨(R u53 Z1038 53),Z4511,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5361,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z6492 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u78 Z268 78),Z3708,Z7724,(R u78 Z268 78)⟩,⟨Z1198,(R Z4662 u124 124),Z1198,Z1198⟩,⟨(R u103 Z2061 103),Z5562,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z6818,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z546,Z3877,(R Z7842 u64 64),Z546⟩,⟨Z1410,Z5107,Z1410,Z1410⟩,⟨Z2245,(R Z5764 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2935 121),(R Z7036 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4284,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z5232 u124 124),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R Z2395 u106 106),Z5852,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3234 u64 64),(R Z7319 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3540,Z7557,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z4578 u106 106) u124 124),Z1090,Z1090⟩,⟨Z1949,Z5389,Z1949,Z1949⟩,⟨Z2673,(R Z6581 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z339 4),Z3738,Z7761,(R u4 Z339 4)⟩,⟨Z1231,(R Z4700 u124 124),Z1231,Z1231⟩,⟨(R u57 Z2095 57),(R Z5584 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2836 117),Z6870,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4142,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1458,(R Z5149 u106 106),Z1458,Z1458⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5786 u106 106) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7113,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z885,(R Z4382 u106 106),Z885,Z885⟩,⟨(R Z1738 u50 50),(R Z5273 u106 106),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u79 Z2437 79),Z6020,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u96 Z3310 96),(R Z7407 u80 80),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,(R Z7632 u64 64),(R u68 Z164 68)⟩,⟨Z1122,Z4602,Z1122,Z1122⟩,⟨(R u103 Z2007 103),(R Z5412 u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2722 53),(R Z6685 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3789,(R (R Z7790 u64 64) u95 95),Z387⟩,⟨Z1294,(R Z4724 u124 124),Z1294,Z1294⟩,⟨Z2160,Z5678,Z2160,Z2160⟩,⟨Z2892,(R Z6940 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z634 78),Z4192,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1507,(R Z5169 u124 124),Z1507,Z1507⟩,⟨Z2323,Z5809,Z2323,Z2323⟩,⟨(R Z3074 u64 64),(R Z7166 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u91 Z945 91),Z4414,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u103 Z1802 103),Z5291,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2463,Z6272,Z2463,Z2463⟩,⟨Z3372,(R Z7440 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R Z7477 u80 80),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4499,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5335,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2504 u80 80),(R Z6344 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R u65 Z213 65),Z3671,(R Z7686 u64 64),(R u65 Z213 65)⟩,⟨Z1161,Z4636,Z1161,Z1161⟩,⟨Z2044,(R (R Z5548 u106 106) u124 124),Z2044,Z2044⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z6781 u80 80),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3858,(R Z7826 u64 64),(R Z490 u106 106)⟩,⟨(R u91 Z1370 91),Z5076,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2222,(R Z5705 u124 124),Z2222,Z2222⟩,⟨(R u57 Z2920 57),(R Z7015 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4246,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u78 Z1545 78),Z5203,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2370 u14 14),(R Z5835 u124 124),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R Z3184 u64 64),Z7274,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,Z7526,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4556 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z5375 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2623,(R Z6533 u95 95),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3716,(R Z7736 u95 95),Z281⟩,⟨(R u96 Z1210 96),Z4666,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2066 103),Z5567,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2788 117),Z6829,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R Z7847 u64 64),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),(R Z5112 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2253,(R Z5769 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2941 121),(R Z7052 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4302 u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z5249,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,(R Z5866 u124 124),Z2407,Z2407⟩,⟨Z3258,Z7358,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3566,(R Z7563 u64 64),(R u4 Z146 4)⟩,⟨Z1100,(R Z4582 u106 106),Z1100,Z1100⟩,⟨Z1963,(R Z5394 u124 124),Z1963,Z1963⟩,⟨Z2684,Z6609,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z346 4),Z3750,(R Z7765 u64 64),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4705,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2125 121),(R Z5664 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6875,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z619,Z4162,Z619,Z619⟩,⟨Z1470,(R Z5155 u106 106),Z1470,Z1470⟩,⟨(R Z2293 u124 124),Z5791,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3002 57),Z7124,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u114 Z899 114),Z4390,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1750 114),Z5277,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u103 Z2441 103),Z6129,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3323,(R Z7419 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3606,Z7649,(R u68 Z168 68)⟩,⟨Z1126,(R Z4610 u124 124),Z1126,Z1126⟩,⟨(R u103 Z2013 103),(R Z5416 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2727 53),(R Z6708 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3806,Z7801,(R u1 Z398 1)⟩,⟨Z1302,(R Z4728 u124 124),Z1302,Z1302⟩,⟨Z2190,Z5683,Z2190,Z2190⟩,⟨Z2900,Z6955,Z2900,Z2900⟩⟩,⟨⟨(R u79 Z639 79),Z4200,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5176,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2342,Z5813,Z2342,Z2342⟩,⟨(R Z3078 u64 64),(R Z7187 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z956,Z4419,Z956,Z956⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨Z2472,Z6284,Z2472,Z2472⟩,⟨Z3382,(R Z7447 u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R (R Z7452 u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z4476 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z5306,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2482,(R Z6308 u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u68 Z173 68),Z3620,Z7671,(R u68 Z173 68)⟩,⟨Z1134,Z4617,Z1134,Z1134⟩,⟨(R u103 Z2022 103),Z5525,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2735 53),Z6732,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3828,(R Z7807 u64 64),(R u65 Z428 65)⟩,⟨Z1313,Z5057,Z1313,Z1313⟩,⟨Z2198,Z5689,Z2198,Z2198⟩,⟨Z2905,Z6976,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z685 78),Z4218,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1532 78),(R Z5187 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2348,Z5819,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7214 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,(R (R Z7482 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z4504 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),(R Z5353 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6381,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z244,Z3679,(R Z7700 u95 95),Z244⟩,⟨(R Z1179 u95 95),Z4646,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2052 u39 39),Z5554,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2761 53),Z6794,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3863,Z7834,(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5084,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2237,(R Z5756 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2927 57),(R Z7026 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4265,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1643 96),Z5223,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2382,Z5845,Z2382,Z2382⟩,⟨Z3207,(R Z7286 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7541,Z88⟩,⟨(R u117 Z1069 117),(R Z4562 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1936,(R Z5381 u106 106),Z1936,Z1936⟩,⟨Z2649,Z6549,Z2649,Z2649⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3726,(R Z7753 u64 64),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u96 Z1219 96),Z4671,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2072,Z5577,Z2072,Z2072⟩,⟨(R u53 Z2810 53),(R Z6847 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3886,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5130,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2261,(R Z5779 u106 106),Z2261,Z2261⟩,⟨(R u57 Z2949 57),Z7083,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4307,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5255 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,Z5871,Z2428,Z2428⟩,⟨Z3292,Z7383,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3583,(R (R Z7604 u64 64) u95 95),(R u4 Z157 4)⟩,⟨Z1110,(R Z4587 u106 106),Z1110,Z1110⟩,⟨Z1971,(R Z5400 u124 124),Z1971,Z1971⟩,⟨(R u114 Z2696 114),Z6664,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3759,(R Z7782 u95 95),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4714,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2147,(R Z5670 u106 106),Z2147,Z2147⟩,⟨(R Z2880 u64 64),(R Z6883 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4178 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1495 u95 95),Z5161,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2310,Z5797,Z2310,Z2310⟩,⟨(R u121 Z3037 121),(R Z7140 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z911,Z4402,Z911,Z911⟩,⟨Z1789,Z5283,Z1789,Z1789⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6176 u80 80),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3341,(R Z7430 u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,(R (R (R Z7460 u64 64) u80 80) u95 95),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z4484,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5311 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2488,(R Z6320 u80 80),Z2488,Z2488⟩⟩,⟨⟨(R u1 Z186 1),Z3639,Z7675,(R u1 Z186 1)⟩,⟨Z1141,Z4621,Z1141,Z1141⟩,⟨(R u103 Z2026 103),Z5530,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2740 117),Z6738,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z450,Z3833,(R Z7811 u64 64),Z450⟩,⟨Z1330,Z5065,Z1330,Z1330⟩,⟨Z2212,Z5698,Z2212,Z2212⟩,⟨Z2909,(R Z6991 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z695 78),Z4224,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5191 u124 124),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2353,Z5828,Z2353,Z2353⟩,⟨Z3158,Z7243,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R (R Z7487 u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z1023,Z4508,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5358,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2606 114),Z6461,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R Z254 u14 14),Z3692,Z7720,(R Z254 u14 14)⟩,⟨Z1186,Z4655,Z1186,Z1186⟩,⟨(R u103 Z2058 103),Z5558,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2781 117),Z6803,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3874,Z7838,(R u79 Z532 79)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5103,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2241,(R Z5760 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2931 121),Z7031,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),(R Z4275 u106 106),(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z5228,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u78 Z2389 78),Z5849,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3231,(R Z7292 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3534,Z7552,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z4570 u106 106),Z1082,Z1082⟩,⟨Z1945,Z5386,Z1945,Z1945⟩,⟨(R Z2665 u113 113),Z6561,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3733,(R Z7758 u64 64),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1224,Z4696,Z1224,Z1224⟩,⟨Z2083,(R Z5581 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2833 117),(R Z6862 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4126,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1448,Z5136,Z1448,Z1448⟩,⟨Z2268,(R (R Z5783 u106 106) u124 124),Z2268,Z2268⟩,⟨(R u57 Z2956 57),Z7091,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z864,Z4312,Z864,Z864⟩,⟨Z1734,(R Z5269 u106 106),Z1734,Z1734⟩,⟨(R u79 Z2434 79),Z5989,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3304,(R Z7394 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,Z7623,(R u68 Z161 68)⟩,⟨Z1118,Z4594,Z1118,Z1118⟩,⟨Z1975,(R Z5409 u124 124),Z1975,Z1975⟩,⟨(R u114 Z2705 114),Z6677,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u68 Z373 68),Z3784,(R Z7787 u95 95),(R u68 Z373 68)⟩,⟨Z1288,Z4719,Z1288,Z1288⟩,⟨Z2157,Z5675,Z2157,Z2157⟩,⟨(R Z2884 u64 64),(R Z6916 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4184,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1499 u95 95),Z5165,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2319,Z5801,Z2319,Z2319⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7162 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z940,Z4408,Z940,Z940⟩,⟨(R u103 Z1796 103),Z5288,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2458,Z6224,Z2458,Z2458⟩,⟨Z3355,(R (R Z7435 u80 80) u95 95),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,(R Z7474 u80 80),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z4493,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z5331,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2497,(R Z6333 u80 80),Z2497,Z2497⟩⟩,⟨⟨(R u65 Z207 65),Z3645,(R Z7681 u64 64),(R u65 Z207 65)⟩,⟨Z1152,Z4629,Z1152,Z1152⟩,⟨Z2030,(R Z5544 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2745 117),(R Z6747 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3840,(R Z7817 u64 64),(R Z466 u14 14)⟩,⟨Z1338,(R Z5070 u124 124),Z1338,Z1338⟩,⟨Z2219,(R Z5702 u124 124),Z2219,Z2219⟩,⟨(R u57 Z2916 57),(R Z7000 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4240,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5199,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2360,(R Z5832 u124 124),Z2360,Z2360⟩,⟨(R Z3181 u64 64),(R Z7256 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,(R Z7503 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z4512,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5362,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6493,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u78 Z269 78),Z3710,(R Z7726 u64 64),(R u78 Z269 78)⟩,⟨(R Z1206 u32 32),(R Z4663 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2062 103),(R Z5563 u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z6819,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3878,Z7843,(R u4 Z548 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5108,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2247,(R (R Z5765 u106 106) u124 124),Z2247,Z2247⟩,⟨(R u121 Z2937 121),(R Z7038 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4286,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z5233,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨Z2401,(R Z5863 u124 124),Z2401,Z2401⟩,⟨(R Z3235 u64 64),Z7338,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3547,Z7558,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z4579 u106 106) u124 124),Z1093,Z1093⟩,⟨Z1950,Z5390,Z1950,Z1950⟩,⟨Z2674,(R Z6585 u95 95),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z340 4),Z3739,(R Z7762 u64 64),(R u4 Z340 4)⟩,⟨Z1235,Z4701,Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R Z5585 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2843 117),Z6871,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4150 u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1459,(R Z5150 u106 106),Z1459,Z1459⟩,⟨(R Z2290 u106 106),(R (R Z5787 u106 106) u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2999,(R Z7117 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z887 u50 50),Z4386,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1739,(R (R Z5274 u106 106) u124 124),Z1739,Z1739⟩,⟨(R u103 Z2438 103),Z6061,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3311 u124 124),(R (R Z7410 u64 64) u80 80),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3595,(R Z7642 u64 64),(R u68 Z165 68)⟩,⟨Z1123,Z4606,Z1123,Z1123⟩,⟨(R u103 Z2008 103),Z5413,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2724 53),(R Z6688 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3800,(R (R Z7793 u64 64) u95 95),(R u1 Z389 1)⟩,⟨Z1296,(R Z4725 u124 124),Z1296,Z1296⟩,⟨Z2161,Z5679,Z2161,Z2161⟩,⟨Z2894,(R Z6941 u80 80),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z635 78),Z4197,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1509,Z5170,Z1509,Z1509⟩,⟨Z2325,Z5810,Z2325,Z2325⟩,⟨(R Z3075 u64 64),Z7167,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u91 Z948 91),Z4415,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u103 Z1803 103),Z5293,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2465,Z6273,Z2465,Z2465⟩,⟨Z3373,(R Z7441 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R (R Z7478 u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4500,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z5336,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2505 u80 80),(R (R Z6345 u64 64) u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩⟩,⟨⟨(R u65 Z218 65),Z3672,(R Z7687 u64 64),(R u65 Z218 65)⟩,⟨Z1162,(R Z4640 u124 124),Z1162,Z1162⟩,⟨Z2045,(R Z5549 u106 106),Z2045,Z2045⟩,⟨Z2753,(R Z6787 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z493,Z3859,Z7827,Z493⟩,⟨(R u91 Z1375 91),(R Z5078 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,(R Z5706 u124 124),Z2224,Z2224⟩,⟨(R u57 Z2921 57),(R Z7021 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4248,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u78 Z1546 78),Z5204,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2374 u14 14),(R Z5836 u124 124),(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨Z3198,Z7279,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,Z7527,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4557 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R Z5377 u106 106),Z1924,Z1924⟩,⟨Z2634,Z6537,Z2634,Z2634⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3718,(R Z7737 u95 95),(R (R Z303 u15 15) u39 39)⟩,⟨Z1212,Z4667,Z1212,Z1212⟩,⟨Z2067,Z5568,Z2067,Z2067⟩,⟨(R u117 Z2789 117),(R Z6838 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3882,Z7849,(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5113,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2254,(R Z5770 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2944 121),(R Z7071 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4303 u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1689 65),Z5250,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,(R Z5867 u124 124),Z2413,Z2413⟩,⟨(R Z3259 u95 95),(R Z7361 u64 64),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3568,Z7574,(R u4 Z152 4)⟩,⟨Z1101,(R Z4583 u106 106),Z1101,Z1101⟩,⟨Z1965,Z5395,Z1965,Z1965⟩,⟨(R Z2689 u50 50),Z6633,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u4 Z347 4),Z3753,(R Z7767 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z4706,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z5665 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2847 117),(R Z6877 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4169,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1471,(R Z5156 u106 106),Z1471,Z1471⟩,⟨(R (R Z2294 u106 106) u124 124),Z5792,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),(R Z7127 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z901,Z4392,Z901,Z901⟩,⟨(R Z1760 u106 106),Z5278,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6133 u95 95),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3325,(R (R Z7422 u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3608,(R Z7651 u64 64),(R u68 Z169 68)⟩,⟨Z1127,(R Z4612 u124 124),Z1127,Z1127⟩,⟨(R u103 Z2014 103),Z5417,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2728 53),(R Z6716 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3808,(R Z7802 u64 64),(R u65 Z415 65)⟩,⟨Z1304,Z4729,Z1304,Z1304⟩,⟨Z2191,(R Z5684 u124 124),Z2191,Z2191⟩,⟨Z2901,(R Z6958 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z640 79),Z4206,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1527 96),Z5177,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2344,(R Z5814 u124 124),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7191 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4420,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1818,Z5297,Z1818,Z1818⟩,⟨(R Z2475 u64 64),(R Z6289 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3384,(R Z7448 u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R (R Z7455 u80 80) u95 95),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z4478,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5307 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2483,(R Z6309 u80 80),Z2483,Z2483⟩⟩,⟨⟨(R u68 Z174 68),Z3632,(R Z7672 u64 64),(R u68 Z174 68)⟩,⟨Z1135,Z4618,Z1135,Z1135⟩,⟨(R u103 Z2023 103),Z5527,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3829,Z7808,(R u65 Z430 65)⟩,⟨Z1317,Z5059,Z1317,Z1317⟩,⟨Z2204,(R Z5690 u124 124),Z2204,Z2204⟩,⟨Z2906,Z6977,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z686 78),Z4219,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1534 78),Z5188,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2349,(R Z5820 u124 124),Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,(R Z7483 u80 80),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4505,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z5354,Z1871,Z1871⟩,⟨(R u114 Z2600 114),Z6409,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R Z249 u14 14),Z3689,Z7707,(R Z249 u14 14)⟩,⟨(R Z1180 u95 95),Z4647,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2053 u39 39),Z5555,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2762 53),Z6798,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3866,Z7835,(R u79 Z526 79)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5085 u124 124),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2238,(R Z5757 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2928 57),Z7027,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z4266,(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u96 Z1645 96),(R Z5225 u106 106),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u78 Z2383 78),Z5846,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3208,Z7287,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3528,Z7542,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R Z4563 u106 106),Z1070,Z1070⟩,⟨Z1937,Z5382,Z1937,Z1937⟩,⟨(R Z2660 u113 113),Z6553,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u79 Z321 79),Z3727,Z7754,(R u79 Z321 79)⟩,⟨Z1221,Z4672,Z1221,Z1221⟩,⟨Z2073,(R Z5578 u124 124),Z2073,Z2073⟩,⟨(R u53 Z2817 53),(R (R Z6855 u64 64) u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3954,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),Z5131,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2264,(R (R Z5780 u106 106) u124 124),Z2264,Z2264⟩,⟨(R u57 Z2950 57),Z7087,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4309,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1706 u113 113),Z5256,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u103 Z2429 103),(R Z5872 u124 124),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u96 Z3294 96),(R Z7387 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,(R Z7617 u64 64),(R u4 Z158 4)⟩,⟨Z1113,(R Z4588 u106 106),Z1113,Z1113⟩,⟨Z1972,Z5401,Z1972,Z1972⟩,⟨Z2698,(R Z6672 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z366 68),Z3760,(R Z7783 u95 95),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4716,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2149,(R Z5671 u106 106),Z2149,Z2149⟩,⟨(R Z2881 u64 64),Z6896,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4179 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1496 u95 95),(R Z5162 u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2313,Z5798,Z2313,Z2313⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7144 u64 64) u95 95),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z917,Z4403,Z917,Z917⟩,⟨(R Z1790 u39 39),Z5284,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2454,Z6193,Z2454,Z2454⟩,⟨Z3351,(R Z7431 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R Z7464 u80 80),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z4485,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5312,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2491,(R Z6328 u80 80),Z2491,Z2491⟩⟩,⟨⟨(R u1 Z193 1),Z3641,(R Z7677 u64 64),(R u1 Z193 1)⟩,⟨Z1146,Z4622,Z1146,Z1146⟩,⟨(R u103 Z2027 103),Z5531,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2741 117),(R Z6739 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z456,Z3835,Z7812,Z456⟩,⟨Z1335,Z5066,Z1335,Z1335⟩,⟨Z2213,(R Z5699 u124 124),Z2213,Z2213⟩,⟨Z2910,Z6995,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z696 78),Z4228,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1539 96),Z5192,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2354,(R Z5829 u124 124),Z2354,Z2354⟩,⟨Z3175,Z7244,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R (R Z7488 u64 64) u80 80),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z4509,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),Z5359,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6473,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u78 Z262 78),Z3696,(R Z7722 u64 64),(R u78 Z262 78)⟩,⟨Z1189,Z4658,Z1189,Z1189⟩,⟨(R u103 Z2059 103),Z5559,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2782 117),(R Z6805 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3875,(R Z7839 u64 64),(R u91 Z535 91)⟩,⟨Z1394,(R Z5105 u106 106),Z1394,Z1394⟩,⟨Z2242,(R Z5761 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R Z7033 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z4278,(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z5230,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u78 Z2390 78),(R Z5850 u124 124),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3232 u64 64),(R Z7302 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3536,Z7553,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R Z4574 u106 106),Z1087,Z1087⟩,⟨Z1946,(R Z5387 u124 124),Z1946,Z1946⟩,⟨Z2666,(R Z6565 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3735,Z7759,Z334⟩,⟨(R u96 Z1226 96),(R Z4697 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2086 57),Z5582,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),(R Z6868 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4128,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z5137,Z1450,Z1450⟩,⟨Z2273,(R Z5784 u106 106),Z2273,Z2273⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7092,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z869,Z4374,Z869,Z869⟩,⟨(R Z1735 u50 50),(R Z5270 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u103 Z2435 103),Z6008,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u96 Z3305 96),(R Z7396 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,(R Z7626 u64 64),(R u68 Z162 68)⟩,⟨Z1119,Z4595,Z1119,Z1119⟩,⟨Z1976,Z5410,Z1976,Z1976⟩,⟨(R Z2717 u124 124),Z6680,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3786,(R Z7788 u95 95),(R u68 Z379 68)⟩,⟨Z1290,Z4720,Z1290,Z1290⟩,⟨Z2158,Z5676,Z2158,Z2158⟩,⟨(R Z2885 u64 64),(R Z6931 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4186,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,Z5167,Z1500,Z1500⟩,⟨Z2320,Z5807,Z2320,Z2320⟩,⟨Z3072,Z7163,Z3072,Z3072⟩⟩,⟨⟨(R Z941 u27 27),(R Z4410 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z1797 103),(R Z5289 u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2459,(R Z6236 u80 80),Z2459,Z2459⟩,⟨Z3357,(R Z7438 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R Z7475 u80 80),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z4497,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5332,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2502 u80 80),(R Z6336 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u65 Z208 65),Z3647,Z7682,(R u65 Z208 65)⟩,⟨Z1153,Z4632,Z1153,Z1153⟩,⟨Z2041,(R Z5546 u106 106),Z2041,Z2041⟩,⟨(R u117 Z2749 117),(R Z6763 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3841,(R Z7822 u64 64),(R u78 Z472 78)⟩,⟨Z1339,Z5071,Z1339,Z1339⟩,⟨Z2220,Z5703,Z2220,Z2220⟩,⟨(R u57 Z2917 57),(R Z7005 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4242 u124 124),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u78 Z1543 78),Z5200,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2362,Z5833,Z2362,Z2362⟩,⟨(R Z3182 u64 64),(R (R Z7264 u64 64) u95 95),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R Z7511 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4553 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5373 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6512,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u78 Z274 78),Z3712,(R Z7729 u64 64),(R u78 Z274 78)⟩,⟨(R Z1207 u32 32),(R Z4664 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2064 103),Z5564,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6823,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3879,Z7844,(R u4 Z551 4)⟩,⟨(R Z1418 u27 27),Z5110,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2248,(R Z5766 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2938 121),Z7042,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4293,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5234,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2402,Z5864,Z2402,Z2402⟩,⟨Z3237,(R Z7342 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3548,(R Z7560 u64 64),(R u4 Z144 4)⟩,⟨Z1098,(R (R Z4580 u106 106) u124 124),Z1098,Z1098⟩,⟨Z1954,Z5392,Z1954,Z1954⟩,⟨Z2675,(R Z6589 u95 95),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z341 4),Z3741,Z7763,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z4702,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z5586,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6873 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,⟨Z1461,(R Z5153 u106 106),Z1461,Z1461⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5788 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),Z7120,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z888 u50 50),Z4387,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u114 Z1741 114),(R Z5275 u106 106),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2439,(R Z6100 u64 64),Z2439,Z2439⟩,⟨Z3317,(R Z7417 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3596,Z7647,(R u68 Z166 68)⟩,⟨Z1124,Z4608,Z1124,Z1124⟩,⟨(R u103 Z2010 103),Z5414,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2725 53),Z6692,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3801,(R (R Z7795 u64 64) u95 95),(R u1 Z392 1)⟩,⟨Z1299,(R Z4726 u124 124),Z1299,Z1299⟩,⟨Z2162,Z5680,Z2162,Z2162⟩,⟨Z2895,(R Z6942 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z637 79),Z4198,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1518,Z5171,Z1518,Z1518⟩,⟨Z2332,(R Z5811 u124 124),Z2332,Z2332⟩,⟨Z3076,(R Z7169 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u91 Z952 91),Z4416,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1805,Z5294,Z1805,Z1805⟩,⟨Z2467,Z6275,Z2467,Z2467⟩,⟨Z3375,(R (R Z7443 u64 64) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R Z7479 u80 80),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4501 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R Z5337 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2506 u80 80),(R (R Z6348 u64 64) u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩⟩,⟨⟨(R u65 Z219 65),Z3674,Z7692,(R u65 Z219 65)⟩,⟨Z1167,Z4642,Z1167,Z1167⟩,⟨Z2046,(R Z5550 u106 106),Z2046,Z2046⟩,⟨(R u53 Z2755 53),(R Z6788 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3860,(R Z7829 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1377 91),Z5079,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2230,Z5707,Z2230,Z2230⟩,⟨(R u57 Z2922 57),Z7022,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4250,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1568,(R Z5205 u124 124),Z1568,Z1568⟩,⟨Z2376,Z5837,Z2376,Z2376⟩,⟨Z3200,(R Z7282 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,(R Z7530 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4558 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1925,(R Z5378 u106 106),Z1925,Z1925⟩,⟨Z2635,Z6541,Z2635,Z2635⟩⟩,⟨⟨(R Z304 u39 39),Z3719,(R (R Z7740 u64 64) u95 95),(R Z304 u39 39)⟩,⟨(R u96 Z1213 96),Z4668,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2068,(R Z5569 u124 124),Z2068,Z2068⟩,⟨Z2806,Z6843,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z560 4),Z3883,(R Z7850 u64 64),(R u4 Z560 4)⟩,⟨(R u91 Z1422 91),Z5114,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2255,(R (R Z5771 u106 106) u124 124),Z2255,Z2255⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7077 u80 80),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4304 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5251,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2423 u15 15) u39 39),Z5868,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R Z3260 u95 95),(R Z7365 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3569,(R Z7577 u64 64),(R u4 Z153 4)⟩,⟨Z1103,(R Z4584 u106 106),Z1103,Z1103⟩,⟨Z1966,Z5396,Z1966,Z1966⟩,⟨(R Z2690 u50 50),Z6653,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u4 Z351 4),Z3756,(R Z7768 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z4708,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z5667 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6878,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4170,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1472,Z5157,Z1472,Z1472⟩,⟨Z2295,(R Z5793 u124 124),Z2295,Z2295⟩,⟨(R u57 Z3011 57),Z7132,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u114 Z903 114),Z4394,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1765,Z5280,Z1765,Z1765⟩,⟨(R u79 Z2443 79),Z6148,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3327,(R (R Z7425 u80 80) u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3609,(R Z7656 u95 95),(R u68 Z170 68)⟩,⟨Z1128,Z4613,Z1128,Z1128⟩,⟨(R u103 Z2016 103),(R Z5522 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2729 53),Z6725,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3823,Z7803,(R u65 Z418 65)⟩,⟨Z1305,Z4730,Z1305,Z1305⟩,⟨Z2194,Z5685,Z2194,Z2194⟩,⟨Z2902,Z6964,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z641 79),Z4208,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1528 96),Z5183,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2345,(R Z5815 u124 124),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7197 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4473 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1822 4),Z5303,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2477 u64 64),(R Z6296 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3385,(R Z7449 u80 80),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40660 ok40660)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s29154 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 927853678659469340) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 9150548943038434689100) (lf 17114325167) (lf 17114325167)) (node (lf 6510288929) (lf 7010609502809062080526) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 837756398149779486) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 1117024657037197402) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 7010483406417541988374) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 927837189676056622) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 963864884700430380) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 936839988602601510) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 7674701306558673305632) (lf 811059) (lf 811059))) (node (node (lf 18143888187405) (lf 136348502524000) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 927840485727911988) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 6493974566855176880140) (lf 135804116066455) (lf 135804116066455)) (lf 2089213))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 96218610196643) (lf 117654187327516) (lf 96218610196643) (lf 96218610196643)) (node (lf 1450145) (lf 8855401038958056620110) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 6936669407425293664276) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 98965106622492) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 9150512888952648220702) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 9372026979807314968678) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 7674566195271317061658) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642899) (lf 102263507599418) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286643) (lf 9372080991117006307372) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858317001) (lf 1130512370738184252) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147479) (lf 7010609514903689986084) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121435) (lf 86867861291036) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150619963546) (lf 1080962874132398132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384921) (lf 8117360102938608271372) (lf 14564384921) (lf 14564384921)) (lf 3326217))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 139646433230876) (lf 7046897705) (lf 7046897705)) (node (lf 1646789) (lf 9298194954321929224270) (lf 1646789) (lf 1646789)) (node (lf 15638257833) (lf 7010501419716539875348) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473615) (lf 774706006386376734) (lf 3288473615) (lf 3288473615)) (node (lf 34637770743823) (lf 1116979577060327454) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 1130491477332590612) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 7231970438291049119770) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877015) (lf 1035941170838618119) (lf 14563877015) (lf 14563877015)) (node (lf 846776247694688404) (lf 927837187193028654) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 5682236762817187397644) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164280) (lf 8117423173124600873008) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228112407) (lf 1116987273641295900) (lf 4228112407) (lf 4228112407)) (node (lf 16980091067) (lf 8855364999165921312826) (lf 16980091067) (lf 16980091067)) (node (lf 51133398229021) (lf 5903624714399380570126) (lf 51133398229021) (lf 51133398229021)) (lf 3522845))) (node (node (node (lf 1646737) (lf 3506545) (lf 1646737) (lf 1646737)) (node (lf 3959775267) (lf 7600842271570151194654) (lf 3959775267) (lf 3959775267)) (node (lf 8486466154191170060422) (lf 1135024762163822678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 7969840197942238478356) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 1035914784774340638) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1130517866014703642) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 8117315077937450762272) (lf 16175177961) (lf 16175177961))) (node (node (lf 837756402512576650) (lf 1144031962157006934) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1107989974287171734) (lf 1080959575597514798) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 118761350267028) (lf 7969660049559096819724) (lf 118761350267028) (lf 118761350267028)) (node (lf 2072701) (lf 8560226102284798001212) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802154638) (lf 98962086723612) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325103) (lf 1144016568389992506) (lf 12819325103) (lf 12819325103)) (node (lf 6510207007) (lf 8117261024846317568014) (lf 6510207007) (lf 6510207007)) (lf 3506477)))) (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1080976068271767580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564861) (lf 1135019264605634636) (lf 1564861) (lf 1564861)) (node (lf 53332555735073) (lf 8117423154432903200782) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 9297996769550045495326) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 1144050653250650202) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 7674692293861860409366) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 1080959577006932014) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 94564443177004) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 936845486160740400) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8117450185926272122912) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 139647037456480) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399027) (lf 963869282746941492) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076770979996205891734) (lf 7231844329804901122060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072817))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1135024762163740700) (lf 11745419427) (lf 11745419427)) (node (lf 13356277955) (lf 113256140849230) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 8117261028144852451348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113811198713999) (lf 9060433948) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707655931444491223180) (lf 963857188119035934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 9372081032898448162936) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 7010501423015074758682) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 927853682350473292) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 7600896323561772761134) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595473) (lf 1130522266342981692) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114800375) (lf 8117423166527531106340) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214846487) (lf 1134993975837704220) (lf 2214846487) (lf 2214846487)) (node (lf 33539064504365) (lf 9298239976024551850036) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711884953) (lf 7674692288364302270476) (lf 16711884953) (lf 16711884953)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 1144046255204073500) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 9372026966613175435342) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 8560027921910960783380) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288604689) (lf 837756401169678366) (lf 3288604689) (lf 3288604689)) (node (lf 97318524477583) (lf 9371981904228622581790) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 1130517865612050452) (lf 130306960662733) (lf 130306960662733)) (node (lf 1974385) (lf 8560136011600552755226) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 1135020364855738446) (lf 12416458905) (lf 12416458905)) (node (lf 12819308711) (lf 9371873826633658515502) (lf 12819308711) (lf 12819308711)) (node (lf 14832836819) (lf 7010402336126691033100) (lf 14832836819) (lf 14832836819)) (node (lf 136905775456473) (lf 8117540266714912718896) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014166282395) (lf 927837185984806940) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685058221) (lf 8486466146488078221370) (lf 12685058221) (lf 12685058221)) (node (lf 68725987057693) (lf 7674512145478718750734) (lf 68725987057693) (lf 68725987057693)) (lf 3326241))) (node (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 8855220868584682405918) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 9298239994716249522262) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 7674728321559367811092) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 1134993976442454046) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 8855274919476792344620) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436465167) (lf 1130507970812559392) (lf 5436465167) (lf 5436465167)) (node (lf 16175145137) (lf 7969786161343779700768) (lf 16175145137) (lf 16175145137))) (node (node (lf 102264984453258) (lf 9060483162) (lf 102264984453258) (lf 102264984453258)) (node (lf 66524279119897) (lf 9371981913024715604014) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106587207) (lf 5903633720499123699724) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050138345532) (lf 8117504245614475083838) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 53328528777241) (lf 1116991671687872540) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564831) (lf 9371981919621785370682) (lf 1564831) (lf 1564831)) (node (lf 6107619359) (lf 7674566188674247294990) (lf 6107619359) (lf 6107619359)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 113255738097692) (lf 11611185315) (lf 11611185315)) (node (lf 1564833) (lf 1135019264605683788) (lf 1564833) (lf 1564833)) (node (lf 811075) (lf 7969930266636251168782) (lf 811075) (lf 811075))) (node (node (lf 112709673787531) (lf 3441023) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059277) (lf 918821191845249054) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 1135033558256894048) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 6051252716781923729434) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517438318590189256710) (lf 927840488210939956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 1144008871808548908) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434513) (lf 1130506872911527992) (lf 62127843434513) (lf 62127843434513)) (node (lf 1728691) (lf 8117540257918819696672) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569877) (lf 1135043454599921784) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 9298122882434240004148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769431) (lf 8560009903114404757516) (lf 66526963769431) (lf 66526963769431)) (lf 3416479))) (node (node (node (lf 565253) (lf 3391835) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 131948912263196) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1144027563506221134) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996358) (lf 6789122476433113088020) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 113811198828687) (lf 126452897726492) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 86867861782558) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1130524462145044492) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 8117315074638915878938) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 1135019265344110668) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995749) (lf 8486340039101441851438) (lf 103915996995749) (lf 103915996995749)) (node (lf 941365585509941392) (lf 1130524465500487742) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783975) (lf 8117360117232259432486) (lf 17114783975) (lf 17114783975))) (node (node (lf 17044242358287) (lf 837764092583575580) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 7600977394952135344186) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107521051) (lf 7674701295563557027852) (lf 6107521051) (lf 6107521051)) (lf 3326229))) (node (node (node (lf 1384583) (lf 3457387) (lf 1384583) (lf 1384583)) (node (lf 12416589993) (lf 6641602572536254922782) (lf 12416589993) (lf 12416589993)) (node (lf 127007486189767) (lf 1035945568885227606) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016041) (lf 7674638249566820237332) (lf 16712016041) (lf 16712016041))) (node (node (lf 10805715087) (lf 927828393717252126) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 9372080983420424912926) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 1130488178931875862) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 8117450182627737239578) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 117656804606038) (lf 1269787) (lf 1269787)) (node (lf 12819259543) (lf 9150548926545760272430) (lf 12819259543) (lf 12819259543)) (node (lf 14832787605) (lf 5682263784414951669772) (lf 14832787605) (lf 14832787605)) (node (lf 1121531562716496056) (lf 8117423177522647384120) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 87421577519247) (lf 1035923578652311580) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135011022429913260) (lf 1035930175722438714) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510305367) (lf 7010438366023221690382) (lf 6510305367) (lf 6510305367)) (lf 3162407))) (node (node (node (lf 5033385995) (lf 3408249) (lf 5033385995) (lf 5033385995)) (node (lf 12550758563) (lf 7600869293167915466782) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 9372081014206750490710) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 5903651740395191353366) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 783720902088310828) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 7896125292435443646508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858300559) (lf 1130522264463933472) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 7969822190140798730272) (lf 974965) (lf 974965))) (node (node (lf 33537319477275) (lf 138547391594586) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515701) (lf 8486340042399976734772) (lf 1515701) (lf 1515701)) (node (lf 48934106488855) (lf 6493947545257412608012) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980353213) (lf 8117540284307098763344) (lf 16980353213) (lf 16980353213))) (node (node (lf 10625756950164884619280) (lf 927843783054671900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17114325151) (lf 9372062984415078187066) (lf 17114325151) (lf 17114325151)) (node (lf 8523538511) (lf 7674584203072756809742) (lf 8523538511) (lf 8523538511)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1117005965339246620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548449) (lf 9372081008709192351820) (lf 1548449) (lf 1548449)) (node (lf 15839592612) (lf 8117243013746342936596) (lf 15839592612) (lf 15839592612))) (node (node (lf 918813498284261508) (lf 86870478536732) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511117) (lf 927828390697353246) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893214411) (lf 1144046255204073568) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 6936696432321592819738) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171548823) (lf 1135006071204577332) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466515) (lf 9298239971626505338924) (lf 1466515) (lf 1466515)) (node (lf 62128917192721) (lf 1130524465097834552) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566517) (lf 7674638258362913259556) (lf 8389566517) (lf 8389566517))) (node (node (lf 85837127663781805736230924) (lf 810734797835190300) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 1116991671688183860) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691792317210438467608) (lf 8117315066942334484492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211529))) (node (node (node (lf 1613957) (lf 3539291) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 126450683084828) (lf 3288670245) (lf 3288670245)) (node (lf 13758931139) (lf 1135020364117311566) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 7969714097152671875092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581174406) (lf 138547391594524) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994343) (lf 1134993975838195742) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 936826794463068174) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194319) (lf 6936804518712649908250) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972959257) (lf 963883579015348302) (lf 5972959257) (lf 5972959257)) (node (lf 103915996881045) (lf 9371783754641110941742) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823225868432) (lf 990906273875329104) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023655) (lf 6936804530807277813808) (lf 2023655) (lf 2023655))) (node (node (lf 2080595983) (lf 94564040146972) (lf 2080595983) (lf 2080595983)) (node (lf 68723570810909) (lf 9371864826031473524794) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817037) (lf 8117540246923703418892) (lf 53332555817037) (lf 53332555817037)) (lf 3277079))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 8855211861385427648542) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 1144031961552732246) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 7969822183543728963604) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 86867861291013) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 6862999537914772619308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1130524462816133142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194345) (lf 8560280126788628873242) (lf 16175194345) (lf 16175194345))) (node (node (lf 50031738740763) (lf 117656804655190) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096216887446) (lf 1116988373153300526) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564237461) (lf 6789068428839538032652) (lf 14564237461) (lf 14564237461)) (node (lf 1007675) (lf 7674737350748855124028) (lf 1007675) (lf 1007675))) (node (node (lf 7010483411371519295630) (lf 1144009971319816220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705567) (lf 1035930175722487866) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510272591) (lf 6125012664882062114830) (lf 6510272591) (lf 6510272591)) (lf 3375405))) (node (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 9297969747952281223198) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 138546787385434) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 8117261029244364079126) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 1080958477495304236) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 927836087681400876) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 936838889090973732) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 7674692299359418548256) (lf 974947) (lf 974947))) (node (node (lf 51129237069845) (lf 139646433181703) (lf 51129237069845) (lf 51129237069845)) (node (lf 2039993) (lf 7600977391653600460852) (lf 2039993) (lf 2039993)) (node (lf 135804250415303) (lf 7674539165976971395084) (lf 135804250415303) (lf 135804250415303)) (lf 17114783983)) (node (node (lf 2617548835) (lf 1080966172666970140) (lf 2617548835) (lf 2617548835)) (node (lf 105015911243935) (lf 9150512914241415659596) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321753) (lf 6936768483318561112078) (lf 6510321753) (lf 6510321753)) (lf 3277113))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 963882476215304220) (lf 11476983971) (lf 11476983971)) (node (lf 17114325151) (lf 9371909871923351961676) (lf 17114325151) (lf 17114325151)) (node (lf 6510223393) (lf 7674692289463813898254) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 90673421184014633310388236) (lf 837756398552432670) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027399365) (lf 1135039055815114842) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 8117288050842128351254) (lf 7584194605) (lf 7584194605))) (node (node (lf 83417800140907063963435012) (lf 95663954444293) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686377) (lf 8855401020266358947884) (lf 16174686377) (lf 16174686377)) (node (lf 1071971074416656526) (lf 846773493613166640) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 679987) (lf 7969849211738563002400) (lf 679987) (lf 679987))) (node (node (lf 33537319477269) (lf 138546787385351) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622825) (lf 8486430114392524308532) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068102) (lf 6789122472035066576908) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2089209))) (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 1035945568885194780) (lf 11342766243) (lf 11342766243)) (node (lf 855787295642878112) (lf 9150548944137946316878) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108203214782563847118798918) (lf 7010456383720266088468) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370651179753903570950) (lf 102258473926661) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 9298086841542593069086) (lf 130304812884109) (lf 130304812884109)) (node (lf 927853687049044106) (lf 9298276032309361573990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751535) (lf 7969714100451206758426) (lf 8523751535) (lf 8523751535))) (node (node (lf 14429708439) (lf 1080966174076698682) (lf 14429708439) (lf 14429708439)) (node (lf 31339638579221) (lf 810743596478529582) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595533) (lf 936852083230507068) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 7674692301558441803812) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214846491) (lf 1035914782559158300) (lf 2214846491) (lf 2214846491)) (node (lf 9224218816401005428890) (lf 1116991671688233012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043081) (lf 7674674273965792755724) (lf 136903762043081) (lf 136903762043081)) (lf 3178765))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 1135033558256893980) (lf 11342766245) (lf 11342766245)) (node (lf 1679557) (lf 9371981930616901648462) (lf 1679557) (lf 1679557)) (node (lf 132506789404873) (lf 7231862348601457147924) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731789) (lf 783713205641134110) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 1134993975838244894) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 846758100450377748) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718415) (lf 7674692296060883664922) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780629) (lf 1080977169192976462) (lf 10805780629) (lf 10805780629)) (node (lf 846777897163456660) (lf 8486430111093989425198) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728659) (lf 5903597691702104670220) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466033208) (lf 7674728336952530599984) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228112399) (lf 1135001672419213340) (lf 4228112399) (lf 4228112399)) (node (lf 103916399665325) (lf 9371873833230728282170) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605853) (lf 6124985643284297842702) (lf 68725718605853) (lf 68725718605853)) (lf 3178785))) (node (node (node (lf 1384601) (lf 3539313) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 783713202621235230) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 1144031961552781398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 8117414150532183326740) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 1080950780913909790) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695688749) (lf 9371756731943835041836) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523139655) (lf 1130522264061280282) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057856721) (lf 6936768493214165762080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86871821664394) (lf 6443188229) (lf 86871821664394) (lf 86871821664394)) (node (lf 1107989973884518550) (lf 1116988373153349678) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 120960373522580) (lf 8117234002149041668108) (lf 120960373522580) (lf 120960373522580)) (node (lf 14020088513050675347548) (lf 8117540273311982485564) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 855771350710796430) (lf 98962489376796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 8855473085556978401338) (lf 12819325087) (lf 12819325087)) (node (lf 8523620383) (lf 6493974567954688507918) (lf 8523620383) (lf 8523620383)) (lf 3522861)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 10773132750418941878276) (lf 1135019264605519900) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12819308721) (lf 1144026463994593356) (lf 12819308721) (lf 12819308721)) (node (lf 53332287299617) (lf 7305793436785970806798) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 9371783745845017919518) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077641) (lf 1144052852273938522) (lf 15638077641) (lf 15638077641)) (node (lf 1974509) (lf 7969840199041750106134) (lf 1974509) (lf 1974509))) (node (node (lf 12147957909) (lf 1135002772535476270) (lf 12147957909) (lf 12147957909)) (node (lf 3959857203) (lf 1035922479141044268) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 936845487771353136) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 8117459193125526880288) (lf 2023603) (lf 2023603))) (node (node (lf 51131384602653) (lf 1144040758250029158) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638710399003) (lf 8486466143189543338036) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108004270018969750) (lf 7674566187574735667212) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2040049))) (node (node (node (lf 106501) (lf 3227993) (lf 106501) (lf 106501)) (node (lf 15503515811) (lf 1144031961552699420) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 1080977167783510094) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 8559982885914686996500) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 96217938911371) (lf 6442680325) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 8855401012569777553438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 846753702403866636) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 8117306067439661121562) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 112159112298572) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 7896044228741662457902) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579145) (lf 1130524465366270012) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130791) (lf 7674728330355460833316) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636831121423) (lf 1144001175226662940) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504349) (lf 9372026952319524274228) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117012018962432152) (lf 7969840193544191967244) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178773))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 1135043453861691420) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 9298276019115222040654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145161) (lf 7010510426915794632724) (lf 16175145161) (lf 16175145161))) (node (node (lf 5436088337) (lf 927828389891653637) (lf 5436088337) (lf 5436088337)) (node (lf 131403519221903) (lf 9298239963929923944478) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301325) (lf 1130522263658627092) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 7674701303260138422298) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563942553) (lf 1144027563976278094) (lf 14563942553) (lf 14563942553)) (node (lf 12819308695) (lf 963865983809404974) (lf 12819308695) (lf 12819308695)) (node (lf 14564352197) (lf 7305550241306580729868) (lf 14564352197) (lf 14564352197)) (node (lf 16712016089) (lf 7010609525898806263864) (lf 16712016089) (lf 16712016089))) (node (node (lf 88521357582479) (lf 963865983540641820) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091061) (lf 8855401027962940342330) (lf 16980091061) (lf 16980091061)) (node (lf 68725718491165) (lf 8117234003248553295886) (lf 68725718491165) (lf 68725718491165)) (lf 3178789))) (node (node (node (lf 1138699) (lf 3473779) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 9371729702649489375262) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 9372026971011221946454) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 8117504222524730900500) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 1134993976576671774) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 9150422824656682041388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5302181903) (lf 1130511269347491872) (lf 5302181903) (lf 5302181903)) (node (lf 132506789224625) (lf 8117360113933724549152) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 837756402512576650) (lf 126452763508826) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1405154423310975000) (lf 9372062977818008420398) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 5973401671) (lf 8117243009348296425484) (lf 5973401671) (lf 5973401671)) (node (lf 114852565098911132447113276) (lf 8117540274411494113342) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 53328528777233) (lf 1135006070465789980) (lf 53328528777233) (lf 53328528777233)) (node (lf 2089151) (lf 9298239979323086733370) (lf 2089151) (lf 2089151)) (node (lf 8523571279) (lf 7969714093854136991758) (lf 8523571279) (lf 8523571279)) (lf 3260721)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 113256140750876) (lf 12148056227) (lf 12148056227)) (node (lf 12685090977) (lf 1144026463994642508) (lf 12685090977) (lf 12685090977)) (node (lf 811043) (lf 8117504219226196017166) (lf 811043) (lf 811043))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 9150503881753393463326) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 1144040757645852768) (lf 6107537483) (lf 6107537483)) (node (lf 2072813) (lf 6125039693076896153626) (lf 2072813) (lf 2072813))) (node (node (lf 10256777027746147745798) (lf 963869285229969460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12148170899) (lf 1116987273641721900) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 936849884207251512) (lf 62128917192781) (lf 62128917192781)) (node (lf 137455463973042) (lf 8560280130087163756576) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 51131384569869) (lf 1144052852743716988) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178115550791936065562) (lf 9371909858729212428340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882121) (lf 7674584201973245181964) (lf 66526426882121) (lf 66526426882121)) (lf 3514795))) (node (node (node (lf 1155205) (lf 3440987) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 136347495645212) (lf 2751782949) (lf 2751782949)) (node (lf 11953832472922519257092) (lf 1035941170838765646) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365787996326) (lf 6936696429023057936404) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 6420178585566483398790) (lf 131950321729564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 1035914782559649822) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 1130488178395004942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 6936768489915630878746) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 1144026464464650316) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995733) (lf 8855274920576303972398) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855378520966094717072) (lf 1130517868833275972) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783959) (lf 7010609516003201613862) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870935) (lf 918828887084204060) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860061) (lf 918836584605384762) (lf 68723570860061) (lf 68723570860061)) (node (lf 50033349713947) (lf 8117423153333391573004) (lf 50033349713947) (lf 50033349713947)) (lf 3162391))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 15637815465) (lf 6862963501421172195358) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 1080981565830021206) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 8117360107336654782484) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456911) (lf 963857190736281630) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 783720899202629676) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130491477466808342) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 8117459189826991996954) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 32437673631771) (lf 117654187327493) (lf 32437673631771) (lf 32437673631771)) (node (lf 12013854871) (lf 9371909855430677545006) (lf 12013854871) (lf 12013854871)) (node (lf 14161584277) (lf 5903624713299868942348) (lf 14161584277) (lf 14161584277)) (node (lf 1024123) (lf 7674701321951836094524) (lf 1024123) (lf 1024123))) (node (node (lf 105014032031895) (lf 1080959575597105180) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 1080966172667232314) (lf 1564735) (lf 1564735)) (node (lf 6510305359) (lf 7305586271203111387150) (lf 6510305359) (lf 6510305359)) (lf 3227943))) (node (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 810734800385507358) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 126450683084890) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 6493947550754970746902) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 918828890909671468) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 918828888023990316) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 990879885596262432) (lf 131405666967751) (lf 131405666967751)) (node (lf 958563) (lf 8117396142730743578656) (lf 958563) (lf 958563))) (node (node (lf 51129505521691) (lf 138547525812314) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 8855274923874838855732) (lf 16711622837) (lf 16711622837)) (node (lf 5839151175) (lf 6789095450437302304780) (lf 5839151175) (lf 5839151175)) (lf 1139548160517701820)) (node (node (lf 10805829785) (lf 102260621656092) (lf 10805829785) (lf 10805829785)) (node (lf 12819325103) (lf 9372080998813587701818) (lf 12819325103) (lf 12819325103)) (node (lf 5839118367) (lf 6936723447322287325198) (lf 5839118367) (lf 5839118367)) (lf 3178809)))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1135020364117164060) (lf 1368103) (lf 1368103)) (node (lf 12416589985) (lf 963883575995449422) (lf 12416589985) (lf 12416589985)) (node (lf 129757942939812) (lf 5903651739295679725588) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 918828891447050372) (lf 94567060045852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 927828391100006430) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 1135043453861691488) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 7010483408616565243930) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429659287) (lf 1144013270325116980) (lf 14429659287) (lf 14429659287)) (node (lf 12550824099) (lf 9372026947921477763116) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 1130507972691607612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 7010591500505180471332) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 837756396002066460) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 1135006070466101300) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987383320) (lf 6936768482219049484300) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227913))) (node (node (node (lf 122887) (lf 3318163) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 131948912312348) (lf 3825541157) (lf 3825541157)) (node (lf 1614019) (lf 1144027563506270286) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 8117288049742616723476) (lf 16175145191) (lf 16175145191))) (node (node (lf 7600842271574514024582) (lf 138547525812252) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 1144001175227154462) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 1130517865209397262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 7010591495007622332442) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155865) (lf 113258623877198) (lf 5973155865) (lf 5973155865)) (node (lf 846777897163571364) (lf 7600977388355065577518) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728595) (lf 1130524466708447312) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 7010609521500759752752) (lf 2023639) (lf 2023639))) (node (node (lf 4228112411) (lf 94564442800156) (lf 4228112411) (lf 4228112411)) (node (lf 68723570745373) (lf 927843783860142138) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 8560262104693537964044) (lf 68725987057755) (lf 68725987057755)) (lf 3293463))) (node (node (node (lf 1646725) (lf 3441009) (lf 1646725) (lf 1646725)) (node (lf 3154485291) (lf 9297933719155262193694) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 1035945568885276758) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 8117396136133673811988) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 86870344859678) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 7896017206044386557996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 1130491477735243802) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 6789140497428692369440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738707987) (lf 1135024762902249558) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974287270054) (lf 1135002771931217966) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14832672917) (lf 6936642381429482881036) (lf 14832672917) (lf 14832672917)) (node (lf 2072827) (lf 7969885255928744820796) (lf 2072827) (lf 2072827))) (node (node (lf 720663361889681550) (lf 837768490630152220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216607263) (lf 1080966172667281466) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523620439) (lf 6493947546356924235790) (lf 8523620439) (lf 8523620439)) (lf 3391789))) (node (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 9371756724247253647390) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 139646433230938) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764565676202) (lf 6493974572352735019030) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 12013756563) (lf 1135001673023848492) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 9150512896649229615148) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 936838890701586468) (lf 131405532684431) (lf 131405532684431)) (node (lf 974931) (lf 7969840204539308245024) (lf 974931) (lf 974931))) (node (node (lf 33537051025421) (lf 139647037456474) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 918833286473154612) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 7969687071156861091852) (lf 119311441649815) (lf 119311441649815)) (lf 17114718399)) (node (node (lf 2886000675) (lf 1116994970222805020) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866543) (lf 9371873843126332932172) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321745) (lf 7010555459613533536270) (lf 6510321745) (lf 6510321745)) (lf 3309881))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 801734203301724323) (lf 112156226453532) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 140200551768223) (lf 112156629221452) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332555800657) (lf 8117414147233648443406) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 8486340030305348829214) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 1144046255204073562) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 7010609507207108591638) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182728842672787832836) (lf 95666437881902) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686353) (lf 9298122878036193493036) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416623758) (lf 1130506872374657072) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111830139851395718072385586) (lf 8117423164328507850784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521685) (lf 138547525812320) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622809) (lf 9371873829932193398836) (lf 16711622809) (lf 16711622809)) (node (lf 972895731106496662) (lf 6936696424625011425292) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089201))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1080981565829988380) (lf 11745435815) (lf 11745435815)) (node (lf 4765294659) (lf 9298122896727891165262) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 7674539170375017906196) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96217938927759) (lf 102258473926663) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 9371873817837565493278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 9372063014101892137072) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 8117288053041151606810) (lf 7584211023) (lf 7584211023))) (node (node (lf 7895918115861830975622) (lf 1135009369739460666) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 810743596881182766) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 1130517868296405052) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800663) (lf 8117414159328276348964) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 1080950779503951900) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227823600260169882) (lf 1135006070466150452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043033) (lf 8117396131735627300876) (lf 136903762043033) (lf 136903762043033)) (lf 3195149))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 1144040757645852700) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 9150666037728258162766) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 7674584206371291693076) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 810734803271188510) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 1144001175227203614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 1130506870495608852) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 7969840201240773361690) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393365) (lf 1080977167783411719) (lf 12416393365) (lf 12416393365)) (node (lf 12416606375) (lf 9150512897748741242926) (lf 12416606375) (lf 12416606375)) (node (lf 14430134467) (lf 6051171644292049518604) (lf 14430134467) (lf 14430134467)) (node (lf 16712130793) (lf 7969930285327948841008) (lf 16712130793) (lf 16712130793))) (node (node (lf 88521357615255) (lf 1144008871808172060) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 963872580879171642) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057741) (lf 6936642382528994508814) (lf 68725987057741) (lf 68725987057741)) (lf 3244321))) (node (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 783713203023888414) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 9371981935014948159574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 7674701299961603538964) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 1080950781048127518) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 837764095133827116) (lf 62125695688721) (lf 62125695688721)) (node (lf 5436465227) (lf 1130524463084568602) (lf 5436465227) (lf 5436465227)) (node (lf 16175177937) (lf 7010555469509138186272) (lf 16175177937) (lf 16175177937))) (node (node (lf 102265185853586) (lf 8926265434) (lf 102265185853586) (lf 102265185853586)) (node (lf 1515577) (lf 1135002771931267118) (lf 1515577) (lf 1515577)) (node (lf 120960776175764) (lf 8559955859918876213260) (lf 120960776175764) (lf 120960776175764)) (node (lf 14020088513050675347516) (lf 8117450202418946539582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 1035926877187244060) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9150620990736868098106) (lf 17114325179) (lf 17114325179)) (node (lf 6107619407) (lf 6936696425724523053070) (lf 6107619407) (lf 6107619407)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749859) (lf 1144026463994478620) (lf 11342749859) (lf 11342749859)) (node (lf 1564857) (lf 1080976068271931468) (lf 1564857) (lf 1564857)) (node (lf 12986944727638820388896) (lf 7674728318260832927758) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 7600977379558972555294) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638143177) (lf 1080990361923141728) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 8117414151631694954518) (lf 16980517101) (lf 16980517101))) (node (node (lf 810731505810817156) (lf 1135002772669693998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 1080958476085837868) (lf 1482931) (lf 1482931)) (node (lf 62127843434573) (lf 1130517867491098672) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 7969930276531855818784) (lf 2056403) (lf 2056403))) (node (node (lf 33537050976269) (lf 1135039056419192944) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 8855401024664405458996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108003719927611542) (lf 7969714092754625363980) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139654890193136))) (node (node (node (lf 172037) (lf 3277145) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 6443188252) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 1117005965339344974) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 6051252713483388846100) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113810124955787) (lf 6442680327) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709974640019669132) (lf 9150548917749667250206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1130506869958737932) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 6494001596149522546714) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 1080976069681348684) (lf 3825410071) (lf 3825410071)) (node (lf 64324987297813) (lf 837765194242801710) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579089) (lf 936853182742134846) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130775) (lf 8117504231320823922724) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846479) (lf 783720896249823260) (lf 2214846479) (lf 2214846479)) (node (lf 68723570860085) (lf 9372062981116543303732) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869851) (lf 8117414146134136815628) (lf 6241869851) (lf 6241869851)) (lf 3195157))) (node (node (node (lf 1187975) (lf 3391851) (lf 1187975) (lf 1187975)) (node (lf 12416524453) (lf 1144050653250650140) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497987) (lf 9372081009808703979598) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175145129) (lf 6789194534027151147028) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436219409) (lf 927828393583034398) (lf 5436219409) (lf 5436219409)) (node (lf 96218744414351) (lf 9372026940224896368670) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 990873288526495764) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 8117423161029972967450) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139161) (lf 1144027564110495822) (lf 14564139161) (lf 14564139161)) (node (lf 12416508055) (lf 963865984212058158) (lf 12416508055) (lf 12416508055)) (node (lf 14564352149) (lf 7674485122781442850828) (lf 14564352149) (lf 14564352149)) (node (lf 16711884985) (lf 7674692312553558081592) (lf 16711884985) (lf 16711884985))) (node (node (lf 105014166282391) (lf 95663551791132) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091053) (lf 9371909862027747311674) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 5682272792713718054926) (lf 16980353229) (lf 16980353229)) (lf 3195173))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 6862999530218191224862) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 9298276023513268551766) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 8117540251321749930004) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 1144001175697211422) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 9297996777246626889772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100949364581849158054887438) (lf 1130512368859136032) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16174948529) (lf 6936804522011184791584) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143888236565) (lf 131950321729626) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189058262892568) (lf 837768492777685044) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 7986683991) (lf 5903651734897633214476) (lf 7986683991) (lf 7986683991)) (node (lf 16980484317) (lf 7674737355146901635140) (lf 16980484317) (lf 16980484317))) (node (node (lf 10625473221738958618640) (lf 1144013269854748700) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819226783) (lf 9372026955618059157562) (lf 12819226783) (lf 12819226783)) (node (lf 6107553823) (lf 8117288046444081840142) (lf 6107553823) (lf 6107553823)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 11611218085) (lf 1035941170838618140) (lf 11611218085) (lf 11611218085)) (node (lf 1548473) (lf 9298276018015710412876) (lf 1548473) (lf 1548473)) (node (lf 15637979301) (lf 5903633724897170210836) (lf 15637979301) (lf 15637979301))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 9371864810638310735902) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 1117024657037197408) (lf 6107553867) (lf 6107553867)) (node (lf 1941709) (lf 6493974574551758274586) (lf 1941709) (lf 1941709))) (node (node (lf 10256777031044749778950) (lf 98964972716084) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1532083) (lf 1135001672419639340) (lf 1532083) (lf 1532083)) (node (lf 62127843418129) (lf 1130517868027969592) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599349) (lf 6789194542823244169252) (lf 8389599349) (lf 8389599349))) (node (node (lf 85837127663781805736280084) (lf 1144052852877934716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124557991190806554) (lf 98962489688116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769417) (lf 8117306059743079727116) (lf 66526963769417) (lf 66526963769417)) (lf 3383707))) (node (node (node (lf 1220741) (lf 3473755) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 138546787336220) (lf 3288670247) (lf 3288670247)) (node (lf 1459208065542299652) (lf 1080977167783559246) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1108016365720617126) (lf 7010483405318030360596) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600770206283894702214) (lf 131950455947292) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994347) (lf 1080950779504443422) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344237589254090412032012) (lf 1130491476929937422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 7010555466210603302938) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 1144026463994478599) (lf 5972893717) (lf 5972893717)) (node (lf 99517816152213) (lf 9150422825756193669166) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118928) (lf 1130517868967493702) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2089207) (lf 8117414160427787976742) (lf 2089207) (lf 2089207))) (node (node (lf 2080595991) (lf 927836086473162780) (lf 2080595991) (lf 2080595991)) (node (lf 33538661785629) (lf 918836585008037946) (lf 33538661785629) (lf 33538661785629)) (node (lf 104576584816600607743361050) (lf 7969930265536739541004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211543))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 15637881001) (lf 774706003366477854) (lf 15637881001) (lf 15637881001)) (node (lf 118211393151171) (lf 1117010363385856086) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 7010591491709087449108) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 86870344810526) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 783720899605282860) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 1130494776001740822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510795824) (lf 8117504225823265783834) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50029859676187) (lf 117656670437462) (lf 50029859676187) (lf 50029859676187)) (node (lf 16577454231) (lf 95663954804782) (lf 16577454231) (lf 16577454231)) (node (lf 14832836805) (lf 6051198665889813790732) (lf 14832836805) (lf 14832836805)) (node (lf 1040507) (lf 8117423179721670639676) (lf 1040507) (lf 1040507))) (node (node (lf 105014032031887) (lf 1116988373152940060) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 1135009369000984634) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523620443) (lf 5903651735997144842254) (lf 8523620443) (lf 8523620443)) (lf 3260711))) (node (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 810734800788160542) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 131948912312410) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 6936669408524805292054) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 927836090164428844) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 918828888426643500) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858267791) (lf 1130524463487221792) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 7010609512704666730528) (lf 958547) (lf 958547))) (node (node (lf 15944730714125) (lf 139646433181701) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515689) (lf 9297996781644673400884) (lf 1515689) (lf 1515689)) (node (lf 5839052823) (lf 6936669403027247153164) (lf 5839052823) (lf 5839052823)) (lf 2089087)) (node (node (lf 10805829777) (lf 102261024309276) (lf 10805829777) (lf 10805829777)) (node (lf 12819325087) (lf 7896134317226884448332) (lf 12819325087) (lf 12819325087)) (node (lf 8523538463) (lf 7674593210272011567118) (lf 8523538463) (lf 8523538463)) (lf 3211577)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 1144027563506122780) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1515697) (lf 963883576398102606) (lf 1515697) (lf 1515697)) (node (lf 15570862244) (lf 6493947549655459119124) (lf 15570862244) (lf 15570862244))) (node (node (lf 918828891648401540) (lf 95666571690012) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 8486430102297896402974) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1144050653250650208) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 7231844337501482516506) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671546515) (lf 918836587491065914) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 9298276000423524368428) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 882808887701962812) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 7674674287159932289060) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022454295) (lf 927828389891653660) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029098) (lf 1144013269855060020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384969) (lf 7674638245168773726220) (lf 14564384969) (lf 14564384969)) (lf 3260681))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 136347495694364) (lf 3825606697) (lf 3825606697)) (node (lf 13758963909) (lf 8855473096552094679118) (lf 13758963909) (lf 13758963909)) (node (lf 16712016103) (lf 8560009907512451268628) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187857) (lf 139646903238684) (lf 1187857) (lf 1187857)) (node (lf 34637904994319) (lf 1035914782559698974) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301387) (lf 1130524462279262222) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 8117396139432208695322) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 113258758094926) (lf 10268893333) (lf 10268893333)) (node (lf 846777897163571348) (lf 918829987938271278) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107619411) (lf 1130531063778312272) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7674692308155511570480) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 1035922479140667420) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107381) (lf 927843784262795322) (lf 12685107381) (lf 12685107381)) (node (lf 53332555816989) (lf 8560280119092047478796) (lf 53332555816989) (lf 53332555816989)) (lf 3375389))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 3959791659) (lf 9371720695450234617886) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 1080981565830070358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 7010609506107596963860) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 86867861291015) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 810742497369554988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 1130506870898262042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194321) (lf 6936714450018637217824) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008776339) (lf 1144031961552699397) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989974287270038) (lf 1144009971320176686) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 120960776290500) (lf 7010429357724455305228) (lf 120960776290500) (lf 120960776290500)) (node (lf 2089211) (lf 7969930291925018607676) (lf 2089211) (lf 2089211))) (node (node (lf 855771900802187414) (lf 927840484519739420) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1432213954964602910) (lf 1116994970223116346) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 6510272543) (lf 6936669404126758780942) (lf 6510272543) (lf 6510272543)) (lf 3440941))) (node (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7527109338470707314718) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 1080990361923141722) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 6789122477532624715798) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 1135001673158066220) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 9371873825534146887724) (lf 11879686313) (lf 11879686313)) (node (lf 1071971074416656582) (lf 1130517866685792292) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974899) (lf 8117414157129253093408) (lf 974899) (lf 974899))) (node (node (lf 51129237069837) (lf 131950321729632) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 7896134304032744914996) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 8117261023746805940236) (lf 135804250415255) (lf 135804250415255)) (lf 140204310388927)) (node (node (lf 11208532131) (lf 1135009369000722460) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866527) (lf 963882476483821644) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321697) (lf 8117360104038119899150) (lf 6510321697) (lf 6510321697)) (lf 3359035))))) (node (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 112156629106716) (lf 1351717) (lf 1351717)) (node (lf 12819341473) (lf 1080976068271882316) (lf 12819341473) (lf 12819341473)) (node (lf 53332555800609) (lf 7231979438893234110478) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 8855274911780210950174) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 1135043453861691482) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 7305757412386998288406) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268876947) (lf 95663954444295) (lf 10268876947) (lf 10268876947)) (node (lf 8855234388183685070992) (lf 9371909854331165917228) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1071970524325265550) (lf 855780692867924016) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056439) (lf 7674728328156437577760) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 139646903238752) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 963869282344288308) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068054) (lf 7010483400919983849484) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072825))) (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 1117010363385823260) (lf 15503532199) (lf 15503532199)) (node (lf 5033746499) (lf 9371909873022863589454) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563297027211302) (lf 7969687075554907602964) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113810124972175) (lf 102263641554972) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 963857187716382750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 9372081028500401651824) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 8560009910810986151962) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253401) (lf 1144016568860000314) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 9150395804158429397038) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 972880880249536572) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986798679) (lf 7674701308757696561188) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636831121431) (lf 1116979577059786780) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548349) (lf 1144013269855109172) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 7010609501709550452748) (lf 16711885001) (lf 16711885001)) (lf 3162383))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 1135039055815114780) (lf 12416524455) (lf 12416524455)) (node (lf 56630151028807) (lf 9298239990318203011150) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 8117306064141126238228) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957261) (lf 810734803405406238) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510351) (lf 8855473070163815612446) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 936830092997951508) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 8117414153830718210074) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877013) (lf 1135020364721520718) (lf 14563877013) (lf 14563877013)) (node (lf 12416606359) (lf 9298086850338686091310) (lf 12416606359) (lf 12416606359)) (node (lf 14430134419) (lf 6936615359831718608908) (lf 14430134419) (lf 14430134419)) (node (lf 16712130777) (lf 8117504237917893689392) (lf 16712130777) (lf 16712130777))) (node (node (lf 88521357615247) (lf 810743593928343580) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 963872581281824826) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555702301) (lf 7010429358823966933006) (lf 53332555702301) (lf 53332555702301)) (lf 3277089))) (node (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 8486285987109820284958) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 9150666042126304673878) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 8117423157731438084116) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 1116979578067157022) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 8486340038001930223660) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465223) (lf 1130506871300915232) (lf 5436465223) (lf 5436465223)) (node (lf 16175145169) (lf 7674638256163890004000) (lf 16175145169) (lf 16175145169))) (node (node (lf 102265185853578) (lf 6443188231) (lf 102265185853578) (lf 102265185853578)) (node (lf 66524279119913) (lf 1144009971320225838) (lf 66524279119913) (lf 66524279119913)) (node (lf 1761367) (lf 5682272791614206427148) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 7969930293024530235454) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 53328528793629) (lf 1080962874132037660) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564847) (lf 9298194943326812946490) (lf 1564847) (lf 1564847)) (node (lf 8523571287) (lf 7010483402019495477262) (lf 8523571287) (lf 8523571287)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 963883575726948380) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564849) (lf 1117004865827766348) (lf 1564849) (lf 1564849)) (node (lf 843875) (lf 8117459183229922230286) (lf 843875) (lf 843875))) (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 7896125284738862252062) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1117019159478976608) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 8117423158830949711894) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256524826167014998022) (lf 1144009971790233646) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550840499) (lf 1116987273641672748) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 1130524464560963632) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056371) (lf 8117504229121800667168) (lf 2056371) (lf 2056371))) (node (node (lf 51129237020685) (lf 1144046255673950320) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 9150548929844295155764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 8117288045344570212364) (lf 1777753) (lf 1777753)) (lf 3162371))) (node (node (node (lf 303109) (lf 3359067) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 126450683035676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 945866985711370435) (lf 1135020364117262414) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407143297191) (lf 6493974571253223391252) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198697611) (lf 9060483100) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488437388) (lf 9371909846634584522782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 990868890479984652) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 7010510430214329516058) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 1135019265209892940) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 837765194645454894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080978823360118984) (lf 1130517868430622782) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2040055) (lf 6936768496512700645414) (lf 2040055) (lf 2040055))) (node (node (lf 4228128799) (lf 810742494416699420) (lf 4228128799) (lf 4228128799)) (node (lf 33539064438813) (lf 9372080995515052818484) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398278171) (lf 8560136003903971360780) (lf 51133398278171) (lf 51133398278171)) (lf 3293461))) (node (node (node (lf 1253511) (lf 3441003) (lf 1253511) (lf 1253511)) (node (lf 15637749925) (lf 1144052852273938460) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 117654187360342) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016073) (lf 6936768486617095995412) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956877) (lf 927828389891653639) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904783) (lf 9372062969021915398174) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629957) (lf 1130524462681915412) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454063665) (lf 8560145018799807512602) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576596) (lf 117656670388310) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577405079) (lf 8855401021365870575662) (lf 16577405079) (lf 16577405079)) (node (lf 14832787653) (lf 8117206980551277395980) (lf 14832787653) (lf 14832787653)) (node (lf 136904835801273) (lf 8117414170323392626744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 105014166282383) (lf 95663954444316) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 102261024571450) (lf 139100905971885) (lf 139100905971885)) (node (lf 16913244364) (lf 5903633721598635327502) (lf 16913244364) (lf 16913244364)) (lf 3309861))) (node (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 7527082316872943042590) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 9372062999808240975958) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 8560280123490093989908) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 1144001175831429150) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 9371783753541599313964) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858300615) (lf 1130517866417356832) (lf 114912858300615) (lf 114912858300615)) (node (lf 8892402629997261095088) (lf 7674674284960909033504) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888236557) (lf 136348368306266) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405189058262794264) (lf 837768493180338228) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 5973401623) (lf 6125012663782550487052) (lf 5973401623) (lf 5973401623)) (node (lf 16980484285) (lf 8117504250012521594950) (lf 16980484285) (lf 16980484285))) (node (node (lf 87046200935750735069642768) (lf 918836583665713180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17114325167) (lf 9298276008120105762874) (lf 17114325167) (lf 17114325167)) (node (lf 8523571231) (lf 6936714440123032567822) (lf 8523571231) (lf 8523571231)) (lf 3326257)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 1080977167783411740) (lf 12148121765) (lf 12148121765)) (node (lf 1548465) (lf 9372062994310682837068) (lf 1548465) (lf 1548465)) (node (lf 15839592644) (lf 6789077440436839301140) (lf 15839592644) (lf 15839592644))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 7896134291938117009438) (lf 130304007577765) (lf 130304007577765)) (node (lf 99739700883462732043010058) (lf 1135039055815114848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 6789122479731647971354) (lf 1941677) (lf 1941677))) (node (node (lf 10671562903) (lf 98964972765236) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 1144008871808598060) (lf 1466531) (lf 1466531)) (node (lf 62128917192777) (lf 1130522266074546232) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131061) (lf 6936768495413189017636) (lf 8121131061) (lf 8121131061))) (node (node (lf 85837127663781805736280076) (lf 774706000279355420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105016045559979) (lf 1080962874132348980) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769369) (lf 7674593209172499939340) (lf 66526963769369) (lf 66526963769369)) (lf 3178761))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 139646433181724) (lf 3825541159) (lf 3825541159)) (node (lf 13758931139) (lf 1117005965339394126) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 7674566191972782178324) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 136348502523932) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349391) (lf 1116979577060278302) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 1130506870092955662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 8117360110635189665818) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825475609) (lf 1144026464598868044) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 9297996778346138517550) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823360086160) (lf 1130522267685158992) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577781975) (lf 8117423167627042734118) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636696870927) (lf 963864884028997660) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810925) (lf 8486421110491804434490) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 8117504218126684389388) (lf 1810525) (lf 1810525)) (lf 3227927))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 8560118009301034123428) (lf 774706003769131038) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127007486173379) (lf 1135024762163773526) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 7674674278363839266836) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 86870479028254) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 9150368781461153497132) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1130517865746268182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 8117540254620284813338) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738724379) (lf 117654187327495) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577257623) (lf 1080959575597465646) (lf 16577257623) (lf 16577257623)) (node (lf 14832836757) (lf 6493920523659648335884) (lf 14832836757) (lf 14832836757)) (node (lf 1007707) (lf 7674728343549600366652) (lf 1007707) (lf 1007707))) (node (node (lf 105014031999119) (lf 1135002771930857500) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 1144016568389943354) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510305311) (lf 6051225688587089690638) (lf 6510305311) (lf 6510305311)) (lf 3309863))) (node (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 9150395795362336374814) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 136347495694426) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 7010456384819777716246) (lf 2056363) (lf 2056363))) (node (node (lf 12013723795) (lf 94566926204972) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 9371864818334892130348) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 1130506871569350692) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 7231970441589584003104) (lf 958515) (lf 958515))) (node (node (lf 33537051025429) (lf 139646903238746) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515673) (lf 9371783757939645825076) (lf 1515673) (lf 1515673)) (node (lf 119311441748119) (lf 7010456379322219577356) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 88521290481808) (lf 1035930175722176540) (lf 88521290481808) (lf 88521290481808)) (node (lf 17114325179) (lf 927853679464792140) (lf 17114325179) (lf 17114325179)) (node (lf 8523472927) (lf 8117315068041846112270) (lf 8523472927) (lf 8523472927)) (lf 3227961)))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 10847144904496058220550) (lf 117653784674332) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1515681) (lf 8486466157483194499150) (lf 1515681) (lf 1515681)) (node (lf 15839297700) (lf 6789095454835348815892) (lf 15839297700) (lf 15839297700))) (node (node (lf 43433863667727) (lf 98964972404764) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 8855364983772758523934) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198019) (lf 1144052852273938528) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 7305631313796454940698) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 927843786745823290) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1130511271226540092) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 8117396144929766834212) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022454287) (lf 86867458637852) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 1035926877187604532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885015) (lf 7969786150348663422988) (lf 16711885015) (lf 16711885015)) (lf 3293449))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 138546787385372) (lf 7046832169) (lf 7046832169)) (node (lf 13758963909) (lf 9150621001731984375886) (lf 13758963909) (lf 13758963909)) (node (lf 15638257865) (lf 6493992585651732906004) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731791) (lf 139647037456412) (lf 2214731791) (lf 2214731791)) (node (lf 61027123601455) (lf 1080950779504492574) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724082829) (lf 1130488178797658132) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 7010609509406131847194) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 113258623926350) (lf 10805780631) (lf 10805780631)) (node (lf 828761849185206420) (lf 927837186790375470) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761491) (lf 5460875833932270125068) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164312) (lf 8117414165925346115632) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080563215) (lf 1080958476085461020) (lf 2080563215) (lf 2080563215)) (node (lf 12685107373) (lf 8486430117691059191866) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605901) (lf 5682263785514463297550) (lf 68725718605901) (lf 68725718605901)) (lf 3490077))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 3959808043) (lf 6862972508620426952734) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 1117010363385905238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 7674692292762348781588) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 86870479077406) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 8855247897879028072492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1130507970409906202) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194289) (lf 8117306070738196004896) (lf 16175194289) (lf 16175194289))) (node (node (lf 102815008776331) (lf 1144031961552699399) (lf 102815008776331) (lf 102815008776331)) (node (lf 1107986675349635222) (lf 1035923578652721198) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 120960776290452) (lf 7674512144379207122956) (lf 120960776290452) (lf 120960776290452)) (node (lf 2056379) (lf 8117504244514963456060) (lf 2056379) (lf 2056379))) (node (node (lf 855771900802187406) (lf 963869282075574300) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564859) (lf 1135009369001033786) (lf 1564859) (lf 1564859)) (node (lf 8523620431) (lf 7010456380421731205134) (lf 8523620431) (lf 8523620431)) (lf 3457325))) (node (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350157) (lf 7600896314765679738910) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 1144040757645852762) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 6936696430122569564182) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 1144008872278605868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 963864884297777196) (lf 11879686289) (lf 11879686289)) (node (lf 936862535504150670) (lf 1130506871703568422) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 811091) (lf 8560136014899087638560) (lf 811091) (lf 811091))) (node (node (lf 51131384569883) (lf 136348368306272) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622761) (lf 927840485325258804) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 8559982881516640485388) (lf 118211661586583) (lf 118211661586583)) (lf 1148555360443678910)) (node (node (lf 11476967587) (lf 1144016568389681180) (lf 11476967587) (lf 11476967587)) (node (lf 12819226783) (lf 963882476886474828) (lf 12819226783) (lf 12819226783)) (node (lf 6510288977) (lf 7674674275065304383502) (lf 6510288977) (lf 6510288977)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p29154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe63638ff89fb71d7c7ed4fbf806a3efa7e1c0351f8508be023822e88c3012423044658092119222fc04908bd1176024845c88c70124231477f8eba1dfa7b9c75d1ee50e963af83a4813700cc04d409980660262086c035021902de02180b68177010c05d4125808a049205cc043017102ce02180b2816b010c05a409d8066027210cc03704310e763af839c873f1d7c1cf43a18ebe0e821d1c75f07453e2e3a98f8a8ee71d6c3b9509f8086429a3c7c753213d00363c7800ca16b02cc03e90b380fe19ea858c461085a1c4a857c27304e21c4c856c5450a8e00a2855c6a90c49429e06a84f1214d42a6215845ea14f01fc05a50a584da0fcc16d50a3862a0fd481250a1a142178c2ea8ab8a14331e42f78ac2a13f1d5c3aa8c8aa133426484ec0490b09426e84d85df0bb6309284dcc390be2318284cc72d0b0a161c216845ea12f14fc2b050959b66399c0c08f04a12711fc242842ea12305b40c08d7ca11f1ae424c8502a11b41bc01180f5045e0d8a842cd871c6a063c7824897802e00640b1437d8e5e0df408b835c900f201c40688968f2b1d4c3ca487f8e5e421241ec60d107a21fa445c7531115422e1f5891a8ecb1d4c3b247df90be1f7a7f2ce951c5e05d46c047678ea61d9a7c0c25f1f01222e3b28fe51115208e42f8822a1131ff46c281751d311ff60b681811ae91e563ca87fc912f225c80f508786f20f7c1ad508586f20fa41ad50838d6a18ca840c31506b541fe2cf8582904f0f5c69747c98d52188a28ec51d03e2209c42a87c68f3721b43cd804a83df20a40f7880b0f9141f62bd81e08f6721e43d9482b829220aa433c88110ce1c12835d06b0f6d1eb643d87aca0f72b8c1d68aeea0f3039c08850758eba41d4613d0790ba2174c2ea8c26a0f341e461d85e518c541e62f385eb183941d63ae907518f641de61485f1189d41d63ae8c1b20e731642ec8c309837176c2ef8c1a8fd31fdc3f45071993e31e42f38c60a0df0114023836290d321d44348704a0db1f0c3d3c8790f4d41ae43687c48f4b21ec3d2482d829620ae06e80688f3b012c3ce882c8b3711dc09c860b0b36147c412c82b10da2092834c0d500d1059e2cf858682cb059c00e8164a0cf0c141818068a0cb09741d88390a0c70bd435d82daa0c310b4214855ca0bf0c7418d90129f6b1d640ab85c11f6941764068806a0b70bcc16c484990be2122445c88b0ffa1dde3aa87770dfa0e3282ccfa110f9415e36982e105b14156334866708063dca41ec8811079414e136900c88931124311505186363e442ae4f8784da1d7c1f083c11f0d3e962e38689010e3e927f5c3151fd5413e2918500a09b126426a504b8f8e41263ce804a8fef21b43fb5047849e194a3fdc83b0ff5411608b806890a3214433247918f2221fa821c50d0da91e563ca887d0ec94106136867aa07f404c33d503d8162140a81dc44309a940e61338fe8a06f1c442af482f911a20ba81ac06100ca07da7cec45b1ee920fe3af8f9c8f271e4c41f4f7f8ebe3dfa805c3f520153fa63af83151fd140ce1f18f7b8ebe3dea818c5410a8600a2817c75f07fa1dfa816c12303b940ae33990298ebe0fdc7b950278ebe0fdc3bf50258e76048c1b1422184420b7a2c5c1230b0b162c3848584a047128424f8028a0431d543b18ff3203f1d5439186a90eed189e3078626a03b1afc22d87370c69406e24c8fcaa033092412186189fff09241218ffe90971e544258664a02f1dac332887d111a212a41bc793106d20c64408830a02b099c7c9c75f062a3e4a809c49d093600a2808c02502c5403e4238890a01b0f7c805c75f062a0e9240fc85f103d4026369900790fe220442c50059eee215a7e5c69d1f95400e35190018eaa1dda7ffc66b0c313ff634a867a9ff71a4c30c4ff9816209b41fc82da9fef09b416d4ff58e76048c1ae4ff39fca222a7f8c35d1fdf1c442c6484790ea211a426c84d0cc93fb6332883510be21427f5c6730cde3e4a7f4c3f507393f9e4178fe5911a21f23f2c85f0fc93f8e05d80b9003a01740924fe18e5e0de43a8436f86de012c3fc879d90aa1e727efc3190e2603e41ae4fdd8852117a079c0f301e21c4a7edc30f07393f6639d81249faf0c341ae4fd5806a0c3418c810c9eeb1ce47ba4fd3806a05140344fd18c5e19ea7e7c0490856126422e4fcd848a090c1534203840609d27e5c75f04ce19ea7e4c14d091a3f127e3c6bf093219ea7e2c047048e01a27e1c0ef02193f0611e836a9f7f03bc0a2810c9f7b1b9c29c4fbb809212040344fb98eba1cc43894fb7853a025e01980968f9b21ec3e64fb587261c0c2da4fb387060e140344fb1891601a27d7c3e31f453eb636385069f4322343fe4c7d9f4231f2111c31706ea088c1ad4fab844a0bdc16e4fa983e6045c0f0453583a20d8a297c52f00c214d27d3c12303c53e962858491096d3e8e3af8267077e0e827d0c5d519413e0e3448f829f3f0c3c1a04f9d874219b43b94f9b8e761c4a7ccc38106793e5e0ac83949f2b0c543894f9387be0e727c8c43900513e3e10b8f8d8886187a7c5c7190d0e0edc3b24f898ebe3e1e18a839c9f0b223c3ffc8810ffd3e0e04382869f030c2c1c64f7f862a09b41ce4f7d890e194a205c2a708160cea7bdc315073d3de6332888f109b22044264f77911a222a7bac6c1045a18d27b9c7350efd) (ReplayFast.packedGroup 6 0x2c8a4d6c67f15a647141d385c9138e3e2c80a89aca38b1da43b285c90e32271a569c67f15a647143b44ad3874e47441dd830f07020cec2ea821715a547462ea89cca39f15743848750a39b1cbc1b98fd6a3971c641d68764a393175459651c78bb645c28e2c5c9238716ec4e6511b8886158a646c697223531f663e8c8ca383100c09240f98a5e14e406a850681ef03e407b8712a37f01cc0678097013245f405991bd89321b1c40851bb827a3f647ea8712a3731b0416c44df8cce19c426c44d789be19ac26b41ef819607bc28d51b7863609c41d147b188d2109408287b1086546d634b86188dc700ac06387968db7122c29c86e30db619ea282c0e902da041227fc4ff0a0946ce35e877ea363194c8d7c0630b5546b60708538a35701742d551a9899614e28d3c0db0a6d469608780090439468e333867109b5204634e91288f6320443d851a1829616aa8cfc06700be14da8cec74f0ca5402633f9008a3370c348ba4fef8e76048c7f79024a3331ce4360822d0c65465e34d8772897f12fc266867a86c308ec017803d025a41221acc3610e160d628cac0fb00ea0e640b4519381f61c4a8c8c0e70209463e1868712a31b0cd4086518b89ea118a8c4c34f068e1c4a8c3c3530e2546165b385eb16a9460e03a8098a303117c39b85868f9702040b1421f843e1f443e5517f863200a28bec073019e02d23bbcf771f421dda8bdd00122f33e141c6517780ee036c04c5009a0121d8a8a8d02322a145d6397835a902f16fc2e18a068017412402587b9102e044c005844a99ab00fc01e8cd4a2e7202c3a051718baa2d2a8b7cf5d0c063bea8b6d0310ac145ae2ff8d24a2d31ce431a51679dd63d243058f46a2cb43143b35163a15a161a8b0c7110b0d21ee23d887aa2bf07e4104515d8d0e1da28adc75f062a3e6a8acc267074106660438198a2af035c04e515581a202e28a9c6bf045618d23d6c7ad0f69454635f867aa29f01d40b1514d80f6058a0d8c1b11bcd452e18a835ca2930f048a251478e2a1d9a8a2c31507be0e7a25cc4930971450e3588b60a28308b41b1513f81ea0492439c873045e007c0b1513d8d7e1cdc22d8630a2770dc489b5139875a217289bc30d067944d61df90eca2671c7c4345131862e08ba435c3d504be21aa897c659072544b61868373067544ae13182daa253098c33d5127842e0d02892c3990e25448e811867aa24342bc1d150df8d7e437a88cc7190d0e446287ac6c521e9447e3438762a22b0f8488a50cf8e32433a205c21708160e7288ec68707760a0288dc2170c3144661db876a91031acc440511784e60e8288ac26d21b9444e1dc91118e321d9a162c09f0d660b1240cc81910f9412e82581eca21f1c54854510d8cf20aaa5d4d10d17520eac5f5510d87720ecc5b9510b80be018c0fb51098c6e1862883d10707720ed458c510797520eec56f51058a7e157a881c4370ab9440622b8028a1ff017429c50fd82a60e3a87dc30f067943e6399877ea187430c3bf50f7853e19ea87ac3ef0efd43ce10b90f18d2e187a877c30b072543b6133839ca1d70c3c38950e984ba0e4a873c07d0175439613390dca1c709c41399030a1c301dc04b50df88b613f286ec3bd1fb5436e31e908ca1b33fcc3b250d78402086286ac42908b9434e35e873108fe123431850d18a7e1572867c3b90ed543362198811009521be40a886ea19718dc39f443f8d2a10fc30b50c98d26185a863c07b016543163c88870a18719cc1d050c18fda1e7a0a2c145021942fe185838ea17b01ec05d50bb8886158485cc0f3021942de3cf90b58fda0bba855c7b30f2d40ee34a903a85f30be417b8068a1531714848c6850ec5423634a84430c2d421e82c8390a0f3035405c506581be07da828c637088a188a7f1c2ff05fa01a27dac79f0fda0bc27d4c5910e7d3e5e12f83949f03094c329488d81a602e2440c25b109d13fe33884fe90f710a42304879863a414243ac043216921ce18c908c90db124c7da459b8196166a224c727089121ae3ac8f9690cb183c855485f830a42423fec1830ff921763ac8f8090ab00f483c47c98c1e1f22415c2511055214e18a908690a31d648324843808a3f8a110c26b044121061f48fa887231d641c84103805a040a311c60f0c4508260178208886700c4219408d80560232044c02b0111022e015808a822700f40894111807a044208ac03d0229043e01e810e814300ec05040a38076028a10fc03f043d087601f821c886b00c421a420b805e082a082c02d0209112e020844a8c4b183c31247db91021f6a40ec881103920664468818902b223442147d590aa1f523f5c8550fd5203642a88148fa721b43e947b790da1eda3f1c80d0fc51f0640687c09043210441047bf90821efa427c85f10a120ee42f885c901721d443947f190ea1fc224bc80b092d204640588109053202c41448179016205a3f6c83b0fd91f5e41d87d68f9f20ec3e7480f90f6203a006c87900191f4643c87d08e0b21ac382481990ca1c12332c8530cc91e864278664892f206424b404b8f42012a3cfc79f00951e663cc804a8f2f1e5c025438d8eb20e321cac75907290e3e3ac838e87271d641c947638ea61d8a3b5c7530ed51da63a987689f570f9c7d545b58eae16d2853c0492151423e291908ea0c7098c8314fd9808a3f627eec0491fb9)) (q (ReplayFast.packedGroup 6 0x4712000c03d000144863af912090f31c4443c4f798eaa3de2001c46d0005493e11d9250884b11a421250af8ebe42ba858c04921614886095924ea43f488490f51bb81da46ea8d8c48d2361002e097800aa3570dc48d5525b818a496a8cec2552339205e2dd8816a55f0f14957529d829649d28cdc49d253900460848010a2bf08cc8af515386e6466a224c6ab0891219639c915290ab1c8c4324853825221523e4c7230f911f9e39788528f4f030417787a70fcd49960399264a477033c91d52e7880647e28d9c73123654b9634c91e0a1ab11ec86a4fdd88f63f72971c6c701620b7a7bcc60f1ef2407a970c3f71f114b0e18992c2a5bf41744448766a5bb3e841c646558caa19648bd51e9861a0dc48f452db8496086296cc477019a1e5a948c0db0139044e2a98712801715c40758112800701042b880018016000c0009290a5af1ae437792d58cd6140a969c6910ddd4b4606c92a2a59f034c86352cd8ce619e428352cb81b6132c8c147c78fd61f1a7d8c0d5016d094e1298fb0a593020c040867aa58f038412986eb060d4b1606f8538a5870c4401452c181aa14c295fc52f0b9a1e3295ec6b909324aee347867aa5731a1424985bf096543ae3af90eaa56f034c43a52b5892212ca8f3d0070da946ae18691e685bb01848d542d785ba19cc16b4b438d861b1435e8b42a567183c350884aa5631a4c3b952af9fb619b43b9521d84c60bcc90e82aa9f330c3c1de8f98a55b10441ae52ab876227d2950c31507be4a82954c3711fad4a9e1d5838ea54b035c951c075012d4a861bc835ca53f19fc8e5529d81264a6e1348084a137426c64f52998d6a18c2082c0e7020946460949190a52f1a2c30c529588ba49c4230519381fa464a7c6c6951f194a4e147867aa5231ee4089528f83f208728b6c47f00d10abe364852e854b0a9433682ae8023007400c8011004645b2946c14b24c14056011822f06324052945d06b03e14a262408460a50f486c10c528589a20262941c0d70131022e037808aa5031ccc92e527f84aa01a2104c7fb0f7504160948105041149f60e2913ea4f703dc092527986a20d543894a0380e649e20f7c471095a060450281ef0bca280a93cc0cf013149de0e8926891df093c7dd48ed91de23b40345275891216aa939c011003201a2866c00f002e01a2212c041084a43327dec48b1f7948de0d49236a4e31afc319450582621412937c0fd02d149b603b80790cf5485e1219216a4d7072c8df5269828244fa933c99d133e17ac4d55265819e025a931c53f0b19498601980d700d1497e145881389e213dc33d444b891214e2219c469084a112c219880f10254976361877e879f0f3c8cb44fb89f213ec33d525b84fa023292cc06300ca18b43295257846e0daa92ac03f24a71e7c928c7fb06d5493e11d836aa49b08bc00f80b2a49709541268618901b14fc2cf8560820b1eb40824003901a4124001844a8f3703243cd52498d1e13727d8c0e11f61491e018847320911ff63fe8d5102e2356a081c3270266040a922c1290413039c087400980120822921c0cf00e602ca920c03700660ab291fc7f71f8148f600b804d013148ee03980b6a473213c4018392a43304f490c47a78f4e028291bc12b02213ed60648fb49143029c281489f913e228403452358906036c2638538a467223c3ff838ea4630f5c403885ca45f013c7e151a983960d728c3c0db23511e6e3cd9186a1834304175522d8be22a6a915c5f7183941de3ba8c2720ed48a6122822ea44f122c375922581c214da911c6a30e3a4002910c5e70baa2f1a90fcbc50bb62f3a3cec79d0b314876333866d05b5486e34b8616a43303b40865033877a40ca2c0c57f0b021c4a8c3c7c503e13f667ec9186a42f07f410c521581b2025a797c2c31e5d484e18a873906b9484618d82710739483e30f824f0c2d2cee289850f1675483634e82aca417051c7e152098dda108a903c0450086078a8adc53f22b5481639b9026a3ff1584268855ea04f14fc38944498c1e11224e5c9cd204e47fc8e889d90d8627242f2853f13953f9e7f385b4a05f1b0c8175027a3fe1c2481351ff939a456c8ff89caa4071c842dd859124031d8c862d0c50e7d47fe2e889cea3fb188c39f84450b1e160a4ebc78113ad409e8e8902713b147ee222850909f947e63618f72a3ef205443e51f5910a20ec36851d1a3a2273a8f9c72f1f2947c628486370da147be1e08f929f2b1d7c7ca51ed9122202c39f51eb84ce0efc7c951e9842e479e1e4833aa3cb0c348f1c73b06b947862e68772a3bf21bc31151dda00219741c651db9016216a382c84f0e09476631e8750a3af10c425951d58eba1cd48c751d38d461a0428986d0a38b09741c651c38c6e423280ac7390e253e3e39a835a854f0a9c15682ff01312c8e34e8f8e95ab10dc217440b95aa102c59183b3165d2c8e205867f202a1da256ac67f15aa0e9c3b487650b861c641de8b2295ab102c56a90158b862d5256ac40b0cfe1da41dd8ad4964f1c2c1d14ad5a02a2b524d6c2170d2e0a9a205c67f135a470c2e489c70ed21d8c1d383bb0e2a2c9c56b8b35061e099c34b840aa2e745cc4484b278e2a1c6459351c3935a19fc8e187630e2a2752569c55b0685218e3f18862935b26b433f85d5139a2cb44e3c5c907661da24d6c67f15a626b43b187190baa) (ReplayFast.packedGroup 6 0x98c987545581620fb417994538d8e44aaa28c2630d760bd416c544f888a1f22a26c5870e6e3f72a25cfdd0ac1512631c8448a88f1bfc2da544582ae4c962e093248cbf055c32f544388b6163214bc6b90d1e148c20b86ee85130a2414b867a88a7114c318531ba15a404c98d8028a88319dc16d542780ba509aa1fc6390f9150f61da943b84b60b8c99a54398caa4362894c6c7225150de0ab8ab0a86b0ebc99a543382ae2e52a18c38d20b21daaa17c67f0ec550b602e8306a85711542175429808a010c0ec5427823207cc9e4542584be5022a11c75904ba4cc62489330a84318e431153538c3e4d4c97f541fa59205a299dc3af04ba1a0c99d4f859f0a488a9c4c73927114a0e03a9282a83b0f6c800541b87560ebc56e517b87ae1ac412f917aa467054c1ec9233200150661f48ff495eb1a0c3408af4a82f02c43639415a07a19e416d541386162e9aa08c30d06e20d6aa07c26f05bd50369b29341a6821d02a05c1ad1c015026359849110954dce24a93728f471e8c1c9540785f60b5aa02c0b103c1500e1038282a80319cc15553ff8d16185a9fec22906b54c6e98d8ad4a7f70bcc15453f988460c043c653f78d220aaa9aac60f26a94fd635486269f5721047d58068a7e7179c5544f8987ee0ef47c45087a10e1d9a9f8c30b2613097c1c9485d875a217240cc30b1032472a8dcc26305e646e2243c219090e4c229f7c3d525d14fb61228306a7d74fac5bd517f862e45fa9f5cba10a1a2e029f4c7330e254f9e3b88db8a14f163423f90a6a7cb3ddc3ec53e3a71a36aa9f0c6b71ee54bd609e92f4a7bf1aa47bc53dd81364bec139900aa7b70ffc7d353d981620b5a9ebc5f5189d4f5613392bca7a71ae429186eea7a302c484753cf8d6240029e6cf772445420e39c9082a71f148c9c793b6a45b090c117522ba45617d4916522ba4562aa29e1d3c327974f2c2fb85ef18514f2e63d85ed18754f260f081dd278f01ec05b53c5808e1d7c34786bb20a609b4114815d207d217696f885c9103125444053c3958a2ac42f58a9aa7831aec82052ef8d764bba9dfc60f092a4d529dec75d0d8a41029ddc39b0cf54bf629192fca77318ec37753b78d1e148c26d53b58a464ece24c84d8a763100c7b94f458c123d129d7c50f0d4a4ca29d6c9b525ce265a9d5d0ab02214ea69649346a74f06346b653a58d7a18c2894c69b22514e8e3998404a7431a4c30f539f807200dc30f539d8e66160a9cdc0d110e9475e31b91d6880b1b14202877ea733100c9cbc12303c13bde6c28ef9095a3bda9cac60f0d56125442753938242151c07f53918c764662899c60f226542be39d90aea71f4994280538da4da026a99dd33b07254e2e5ae822d18fd4e2635f8630a70f18dc9c147a38cc221a2006c00d0f454e160ac8153146d4e0e39783730ea14e0634a84d8a6ff05d46c7537d8e161d429bdc63726f31a5430c537788022d5a9bac491109d4dce359884ea6e3011c0248634a6df19e4154536d843a1f543dc532b8d424caa9b5c067045d4da624984b6a6cf07f411753658d4218e438f86248c371a5c30d5361a6c216d23a0c6390e3e1d029b1c6950c354d860a884d3862a134a9afc3f71f114d7613392e0a5e70c5c979535ba566215a9acc3ff228141160ef81dd014a41129abc60f0d56213a9aac6ab109510e6013843925fd4d4e90b831720494d462da866307214d163529344a69f4acc3ec534d80ea05a29a5c22d06b54d2643186d4a68f464c0b4531f9e7e4c7c6d653458a1a1b4232fc5b50cbe21a29a1c15715754d0610d836506b5100636284011ee54cfe0a981591469129e25386d4a67b008499e4dfb835a37ea26dc49909b54cf6012816aa6771c0442753398cd61bba99bd26503bd4cd6043868905094cce7318dad03023bf273dce95036a39ea998c689109d4cbe0c6818f1df94cb6133830f07860e8a821c6a520854cae31c86d2a05709b41d050298d8640a2269c3f720560e92260c4c109a619ea994c83b0da94c9e75e8ef302de3692992c4930b694c8e9368098854f0a9c03a82aca0730f1c81c5321a4ca136298fc0d90139425698f9321030a425297cc6a70da53e4634a86171f2218621f9c3f31efd475e8eb8616a023008480843f987f24be284ad32102f23a52842d095210a06140c48d5ca64338740b98e2ea63f3bac729816d1d6d4c7672d8ebd02ea369298dc04908b200a298cc247045d4c5e36290289fdb3fb42da531581b64a8a8efd1df0e81205640a8856a627050409251b9845a46e28a0c73922814c461558a0305ad4c3e1558a0322554c36022804303c14c2e18d92eb07494c263298618a60b483c3298616890f4bfc033848726094c1e80c822ea60b086430c4f899f1219cc7b9486f8e3e1a8431c862510de1d02981c68305094c0630c8f7d0c3d3e461098f90a5ff187c9078218a07b1b1c81e52fd89321a3c847926509b519962498665109e417441a886ca5f701d404d52f984da3f6a97bc0a709fd4bd60768124a5e709ac1148204a36f4bac8db5173a2e6488a91cc7592471415e3609199045a18dc82b52dd90fa197496e52f184ce3e22977c2630d2219ea976c48108b94bae00f802302c50e563aa86b104be0f5c4278803106a0e5438185b48fc71f8c44450d9a1b24002974d1cb20b244e287ec30b075643f28e2c30b0752))) (q (q (ReplayFast.packedGroup 6 0xc2c5d18c950d0647a458954d18dfa32744438ebb192a1bdca38949d8f02326aa38c67f0ec91bf637e8ebb192a225480151dd86164772981c7690b962c8c60750e982ae43a275dc895100a16c45ee87850f12327464d8ebb16c60f5c9e786fd2942519275dcebb16261e1464e88950b622f748dc8c8f203e0f64560945525db30dc82dc5eb18ed3aee3c48c9b110e16c45ee8687076218d63b48a3d0b8631da215c6350c6610ac9764ea98876086497f861d0cd61a2c3298481085d20ae131905a8b6320ac2d8914491030c6c13883a48b630f7c1de8ba30782326c8f58b131f1621f47bb882b110216c4385871b074a09b45b193cf0e6a32722d8c3bd17460f0464d91eb16263e2c43e8f77110a1f7c51e83a710562204a4e8b63082e105420c9303192a1e1464e86b120021be418a835b06ba16c490b92191d763aa41948e22a607096c171930328e23ad22d8d1eb1626096c34387530d62213c2d88c76a93b20ac829547182de3b929b0c31506e20ef419d482b905631da817d4c70e665272415d361193a05448f58b130ebe1e0464d9471181e28f42e194d107320ef45d19119110a21f4417882b0e12534a415c7811936170c8f58b130d0e0f943ab94c7158220ac81785b5092a30daa69c7350e2553461f28f89242247aca67c6952997110c97f5471a6c232743c08c9b07ca16fc252888123d62c4c51e92fb0b9e51c29b0c5e722b6317a851c43b0ac53e1e1e092e4910322045d183d3061e31dc86e898112fe3e2485790a3193922064408ac11f0e32742f78c769f0f22041e987351582531c63b488198ee28f48f58b131f0e326c34387530b864464442887d105e220464e92e7105630dc24a9360910322049fac5eb186d22068f58b132232221442488812147179c62f488182461cec851853f0b1a086ca21844527ea323a415c53d18be1bfc9d1882b16c6220461b4f8787a626044bf83c10f02484464e8f8716c60f6c56091ef228a057c336815d0052533c5d191eb2995533e18a8781193a53365f294c2a9970c7c21d92fea993172c34290cea0b71b1482d54c78bda497461b54c58b8628f2a61cc5f0bce31daa60c3e705b20be408d837706b14b760908362865f081c080832e8cab1954a1c92dd0ec952fe0ee807b03c152f601b8035067d52ee29288a0a0e7309c83954b9861a2f927b3c6031ecd52de82c9464a8ff0fac954515f893251fa10fc1f9043e457aa5ac78515953ea63908fa8a84b1d64a1254b380be02caa58c1ff04e947f638f91fca95f0ef41d154ad84b2402aa55c5e1186152a609f8586a1b30f641d890d8a83b1ac4a0e54a7821e494692887ba8a3b04e4065851ca94b115427e54a387aa0e42a50c3b31479219622d944321be21940909022a93f19e427c82dea6e7097c9b9549d8bae17a462f549b87d64972880c6bf0456140c27e80ad220152660919442a82b0fa495453f787d646ca9e0c4550b194ad64248622a4ff0f9486e86730efd475e1de839ea3471a3c9e0510f843650427d2c6bb05f61bba5f4c71f0cfe18e49004be78cfe4d948fb876297cb0dc4a0c4be38d4a1a9c5a44bd988fe11825e8c3eb2501162e2c58bd097931cb43a84bbfa06a4b12542c30127ed162e5ec858b0bae2a120b5c0f500f605aa5dbc48b24fd2cc639787508b172f645988be90b16176c5e44b3197b2162c5e492e70bb22efa3e9c11706ee0d722c5c58b17d21f4c4fbc6b72761162e2c585eb17a120ae1f892808b172efc9738be917a217545ec40dd82461cec36380b107fe4f6c0f080dd13ee08a41128ae722c6162c2c38081089e1c4416d882b06b92b9e0a5806908fe122427f49f787fe3fbc81292e308aa09bc8bf40dd81621b1c06f80dd28291f4e2018be30f022f645988bb717ce1714399925d177e1244340850f0efe199c3e989f715ce21643c18be5221e221440f91d695cf171440e8791256a3e94889843115cd2cc6598867f0f022f9a598cbd90f022cc45f34b71a346155426f4b318e6649745df850f0f062f943e987151662221441d91c30da12cc63b185bb17a1059e29f816695cf2b9c8798b708fa71a7c3e98b310d624ec45f451a5803e008c0b447d397b24e8c5f485d517a11ede3db87d323490a6614c92d0a92f0a4c90b5495878e465aa49cd83031e38c2a48c4990a461352a47c09b25f609cc1d1548d803a0174086548b8c7251ba0cbc5c702ae521c30181968973170425c54898926213a9dfc757277d4f063af93c0a65f060499744398d2a10e2985c27126154ee634593b8a3730f9c8dc53f58e464fd29dac68f27694676246919c83df180c0f75255805e4952a43c4930b7212daa42c63b2119520e9e480d303c152061d583af15c54e9639893a4906720cc41c886920ba19841c9547f8a4613f2a3ec3a9164151ee34c9474a8f31a4c9cf547781623eb2a3ac3cb0ee551ce28592b4a8e3021c6d9546f8d4a143c368546d8d421b42a35c3f1236551a621894678c6e43228b2d1650e85519612f838ca0871a0482154438e6e510a071c0a701c5518e35c8500a8c3143c36a545f8a261a0436a545d8d461b429dcc6b52771448e35c9122a54f055c95353758d0a4dd2a2dc67109b9475e28991d70da12b4e10b8ad321e516ce37f85b30eb20974341884ea8b3054c55a4b798a262de2894c75b2251515e2428562a61f) (ReplayFast.packedGroup 6 0x2032a1cc92127db058c829524187b20c2c1d69438927b098c34d9240883710040218049127a106c4a68fad29e625ec1ff88ed0bae262220dc401127a011c021804527da106c47654f3808e010c33c867105bd24f60238043008a53cc49e94f508370ffc16b835908360782a7ad4f511a617c446854f58bea17dc49c493d8092011c022873b0b1a1c441b183ff29ea17bc2fb893ca9eb23442f588d6a9e701240238043008a1b1c96682df07fe53cc39d9262a9e753c42fa85ef12a153c646985e711ad4fb62f6897aa6d7034c9f650d981aa43627e8c0b70042007c03e807f1fa24dac22f50d988fa13d4299506b8d0e43620f6d06b03d953be2a68712a9db17544f954eb8b7627ca9b6c78513f13db627584e91ed94ab620f92ac904b050c0fb4799a6da043a2ccc1dd07fe02da045c7990f4a05bc045451b88ee146c41285988ae315c43ce54e98b762782a73c2551fa51e9e09f81f680db01b43d354e586ea4ab2a71c4e10bbe4f0aa70c3b10ed5537e2de94d2a0ef41dc61485c3187141de2e485bd185d306e60d9076a4fb04fc93e54dd829607daa6dc0d703ed53663b885ce9823051c93a48178e7a1e323fcc8170ff216f42e08c108ff3205c51f85b914151f563ea87f8a9af132c94854d5946a17145024c098b8e172460454d3989e287c2e48c56a9a32c040438bfea99b03440fb54c786e2486291fc1f1247e1f12044c06f018a0222a62c043008e0b7aa61c59f0ea14e16369900728e14d0e9c293431355528ea3e8baf16ee0ecc4f6547da8fa0ee41d58bf2a8fb293c1d689fea0f741ec5f9947d175d52868668096a0f741ec1db83b116ed5276124822ea14b0bec8525465847a032417853f58d0a17143b4536988120d72914d22906b54d262bd84fc9e4b0c9c1948f248c87122429b44538c86114a981c63915914bb65228a4d0c722922852c6bb21494b7e29f8588a0d3122483452d59dbe3bac13e8d8ea54f009c115845ea3af199c96a463d8d2e18f430c4f9ba2fe3e6a8bcc6850e2a18e48fa909097d31c545f4512f8e7644ba8b6c6c30932141a897c53f2001413e35c80490086126482750ef8d7a1cc49b8505b88fe122427e4981a07a2604a3b4db1877251c2477c03711dd365e6cb8db10692368a807d00f0bb640be2f38c74a01f31742ea8c52a0030114024858c9f6b1cec18b87129e0317fc7804fab81320274348926c9ef301248b64ebb893210dca154ca5994a2adc2f18c88994b17542eb8ace993b0c3c8eb4c9b87ca4a02647c23d1f6932063618c6787d63dca622cc81191e0e242e98c4519364a042e88c6699370fac6474c9586164a9a647c3890baa329263bc3bd227645147c980ef0f95317e1d8825d07ae30de35886f0981f1aa412e86891ef12f9689790ce97bb16fc84847d387d21f4a5d1c1811b4d2c4e05990c7222d2b0634086a705c64d2499a4a3da03e403c42a498188fa1182445c30b0e3250c231ac2e105ad0e261c48c768b6308ac8b443898b620e2464a45b18c6a1e2464d43898c6a326c2d883cd162628f41e5898118be222c64e86a30d060e246078415081217bc560812306b21bf690b8f8c8b6318d464d888b193a4b943c48c0f192a1a8c3408a3d0713124c4458c9d0b622f743ac8389106e055ca2285c10dfa1bfc589825d075e19925b1c4a1015a141a4c0c88b0bce32724bfc3ab02ae43ba445d49d0c6b53142d88bdd0c6a47a45d183ad0e320c2c4458ac1147a055c96f8389106e16c45ee83930cb2198c12f86fd0b6a2d8c64e853d2746317a445c5b117ba18d48f48ba3075a0c2c0ac888b10fa3e842f7838f193a0f4c817488b8b622f7431a91e917460eb48884635962618d451e47958f2a0e4a31ac88b192a18d434385b117ba0ec412e8389106e055c2e1873507d6531c56092e7186e125435285b50dfe1c0c91c488b8f0a18d237ec389106e16c45ee85b50bd61bfc2f78c37072a2b04a2a8b628977097ca5144b58976195c25a46af8d0a16fc9b44635993a18d43428c0f0d0e2c4c5918ba30d5e2d8c63b85ef0bd62b04a2a8c368d5f16c45ee83ad061618d43428c0f17ca325464e917b0e46521464746358b622f74a508be5192a32742d88bdd0d5e0f5c5b19391191e18d42d88bdd07ae2d8c35d82fb07b22b041e988850dfa096416d80b125d91bf6354860f0b622f741eb8b630d760f645608759130225fc427905b091e30dc81e80b10a4e14a47d546af993a1bf43578c370d52323c3588b631f3a530a37ecc9d0b622f74378825f04ba2d8c58986fd10fa3ddc80f91b9191d1bf62d88bdd04ba2c4c8e586fd17451bc644586f10dee45e2378d0010de2222a5f2c7610d921e3237eca3d0b622f741d99302871316c45ee86fd193652841c48b130dfa326c75d8c95110e16c45ee929f23d22e8a1c4c3890b622f74402825d07263aec64a86fd193619fc44387690b5a31da37ecc770b622f743c08c9d0dfa0f6456083d716c626044bf85e718be03749fa489584ba0ebc7c146fd947a1e0464e8ebb192a2254801901f0e4a323c62f86fd17460c3463b8be50bde2b0237ec389100a16c45ee83ab238a519458991b916c50e262d88bdd299a0e2437e8c9d293a16c45ee94a1299b3aeca6986f7110e53343b28c9aa99b53343c08c9ca99b53442d88bdd06162e8c18483d9299a2b02a69c5b117ba)) (q (ReplayFast.packedGroup 6 0x54a1c8012802b003ca3c80370cfe3e3449740138026003c462947927da24bc495946f10b21e447c5929f11e5004e02a805b117a480c47f8537001e2314a3c8057006600e44a38901128624a438c86a70cfe135c26f85b70026402417188f5276247ac46693ef123d004e31b9362801f22f4462920328f2015c01b8039001e251c48089430e321a14353893f0a2642a400a888511ea20ec00986d0802b22f402b800f1202480c4a186a728f2251c34288c50e321d4c02a805b094a14cc019803900b209dc12d83b705c60c1c6ce8f431a1212c42549016801f003c02b920312121a944629479121614344aa88f10d0a1d4c248805500b622f42528533006e3e2c48288850b8a207c41d84b70daa09e413e8cf9109d004e31b861a801f004c901800f0a1a142c4be400f80aa480c02b8059002a0c1c02d88bd094a14cc00780b7118a00cc01a82e3069209f415b8d4c806b1a2412d80552406015c02c8015060e1acc248805b117a129429988c528f200d401b8d0b1ca23c64684832d065621349988859110a1b543b2898c80270054901947911f2004c47d42b7806a00cc01b8d5f1b26367419482bd0576365a00ac2c1056e0f4c274805500b6480c45e84a50a6623fc0078057016e00cc00a80392366117c70584ad09ce352a15bc2b724060b04a3c898d0d0a2314974892309d223fc007805500ae22f405b83e5006600e470384ad1a910b0690182b7118a015402d88bd094a14cc0078057016e00d41a482c11b920cac1948e03082a37fa160c2b70692480ca3c898d0d0a231438c875300aa016c45e84a50a66027c47184ed057a0b04411940910fa2f744b64823918a00d46638d090656105c69144eda40651e44c6868500aa016c45e84a50a6623fc46292e912460ff445983b9077e3d4a1a4d20328f2263434288c50e321d4c359805500b622f4252853311fe003c02b80b7006600dc01c8cf91e5637c46c9809f0962238c848888510fa4dd4a1282c112460ff479342b780aa016c90188bd094a14cc47f800f00ae02dca3c80370a1a004c15b8cf919f637c404f88e90692100c79343498d020af416090432812215a15bc00f00aa015c45e80b7118a00d40198037056e37241a482a51cbe10741928e568693102420b8e65057a394215bc8c506560ca415b8f4d0066368ca3c84191172060477742b7806600dc20a841d0549004e286868100aa016c90188bd094a14cc4628035006e00e43a9871900261d943b182b709623cac1958e68856f00d401980371abe0cac6c940138a1a1a04359849100aa016c90188bd094a14cc47f800f00ae02dc462801300b2221443e882310761b543688637056e13b465c844528124e94159822f1be90ade2868681006a00dc15e82b7057650246808d2d198e33e41a483291a2523fe45e88c5240651e44a7805700aa016c4878993131e252c35387190cfe261c29b850f123624cc854888510761b54171895511fd246ea3c894f132619fc02b890f0d4e00cc01b803909ae16dca17888510761b5417082e311fe1a749b749178cf21362489c719285d22f64a780571902243c489892704be51e44c988c5075a0c2c901898f0cfe22f44bb91ca9227253c9018c81131e51e44c9867f118a1c6402b890f0d4e244c4c3891711fe483449990a90a26479a48bd479129e264c33f8057121e1a9c7c5888510761b5436985130c6e4d8c4994913929e015c48782e105c623fc01980372979244633f93ee918b245ca7f88c51236244c2f089109237253c8454913a9fe23144a7891b122e4a042ee8912a9ff253c48d92e7129e246c1f880570026005402c805b122253fc489946b045e117c7f754ff8bb2245aa7ec53d0b69420639a83f7210125de43e8fa10726055c4bb54fb830205b46b84f6d8a72140a706c31506c5382e7b68e0d09ce382a332c7570cc9253ea3c9203129d53e6185917aa6c700dc01c9362a9ef0eb461b536fa6de1362906c033006e099c1df920ca9eb1f8ca1e4c3787ae30daa5ec3bf0549253e3ba80350072253c406878ca87318dc30e53ed806e3e3261bc25f186d24761d886f091e724748f588f2a2730f5c89c50f182460d624b2c6a30da5255601b803921e1253e4b2894f12a925962ed85e712c94f6e3b88d74a73f0bec7fc494f8baa253a9bfc51323e9015e02b805500b2016c20d5203806e00e4345861ea0d738e46c681751d45408639990f49ddb19fc3b44edb836a373a72ccedb06563bb24b8c7110ac525be384856292d71c442b041b19d3606c4740493d9c764dfc75249219ab638cc0b78e20922b04dc72c48db81624b3497148078e2a480a20dc41b00d22484403891507fe00dc01c88db0c3e08b433692e2927702c436383ff05b60b5c33c822d13012486403891501624334939892127b5245620d8069122a106c03484011296261c2e98976922b24544b285df127524868ad8168922b17542f5893e91b700544c0866b273d201e20d806908024334939880711b617bc2eb898691b7100420d806924e6433440388ed0baa236a46ac67f2041201e200897711aa17d42fb894f12762484a1c88d507b224f447b8807122923de18683712979201e47b8f9d12d6201c8e2493d879a24f2490c40112ee3e744b586a90e46235401c897129ea25bc38a93ed124241ac92088f721e62452a7ac0350072) (ReplayFast.packedGroup 6 0x16e43ab8089079a13e441a85b1109a212c42c881b02b516c637f8d2d1f3a348a27cc681103e20ec0adc4b328d21b42044c6c9094a14bc34085130b7231348e588851f92173c69c400d8e72263415885d50bae174435f86db155e16c4228845709f231ac3538b63180616e4289868107d2191458391eb179a097c0068c71011218cca08863717261b4480391ca811347ac5e687390d7e4dc44508da307d2300c115822700d2029c0fa81e1023a0d340148423011e0e9c1e48a2b2432173c3328cf3195e0604666400d8ba2175458391eb179a1ce435f93710bae2abc22b88a108a2368c1f48c030d02144c24985b912ba257c3ad83cd1a06003442c86d10c6e18cc11390c9256201a405381f50a9e07848c48422801b124c2dc87571062207442694870dfe184430985b5288a01bc044815b0019340e3ab86d510b220c442686ff1a0e340c7cec38b0b69191615886db0d4e0b8c34085130ba2175436a8859103a1914a434b63931a175415886db0ba2175c55785b108ae114435f898f0e724dc44508069044e190431948a18fa621040568e6489f318ec15886db155e16c422b84510e721afc9b884f9114201a408b87d307d207cc535d4bf1cc9228629488a08c8b021c515463b844e191484144f98b62115c22887390d7e4dc427784f90942399431d92d70fa6365a2d8d3890c764e2435f916904922d8c39c93710b6212644c784fd091601a408b87d307d207cc732831504f207722d8c2b114d64e2435f9169049216c439c93711f3a19d480a8d929f3b13f424580f896d3122c29c4a6b8d7e2d8c2d8873926e2352a36dc7390d7e4dc480e845b227a08ac53588650e1a36c425090df0a0e035403e88750d2a1b6a432d13d203a0924115845b0e721afc9b888650b06510c09081411b26003c2834a6b82463e724c6c5d30bae17542e88b690e72408c35f9371131a2d4c535901d08b6048c1158f9d96c636c42c6498d8e721afc9b891991eea08b47ce8457155e0ffc49d80b125c62634281826f04a639943e950238ba6175c2ea8c27154a25345a480ab87fe048c7ba822d0d82450422c8e650156503a5b4cb6918ca262c56480dd1885405e5a18f72802b1a141dd85cb002a3e0a809c1f503e601a27f1c2e325f13f263ab94889f8b10ec08480289f830384913843f0a6d3eee24d842e9f67043401182189c87009c6aacd4b085d1346015802f006200b47238d5509a2390a7cfd1f31bee3e4a7cdc07502c114ce2418532854f0ecc25d42178d2e099c1e1932d042e2c8c1534f91a38651ba7bcc80b1f513da61f48422841306cc0968c0904123f027a1c7f9140a31e2007c00f20d13cde0078f789e57003c7cd4f27801e5302432c00f10c93c66007910095cf003c5734eef801e448a75dc00f26353996007917e9ca3003c8574e0b801e4f12703c00f1f2137fe00790449bfb003c9614253801e094a6fbc00f21c537d600791509be3003c8904dc9801e458a6d8c00f21590be600782f89b47003c7f1482d801e20b26cbc00f20cd21e600788789b27003c8114d4d801e404a6a5c00f206135260078fc49a8b003c7e44d13801e3eea014c00f005101a600780689a17003c7d94d098ebe05922b8c12f0ae134061ef816099f709fc13d8d448947020c2514cf98eba4fa206ec00f01b9331e16e844a99731b1435e822e981304b40874927a4fa14fc493451d88ee14725f3c73324fd22e60a588b891170eb44454be38eae4dca496c6b912592ede34394e0940b16f460449938eea538a215c671085508ce38c8db0843f08cc10f498f893252ea4c6c6c7293d261e38a8be6820703a4081483781aa20da02bc4a100ad25f6164936a92ef08cc94744538d6a114a4b6c73528fd25562a2942a929f151475d482b87de20aa4a5c6a317c5251e18c939285ef0f9c17b822505ad07be09881ee92871d6499d493f8d264d4a499c263262124be11c9254925b12649c7485d8e322172495c71d22e5000e0978002884b00c421249298672525a3cdc23d0f35249e0e291ba92470a54968491f87760edc4f6491b8766421a487c7910ffe0c2c8e586590719242e39690269213003c22185432062404c04984dc920b1cd409181668977054c25d49019faa53ba47fc53f0b3e157a47dd35b0da123e66c78f0f095a3c2247bc047008601141f38359083a0b5a47ac411083e0d62479c29f051a13ea081c177020523c6007917f204923a60078fdf207d14c618688bc816b427c05c80b50a6e14c403e86bb2575238e27094e32786174c55d48cd801e2eda2d6c5ad02fa12bc50248c58ff228b245ec73b204d22e681a85aa811700ac04548b38056031c3cf483789ea02d21bdc37b22e9208e29f872d20fd1ace3af830f2409195e39d85828c37018402f865289db0d64898835c892300b40158d52869303343ce4341857a0aec79b432d9bfa37dc15c8e0885830b0464f85c7149d0b062e285cb14810ade341825b05c60a02156c00f0e1e417c8204279804200940b441118d3a09a404982a880b70c4c1a04059825e044202bc26f015e021202ac3c51f3d00e6402905d106e22242da86570ed100de13682d8806b3da46d984ad1ec9003e47b800e8067199c33982ac802b1f7c44287688027359c0d28d40801f015402d88bd240623fc29b80390066003c009892d09be319a009c0370072)))) (q (q (q (ReplayFast.packedGroup 6 0xcd438947f3864e0cac78d47cd82823cda004c23b24421fcc3fa87b30f9a002408750ff8252494492250e3a22e00a2728d1ef062a39423fec921030e1ff286fd21107c646da2a7c3df0a9d42260bb817b1aa524868448920834b39dc74d81a51bbd373e86f81b7034206cc6e750df8362067c0ce8dd0800b0aec00250cd83463b6e86681b91db543366ea81bf1ce142be02f84eca15b352c2b050ab9b2644a2853c5d5143d42462189472829f10dc01441198232053a845cd4d09b1421e21d861ca107120c29c507f817e380a839c8a7076222ea834c63923f9419e39c918e9f9735347e548cd8292037c466505f84c6410a822c6390ad1410e34b867aa083429c6e4491d84ba247262fc68718bd40fe077914e801f010c0075031890646b280bc28f03ff07fc10c4135826a04e409d8e30810301ec04082da8db71b6c97a4fff81ce48da40cc75310313fb6031942c9ccf3ca47a883291ccd3f9e7118e9b030235da783cf051cce05b476644b19e0e12c46c54a8782ae2a1a7ced34315153e563ba8bdd1a07340c5844f6d9442179c5164f4b969a179c5aa4ac184b6144c5604bdd97ba17542ed8afe97bb2f745884f43990a17446354f21979a38d62e88bd69bdf05d40b78e349b77183c5e1414f83e6053a6dac0d300d1367ea5f81689a8f34e44d09437150534e669c89f502aa2f3a69cc15302b228b2666cc3f199a2b1463185e918f5250e24c86bf0a0120e6022804706b11b3641a8839103e1f7c82e84b7266a1b344a14d2d808e09240344d0786f250623cdc1370f35340e2f38b0099f733cc2ea85db170d33ce5ca85e717112dae5d38b6b1739333666693d7156133362f793f28bef499c2f785f714212e0e2f385eb141d272e4e58d871dea063471a49cb9396060c5c14ca196c214345a0450b8a26142c50b4c658d522f0a626ca3b140e14345094c4980c2019c18341678e5a059a621ccfb1bde09f46a34bc3875e2f0a61fcc3f0bc617742eb8c58987f30fc55d8c418ba22aba61fc5db0baa2a9a613c66d0cce53120cbc7bf032d306e91585e30bbe176c54b4bfb984e2fea4c9c9930baa178c54c4c17a19a49cc0b445998b32076a5fdcc1b20e631ea0cbc0870d12065a5e1c25d0d121992167c2cf213e19ea5d1c3ab29f12c7e7908f4b065239724e5cba31cb90e4612f83d7072115a63908847101644cc31185690e7d24de1da8aee8dab0f043c08bc3222a0c3c3c491ef23d60f7c9b0914906e20964336867904e209cc957820702a243ec972915b0b6e155c08485510ab6523c8758739163e24dc36a897b18f6321451b8b5d1622316463f80290a260b8c04385910c7210bc6da8d9f1b7612048d646d58926272c36a8b67109b17445a946d589261b5458d8c6b19421a2429e860f0d5a213236ac4930eae1a045fd82e30daa021c2898283269e324a5fdcb1717bb17445834b1f97861e1c63b83c125ca1e0458f8c1697871e045fd8b9d22b62e9c5b5c5d117252c7e25283e30f022f7488a8789255e327487287870b6e054458f8c89187e31145e18b6a97bb2fec3c0878717590c7618e815d073d24de13986790e7a24dc0148df721d610ec30b920f085e18ac2408652939729244e58bdd0daa27125fdc3df17f530fe1c48c450a26305a5fdc31f0a9d2e168d680531709153e1e092110f0e1e24958869323de47ac8a483f304e64bfc2a7843b1f2a1ce4983848700a2492c01480f506b12f765208a490a2628325e1c4930da92e164af8253235a11048644b839c6a061c6ae46d78d02144c36b4b638f123212426c7571fd91b56341875704b61a9c17186d510b220c4a23884c95fb037c5b4498da652224a4c5c6990d36262c948876d1ebd262e3b68dac92bf019487f495d849e095419f494b840e0cfa49fc6810a2651b248dc98107fe19e46c9822925c5243e2ed88c58baa315a40dc5db0bce31e231dc22d0c751ede1858b948f53515c2af47998b3e0e22128c251049a0a92005c03d001611b485546db8a624862322c7f9180a129446285cb1e85129e340883b094e213a050c3ad121d001e186833a800b08d43db87a90142001400387988c771afc8b4845701620ffc16f826f04d63994014811d26b118ce23e84f525810e3e381838e8c2704ec92945bfa11e490c9db45b182ae170c48d44b389262f742df8fe688a714fc432400d801a4fdc00685d30bae174439a878507d61e0c80b925d0f0230fc60f8c3d153a3104a5c867f22b616ec38a87631706162c43e830b075a097c7d0839302ae2852006c5d30bae17542e8898d001a31945648c430562048c1f4815b0e76262c29f858d0b0e113c22a85a100d20dd4111941906b24c1c7328fff0cce1a5434580ad1ed9056e05381f503c102261219366801b263400685d50ba6309c2eb8aa50246253439c82b107d2509c0448c4908a618ec6cb806903ea078406a93b88113456c5e1815b2972097c0448bfb0b6212cc33f8683189a2bf4308c3cd25c916c65c283ab143912ce8ad8bc329722e1418583e90726417444491cb189a12cc20c92e489671d6c091915b297e4d1c0ee415b82ae2872044c2b1129652e45c283e922b62f0c12f85b90a261a040448afd05c6056c62691e72395056ea5c8b8522b62f0c57e83a909260fa449f84310966206c4178fa110da2872044c6c9094a14bc34085130926) (ReplayFast.packedGroup 6 0x395e20084031a5d391652983ad14b5390e3ae854b231138b60168131209535566aa80289c2f1d2c4ae4e15828225742d58067090a34349438023238208047c74dd38e9634f2665cccb1c5a38c41928e329b6b374c6da8e5f06523c8a6e9cdb5064e0c947224dcf8cfe47d46e1c71928e136d678e8e5706563d326cec5fd1b6d34f6246904692df46cc4b785630efe14fc33391b10c2d34de864848d19e10d161a287129993332469b47b180821ec2094c1291c2a04b47184d3b951a2a425bcc6c927d6143c5bc4cc98192332269bccc9019a03146c54d3580f6140a0d8d1b30c3a187c8d8866721f106960d281b09a6700b40188e6899d7122406d8ceb0a6d34be39a84ec9a4331247f685aa9a2f100439a87ad25ce490a3d6c0cf00e61eb48be4d159dd61b3c7894d0da436485a67ec1ad1b9933c6329824f274106f6065907e836306c46e78dd5037a39c266bccd71c6d33be0d18e7299db4a0439991b319d92dae0988b6a99db3f742c64ceba50216aa66bce2f0d9e38f2669c047048a01a2665ce59064e0ca476e4915826a2452094c133026204a473e41ab808636d20d2cdcf034a06ac0d38dcc9993332406180cb1b3933266c080c71dcd32866c98fac951b144c2878a8c96d704dc0958e16967b010c067806896771d6c3c646078c0e3d147a446078c16181c7a3495d891a16aa41ec67f0e2a4e12413c95d1f72194a407c6c126e11f363648b3b19422cf23d8c03b1ba51eb620280b68ae300f42b847ab87021e32282c2b9057a370a21ac0db0a7110ce8c3923509121582104c0eb04110d6e39a830d06b50416347949081d320f488f40d78eb6035c0748cef19e217ec67a85cf0aae15542528cc119d611c40828cd30a0a10cc2eb84348867141406b80e919de17ec67a8cf10eb6155c660810519a6155467584710b9e129421985e3086b214c3da880f086910ce3ae870f0e0e1d7c3ad8a3708662f5a282c0e901ae04143ad875d0e1e1c1c3af85670bb617441a88f210867322c1d98ce706ab10549b4410581ae03a467785fb19ea33c43ad85550b9e19d4334875d0cde04142b39075199a13f44c7920f0f99041608280d701d233bc2fd8cf519e21d6c2aa8ceb0b9e12943ae86750cde1d7c1aa85d50ba610cc676857b20ea3c84281815724ee336a1aac0d701d233bc678875d0cea19bc1aa8c590af613f467684e718610d5606b80e919de17ec67a8cf10eb6155467585cf094a1d7433a866f0ebe177c2198ced0af641d46668bc50a0640f40eb8b4b07ae33a2082c0d701d233bc678875d0cea19bc1a88105146e287c2ef857b09fa2842082c75d01ae03a41a88cef19e219d433785d50ba628749a48a2a81d31d743ad88270262180430183551a6e173c2aa84a51a660414670816d01d214143d887ab1a6a1ecc1a88fff19ae15ec50f85d514550d462ed85d1146d041630183550c0234dc3ad85550b9e19d433484d9104e035c3af816500ea066c0b480f519ae1eb468a8351020a060c692840903c243fc06783291f6e33f23d6c75d0cde19a43ad874d083a05343c684150dde349424681830f59209e300860306aa34dc2ab8cc88f5f33ec5b547ad8b56159c42987ad23210db623f857b028216aa1aac6030bfa34ea1a8c75d0eb608f41208d0d1a7a1ba43a5878c81af107c20880d70eba1c3c38386750cde33345fd91a90a05040e387870706b9035e06b8f1b0ace0d543ad84191a5e45ac694857b1a42139c2e784a50aaa10cc68f40d79e36035c0e28d0881af0d543ae875b06a2107c06b878d0bfe040c2cf8ce282071cf41b681030b3e332a1b6c59f1a2d040e193810302661ebc3fd836c81af1c3c1a887071a923c6c2109023083e1044413866f0cd21bbc72180d71a5a0d6a721c70f074e0cf43ae86770cd21d7c3ad82ab20f6048c4c943519e360d540f2835108420e9c6a4870d0e0e4004811902529b6107c1d3870f0e0e0d6c3ae866f0cd21d6c72186ef0f1a3f162cf8b309c8719dc076870f0cea19bc696824901a20b6c0429219067607f47e2822f005218b47215025a046352438687072002107c3ae870f0e0e19bc334875b03ea4864034833b049e1bbca61878ca0471d74383866f0cd21d6c81186ef0f1a107c2d18750a0471c34383848d0902160a78dc7070e1e4ab2697c5fb1a55209e33a866f09fa113c2818d49104e1c3c6974d498e1a1c1c09f814b0b0d209e33a866f299a140a1aac6750cde0d542ed85d5104e35240918993105a140a413c75d0cea19bc3af8ccd17f6487c81e85031696073c4134d4986aa1c3c38687070cea19bc2c685871a92140c4c98ea387d2107c7fa4d4982961c3c38380d129ca3cda697c1cf01a23fd46a4902486ab0d542088d2e86ab1c3c38386750cde19a41e9835509fa140c0688ea303960d741b18149048e3524689847b0c2d3a8e33a866f06aa140c06884fd07a61d743878707187e113c416835d06c605246a4482d81a21e9a1aac75d105a0d5465dc5d729550d563ae8354905b41d4383870f07a641bc3ae870d0cee19bc7fa8123204a05242c68587048e11fc79b882d254e034468682db045e32ec15e862120464e2a1aac8e315490d4678d8ea306aa0d44a774f1b9d4610442fd855719e93a8e2088ea319e317fc6784ea388223a8c2a892789d4717ec2ff8f109b1b36340bd8ea28feb)) (q (ReplayFast.packedGroup 6 0x179c5ff47c78f8e07c2255c4ab11f105e62ac86c910be2dac5019265019e46fc30a82a304ee34b431081788963199c33682d8895712ac258417982f2087c6678173197d087e0c2816d19c905e66608e9102f23bcc770821f1dbd3a4674b8e911d26087e194821e9efb28fc33f8f8096b717242de8b5a9c8f3df46784e219c422904719c351145538867b68351214d064671981911c4238ec0b88e289c4338840bf8e1a832338cc0c88183226138ce7238e331c42398a723c1911dfa05b4763418b9c8e05c40c58ce49c8f34ac0b98cdc9b17103c41c8da29aa74b446ad4d159cc6396c1928e46924304c472d485f9242217c68a8d6d031e386a68ac17d02f2354a66bce1d1b7a1b3c66b9025030206146db4cd79c3a36f43678d1519ae063c6c54fa38c8a32c467a8181199d2dae5b58b78842b08548da4f819482273c51f89f529ee278a7b7cfd506b93d2668794ee9e2f3e8c87083a09e273c4c0d181a91cf13c4e75281b51d0535a66b681b51ad139ee07781689cd312349824d899b123dba726c0df0c8538f62468f809c3f084430f4e1397be0eac5d24dbd9b7a3c4c78b8e3c802706040094d8989d6384a6bcce1f02de05b46ac4d5f9abe38946bc8ea09abf36246bc816f1abd36267a48e3699df1e1c2e744af99de39ea255c4af0956362269dcd3b1cd106460c88e2102f23a6271fc69d052219ea6a8ca7914a20ec453648b991723f9269dcd3b1c9a0c9471f485f90be24840b981891aa13eb60ba817902ee36b2715ce2b031a35fa7a3c69d0555399e333945a800b03040024b7996f2399a79cc6451e63348483d8efc9e37014c02785aa9dc719144904e6b9e9a435a5bccb79224638da5bccb791ccd24f612790d69243248449e4e679daa39ac0b68f0e96f306140b98e2486831924034432d86820cb47988f408f9b1f345bc8341065a3cc473347f98c8a1fe20d8c3eb23f206c2710c185031605cc7104e538662435a727d0eb0a9538be350858a9a6b4bac44b81631b2634d26e9c4992075366e82c89c69aaf374c6cd8d57030e393a6e9cee31b0206347174005825a00126cdc1810306366a48bc66d122d021624e80848547374c7c641b1a7ee1b243c182a303620b7404e911721190aa61548d219a4243fc6d6816f1d8d0aa672982a920fe39be0bf81931ad934860b8818b21ed06c669081b1024a25b26decf391cde06046de4e53a292394c0c581931b15394e8a48fff02e63b0a690cd21036215348ea4e1d9e36394c0c481851aad38560af8d4a9a4306c489d81b1082a1e0c033873507e21dfca08830d19720cfa215c419227506c60d885590f06051c15180671c2e3ecc30e41b18f060a8c0d886c9085642324b7c1650ff910ae16e86432362110c39886951f1a136490b842a8b5b44342d68e2a91733874a7d816f1aad16b60c08d7e85533a6477e85ad1b0906c61f587830d9246cc88b81b1029a16ac7b984850cce185a0d8c6c903620aa43c182a30846100469041b18f061b248d0841f0822121445c8e15036122e68d090d300ce395c45c42a9a9b21e0c20c806705461e04204841507a20aa47a3926909a50aa616e86c9055205042d5848512dd35e60b681811af13c8e7918dca9ca736840c08e529dff3eb477f4b6ba12a1b3c5b5514b9a9a053c6aa50e3a4220c7487151499e1e3d7c0c38db68ff31fe4a6a8a2ca283082479f4f3185863cc2898c1771d49448e0bc8ea09e2b37f419e4d3b9cd20cac1938f14951b4844014450d951a34ec2868a9aa24310243bf47b1807a1ec23bdc6c50ef61b0c9e4508986220cfa65cc1fd197133be0d48cee9a2b3454787492190be38a40b78d62824b050409242a3a7ee0a8a3fec7fd124242249d38e1a9c3b53ec70e4e1f9ae6060470f51178e9646c2033c067235d44360b6816f1ac90a8e15186c90f0615548d8921aa203050469750ff831205cc6ba50f9a9de0ccc2a550f7830e35f283fd07b1ffd19165028644a0f7363c0bd8ea49c3335ac0c08e18a0eb278c51f83ad13e9411e7418f0503663a921a0c341065940966af81891cd50a8e3c182a29e373bac78d8e2e81e71564079861ea0470fc40ee40f3828e03cc8c694ee9fff361477c8e990b5a3bf2646d1d524310a8e9fb8c8d0d920a8c8d8921b090a46842d5814d07d6108a646c6c90d2e107420782fd05e646cc8d89301191a385469741258eba049439a80f69fdb397c0b68ec29f5b3b8c3678ef89f1f19ac8864ea78cce500273ecd4b1cf9356e6ad8ea71f1e354c0c98e3a9ab7356c0c381830316358a6add333030a06246ad4f8f83224cbc6c74ea79b0a4cbc7194b6b96d63a9c76c816d1cdd3a9e0c281731c552dae66b8ea702f23c4a094cb6b025131363648c4d0a16143c5004d919c7a36440ba8ea688c711fc2314f4d851a43da7a4c1751b15152e0a390b8855310049e442a388120aa4151829d23661b248d8861885531b2420491b323620aa42ac921a85531b2420491b32362105c20a83c91e921c242a582a89e93105420487a90b56018c0a08f478e6a46cc87a84ec85531dfc33386730552343470a83589e8b01d49374f39830a06246b24f23830206146a74f1d861a0cfa78dc18f1b013c5e0c78d9091d30c5c4744edd84ba48e273ed0a3005139ce1ae8e65086e25c2734cf171e720ca47274e5987ee452a150c2a12525) (ReplayFast.packedGroup 6 0x3f042975203a8fa2ddc1d98bae9dd3181477451f58e8a1c4a5d4cba913ce291c1d689f8a3df036c8c14b7395d20edc5b951e7862e1cbc38951cb8e5e13b2624cc49235939b60c18e6ca3830dc478a51bb890611f42174ad986ee0dd403449db87762b622fcc3b1076e276a296c5f90a5946de8db8f630c023bf2296c52d0c02180c7b8452d9e2217fc787452b8a5a14ac0344f0d84ca00a22fcc5f90bfa17ec78650598ebe2fec9ea92fc921f243c82c8c70a36f17e42fe8efaa0b3174482c51b598f6170c52051b1a43e2f82823c6dd208d185630a85590672187a30ac5630c2a0cfa8d7d26501364a4403c8502a353190426f93a8a32333d40b78cb0a31b173c2aa93b49c3338647414e57a762048c35e8e569e473c8c6f647c7a8ca03243e34eaf8b9216f4641450b8a162822725cc130b8231ea6eccc13010e2c5a6e3cdc705720af46ec4dc79bbe0aec75745058a0a392c15d8dc6a3131a5497f518787c6077205ac0d50169411e372867a83431a1c0d04e8f891a122437741a184ba1e520ced0470342069c0ce8ecc834339e40d08e8ea2f345e477580c51b1d45e606480c31b4145261ea885ca27b08941ac4e698bc639a2866c043009213fa607c493181d29ae535835c9fb33f642eb85e118553f6655a85d3153d3b962e491129db71ae499c84fc97cb1aec052912a8f8314a403447bd8d1e4f4a036c2bd00d914362868b64832b0c2c0ca87bd0f823e844448be49cd3175455a4e53840e1862721c1232905379e33a93a885970b2c4464cfd8cfe30da674c67f23ce3bb2042c417010930c60dc8de691d32d245a046418cd219d426c40858d92167c04287710f1a102461887330eba105429f8cf90b9e0a8c34a8f8d0c8243bc35e8e53051a23a2667c3e903b132d68668edb035233f2009c16d002532466488cdb037232d2648c1a3035a32ca618c085211a53625b5d2652546078a577ca810ba629fa3e6cccf19b606ec674473785c62bba286cc9f17be2e949188c9083ab40748a441799cca0d72042c1d502f21ccc29f8ee502f207542cf850d0e6e1024940875d0e6643e42d0853f083202143648b6b10be2de48df911b034a158c67c86151c8603dc8d98fd9061a100473487cd079a191239bc1790a1a10249408737142617b451647378bae178450841798a1a075420c80850b3e1b243c6875b0ede0f0420a840902ca44f42ce853f0b4245e439b856316f205e40d2836d09fe4f2c4c985d70a1e30c28bcd1a916d544f6286901d928633ae52085ef1459250e2eb85e3146d14360ea8419010a250c3ae87330a7e33ac204928121f23b9488d850d16f133ae4a181d5133e268420492810ba626724a1cceb091a075420c80850b3e1b243c6875b0ede0f341e0841502ca14fc2d087370ac6238c8a4885f02f239a435f845b12864e32734c61b0546027239bc55921f21cdc7344ceb83aa1064042859f0b1e33ac3ae8733082a10243c091b3203a43e466b8b6b00ea05940b190af81ea396280ec9a7135245e48c44ceb883202142cf86c90f1a1d6c1e081d502ca33ac39d90f899d72dac8a4464388124a02079c3bf254502162cf81d50d920214857853f19d61cdc20480f3081233ac39b85a10a7e10643c6875b21f23b94321901d232203dc7ec50af810a167c0ea86c90a7e33ac39b8409215e03ce3ae92810a5e190c34a80f2a15f1b2467587370a7e10643c6875b21f23b948c3914899d7122430d82a30a71190e88d852e810b07542cf86c90a7e1024042918d08321e343b783c102ca46a48c34085881216840ea859f0d9244f49408ceb0c8642bc297804d0e661d7429f8cf921f23b944b88437010944f62cf86c90f1a1dbc1e683cb227a46a62ac8616a27b1b243c6875b20fe44f429f86c91f6a446c243805f089546460d284f524c502163bf8f2b0ce602128c6d281211a14ba8c4cbe91345461e2b1923510bd238e471917fa7862a964c98aa4a2f3267c4d085bb13521e048a451738e2a402228ec60b0a3924560988914a19b054486647578eae4e527f1c6831fc545ae33f946e82d707440b5420380fa080a851c5412145396639a8e58a2bf050ca6d4cb98d72457a10ac651042925561218cb8893f127c4aa4ea98a823aa28b1c26327f537fe1ff8dfe8117030c04551518e3249028a7c6a122f1333e0d181af19bd087e667821f19e945264cf89ab0baa2682772cd4302c932ee9e18993197537ee6fd8ee483ab10540ea513183c24c3407a8028a2530f3404e512587d2077a88bc66f0cea141a0eac1d5222d448e3c0907ea22f10646e0c409205910161f481e083ab37040ea81d100f610142cf8dc10d921e341e0859f0d921e343ad853f00f6010c13c8f2aa15f035432144058e66497420291b3215e02da6e0c4191b8144362c690ff88fe117a87bc57d03c1434e8ca8ff49b8310249cb4d438ebe44920c7cd43031e37025a4cb490bbe175459f4b4996ba174c5a4507fa0fe429e8538a1d0baa2842853c5d30bbe28da83fca41142617ac5164e3f8e0e38fc04b507b8b9216f482cc90f1915409638790f8a00b2c5c1718b669fff3e545ee8b169fcb01240148d4b0852158a101c2cd04052e0e7f28b83142217c450f4fe5945628dc2f28a1c9f0345f49218a0324ca12648944e93a00640144b24e91879633062048cbfa432077247ccc13180a))) (q (q (ReplayFast.packedGroup 6 0x3f543fe852882b7052c071930d02b6105c7cf4223a61a018c12b415b8e5e0de45fd814b261a3dea071c74b06f2052c3c384230f161d1c1118bfb014e056c07180db0a4a1fe42e7862f0ebe3fe487c844a8c5f052c0ef842304f224ec2259219204a3d2419c91ab15cd112e710922b210a387415e8f2281c7088c0a58bfb014e077c03087470846038c97b91d70c5e46543af83bf073642c47e392fa84471e2c111908d089522869868a6a84af0504a0288a08447052c70a81df261a07745fd80ad023a16a42d380690e8e088c3c3842317f633f471082570cd21c3c80c917484af364c6a585a90b4e01a487c871310f20d4c1e8825711e63edc6aa914b0aaa3b8a70ac5a902964c342d380690e8e2fec1118f7b1c2a47ca7bdc2790c5e074403d81789143050445084ed08ae4e2270bcc5d193231f45ed8b6117421c9ca7c414b883e052a6f3ce1715b9071ea648ba082970fa40e3929d0f16052a5ecc8f9010e3ffa573d23724560b8c7ff414b838e12240a592c51c2e4232440c22724e1071e0e393e117f61ae40a584211c2e1e2c56e905b2341071e0a588811c2e071a440d2e7036219ae61a8c5d0bca31d20e3c1f517f643343358bd92342019c23f848515ce071c05688812056106418e4bd9883219ac8368f7a8cd719ac8d0848521921e32335cbfb0e8e421c0e3862f89fe11fc13c929517b218bc281866b1bcd421e3a38bfb219a07d40a585a700d2088c84381e309fe04746c985030cce1afc43d8616a10f072c056835902f2090c84350758cde19d4281506da4fa1eaa82cc5f11779397675f8e5d02ea369a815cd931aa93fae63d815717c13eee1d283d09cff3a640da8e7e9ce30c1c74d81c11ce13df66f281b91d313bf639a878507d649745b44ee9907205e2740cab915020eb45394cfda3e60c5467e4e45890249646964d519a96157a67ecdf7074909361268358974b20e41ae81790e223eea5b4c06500ba14da589d02b16251936326864b00d12b7633586710ddd074e0e98d50921f43547e7924890f31cbc8c746eb86b21cbc696875081c303843758b68860f06d40dd8e8083a739141d483b7151101ae958806b21be2fec0e99145199a05746c983e31c4241c443c91eb1f260fcc4878fff0cda0eec6d6808711f2416426d878d1dce3ba4183490fa3d63fac93293150a0521e6035887901de437c66687f902be075a43cc06b199a1fe41f1815f0aca10dc91a43819586170c55841d79a96440c01440bf90f22b74487406b83a601ac6668bfb236241c471083b3224a02c491580bf1ec63b1c0ab8c4f18f615bc1eb8e8d03ae3d5205fd1b11c4241c41d98cfd23dd028e83a8a4080d7074c13c816503362fec8d890711c4213841d992410f5e028c05f8f631dfa04e40358ba502d102fe8388fff0d0e38841d98bfb0ff246d424c8c371e9618ec4c040a3a4821ebc0e991b11c4241c41d98bfb09c205940cd827919fa3d8c77e813923820e040358f7d02d101ae035807500f6381405f80a320da07c2920c1d32362388483883b302a20c2c38c924103423ffa920c1d323620c2c710907107662fec0b2815128aa33f48e0878b2456097c1c9905d1112433c33f9237a01e3262915cf4b16cd4706695878d0d221ae4a0f80fd01de157a67ecbfb28aa46c47109071076646d48e08f4b19fa403a910c3e906e24fe273dc0751cf541d651085f11425306e60d8c63158a17cc61d503187aa2d9a56ec87907720eec56e4b15a0622b9658a83bb07662b9258acb15075e2f7a709d0751c2641d41d983b916dd47be9328d211b0946d68da8c9ea3831fe418093b7020a025421e913587d22b642114d859b0a05f474c4e1f8d2e387a83dc371041f083c0035031947e4aac4dd4ee79dce108a7bec0ef1e2939b63908c6285830b046094ba581de4702487c9e3076e26ea43ccb15147e0ed45d247ab8e5e4a82294cf7d1475149e5418ac51586295c62f8a64852b0a5421144c78e320c2c3ca41d3a562074a25fd2e5232e0272129c0db097e4a420e9c4c70a5a074c376878d04a630fa0e9c1d3098e30fc29683e903be108c06a94c70aca120c56c4253822e094c7f044bfa1c212fa263c1d3098e077461f44c787d230fa1bfc9c30b7626e20e9c37f0a5a131c0e99237298e04f4904842304a62cc43c644cd8dda48920e9c1d307be0592263c0f500ea4c548f5816886ff14b426384cd06fe149c0778529297e05a486f922b246914a60b287cb1f25149e8db852720f638821bfc4c70a5a13348db87f90a4e0dfc5fd4527a41a30fc1f18e21030e3c44741890f0ade0ecc90f8bcc899b03bc03a903f262a47bc0b483e310f244d21bfc37f2412108c4af903086ff3efc3d5837f0a4e14a47e944c7a46e131c29691b723de4c5426692411c4239b461f8bfb0c0207849108cf524bd49068db8e21187e243c1f183b32461131e29687f90aca131c91bcd5b1c4139b67368f10a46b437c18e8028a463487c790522b9a96440a913d21703fe4b8a910c52308463ba43c6520d9b7218046c751cf84d61b1c16d5031a0621e3205fc0c3017e353a3e0c5270f813e5e1eb8f96a06340c412991cea40b27f44f583a91385459e4fc8a47076226fa285cc4d0a153ba629285211a153b9e1bc878c8c0f181c8b38ee91dcd0dee527891f13890c1e07092c7060e4df4122837a9f83) (ReplayFast.packedGroup 6 0x20e439786370c9e1944276811700d2102c5e38b6f0b16370c6e785f1110a14245de8849289e4bda205cc0d0cfe30dc5a68b5f164a102c3078719103222142b992b486db0de4184c72b23b10aa633f8c3728261e52148c72b00ce0de48ec42578bca30ea01bc6c5006d07be6bc8256829731e42f28c38821f0c341b1406780ce06c43c280e398ba31d42f292e71869019e15481ef0296043c03380e30d1a18bc3b940e380ce043c0f7814b01c61ff45fd85590aae4ed479c40e381c6043c0f7814b0602088a071c14b021e038c111c3e9266d038e0a580e303de019c0878691044606444a58a032249088e0a580e303de019c348810f05ba3c6c2a485cf0126088c35c87a284470b742cc81410b563a3c33786bb2476088a033c41703de1e24148810f03de052c1f4933717f6019c8c693b680cf052c071810f17f607bc16e80670b9e217c608814712ba3cdc76d42ed8e2a43148a342b58e3a39b2087c1ef0f120ad407182dd05da4a8c0f78f1b0296043c0ae815f07c648440148d4b06120bec1b68d5b2416051c86e85ab0cf2424a1b6c2dd1e36173c8c6914b06da4f22184c423029a16ac4ae848915ba424a15ac1ef0f12043c1de920b07360f8c071875f05ba0bb495181ef0296105420b83091c3a42145fd8ff9257a05440718389056a318c64f8c7b18261c5429e84b2856b1fe490580e305ba4a8c7a582b520e223e467d8f95010e00546b183291b490c261cd875f05ba4a8c2aa85cf231a0c241eec4bd208d0c2634782dd09be13646f381412792382c16c42ed83de1e248f5810e85230f341df810f01c6052c0f7830105da10241e483dd06120a74088829105ba2fec35c829709324af471f895d0e1e1f4a1eeccbf10bd0c2650181de85db15540f785cf107e04a614e8f8c821f038c16e82ed25462b9422b814b021e356c608855909ae056a087c0e305ba0bb4951845703de0f742048417082a038c16e81ef00ce043c608814701de3cdc6f3816900f6518c5fd410f85da0f44572815101c60e240878c9f17c2304c58b87150d0a0c22087c14b01c60b7417692a308ae421470e83d103de1b2478d819b234a1fe425f917907ae0c347a586bb01021a2c73e926f01ca03d430a81291c3236f4087823f216a1eea176c1ef0602115c071814b05da20243f5494b982215640a38de709a92026071814b2442038c16e91831e8a482c88d47eb8d22356c75381471d1e16aa176c45703de0e9c20483c924160bb41ee8f4522351e3e40c84a38a7a31ea1eed3b717f50bb690581ef060209dc22b81510d92038c16e83890296066c8c18e1d210a128c64f8be10582304c5d3871522f21a14185879504be0f7417687eb1011128e07182dd2306115c90581ef0712052c38e82791f4612fc4e58f4b28aa128c977445781c615540f782dd0f1e115c07185b703de0b7478d83890296163c180894b1956318c64f8be10e421c541d9914711062fec40590cb0f7932ae071855503de0b741c4814b097e4884709871d0602272c7a583ed28a24ffc6a28422939753e43d7494b86021a448c18ea70f473a3c89a445781c615540f782dd08ae1e3e951883f0b9d0c2612e8795002a0c244a54457874e038c2db815107120f243c7845718c6327c5f08c7b174e1c8438a91470a7a0c2c44180390f45115e2e781ef0aaa115c14e883fa76a2fea22bc5cf097e105c088816901ea115a25fcbc70bce2f3a22bc0e307121c741e48409074e052c5fd87af280a53e491541ef83de0aa67b68a4083df37bc0f782a908ae0f8c1e0883e88af0aa40f780e31bde0b740a5855717b21dc41f18f168553052c07182dd1bde07bc154949525460f8c1e092af2416356a154c0e31bde15540f7815f02ba1dc486f8f1b00522fec81584571a6d07be0718def05ba052c0f783a725ca0aa44e584bf1e62348473749cb9bde0aa40a5862e855337bc0f783a7256237bc8d285570aaa07bc1d3876d055244ec97f42a98aaa07bc8d883ab21e61eba0f7c1ef055112fe89484be8553038c6f7814b0c5e0aa4972947b079a10240ee81df243249945ec42a985ba18bc66389cb224a280c74882a8939706448948bd88c5f155c3b8862f0ff907be8d28def01c6019c0f789cb25ca51ec1e682191f19272e0f780e305ba460c6638def029648dc5fd89cb241603bca3a816900f6475a4e5cbfb1ab60f3420b84091ffe505c70e82e3245507be13c91a51bde038c16e814b033615542ab85cd0ee2331c8c1923717f646c447c8ef703de361c34086a704be199463d83d707d2272a0f7ccc31a3a348c0f78caa9bdf038c3c64d87a45640f41f680b1010644c26aec2e11ff2401267ecf0f1daa05bc6db4cd38ebe393a606c7250e46316a5ecc85f0ee21ff22e5c6a32285071e2e581c71819172e6e18eed0b962dea535c2c11bb24bec6d6497d989e170c63048f386f220e2071c78301c51f9e2698bda8c5f1d6c2e685491406088a14cc29901b24b948c14529a09e48f2225cfe71bde361c0b68d5c84af38c46c181751d2d088e0ef927903b5056e3fc92fb17b236b2071c3e901c5028e051909b0766056a071c74b01c5056e5e3905917c1038e3c580e302b6122484691ac82b7038c0a5815b03be088c7d7897d0fcd088e5fd814b02b6077c05880e306f21cbc111930d01a61e1c2d38da319a6105c932887f22a6)) (q (ReplayFast.packedGroup 6 0x56a1e3c3c71fd1164e0a8900a85f7071c3c482fa87f34af4138868f29950bee0e384bf05f61a3c5fd908f0a4612643c742fb8146071c1fc82fb1ff22fea1fcc0a3038e12fc7ff85cf0ff202fc033819b07f231846278bff169a5344343915d0d62096c4428fc927ba32ba1fccfff017e173c3fc881b17f6179c47c922b0d0e457435c896312ce021c12d8885235e36e46d687df0f16105420c8285071236946c785930f350fd62e7923d250601aa1e2c78b0711071e2f883f50146071c2e583c507f20f8c64e815f25ca0f147ed825921be1d5457a8d030ca2179c4ac8b4d17fe53446a582e309261d7c9b09067040e316c9a782828ca32bd41e28fdb04b21e1c1c4896916aa30146a582e3010e1d7c9b09067040e31cc1418863265518be98c83628b97071c2a780a287eb071c81c80a2838f028c25f81c707ea31746308b01077625f477688850fbe172c88a8b4c8b97318458083bb18ba0adc103936087eb403c05181c707ea172c1fa83a706e220e47cf878c8b9741c4392875f077a0dc486e88391bee3e7c8338389081618ba0e3c4bf017e028c0e38c5d18c2313c5c48b011f1617ac4428c1d0fbe172c5a685ab07e5172ea1e82b706922ffa0e3c1c701460fcc0518bfb0b57105c7fc41c7a01e12fc0e380bf0b9616ac1c445cb8b96206c57391c3107916ae25f81c701460c5437e887e838f02fc68185e718f231d45ca8b55180a53d40e344bfa3d6028a259c63b1235028e05191b08693081c7c642b5a1e6156c89340a3856a1e24051432f86161c5c22442b589660e2415a80a300ce0d246318feb18f614f41978ba707964b946099325106a1f7c1e5830d06e20cec10391e9112a2c5a197c3ab06161c5c224944518264b942e683cd162e09741c988010fe2110c7c6832f0ac911263ac88328693028c1a483cb25620d2405183cb22764b94259875b0aa2419c22483af23d2340a224c0a307960dc4186833b040e0e2415a91e91a0611245fd85f104ba1d643518af5097e179c62d8dbb17fd12fe3518c0518e63e0c30786390fba1f64423884b0c46123c2229476889348dc7a583d7279e4f9415b434989660e2405184bf0b32506c224859928360fa415a8067139616ac1a492e5082e106447b8bfb01621b1c9ec82db045209bc0eb8d51023a03bc0ec4615989e31cca248c2886930ad4a0d89cb0b56340c12e834917422dec5ca8b9f0d462bd4307866486930ad4185871717f60d242f8d02f18b90d263ac8af50be2055c1c988031002212441d880b0bce0d222f8c6a3189e31cc30786390ad2216c3d0945d091e142481e45aba83617c4592444980ce16ac22445f1a9f23d2a2d5c7391eea4664407863b0902418422e4599879a465a25fc3e90b56506c2cc80a309660e243b684bf17f602c417b92272601166639c8449101e18ec5fd44498b3211222d5c5ab0be20eac67945f189660e2425f945517f512fe15a8e171e9612fca7c94328b57028c2e684b307120ad48dc8f4b07ae4f3c447883108920eac5c48b7b172a152629e9444889312cc1c482b5246e11243d744b38f0e028a251c60f18c91126801888f0ffe53e464a8b54885f2ef42f28bce8147028c8d84391887610bc9ff84450c6e1f22154c739045a5042051c0a3055231841c88c9f07fe26142f8865118710e4664f839115ca47a4709439196ca0f5c39293cf111e1ffc1c8815718f10aa61f485490966324c63183b3014616ac2518ba70e4e185444288490c1e1a348f48c3b162e1aac22494230c6e0aa2393c5490966324c5b386ad04be128c5d385ab0c1e0ecc3ac80a30d1647a430a8b17110a1a1c427848f0e4e30ec63d866511f2423c291878f88864c82393cbe318f5128e2d585490966324c18584a28c2b18541c4468d93121942251c38918c60ecc2518615a36a451a251c7590e2a220c251913289671ce42a48c631312028c3c583890e2a18547f58c7b0a7a12cc5fd88f9255250442918499023a3c6230ac0a30a9218549c88b668c2b15245d3830b18c60ecc7f58c7b236a4c2429e80388a930fa42a480a30c2a2fec1b888390ca30bec058941705ee21043e0462f8bce31ca30ac54901460bec2d5939117f602c4a2a93d912760bdc1148ea88b571e2c051454981461e2c1c482b50a9216661eb8f4a8a930e2438a83b30caa0c2c6798f4b186e317c12f86850b622c245918c048a1b18e441e40a387d2028a205c71528e2221444188491016102a25fc3d71f0a0e421a4c95312ae316c31c874126ca4cac3e4945d0e7e08dc09d846d0691102e31c87c90ad61cfa17cc30b2089028e051878c8553423460942918e322062051c3790522019c39782a9074e2b94709907b27065044a4e945501450aa620582a910721cbc186837d2822089403393830c9e0be403481f51bfe09e449d8bfa88170aa414892371072019c2058c611fc2327c2f88c3928aa02c41e8884105ee193c286440b8cfe102c6318be1174e324c38c860f0e4e1e3a205c40b0c6e20e43278651097e1c645c485f11702515405883d11082143617c806903ea3b9a25fc67f28e2221441d896528ba0b842848457a82e2fea205c0671fc10aa6397829100ce0aa49c19411061a52741be81fd225a10648d291250c9e34b40538bfa85530a440338e170a1a102c5f08b67174e097c38c8feb0551102e70b85cb1fc2) (ReplayFast.packedGroup 6 0x55c3ca402da3d6023c184802d09321a7408b85210145045e03394550f420fa41bc88390e5e119490182151eaa045c02f82fd226a3cfc17282bd0396381210ac06728aa1e841f483790e5e119420b8419042a0cb2172c06310720d647b78243022239ca016c309011e47ac033945524060de439784650e7a1e8424285931a563d3c08b805f00c608c417e853921720db479f8f5f1cc60b9428b8513005a04cc49a836e822f0fa441c84ed2026045c6d18ee6890b1cbc327921b090a1d422c9d1eb0832019c20b9455240611943d08309011e0fa41bc88390e5e0cb402f85390a5a1d2c39588391ef50cb641c84ed2432045c03480a7065a08bc8d28f07212a0af46e58ded02da378221ac5d119150c268f585cf0d3a023ca2a83790e5e0fa418491a5042a4234221930709da1d2c43f921912d50db62e88c848613173c1f4837910721cbca2a8727042a42347c6844309da1d2c10892192159023e1f4837910721cbc35f85cb0b26404c0478ee71b461f4c3878319062e364c144863c811f436c047417984f220e40b4811d02f1023e03391eb28aa105c3d1859307d20de441c85cb20261afc39787a1011e1a5c184863d2752482c14e8fa2811f019c2c983e906f220e42e5901308ca023c03485a906d9023e35f80a703b20cb490c811d0456217c6c98435011e3f9428047a3a1b6173a3d0c5d116b900167028e8d1e9e3cfc0028f348e57019c2e7872b0e121d1c0358cc10abd1cae2e7872b08121e6e0ef81dd14061e3e90c8ee28e5734ac0c8854b236d1c9e056919a88cb17242de8c8a885b10b423247258136523404e417d803e533a0b9c17d0e4a06240b98d708e4b3adc0b78da082fb3a54775817d1b011bfe99386ff031205cc6b946ff8dfe3a5a380c7011cb63bcc0c08da48e03524c0c281891ab11bfe0be8d828dfb077490c8bd88df31ae4932908f235d1bce0438c0a88c3183c3568fc8804f009c23046cd8e2a1c645c746afa232532457b468d87720eec56d4665a99244645784535840e4dea149d2f304520a4c29a82d68cbf2ebc1da8b208cb7470c7f1465197220ed458241d7a3fe48bc0eb45498d0609740ab85490b82124c04386cc8c77124c5e183af0c7519263ef943a850b1a0c171825b05090e560ab84930b820e5431dc6f30891188e0be8ebe8c2b07840ef811d269917c61d583af15c1172e22886472711164e3958649110115b63848560865f055c6388c19175e1c8429e854928fa0cba28ec7150e7d12ae39c84aa8a231a8431c93650c46086c22288da85f331fc17c8b9c871f0ecc1c78bad1912138e43e830b02ae3e8498442fb8e2a1c842e1830b05f6444a26ac71d174512fe10d91528957203c31d44498dfe1be438084490b69111e7f99146887b1c749e7442fa3ee51221fec4430ab9098630787530cfe1c5431c871f28e220f44428883109220ec40593650c461b443a0873f046a111c28884e302761e7c42787d704be098410e43f9910a20ec42487230c46139ca2e43c39eb615bc743438f975a370c62243238c6e486a17dc87d105e220c3a9853d0b86197a160c69d121105761d98b6c80cf019c97380e31442284c2f28a2c81c7038c3c08066829f4ed443d8cb881c7038c3c2806682970e3c9a840e380ce038c0a7814b00cd053e17d815d0712019c0a7867f0e2a0ff49738735062a0b04a1787650b860e9c1dd935d16110b0638a888511062124405940d05810beea35806684af43746fb90ea829f019c0a7814ba5ce052a0a7c15d029e019c17d83b304ad0bee1c4871501c619fc3b2888510921cd420192e72822086c9b291b30583185462d85e51865095e5e38bcf0bca4b9c5de4199821203fa0adc7830711053e033815d1c26053c2008066829f0e2420192e701c6052c0a782570332056a12bcb89172a17945c041998e2a51c443e8fa1110a2124185930902ae46cc30a415d8f06019a0adc42f178d052e0a58c60829f2d345aa85e51681028e21e84d480cf38840ad80a30daa028c0a790330146056c6318067097e053c8da85cb02be05740a88c7b193e2c5c1dd8687131232647768257110a21f46ae883b105e53f432d86d30c6e381a0a7c15b097e019c63180a3174e31ec2f28c3b029e52b40cc8c99038f1d7c1fc414fa36a31ec64f8b170d0e433c43e882f0bca30ec24c89890ebe05440ae815f29fa198c0cc8c990d1e4af4847852304e249940a784d88333327c58b8687236a433c44287df1aba0d2488e406782b6028c36a815b193e071c58b83bb1bb20b0417d8c1318c6028c033819b07c631ec2e78199174e0ef45358c9c833314f41dd86850ea61b2438c94c90bca2214441887d110e2fec40f882f0f7e1ae435784b9264a46bc284843102a232bc6d68db90a3a15b4255819910d2104c08083232639071e0ad89890146019c2e781c7265a43941e181c900d5071e0ad8c630146304c63d853d193e099c5d381c729910fd634882671f5e0c041df83f505550bee0ad80a30daa056c0518c6318f6392c2e791eb07c6327c58b83bb1bb2304c64c86810ed2095c4428d5d103e1f7c142931f0d5e096c20b8509282e2d9a0e3c87d105e164c992415b82b6071c17d80a30b972fec84780ad209e148c1f183bd21be43947ed831d24ca00a421b891682b7071c3c480a305f60f8c1de90e5193a173c8388f950776))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c2e886c90a5e2fdc61685130b223dc2047c5d318ad00d600a8bfa805b0b8c6744015a5ce023c0168015006a1e243d78067029e071c7c382be838f053c033854f041a175438e8c5306122ff41f684ab18a218e48e9885b108e14420a7c067160e1b546358265179a0c2c12e8c5902ae0e4c4018805103e20ec0cb81c7180500d61108015011e053c033803505ba173ca6f856b0baa1be45fe80871b5a32c41e88419082e10249cf82151b1e36846d98b4b0736180c6ce82bd0dca204c6a742dd97ba019a15fc4990baa254418480b10d8e51dc17b903c841b175462a40358ad6019c6388b930b92444c4428887041a00d40a7c6f9290a053a01acc59103e019c63885c9160e1a1c2e78c03010e12e40cb948708622f3428483e3273e4f7401a8b531b5a32bc20b825b1f920afc6d0420d80ce31c42e48b932226221441d8c6b06da071e583908d299e3e3431b820d1fc62d4c1f69226802b019c2ed801481370ecc4ed4015811e00b400a809b0f5e019c2e880670b964b94204841716c62c4438b91c31f5221dc41d8fe316ba533c05891ce8137019c01680150136470c197409b811e00540e38220802b00b40478067002a099c04d84a884cf171c2de8c0a81371b542e582650b221d6c21f809b0f1217446428c0b05ca144c5ae898b0d8e4e349f18cc71b51026e04d878905ba0274663826705f2144c7a142678ee236da04dc7890b96164421f875b27ce026c04e923d003e007403b805f0ede37d42434015805a023c03387f9065a173c2e585910f5e00541e88f6305ba02742424015811e4f7403387f9065a173c2428067005a023c3fc878d273e1e849ee85cb0b22173c133843f27ba173c3fc8bdd0ba2106420a825b1816322c10a8da5002a482c1948d6284cf10fc6dc4265a90224da047c08f0f12099c047802d28aa019c13285db0f5e17541844267811e1e24047802d00ce0c04a2a82652406099c3de863708ca0cbc6388b93179a2d4c62c84e322250cbe2329203065e2ebc5d691470e42164438a90c4865f119490185cb0e42164438b873f10e21e443b3843484cf0994901945504ce31c45c98c03179a2d4c36686850616097c3ca815718b1099e033826528aa0c04254806708ca480c3d0832f0b9e1ae48898719110621f4443880b1f421e4c2e585911f5218dc96985090c1a3c840f2830b10ba4c241e981510f35099635c875f04ce406c1fa83bf150a0b747d5408f84ca18440474309978a2d2c26a8c54811f023c016806723d651542ed85ab0611023e132861123d6099401680672406515404787a1071e329c6228c8517560bec5f6438f8f5e11941ca838f086a1c5c889888323863de21c7c38f19510e565eb8bf117e619fc8e1880684cb00b40338265078e51542ed8395061331145c6871d06110e5690f87af07560e5438e8ba322e10e5662a8c0116a21a041ca43c7a0721e32184cbcb17462d3a132c02d00ce0c2411083cd28aa0f1c1328c6f172631646358c03179a2d4c38b83ab0616055c249868104be1a9c224923884cb0994254c5d117390f1e2db919684cb099417cc5d1181509961e6869b0eb616647a18e350b961c5c2c8830b07561d6428986810ba22d7412f86a705f21afc1328cc705ba15542ab8d2326463d5c72f8da9095205d491c426592f61c5c3908f5d12be13bc13242f98ba21d6463f82f90c720f1a132c6bf0e7219ec9d482651d8913be693848f09de1c142b98f5a84cb09a413291771a9636ac38981751faa39822e5c5d119110f1e42d893e865f2fcc654832f19150c2613383c704431e34016c78b005a403c3c38221005a0c2403385cb0ad6175435184990be212ac21c89808be32bfc5c394d318ae2d2c489871905c6221480487df0d2a18dc72982b68b97403c3c3806728aa16ae2ea8b8718ae2d2c33f94f723d62f122c9d08d23e2374a17bc2f71082263c23e806886131e2c184456b8d1a194229ac5210be22dd2290c3b507560ee457643098f0e00b403385cf0ff20c24110900f0a6a51541e888c50d1a175457f8bfd0a26021c29045358a6a17545c345358ff22314489887d1f4217545a5913917890c2601691eb0442403c03387f9118a1ebc3518665110a20ec1848ff905c2517c1b743098cca0c241b7c5d517f90c2644287df0baa2bfca1e8b4a8443019c2ed802d8f1600b43c3832d00ce1194184836f044231c45c98c59160e31ac88c888510fa1f7c41d8fa10a6a2d4c2b58bcd061643a22b5c3ed1efd08863c3856b0ba20cb42328bd719162c445ce8c850616097438c867f223250c444283d31076196c5ae80b10d8e533c7c68221244d15ae86f94ce86df1e1c196806708ca0f441b78c7117262c1c6359119110a1f7c41d85350b562d4a29ac2b70a6a3f8a1b7c0670ba21e1c1e8806708ca322c5888b9d190a4464442883b0cb616ac5ae4309805a1e1c196806708ca173c1b683090ba23214605836f0a2614866d692911ebd12166d6843f8ba20dbe3798b108613019c016878706da0c241e8436d88ca31c45c98c59160e31ac601867f0d5e021c2898885103e521a196c65f123e0ee457143098b56019c01683a70ba22d74172cb11190a2b0460542158b9e4f743c79186822f193c21f40a38ad615d4745402d8f0e1e2c8f5920328aa00b4047cbcd18e22e4c62c8b5318d6097c33f830b0e32) (ReplayFast.packedGroup 6 0x173c29f91fe83b3005405e81d91b821ff20ecc0bd03b201cc34887890b9e1ef42658093012a3e9405b912483b302f40398789002a07641b687fc83b302f400a92650246333a088c4091f7503ce01d828a817b01cc3c480150b9e14fc05e92190aae156c7e18fbf00ca03cc9da811108460f8c13c91810b0904460398789017a156c2e780f31f86013c03180ef0d1e005429f81110dce1364320808309363caa088c68f05ee1b7425e81d9234a0f440b49287022107663af93ba81e73f0c02e846501e639ea05ec3e900e61e240ec85550b9e1a3c00a80bd04721b6437386410e76456c9d4423980e61e2410cd08d0b9d02f614b8415002a01cc3c481d90b3a16842aa853f0b9e16dc36492cb22b64d3400c811f01f60a6c12a873b226a0d8c10c8b3d017a02541a284d120fa1ec404d8ce7198a347c6828d251a3632dc67b813108e208e4145429ba59601d434787bd1f4a1bbc91d866f21ee4d1a14bc01500e61e240ec85550b9e1a3c29f8423052e1b9c14d873b1a8646a214dd0d308450a5e211801500e61e240ec85a10aaa173c347853f052e0a6c17b84bd065e01ec7d8800f23460f448b1824328a10cbe03982f70dba1a3c00a907d21ee048c08192c917490bde3478add09b10a6e8ca92cb1f4a1bbc91d866f21ee1c4a145c2bd216d076600a80730f1214fc2e781298886158206cc40f0842105c0ee92190ff901ce03980d9028604340788ea3002901ce00a807311fe04a20ebc4810b1105e60148db1278105d62c280491b9104a606c807302f21e3420c92b0823336b40ba8ec681b301cc09481d901b2064490c840f03b903660ec812900e6005420e80d92416354c08c85a50b46362a08cc1d900e603649058d5b0252354c14d81790ee61e3206cc1d900e605e400a80d91ab6486495881670f190366094840f083a0764039801501b24b4403a918305160bf422482f7023203bc73d90df03ad046639682f70b060464689937d28310bde388854705ed076620b812980e604a40ec8d5b065e10167988d211cde3612197cfbf1ed10766197801503b20e1690c816687073c140b78db2865f076490c81790f1a10241e081dd243203bc6cf41d9825201cc0bc801503b2167c3c6841508120f0442f8279087d07660399105002904a60398179002a10140948191065e1e342cf801502f201cc09484050322486429f832f0f1a1cb42c4855d08f63da42068383070a2cf40ec432fa5ca465c3924129880a00542048129079a49941974129881210140398179002a1e3447f921903b204a45014405880a0054224807311fe11967df8e7b07c6108a224c07302f21e34202919702f21e342028464887f10d400a43f587ea362210cd1a5182e025410c4405802a10548ca941887eb139c2748e0e842b035410a420382461012039c203002a10fc03983f5083a103c37e8449090b09e421ac1230e7622821fac073087e080c1fa83e90df90fd6224843f0eb6080c00a8279234a1214206930d024652fc2544299a61a048c39d83f480e7080c00a8487081e40b421f848701b20054101840f0ee20a6421a8073250a4994179923b0eb6127c98691a5095336c4795429981b20a6478b4487887e1d6c101801522b61214206812303ba4d3439d9192890b080c21f87711ed1119697292fa886b07840ef811f26990e56722862d0c3505b60b68d6102de389a0b6c18102da35ea0c1c183072904d648a813508690fd6a5f83f4813714d4290809a871f3bec1c78ec4887f10fc0bc878c840710440bc8015083210fc3c6820325ca280c9418fa6840700548ad8203087e05e43c6876d0eb61064210801508ca3a9c39d93a888cb080c8d2843f02f21e343b684650aaa4bfa232c411083e00541cdc73b0735080e00a81230405085627a82148407005421f81f303ea107c2108411083205e43c6875b0eda078c39d915b06b20e6c9318e450aaa3cdc6868225054a3f4410184fa887f10fc00a4449a2b6005221fc12302cd10d67788133026e38e21fad1a51b92047c0b443c78b4a168c03443418c8e0d021cdc12322c23fd21cacfed1df10e3e0b78daa825304a4932436da2b60f42197c12303b10ca63f98e41064a3952184c2bd1be50806100918883070c240b881831c490c2675081771c6d05e64fb817885f314fca25939c85ef01d41ce816885cb486416ec5570b0d0afe23b879c84cb37140b68ddc844318042ff8ef8842b11f429b4179802a05e497393a30806509c3c093b10ce64154091873303ea107c20c8e571fea0d647b7919f0e223f346768b6b0ac6137c2e7417988064c3409194bf03ba46cc8ad93a30e66469413c8179263223c2106cf2f1bf105d60ba8e62829f050c85c408f95fe021c5fe403584ba1d649aa4015806a1e0400a8067006a023c0a78b7d17221724a358b8b0f062e3c36681c70f0a2e320e3c639285e401c8b5414f80ce176400a8067011e17445bf408f802a00d40a781c700ce023c01a8015029e071c033820d0ba60fc410a878518a508561dc86a50a1e373c62a863923663142106c7830069071e0338c2507e21e0c0e387851841071e61183b90b9246cc60f86390d422fa42ff8dce829f019c2ec8015029e019c2e88c2e829f00d400a8067029e3b94441880b0f06174461687210b22470c28e414f80ce173c0a787850ba230aa0a7c5c90362)) (q (ReplayFast.packedGroup 6 0x15cc9ff8fa51552110406a87e300d120268ad8ccc8a4f2afc2938a8322b6201e55485e71561149e3c58a570f122b0c4d083af04ba0e2438a87a310fa20bc7d08527152221b455845279342295c1d787750f122b0c1c487150f4621f47d083870a4e1aec343825d11be05946a38ab10bce21442638aa907a629d49e1873b2552504429186f900ae048411487a0900b019c4d046e388ee1b8a2fbc5f724ce28dc2f68a1c900315bc08a41ed83da214a3f9c0150f61009e24083090c5a009a3f8cea71f1e417a3f7c1cb0db51fae2458d2c8fd303d48a647e382361cec2d085868fbb32ec47145f98d8e1b047ee409b813617e2140c6870f461f8c1404705808a42722d7c53f24321cf43cc8129243233bc47f4217842e153a24ad15b00cd00d6355860f092a1d64343825d1dba00d4382887d0b5e2eda3e4c53117291f1e350850c8f832ff43e08bff0baa174c60192e717e91f065ff8a8f0bae2ff23dfd13b0db625b21b7c78118060dbc5ff40bba1ce42cc05d43db87aa0f6c4ff47b18f6247444ec47b193ae27344e785bb0e6a1e0c3c283eb13aa274c8d9925d13a2071c4e4463d8e22154419e451186e21442255c4ab0c791ebe00381fd0a211e8e34387648b7b1e8c2de8acc8f5309a478645f98bf24812370c715240118be9a189ff0c5e2f5a2dec5bd0dc11e8e2de8aab0bea179c55a45bd8bde17d462943078b7a0c1a3d0cd93294a00a20bad2ef213e418a076c02902ea03b44a3402d8d4e00b23cdc155150d0f0e03d8fb08147028c1e1479387d616b23c7c53f27391dce9e6885685ab41e416a82ce8e6f05540ab8a888e57271488c89ec8e4b1c5439244bf90fa3ddc4428849270e407c42a83d3097d1c9ea5c80148e4b4d044c346fd8cfe1a1450446f39462179c512468d94621a344d246e7a3664a0417c463b82ae18ea255c3b307762baa243c4870956296a243c015090d1b8664285e918d51b761de90fa8db3055499f8bd48d9b154419f46af87761aba132c7fd140609922fcc5f913620eb44d74239a42208e2357c3b314a518f65f783af16391456186835e807f1c54a1788831016221441d867f17d2261c8a7932b0e8200fc11a85150c790a661f19033077a057c14c468d8bde2922332d15b17a5197e38f86108cb741a42c546518e1601cc84b463d82760afa317c1551f39184635094208c1b06b413245f1a6062b3a14dc7fd1abe0a6c20b86cf1171172e73f81a3035239d2183c3071ce206a473b45bd835e39c22d6c5ad037606bc0e18dd48b5b16b46188e9a8b5b068c0d68dde898f0eb42634549875e15222d5d3b7121d00260958008832f0ebc0cb4449812a1122183c1a3060d0bd617a8be48b4b0f2483d45a3a00241022c4c0471e31069e89881de8013069c00441979042065a005c12f001515c62368570896312c4499456b9aa606422b1c687123914e62ed85df127114d6029804d0a71148607a8f9a8a3f062c67a8cdb02fe339a288cfd7000e0d6439c922c89df05943e58fda89d30ebc1dd8a8889cf0dc400344e3861a3f5c2718358838f1c540e344e38e724d9c19f44db82de366226acc450b222aaa13ad4b1211209d2268c23d05de1fa41b544b988e2494a07dc70f01f6507a255c3b514f112a63859024893b18bc1ae448787720eec528422f86b2484c117418fa43239620c2cf23030a063a242c01f002e00741348eee84cb09946f240d981b23c4223dc3b9076629b21c7c24306b1061e04281b082e30e3c6c6818702e235ea1c0c3810b9d11966a5812888931a7429284db0ab64eca21fc3e7248507fe0ff8ffc80c734bc0318f6e87034ed42ad93b686db0e042de85c9157108e6871815f0051083611c820c83d714fc9318f370b0d07a6091873b22b646940ba41c983d607a49d540bd817a07240af9211073a1c2c0ba40bd8b0a012405e41819cbe36a40c08ef8868b3abc64b85c318e905b60b6906a865f2c3c1718b5885cb1cdc59c429b8b5a364214bcf291e8209f46d940d982de36e205ecb27052d01ce29f82e4802b02f400a840f0842107406c807285332a340b440d9a2b61212039c073017a0c04210840f03be499406c41779c5605dc0bd8d64817b005405e807305320a6c39d812303e607d420f94191ede20e41ac87110f52404c6968243252d0a6e2088299802a456c39d8123017a0cbc1a2930d03ba0784a5f8279234a0a647df88f11b620534123858d08fe2cf414d4345881a0cbe00a915b0e76048c1f481dd04f22282184c62d2939099e1338e4a85ef23a45a491848537105420f8d5a80db08f40364189831204dc49041899de604cc71d41858312061469f42978b0e1c446f8428b9e9e3af40bd8da4826b102420240bd80e61e242e780150a7e04d405e81f503e642341248d2d1a26167432b423985720c2209ac015024604d2111cf331e760aec70042218e7613b209ac8f5017b02f409a921907d207720ecc22122dd04d603981d90dc21b9c00a8789017a14fc2e781350aaa088c3fe864109b2102424d849d28523caa111c07303b202f400a87890b9e04d4111848d0b42025469683e903be514491d8cb90af6077209ac0730f12173c25281d90dce005405e86c9033608e445c87fd1992357c20a813503de456c1e8827704aa08f417887ef1052147c3e3847720d5095630185ff20d508e60398789002a) (ReplayFast.packedGroup 6 0x1142c280a311a50b1616f87fd0322132c91e401b8336013c0268043008a07dc35a40138026006c20384131071006e0098411003500160238043008a001215dd4ef0679006e02782df009a004c28a804503ee005400d85108027005c00c801302c60134027805100a6305c1f1930c834b0b7c29c80e282a70b7c2e188d68027010c02281db002640340a98013062a1e14027804d008601140288053072e069483788ed0e7653c20a9d145002714343c28013009e0134028805302a60e9c16288ed11c2232415d872306e6231c479871906160f4c32a42c582a6010c02284090349054e021804502a632d415dc7850026013c026805100a623b446488e70e2a0aec20d88c285770b7c1eb825f0b62235a0a9c78505be013c026801900860114028805306e604343fe8529196a212c01b85df11d9038e071803680271e243c282df0086004c852801b008a054c00a83e3077a14420a9c9950026011c02288eb07be0c541b1873b0bea256a009c0130f0e0b7c3c2815311d60dcc00a4153932a17bc4b9401390a21e24492890d002623f43c2815323d224620a9c991132a1c745d182de80271e24429801307d20dc441c401390a2243442982df009a005c13b8097124a0ebc12f8019008601140b088eb02a60f5425d88030fbe1f9415d8931209e252404f82c51bba35046ef827d080e375c6ea8339002636fa15dc2df009a005c13b8097008e010c04393351a820aec6b7485385be013400b8277012e013c00c810d07a200540b081f70ff921461f385149097010c02281db196a2342420c98d2445100e38e8654821f011c02287350806043a41fc3fb29e6309c9de446184b6118241ec5c5229d14560238043280d0dce02380450e5e0dcc28a42df85be013c02681f705be226402180450d6b225c65a42df87d2006400b82df107a05a40218045034a50a444c42df85be22ec35a86d4907b107c41c42df85be22fc35ac8af0baa22a2286c049008e1ad48b442df85be1e1445a42df8f0622dc87788b10d421d840238043107a22741f7882b0d8a0b5c16f889b05c209b4839850c907b0144029883d114e19fc027804d008e010c02283eb12da20e444f841d082a0eb410692e8907b0f9418a873520dd20d63438c370f6120ce352946090631c748f6922290531c4438684e706e243e419f481b9b3e07722c9c59321e5203e24c880e9033010c02490cd22da14d2407c69d0cf5201e18690268f971a5498247ab877600b23b5c389173227a400a85d714ed1b762c2853f289a434233ec1bb036a3a12324c6db0a96161a120c23d04821b4a2d7c5d717ad164e21d87a88ae749b402b449581a22092242c0df2105102e30b854f0ab61b721cdd1230eb6102c03387811482125445e870b0ae61ec44fa825f07ae0e6c9728a070a7e22bc5168493293228e460793df137619f4340812306320c5c51d848502f115ce891840b00ce22bc06e4495892a102a1cdc40b00ce1e242048415147602141cd45278f964b82205c0370f024072154c53f23a909966028087161106b62e58e990db606b41324233a96e1d9201bc23314ca26842c98ac3006e2a0c1d985270cfe30dc56283eb006e2a0c4d0859315860ecc293867f0466299461b8ac5055246cc55e42a98a4e08cc53286a71342164c561803715060ecc33f88dd11b230dc56287830e6a0e2492e8261153508ce2c98ac3006e2a0c293867f0466295c12e82a914ea351c26342a98a4e164c5618401158a08cc52b803715061a8c2b183d308160aa455e440b8b262b0c2008ac50466295c4d0803715060ecc205880706da457425fc59f097d102e2008ac50e46149c2c98ac30466295c01b8a830d46158c1e989a107660e24205836d1552261c39d910e846710042c9823307920bcc29386c907ce3b9c89d915f104a034490e423387ce08cc2c98ac314ea1c644d0803715060ecc293867f1562351c1b6876b110a21f4424882f1f4225fc33194fd0b6a2aa429d873b010a10048dc85830b0e2b1455e84450b5e50fc1c442339342164c561803715060ecc1198d091a8e3372119c59305e6149c36488df080246e4773903522161fc48df928d24c2514c09f8c1b21321e3201bd1eb0b262b0c29389a114ae0eec1198ac507ca1e0c8d98389157a0db4350850d130e0b84171821b006e2992119c5931586268452b83bb0a4e203c1c4857314ca1eac53a8233103222143248a908f571d7c7cc86db0f55206629382e304b626841dd871904660a04442820710761a548848fe2902f12647fe4573901e0e2488a8ab10bce15cc554480f8a4e164c3ba86c9102d18ee98594ce8b27237c3c08ac50b262ac42f38e511551164e3c383890f022b1438e875b1342237c54185930b322ac40b285e715521cec29f853100e63ed453a89471746299485593c28b272a0c2938781158a1a8c4d08a570d06097431d85cd156251ec53a897f100620ec2c993c28c772a0c52b85270f022b1435189a115222ac42e0c5c10c7515ce2d781668a4f2afc29387851589149e55f878b0a4e2afc3c491eb1506268456183b30ae60e24561871513420db43b345738ae647a453a457390fa3e847bb88851092220c180838915861c544d091eb15060ecc38e86910eaa237c185913923ba29941e982630d7646e416c912b157a086c11286a922662154313853b0c6e))) (q (q (ReplayFast.packedGroup 6 0x1a04252885528ba216c42b88471eee488c1e983cd05e646e443184b08eab217443689f1143a1d5441e88510d02097442087b110aa5174508885709264acc50a85f701562e0a420c3d705c62102436c85300aa286a431c21b26ca285242ec8530f02286a41ec85314361a8c41e485390a628644288a130b8a453c50a885d27ee287242ec77520fd215631b863923322852429c78320fd21462528c4c90971e1c50c483d8f0228723ecc1d50faf037483f47c981ba284a382c39b147d15f62be872f24e91ace510854f14561acc2c985d7143d1ace9738a0f0ba6287a11cc31d0471158e1ef82568a9f1dd4710449f87b2158a205c3c10f0628942878a2707e21e048d98a29107a288a1e0c5e10b250e3e21b858485cb0b945f6421d843a1f5c45940b783c6077406880b685ef176c62a429984ca0a0e7348c7484cb17541c742178e0a333202ac055042e175436a4217a2b6153c0338c7680ab0f04958854f00aa081c88a831f042e4b943c486d50f0e1d6c17b829916aa0e2463a884b0736099412d871d0d060a0c3ec8f77283a1f2407142998f120a643c0915b0f5501569d0855b00a90a662a791150daa1e042ed85e308160a641f18a6288170f042a792b10d26127c31b83710815127e17b825b05c61a0c1e082170a9e4b9436a896510b21f6c8ad8a1f011e500c9b042f7842e1b543c0849f16120f4c17b449f87824b943c487870eea153c10b8b0f16122bcc586922311262f7441d86b323a618e458542f78a9e085c12b873b17b90a661e08a6316960bdc18e854f053210ec24f484b96aa0b8c584483f95de175c2f08bba8cb72cbc32d8b2b0bb2176c2ee884b1671196e41f8b390cb61e0459b483fa3922cba32dcb2f10a22ccc33f883f0e2a14fc59685bb0ec6221444188491016175459c85d31652196c4328e2e8cb71ccc432865a90a32cbc8e487851671212e59492e714bd20fe5968b350f062ce42ea8b2e90730eac85f481988a6333208dc11b021d128636383e705e64c3a1c7c5ef006d0a9613484a10cf50936121824c84a309441c782a48fcb1cec8c747aba01e3d0a3d4c5ff1bd51e861b8941106b21cec97a4705802a38822dcc5310f8113e62dc84930a2613e235ad3af1109193639a94108c6b03d401445f594161e0450645b1a326206a2ccc6730cda035443a4593806e164c4d585d5133d164e2c983a70f0226a43ae859923d61efc4cb83b7133116663c089a90b260e9c3ae899b075a1efc4cc45938f0226a43c28783134a269c01b867f0e2a1d94442883b0e6a0fac92e91b3133a522c4d14005800a164a055c0050155161600287a881db00140764539800a1e8211cc00504710a6600282988a6f00144664465800a11921a0c00506810f1e00283c682f300140bc4535800a404a12bc00504ad14ae002902a8a530014326406b800a01aa28ac0050a5514360028ad88977001478a44b3800a355220dc0051cf9104e002914a880f00146504397800a3f2a1b9c0051f3d0d8e00284b28583001416042ad800a0ab219fc00525190b7e00294e6858b001479542b3800a3c9a06ec00501b909060028eba83f7001473241db800a37f20d8c00524c106960028df682a700146d8410f800a368a051c0051b2d01a60028d9280a700146a64051800a352a027c0051fa500a60028028809b00140344049800a342a023c6011ecd0116002855b0212422a021c7150cfe1d8c441880b110a20ec424860f0d4218e44c38be90e3e4cac3a0801b04821b4409d848f25b2213c3e882b303f6087200dc6a10c7218448fd86d080271cd4a4d84010e6a005c5518a6127ee2a7400980198f062a82009c6a7002e1c5433f80370b922fa43b18591110a220c54b88491016004a00bc6c90eba0054973946b07e252e439a840123aa4ec418683710362038ca08927f0112139c19f841902261544296852f1cce1eb430a40138a7e41a2002c0050f020b7c897801b008a038a002c2df225e006c0718013000a005c16f4005a25e010c024800509fe006c46985d911a1004e897801b05be013c026805100a6004c00a88d30bb623b2009c013003101160218049000a13fc897801b034a25842ec894c80330dcc3c64017821e0052002c013009e01340288053000a14dc00b81f7240e011460b4017802e004c29a86990032001400d930d0e0a239404291e08033006c02388d3009e01440268053003223b416f85db01c5011e00b801305be005429a947b002e004c0ed40198026013402988190a6d005e00d8013009e013402880530146005c4728c1702a5005e05180470032005c0b48153800a481a023c013009a014c29b80a3058a0014284801b05be013c023804300a223ac47688c902a619fc35183b3186e33a431a88c2858b004c40c40a3802614d402680530a6e142400d82df014620fc97386c311ca23ac461836d20361eac46040a3800a004c479878c808b0b7c027804d0092010c0fb8015259a4372002c0050032005c02283e302d1011600c8005002e3402002c005009e01341f481f6800b013c00c8005021a028a002c045058a0fa400242c5802616640edc5cd0a6900161ef801b11920b7c02283c9058a23ac1d98153081a103c002855b21e5011602280a388120b12022c40905be013400b809707be010c02284050aae076c00d82df119223041d7801b0092) (ReplayFast.packedGroup 6 0x30243dc87b50f4a0a5c037816f0f661b8c67e808d07f200ac3dd87ed02e645e496a925b00160bc42528f0b0d924362046c0d5067224a490b801522f209dc146829f213e491c046904710263c242528532852f08ec11e83f9125205ca065c4770f721ecc82486e30196363a145c119080a034414b87ef051600544124297996205ec695428b863e0a5c04b828b05921eba14bc41f0809025e04b841f023210f404b82b906b10a2e145829707190ae60e587a0852f0bd40bd91411ea9025e1cd8439023210f4202833907f20cdc1998ff50232101419b86ff06720c7c1ad80670792105c5ee817325aa0a5c09b82b9012d0e6e08c843d080a0cdc37f833907f208ec8c8831f0db606741cd83ee887b046421e8405243210541ac443d8232005424a443989b63b821fccedf02de36521f7cd6b02de3a0a1c6c38d1ad50e862468d2c873703ac09694a6871b05ec746433f8e6e2ae20c6cfd523c5046642f818d083204647d6817b1ac506367148d7d031a046420c885e86471dc488242f59ad636846be8db304123692151c067006d04e609c80cb0a3505f60299380812f495c3ea8976812300544b7408b8eba2cea027c44301164234027844301221c34151856081231a54221920f211a0244032805d02fa194c3c18443012201740be908d00ca1a5490786530b52013c09487110e8a1f4c04b417da76a438495e4097809e110c4068ccc8123013c34a8443241e42347c681052766499404890170872533c95e801f012e186c406928909fd02462218695211a483c048810589161494026409188861a549d99265020a1734846849901221204327864b05e90246221869527663e34109920f009a024402888790d2a4ecc37c87ca809f110c027808b8df24ed2027c1050aae173434a8443241e42347c684a502fa122c29284cb0ca6013c0268127021604f40a194cf242e0c8c3af8cd507a2469404d8d2919ce344467f8d1f19ba32b411b847301150c8e7c6908d09161a54221920f0a4a0134085893d0aa247d20bec443020a3e3434a920f276605f47d9908d0b9a0cd4191861b24ca154424c91f50cde140a191d26509325284477864f05eb1404361878c82fb0174085817d012d041634a8443241e423424c84dd209a041406d80970916528400f86530b524bfc085856485531afc281429b86ae53ba0dac2c9259d06c60d881b9036a37420d8cddf037e39da0adc2330a7e1ccc3ae815b0db61d542c3415b87d608cc01a87830f0a46cc01b815b05620aa494081b1248641e405c91550c36112c14d83d50fcd06c639983eb0efe19cc1198781006e056c154853f0b5a1064210910b206a0e8469c82f503620cfca5442f58ce60e8401a8ea7162a39746ee82bd1d650b7629f910d0b0d0aa60b283150a7e33e2148c6db29de161a130c53f0db60b720adc40102b61e145b0415b82b608cc01b873321ea2d5432d85ed07ca4a045a0415b8e66056c3c090f516c9056e01a93f70e6643d45af815b0d421ccc87a890712060ecc1308bd1168108ce01a82a9002900d605082330e661d74403803484670bd440240a199d600d401b94b9100900d605089f50e0a00d451d867f0736384c14887b1046630dc5204233814227d414887b113c60c2c38287190736384c01a8a3b0cfe0c8c4028733087a08ca191c0a113ea0a443c787b08523278c3828035147602841cd8e130522370c442883b10920e3432e849f1376098c33f83ef0f0620ac1c4821b26ca415c51c4291871a198432e849f13761c144f180a10736384c4fa8035147619fc5208dc3237228e43919151052200dc402853b28aa048c3e4873b0b1a0fe47ee8322871b127c4dd870513c602841cd8e1313ea00d451d867f071a29043518dc30de222141ec91b9006e201451c87c90eae28b21c6c0a113ea278c185839b1c261c1401a8a3b1b8621f47d085eb0719127e24f8a410c2210043d846118c22164c05089f50f1f278c3828035122228ea308c49f14821d7430885b7006a28ec03392e70e66102c503854b8a7e446c221854b0ab9127e05089f504ba1c144f1839b1c2600d451d867f0d463e2c24f883510fa00dc40280ab0f9228b49df8a388c2302844fa825d13c61c141cd8e13006a28ec33f888b0bd629041ec8835006e1f5c40245eb81420e6c7098735087b0f4c05089f5006a28ec38288ab115a43d43d883d50d4e00dc40292e7236624145098a3904c20e221e2c72d0a7e23fc8759218814302848ad82f5944217a45164035806a1e145204035806a1dd480e40a1a2b6201201ac80522b600dc05087b107da27d42f58a41145a20141cd87050e76048c05594b90f9228e44f18e130e461c6418580351376514417a853f0fc608940f540a1878a17ac52089f507ae201401b8705087a223c05094b913c517ae4fb8036896317ac2ef8a2c881741fc01fc78327ee102c89184b1007e0e242e98a32807f159c25286110e0a22ac51c87f9007d184629f86810c22163c40a86390e3e4d1442d880b0a3a1cfc38b8cf9061a27aa308c78f088a184440ac5d3145d184638f861088171b2425888150816288240ac5d90be62012308c6810c72184440a9344907b0fc42c947558b422402258c8531436212c4298a1b107a217450e886d13e212c43d883d72446224c50984f9142112c63aa89b510ba28744298a1b10a2)) (q (ReplayFast.packedGroup 6 0x14fc432804e843f4b9c2eb8592843b1e0c4ff420b841600d43ba85d513e6456c710420b806a173410585d51469082e2588209006a1dd44dc8a11076220d42f1859301ba3882104c5d5006907e686d804e83e307244f680350baa27820e7c0dd0b2507260e489df0f021e143c189eb006a279c3b58591039e2fa44f285dd0e621af441e877e839f00d43c094e913d507263c087850f0627844f5876b13ce00d45e889dd0b7617840e3859328d627920dbca0b0816291a0d9c53100cd067e05c86b910e904e63058138833b20643ee40178336005a0cac75d0f7d062e196837a8017002c8b34173802a121a0b7d2c90ae504f62a68cd281cb0cc4072413789362b5209ac23300cd04be33b8598825b0fac326412b8a7e1f8a08cc1e70391018e39a806281e703040794115862e0a4a089c1530b4504462a083908093012437540eb87560652072c70f1cd5036606e8362819f169c2d4804c819748441f9822e818f110429493fe81872a2c1d68ad0816b31b462585e5190d025e5ee83af246102369528f1680b30ca458f404189d2296a015c67d1d7e070473a400b80160ecc1d78b1880172ba41dd8bea80131c741eb8447279d000e0008ce50006147c65e800319ea067c33b866f0ebe102420b8d3105b6343c15e8a5f02ae298a001c75f197a19dc3378411084210646988d0f05b634ac0db82bd0716297a000c00b000246fc001800900561054081402b8002002c8df926500120f2420c9219043d002e000926500120f2400a400980060004932800903ca062c8df800b00290026001800124ca00246728ea5237e49ac00a8d172972169402040098002499400191590056002400a94b90b4a25b4020c51101622fea004d1bf1f021c1c6988cd91a564aa400481b308f500ae0018001019e00ac8df87a70a3d00ae93280150396002e27383710529002636c833e800700041f4843e8003002c0018ea50232000400a8405066e3af409b83391d5608ec6be80c3063e066c1b587f70f8a07c42048ea519ca180430181dd1dae3b5409e857d21f1000e0048001002a04640a180d1001633943f781cf000639e401e831f1afa00ac09680590aea15bc7698ed700823cdc2ac8ed504623b4406384b880b339e40968365063e066c08a8359282a25b439c87bb17f61fec058836b011208ec7554009800200540058ce50a61000608c84950001000e20f8ebc8003002c08c8ce50db639e46be8ea5080a016418f8339066e3aac75e808d0002000c0b9827d00123b3416890791daa08ec061812b007a00ac672925308ee3b5c04b90f880070b244464001811a002c08c840500b20cdc75e83391d5608ec18f8ea519ca1b6c73c8d7d00023b540018ed721f2025c75b80d3048a0b2439c924c812f08ec061812b007a00ac13e9253001211ac23c8ecd1da63b641688579004d0006046800b0232101402c83371d7a0ce4755823b19ca1b6c73c84f51da615d406a84e11afa3a94061812b0006000476b846f028e0e8476c408d801604642028059066e3af419c8eab063e35f47528ce50db639e4095803d1d62025c76b90f9011a02d476a84f51e263b4c2ba8115249e1eea05ac0b508e2156476840b58476030c0159252811b07e473c823b1d4a030c095803d016a3b54046846b08e23b4c768857921a902d667284890169025e73c8eb1047635f475280c3025600f40158003012e3b5483c82b112ee1f443cb846701b1025e0fc823b08ee023610e892f0562223475b40039afa3a940618e79025600f401584e100063b4c27a8ed51e26032c4004059801635f475280c3080a046467286db1cf200ac02c8021003a05140868ebd00ca051c76b8097011a339436d8e79025600f406c8ed50c160afc2b8856708ba3b4a06ccce501690236270808d00063b5427a8ed2812f08dc11d823d1d623aac4948eb680b3002c6be8ea50186046467286db1cf200ac02c8145021a3af402e814701663b5c04b8237047a3ac41648eb6812f023476a88371da618042b8408d825600f423b860b0ade1e7202cc11901ca002c6be8ea50186339436d8f1300b2002c08c85591da2101467290f901ca1b6c73c8ea5007a35f40158747011a00dc3018ed5012e3044769856708d20722046c4050232002c67290f90e8e156476881471afa08c40078ed509ae12b45498a6f06ce023202ccf131cf23a940958ed70c0215bc9458058808311f40204097891215e4020c2150b5618ca005c00b008204d2037c4f7059e166440940418822002a017c79b28b22f4a005c28b08320464145800b24320cdc1998339063e025c8c8811107f21bfc017829b01b201bc09d80eb0b023c2c20b804108da45e496a879f0f9e082a075c29b0db604f41ab811300ce14b406a87eb0c3901be0b7800b0232464436d819b0516486419b86ff063e483420b813702e645e491f400b851610640ce83ef01d601bc06c812f082a1bfc0058c091b1e1ecc3e1920d03e2105c8bc4111852e023620a86fe80df025c14584190232105437f8297012e0a2c20c811923220fbc1c1841722f205cc254854d028e03ac0ce86ff181208243dd87b9063e1fb400a810d00de0ac416982cd05de0bac13b8111242e1dbc1fc92d50cf600dc1b0827d213e145c6ce406f803a52cc80a400b8516105c04b828b083204648c883ef007a1bfc09680eb033a) (ReplayFast.packedGroup 6 0x17c4764861b1f7907163c08b1b190a47a400a85d71599001615a8ad30626107400289ac831b2f34a5c8a8a81331e043c48761013217d40c68015152a302c2eb8c12831b026460580990eb6304c2e885b8813302640c68c85149200540d3cacd017b175c64c40998d32173497294750812105410b8085220a4864168408d8f021e1c0468a4d0f0e0e242ea87871466023605e80990f0e02343b5875b034e2adc2f385311559069e3c380bd0712175405e8787011a1dac1c494b905ed064e3fe84cb030506362e6947a82ff0fb436380b12592069a05ec7810f0e322404c8acf011a1dac1c494b90ba231ba05bcecf1d961b3c75a40998f021e1c1c4819b194902363c383890f020c7c00a8ca480f30fa401f902c809300fc396841f0822001c0f981f50b3e1d443968d0700921c440eb40598a1600d201fc03f2972005420f84110832001c21081f303ea016487882d107424b943c687bd20fd016601f94b9002a00d4169841f08221064003842103e607d4046845321e21cec0c6835d02063f7c04c84ed01120c5c3d880591a7601e415e81e32506094462189b90baa271204cc2d1047644f479b408da97200fc00a907e807f52e4169801508221064003842103ea4b9c9d189f70f023dcc3d886670ce6023405e80b7013205441558f93036e1bf438c809b0eca21f47d093f113f200fc4f740bda5ce1ccc20891b3000e02f2046c733082246cc9738007011a05fc05ec02105b902362088f730ce627dc9738419000e07d4978808d017a39345b8417f8e6646cc9d180b704f20b720bcccf10ab64ac203cc0ad02f1001e0918067000e064c710400780ce072c0e68421000e0b5c03c81c5002a40cc096827d246205fc1c58419041905fe6e38ead0586376a003c419000d030615e827c800f07340e58421024604741ab834d00ce05fc0038225038214d4060840717f5088e33794408183048c23e8456800f0734091806702fe0d341a98357023a072c0038227045614d410b833d044618fc060847f21aa2cc486493ff0f19030694c86310cce19bc833829f0aa20302111c6bf00d211442834007869a048c0448007042d05fe1a68401236602240038015032501e617a801506e2071417a8015206610640e681cb084201e40918067025a05fc16b827c82ff04b411191e9012d01e60918078818351d43c6407985ea005420c81cd0396071421081f303ea019c186824306760cf429a81fd06ae0cac31e8051018201e40bf432b991a463c5fd80d708fa445a060c46703fa18f4060817f013a031c8468329846e041481d40c1863e18f4028854d0aa605fc1e78093140a3d047048f511ed63d9401d80c1047a00c430942f5806a064c0918e2083274b9c0c981230d65064e2ec85d1142105fe0bf8ecd1b6605ec7aa417f8326369c0bf8d768327064c311427da38e09f2123c67904e609c42594243848e090c19d42f18b261ec47c983da85df1c1c485872900d50bae00a826485b717242c942d3802a07c20b7c6c702de14e20e0c31727f906c60d881c1038606ec6e642d18e7645841ae42cf84c60aac33487f085733c9478f832b1e9d0a7e389854d0ea10a5e7df814501e20e7a10cc0df29b9028e10c83010842105c20786df0f0a1bb42b58297053e01ac0518015243200dc18386dd01de34d2051c4210602086420b8785053e01ac2b5810b21a21104051429f852e10841808219082e15ac20781470526019c07192f5060e03bc2778fc2852f10841808219082e15ac37683050a5a051c14ac0c7014508663c486e904310a4e2d0859d01450a363c48380808f011c7808f0285170a2c61585d118410a2e2ec85d318a509f64268b5c84a7034c1f990c6848b048c8f2801484771cec7f84237a11a110c34a903b09ba122c8d342098412271410080350bae174c9d6420984120802117c9fb0762292a10fc25309b908061008a3504761e0451b4201847628dc3ae821f143e14fc39988070401087e10f8a31046e28cc38a823b146e26e4341822f0f6209f49738a11006a3e448ed8244845f26e410f8a31046e28cc11d8a3705160ec41db822f13e50a2e171825b0e2a0d24140427d847628dc13e83fb26164454a67427d846e28cc10f8a310e2a26e434189f307621d94441880b048a00d211dc237043e082c11d8a1f0bb600d211dca330e3a1dd411d8a3525ca0154a3d83a713e607c4a7c87d90f6108ee3ba87610f1908de11b8a110f0612c451b4237846e00d42ed8a1f1046116c027421f843e082c97e421f8f0a41fa105c20b043e28dc3c2821f1372173451a8035047628cc2db8715223e220c405888510761a1c1058a371462091450f8f9117a22842122d1c31f5108ee105821f046f1e0c51b421f8416087c11b823b006a1d7c2988e328477087c7c48237841608dc01a821f0ba2456c5154237843e00d41f285d30ba208dc507853f0403110c7c6820119f108de973863a8463174c50b422f9f1207c210fc5cd045e082c52780350462087c50d422f845e41fc11d8237045e00d42db824504fa1744359427d8bae164c1d8853f04fa174c50c427d8e661c548a38885110621242e9880b27621a7c35e86b7142a41a450b4245845e00d42e989b484771e0c117820b006a174c50e4237845e08c44f842338f0627ea118c5d3006908be10580350bae164c97383511456)))) (q (q (q (ReplayFast.packedGroup 6 0x17da0e5ce3d233a108a0e2c0050b9d058e1a592f5226d04ee03d80ef02c501c615c8d1480073424001404b901620ec424868704ba1e543a986a10e3e18e43e392b32266197c3a0873f127e0b9c174842700e216cc236813b092e012a0d9ca010816285a0d6c0f72625064e344846080df01bc16a41918d86203a0c6c1930321060e9738a4882ff17243b4417984b61f7c253828482ef1a8c3b986d0811b0e24046859302ee2b3c00985d3156d05de1c48775194905be1b8830d0e720f9c9a540398ece1da437a86f70cb200e41c940798c0601e20abc30b0e2e21a20a6c6c51fed037e6fd81c3035e378a05bd2f52275027623e918a813300143c64097829a1d3c4ae40878aee1f9203cc6011c210156002820b0b9d00fe3a682ba800b015403c80050eea085c03c8097007e021c042873b002a1d6c29f86490645021e03c803f002a001404387891cd1025e00280870baa1e2403c803f002a001404380970bc62a0204bc005010e01e401f80151cd20234002808700f200fc04b83ab06161c745d1801502ca1d6c351923314c6176c553853f0e7604ac3248fb5128e4ac429f80150eb61db404c816f1325026600a90650866024204bc0150bc629ca047c19d1565021e03c8087007e023c3c48c74811f0bac0024087800a023438e86a3007e01e400a808f010e0eac1328b94811f09945e74087802a00dc2f787b7246501e6002875b0a62487c3ad8531000a1dd403c8067199901e600285db000a1d6c29883cb22760dc49728789007e1e1c1b792b123d218f42ad90672192186c7de809d00f2144c2ea8aff011e0ebc6d440798eea314c58184a318f900fe02a80050eea075400287750f0e1d6c043821707d200fc39d81230b6201e2043c0050eea52e47104061806a17545184005800a1e0483f803500c200d451b85d10bae073c3594061800a1e0404b89c5010e1ec417186a700c207c436a89ff0752097418580990f0e517c42c87ff238a0e4c1ed81510b2601e471940978d261b54002878113fe01840f8830b0eb2021c04c907f0d021b243c38a37006a124c2e885130d6614fc04b87b10d4e097c27c880310d6164ca4c92ed11f6291204bc3cd000a1e0404c907f094a1282043c789000a1e0452440618f02001401a8a370eb6174429886b280b706a46b34005800a1e0402d87891931016e002878118f61b545f0809900b62c5c2e085490d421a946318c9308a630ea02dc6d500c200140b287810c5e00dc5f0805b013212943ad83cd035a0eac6668531174d0186002875b0366005202dc7870daa0014030816500b5018601f806680b700143c086d508321e1c7f58c7b0f1232645f0841108420264252910b006e40d496285ed1876016c030869b094240c2030c0b7033a391a02dc26717c22c5c8ab8dd9075e075a002c7890132171c3c086d50eb60014344808700c22fb41d7825d012e1db43b880df190a075c0cb81570b8200543f08d750d3e0a1ca0f820701de016a06fc6d50f022fb404c8277094a1d6c9c6869f0b82321204bc0050daa1e040308bed075e09dc04c85c7094a025c501915725f6037c76381571909037e3c083cb081200542d68acc812f001436a878100c22fb41d78099010e171c6d683cb083200546c781e71599018604c8005010e09dc2e384a50f0e144c0e58061012e257c94880df24ea4ac420c920c81bf001413b8099094a171c04385130396018404b92910daa037c3c086d51afa1c9c31740979b6e3cb48ab809d25f6017c02e8b791f660ce495840618daa025c03080df8e4e0592030c0970a7e060c04c84a50f020184297808d000a1b5443280df0c721b2c63f85c10b15037e29f8099094a1e0429788650ee2001413b94d712be021c36a878701be18bc8328d7f17b2122c0bc40df8f0e01e204bc771000a09dc03094d7013212944af808d010e1e0436a878724ea063404b81771f7a037c0b88591179a31641d781571ae905de6d790c90ab605da04bc18d00c2026425287710eda00140c182e304ee535c2978099094a001404382770f021b543ad8279234a059404b827d1b5e2bf40bf418d81321e043b8876d000a060c171827700c2535c252852f0daa1d6c31b81c52192120c2ad843b258a02445ec821302ca05fc13e4183800a09dc03094d7013212943c087710daa060c0e68637170a43242428d568307001404c87810daa156ca3381cc80c31dc43b680990a26001413b8781094a1b543c3875b031a455c04e92fb271a01840c1855b03c6073431b861683c71a7c13b82e303e617040f18b5c83e70b940f1c6c12609063604c8513000a021c3c086d51b520ebc1da8bd716ee17442eb818c8397081c04c8513000a021c34482770b8e1e0425286d50eb607140e6827b0d264e8421884b510422184368869f271a075c0e5801483af18bc0b293db1af9073628980870d12171c36b8859103a1f6ca4384b717ae198ca1a41cb8796026436a875b0d264ac430f84310ab612d402d83431042107c4308bd90da21a7ca0f41c58c6e3fea002c1c50796072c00283ce83971e040e2875b162217442988b06838b07143c08015039629742eb8b1083970f3400a878101321b543c3862f02ca072c2d78a8a8397005428984a503962aec5ce81e707563a645df8ec28397005428984a50ba2175c53d8aaf075614fc761852f10ca) (ReplayFast.packedGroup 6 0x53c0d98a170f0619fc50c87150e42164404f87651106202c8e1873e836f4b9c15580350ba60b2a0a7c5d90069006e01a94ed13fe4db44f9821d054e27ec0a794ed13fe4b9c2c982b90cfe06dc2dd942f110a006c2ee86b2803720ec42486c308a6162c38f801a854f27ec0a782b9093227cc4f783370ba2144c359914f08a6162a10ed4ed043908ce2c29042836f53b44ff82b90e2a08ca0a7d4ed13fe08cc4f889f3078253b44ff82b90b7627dca7689ff057227e4a3581c70b15027e0a7809f00c607c45918200829f018c0f88035029e0ec404f8b230411053e2e989f0813f018c0f8814f013e102c1bd83b123d226ca04fc09f006a018c0f889430b260d44a5c86b2813f018c0f883a7013d05de9bf90a8829f1b240db806303e20e9c04f82a704a1027e973819480c7027c1d680630b16053c18b89f30baa02820a7c14f13e251ac2c985e10069053e22980350d6617444f9409f80c60c7c04d82b5013e053c1f58316829f0f4c15c830b24460fa48dc888f0b261ec43ff886b0595027e03182b5063e026c15f91b905720b2c01a87b1029e51ac940859302ca0aac17a83d5013e377c28790791d95053e15d85e90b264b9c2e982aa819b110c70f82c10ab9018e31c80cd054e0c5c0a78365064a0c9c1f58401059600d4310831f0f62018c90c81770246174415d41778572164c0b283d505ea388a0a7c0cd054e0c5c15c830b0eb21c7c31c86a10c1e1c5c8ef886f0e82086c438886707d6111416580350a7a175c3598fef0b25033638b867f075a00d4066874110e21e44a758762819b0eb406682bf006a1d743a9871f0c721a84310831f01361c5c1d38365064a0c9c190873502ee0b84211814f069e086c197898706ba018c2db85c504c61b14167897109820dea1a7c82b06b21ec409f8007299a14120bbc67f0c721a84369917310b616dc0bb432f8c1e086c1a986250e26211429d886680c734bc0318359049a092472442bf8e7a02d20bbc7530e3e18e438b831f108e202c89993650a3a14ec10d858f0abe48641ac40cd875a2294451867f0ea61c7c31c86a10e2e0f4c1f58317244628f446a8e9302ee24ac4188891046a18140668369064215a415f42dd85ba456c15d42e585760b762f382ca85af4b7c90c8128854f1cf4140c775016908ee8f58178845f0fc41b8896d000e108a0bcc0b5071200b44e086c902f20f9439a8257002a0e3492e85e115f505e61c4802d13820b9433f8ad70d922bac153838d25ce2bec2e9832e805b00b405ac6c9013100b61f5802d0e6a0e2492e8b450ba62d62016c73507d609dc36482e3005a02d412b834f045d02d63b583a9076e05e2016c3eb236600b405a825b0d4e0b8c1f583890d061b243b581790e32370c1408885040e20ec7f1883328be18dc39a925d26f22fe20bcc2d705ce00541c684d320524d7c20c8417217a037a05ac6a705c60e243648759005a1dac05a823b0c1e0e4c1c683d5238a200c41d81791fc6470c16e4393802a0b9a05ac25b0d4e0b8c34186c9253e1c64488888505020e3441d820725ce20cca2f8f8d17f100b6171873507d60e243ae827706e24aa48c794110112139c78e88290db614fc92e8551000e02d41c1802d0a12105c303431184be0f5c3588776854f366c15341db86260c440ed842908250e4601b82db285d0e360468c4487170ecc2c943838b920d821c0c591011a13521b0c361066d0dfe1b190bd07490dee1bd8bb9176617545da4199862606621bdcbb506fe1f041bd85dd14f90dfe1bd8a7d176a17845e88bb086f72ecc9738bb10ba62ed21b7c025003a0484774436d9fb200dc63a85ed18690dae145866a86cf47548e6809885df1c2c3a382ee86c709b487340418d5e01021b0c0350b7608021add1ff0389095612a8d5e800b00141bf422f800a08ba05ac005016905ce0028172836f00140db4041800a0102009c00500250d3e00284aa8137001404d418b800a062a1a6c00529450d2e002836c868b00141a24349800a480a196c00506590d1e0028e8083a700140e94343800a2c5219fc0051751002e002800a817f001405f433b800a2d6a19bc0050ff10cce0028e12865700143224323800a41da18bc00528f90bde00294b485eb001499f42f1800a441a175c00521410ba60028aa285cf001452542e5800a2c7216ec00518290b5e0028bee85ab001464b42d1800a260a165c00514690b0e00289c28577001451442b9800a27f215ac00514850aae0028a1a850f00145234285800a2ae213ec00517a909ee0028c9e84cf00145684251800a293a121c00517bd08ee0028ca2845700145b24227800a2b2a106c005168d07ce0028c6883c7001462341d7800a322a0e7c0051905073600283d0835b00145cd405b9ad2068c02d40c3800a030c53d405d860e066c3e686db035a44ec02e41ad835a06bc0dd8e98835b3bd40d18ebe80bb1f342d6819b237e017400287351ee64d7c92e82cb1d4e026a02ed145000a026c3e685ad03360c1c0e681ad0cda19cc1318875256e01742118347039d06b6002809b0f9a16b40cd91bf060e1b6c3fe81cd150a075c06982f305fa02cc178807f03c613dc3c680a10e5e011c1e381ac83c70014821809a83af001404d86970555073e33686730cf2098c09792b709fa108c2c0834f24f507360cd85ad22fa1f3418386db0ffa)) (q (ReplayFast.packedGroup 6 0x167c32840899f1a14c4846824f0e7614fc38990d706323ed402984430112158485d921900ca4b7c32984590c5208ca044c73b0a623e34846824f0a7e1c4c86b83191f6a014c2a584430d2a16742d08d3d009a090404a826902fa19ec7e386bd257d005e9d1928102464e6481193c90786017c00b84151cad00ee044822700761c9c1434089839e175c16a403b839e0b542e881f280674b9c1b540218ace1eac2ee92e71569005e00f87330efe1b14940808923661dd400b80a1217a00cc02580370ea607643c181cb071a1c54010850f158e29a452c825b0d0e1e8c44284e526ad00860ec85671df2380c7b085fd037a00ec2758f5f1eb2155c2bd8fdd21fe397c7448f571a66008409880e703da11d40c08119242a08fc79e40a18f06056c0ec80892366072c9cc87330efe1b1494082990e661dfc333853f19da185a00bc7330efe1b1494080890142005c0ad40a1a17a00cc11a4017a5021ccc3bf86c51c864a040ec91b30f06072c2c7842306ca005c3018eff0bf6311461e81e30e3e1c548b240178e661dfc3629281003e066c0ec91b30f06072c79e8f611df23d4c064823f0bfa3d7c2ab85551cbe34cc7ab813108ea005c4a280f31c5a380c3d68180802f08fc064819b02f2005c31c8941209500ce0518ef50386379200fc0a101124a0400f87330f5a00cc8d9935f2732148499e910c8143022400f87330066161c07a935f0e664a043d693991f3500ce388854721da4d3200fc7330efe4a048d98ea700660284010801f05fa1ccc3ae853f01964e747ee845f09024a1c813833505f1032e2d0859d021d02868d980890e661dfc3628ea7083a0bf4019867104220284880815305fa0bfc0878f37212618d42c640a182a61ccc0448587273a03d4014844d0235022602e81dd024601740ef80a10112345c15f408980ba07748d984010e6a4864a08808909cd01769f08f7300ba1b0c1b640a18e6a430a02ec05d0eea012c7b986c30142017400c91b301961dd40258037026f19fc442883b28de18e42e98ab281c30d2c2c940a181421c54065c783071902863ba839100950166038840f0842028497380e1242208e418e802100b2032c0e2805500a6104c2a0843705fe0e5c0b086bd09be118c3bd8c8d06b5032e20780e1063a08e4050840f0e6a095c8518145031d016620780e1063a08e490880a1026a01c4973842127463dcc5f38545284e107433881f1021a0584065852d2126043c96d817300b1032e0e280550196043a070c40f01424b9c210809f2746390a050c071026e04f404f853f0142082c04c859f07f9028609e809f083a01c421080990142167c5e481c501c214b209ec13700e2103c2108239027a05cc0e2809905de167c1e2906125bd05ce01092150416253c21b80cb099a135a09ec137081e484411c831d02e60084038809900aa1d1c09e841a82e704dc210805500d504de17e82ff026e033c20e82f3081e01c49788fe1013e14fc09190f10cae040c0b9413780e20262065c53f089a04da038c41700e1028e0d7940a80e3103c038878505260c0405184210142107490480550a5901c606581910602103c051809f24224b6c0f88421006a107402a9209199636d430480708197028c2078191013e0a5c18192190195064620e9137060a042c14a417b83a206d20b9c2490612009c3168395044215fc8f34161a376489209dc4e3049a3c7205fc049013d02ee2c28f46808346fc2e580410ff902ce204830680831b6c1d384950276058405f8307016602ec0b98c9d008102ce18383a701a62c4c020841d01460bf4179888d016601f40e2869d03223f1c8e58098817f103c09d83a702c202ec05f825302f502fe04d80bf07ca0b0205dd1bf1f1e3a9c0e288110d3a02ec224887482f704ec0e28495237e0e9c0b0840d0276155c0b886db041e0d0c02081e700b605ec2ff8ea1099201ba107d1bf1f1e3a9c10788111e8e1a74097804484a746fc18781c50746156c336806f122d058624a83a7058a094c03d80ef02c2108c63b8fbe84a701ec07783a704a60582162c07b01de340209dc495074e46fc09d840485830cb42f18172857f1ff404f40238632008c39d845309390a660e890bc850b07443f44267951629ec52e87190341097ea5c809e834f0a640d38c8480b301646da404b8096099a116c0010b5906861d881a0809700dc2c9804b044e0a142e9801280971b2417b4019a2fe1e0c2c9801907ca08d454b803700961b241c08aa105d217245f4822c846b456c00c404b953e00dc3c28aa480330ba48bf804b0e2a0062025d17f0f0a2a7c1f5803705d20e44441880b00962a5c3c18aa11f5218e4116d1b31539012e43e8fa114fe012c530825f22fe1d7429882c114e1012e174917f0f0a2a7c33f875d14fe00dc46788cb05621e0c550871507222214441887d1076202c15f8fa9152e14c454c8a710b760c2c1d6822d153a1a845f487c7130e012c36885950b2e08d428c90c0857f45fc3c18aa10f0a2a7c31b8639057d08b629f86c1045a46647ba848108b20acc33b826f05890b0654c897f0b250afe8cc8a9c85732aac2e88ab4836706cc4db409f813e1aca0b1c30d0e5e0de48a9887f02c60d7a15ac593054f0b2c10ec5d7006906de2e882ca813f027c1a880348367179c4dc409f806a027c2ee8592813f1e1401a81b725ce) (ReplayFast.packedGroup 6 0x105c8a24047800a105c0238527000a1074857404780b23e2400a400580ca0fdc005806105c60ac439a807324ba1dfc8d98673000a47ac18a839d074a0dfc0c3841500ee44fc77e804705462c042f98af880ef42048d9873524ba0ac40ad8047233e21ca023c047057a01e43d48de880e701cc908831b0e6a0d52002c2b1001601843c1823b1f120b8c00a91eb026a001416189b5038e26f2039c7351c1a0ac48d993191cb10016002803480c30184158806503360fdc18a902906fe037a032c41926bd018603080650016164c01b85c90cfe1cd41f28783011a1c5492e87630d6a0062032cf89026a4b9c005867f0d4e005416987190f0647ac1b089132012221441d8833143218e4a358a1480c31dd402592e722b63e2400a82ab029e0aea02ec6bd22410126024820280a71cec1b7403d8a86066201dc3fb029900e603280c680671cec076402f8e560942010c3ff02290076095853f00060084882400b805e002c1c3803c80170074005803b00a6170c0178033007100be005801d005e02f201cc5e917962f6c2f08bd1178100ce005801d02b200cc01d803910fa20bc7d085e90bda052c2eb83d318ba4a0461a4053803a066c005868d013e175c0ad40518b76170c01a403380a200ec01983ad076600741d3819b032a0722028c03b00660ecc02840338066014c4fc803b1f1207241db91eb137d014e0198051805e292201ec01d001617a42eb819b06da2f6c64d8c5c806700cc01d83bb005e47ac58d8f8905e100ce00e83a7005e066c5f68195067d00be00e85ef00150076005802f006600f49738051003a3e2400a823102b500761f880490eba00ec298801d002d0146019803d005e007c1d3804907e2005a01ec02f006652e40198015149200540304033806e00bc0d38bd11fb100be005802f006e1744555402f80661eac033401f87e2012400f40218e763f54148400b804200f43328c8500760e1c00585312972342455a8a3107b20ecc0178cdf08123372005cc8500762e5c1d6828318ea002c43e831116ae03742ef8c2a807b28c401d80210a7e47545cb8015068a2ad49bb91490cc900866298c7500420a2a018cf89077a0dcc04c400b80764fd46038053007a12640058f8d211a093c018804f0d7e0222018c073007a1264018800b1f1a423412786950422014403286530d7e406c04f805d05420a947a684652342024202ec70d0e1e0172028cf8d0422423412784430d2a2574082846501264eca01ec4990062002c0398f8d211a093c2218695022e07e410880510b5204a4232870d0a8609a4049881702fa022c8f5803c80a301340828095276500c600580731f1a423412784430d2a1294029805100ee1cf40fc8449019e013406681430aa200c49d9829d012e47cc19f809f002a00bc74c8ec50b363b0a04bd03f002a1bcc0c1403180a601dc0fc8f8d211a093c22480cf019a15440058073006247cc01ec09f002a0592018c05300ee07e47c6908d049e112406780cd0996014402681070286049c16f82110016486424c80730886022c80d833f013e005401780311e9a1c1c01e408b89e613dc94d852a807b0cfc01880e506a900c613b81711d823a6473a8eb919ba00c4239803d0512323c759407780a642347c6824f00a2194c35f80730932002c044901b013e00540b280768113022c0ff407780164864029908d1f1a093c02886530d7e01cc24c84492036013419f809f028e050c00a80cd0aa2017407285cb0572038a02ecfb901310146029800b00e6110c8468f8d0d2a0194245864f0c7e374c9d9804f021a3f0c0788051011642e2028c707053a130c150828f0746027c04c80150efa40d402e40259106444200ecb73075a0ec456f400b80e63e34591800b002200742a887f50eba009404c401d803a2c8c008800b00a201d4261926500a60aa402740759f1a084c2218695235205f432083130a8603dc07f405180a2014e039836a80a30044846848b0a122c8c02a801d00e6110c7c6869503f2013c35f80510ac2468404b805306620282029c33d01f60632028cb23009e1afc0fc8011211a142402a800b003a1a5438693a900a218f429b818c80a3448404c40119f1a084c846824f08861a54008911b0aca1c342a18051091a014c81d84dd01b601dc067804d1a7a3f1c5b440119f1a084c846824f0212042c029832880172c8c22186950e0e004433986790016087c81d400b80221c24385801d1646110c84685b70016022403a8f8d04262c8c221908d0d2a02647dc87cb0c36122c870804481131c6c31b803b0ada163c3a482ed18890046384870b1f1a084c221908d0112014c0848011091a1d24050c8270131022638386950cf601d43bc809880eb1d14846401d803a01cc591802583f20daa00ec75f00e6423434a80750c7e00743158fcf0c5243ac0d2867a803b01cc8468443077a0224012801d0212004404b84ba81131a547c6844300e6084c03a83bd061e1d7c0298247082619ec1d186bd02be16f203ac30f1f1a084c846824f0886194c69e848b090200440be8247082601d4a574073a2b614fc2218f8d011219d40398b230016028411b80550116167c40690db022e195c19c845f04f252e40178cdc81431d740fc809880e702243ae80730b3e0262039c73b0a7e110c86880730ac1022639d853f08861c4c298854b0112))) (q (q (ReplayFast.packedGroup 6 0x2400b81551072417410b8889070a53244068443182500660078009002e0d242e181550032175c17d8c63003a20e400fd05d1112444a00ec1650b8600240aa83d307aa2d9c00e81c5045a1064763401d811204ac3ee809300ca02a402640198012175c1c44017801e002400d81f106160064048801f002e1c641d6821d1466007451b401f8032018200ec3d90805006600b81f10036027c007800912221ec401a85e30bae408451b4017856a003e00a809f001e073405f812307d20774a5f81e9082e021400b80190046206a00cc3e902460774024873b278e017c9318415024610d422c8220802f01e402483e90e76048c06e80ab014a00840448113019602642868102801f005c00a8059001e00d200bc015013e026c169801f069a016400d83ad0032005c01a4019802a027c04d82d300b2006c1d6806305ce0e1429f8167104623fc2cf880d023e07141ad84290175005e1f480bf00360c2c04f842301220d94173812300921c5c38e94bf03ba07a40a8858f0e8621c43ff8f970bbe1ec405882aa801f005404f800f002a0fc407180bf002d003e00a80bf013e0fa402481230e76108c1bb8375001e029c0f5400f802a429a004c02900122aec02580090052003c8f48a5d0d0e00dc63b8a8b0b26271c443888504ba00745648757032e00640278a94803b00a40048abb0c42003401b400f801200a4007819d1591003e01480091576009429e8aaf22b600a4004804b003a2a54342800e803b00dc025800900522aec2dd8a7b007602440619111004a14f4557853b159e1c6402991c30039014e01b804b001200a455d85bb14f600ec04880c3222221f47d08883101622144248a8b004a14f4557873b0a762b3c03887190192164c31b897f0cba47f2007c03b00a600dc025800900522aec2dd8a7b0122030c8888885103e009429e8aaf159e1c7c007401d9106202c44288490e76006435591fc801f00a40048a9500f200dc0258abb0b76007431b800f01ee424400c401d801200a40488acf006e012c55d85bb0dc2163c2c981c50039014e025800900522a2c01287032686099a012c009005200ec0488acf0e3e00dc0258abb0b76183c53d875300a62a2c06181570049014e0148009157600dc8ad8c40807700dc0048029157617440048029006e012c55d85bb00762b3c1bc8aaf00a618dc7e24053805200245578037009629ec55d85bb007600a4004803700961c64350867f02ee2a5455d85bb1226221441d86d1159e1cbc029915b0b3e18bc0b28ce300d2098476b40698a7e167c09440538bfe00da01dc037009600a40048a7b1226221442486a10cfe1c645f486390cbe163c2c88177088a2abc54a853f0e760b5a014c04b00c21e0c0468715006e320400c93f7026e0e42007c63700e2012c040803b0a12037c95c4009805231dc00482651501002601b804b001e014c2c985c90baa298c0048c3701c22ada029c38b0095003e025838b011e02441f3802906e200dc3ba806901ce30fc39d80532822070400740e7805200dc0258265156e451c8f4838280d300a40b78110801f2214424821b0eea1aa43918627088a1f742038069059a02bc0a9800e811f00a40b78037009619fc1408593138e176c2ea8ab3097e2a9a014c77504ca00a4310808e81c319fc0484029806e012c16d80370222012c0838719021a03840e9876710fa3ddc2ef8019203e0f4c442884911061c8c354860f04ca1dd43a98a8114aa30fc185917b0d0e09744348a63109e14ec363848f001e09ac137802901ce13f2014c73b088a115431381fb0052086c96e40e78a121aa4391800f04de09ac363873b0096041c38c80370b064b342c6858f20b60b1c054812101d2143401481e508460214073400f8d8e1cec08a85830a0e163427e814120b6003c11282b2822b1b1c222844f0c4e086c15940e182221c8c354860f04ca043402581070e3200dc3ba8753068e2a04185917b0caa298c1e982f304c603843b3888511062124434853b0fba30fc36394530e760b64057821b044a08a431384450b0616340a08121001e14e2088c265156504368ad8775042d041e01b85d514e5037e21880f680e719cc139812f0a71013601c807301be013430c824b0075012e175804a820b02d403240318d9200c2002c6c9000900463648010802f1b2400b40ff8d920d9a005c19f001500e601c800a81f716fc005407180e2002a07cc175001503de9ff800a81e70a3400540f187ba002a076c6c90429039e088800a81cb4f4400540e3a7c2002a06fc5290015036e3648c48819f411c00540cd8a2a002a065ce8f001503263de800a818f1b247e040bda8a2002a051c92d001502869db800a81334bbc0054097a57a002a04ac6c901f1024e847800a81231e2c005408b8dca002a044c6bb0015020635c800a80f31a4400540778d1e002a039c68b00150196291800a80c31e14005403b8dde002a016c785000b134c01d80050f6240a4030800b0f060f9439a8f8923664d7c1d383bf073201cc032802d15ad01968d9877f0eea019402585e10419019633f85c900ca05fc5a1888310161c92039c22b1682056c5928389169a2d7c2178dc280cb071c2f08a6680770fcc39a86c500c20f9420b84150076414c0409011050a3ba2030d317000a1cd42b187f2808f1ec419d822b00a22d52002c047000a) (ReplayFast.packedGroup 6 0x48a4211400d802a00160068009000a0a9a006c00d04be002a006c005006a456c0db82ba800b00342a78004801b456c00c8035000a178c0044005800a018451b801b001a00d200dca3700a2008400d802f110a002c0028071003e1ec40ea8ff920fd007e00f8055006a21244e28a4d0e3e28dc00280710d5a064c2e98a0d143a032482880a2803700844e28687003e293430786210e2a28dc00d91150f621d8c356825b110a3f243ab8a0d009e287200dca37013e00d42eb801a804347ac8f4800a803f0014048401ba9720022002c01b003e027c3af8005222a0ef41f1903300b2437c1b891370a22249c211401f800a52e400dc005003e31dc00d401f870e000a002c00b23d6008c01287b10d4e07c400f80211b86221441d87df001600144e282e31fc60adc31b820726f200d4a2f8a0c804b002c002802503aa3fe420b8058804b002c0028023006a102c50e8a0d0ba60802011c00b22b6153a010c00b000a0b74128401f8016001401080230316007c1724023a3d6002a010d15b0015007e0f883b7001647ac0d9401d8116475a001c1650005003e00e8fb100fa033a001c01f0016000c0078021001200ac01185ad0052102405b4023806607140128023003e002c00780030db633343ee853f212e409c2c184cf03b601f427d402b805600940118021001e000c36d90f5006e46fc3fe84090dce497442140378f260022019c02b0006003c01180210db6002442f91bf0b5a44141f58ccc8057007c001809f005314c400540258e761cd46664023803e002c0078003010e0494666401f805a3334010800f00061b6c004801f062a40341ef894704e216b4039837e803f14fc010800f00061b6c004826d07c20e942d6801f0af6158481b85f9038a133c1564021804210648a240218016003c00186db0855000e3af870d00160084012800919221d743ee802109ea0084284875d0e1a1c1c004901d199a160c0018065010a147c2ab818c80431d7433a866f0ebe003c06b80351a8e338466687dd0ace138483a84fd0af6338c4168cdb02721294001c1c5066e000a007c0090042002c007910b00461c1c386875d004a035c6a38cd1037e33346598d4901a207aa012d0650432042c2b080290abd008e00780210016008c01290650432042c0a4833d206e25ac014c4c503890096011800f0042002c0048411083e06c40688495237e537419e870b206e01d40e240238832003e010800b007a00240078023081e00ac2048009196a46fc257800f00521a747c78ea700de0092015c02b001232d4383870d0eba00cc06b80ed0b1a3332015c0210012008c015800f196a00cc06b80d500ca0f9c05c4033804200246a38cd10352336a015c0770012003c20784af196a002c01e91bf00de10240148f8f1d4e0092014c009196a46fc02d85cb008209fc104402589b20e3c33d4023838a0cdc78940218ebe002480683df20a619b4339800f273606c200fc315074a19cc33c836304da04bc27e401d80fe13c47d840178792005a00cd4b90015005e1df800a801f0c1c0ee80088017003c0b2800f0012008c005801708121f348df85ac802f008c010800f0012005c66e81a319cd005e011800f001200842e592190016005c00f91bf0c19002e0058017004600943fe800f001210242d6400b802e008c01287fd039a09dc42f8021001e002420b81c51172105420481ef0f9a112c11e81bb035e35b470d80190922031409982eb0016357c0148061030e05b412a8477003a0b441ea90c0805309ec2eb81d680171a7425280d5098a3a742128e9f01da03e40054025801e008c90c8021001202cc2e54023883200840078009004606e40e184111d7d008e010800f0012008c09f84110055008e01080231bba034400781f68047008400b800f001206ec208802b1c02346c90c926b1cb90086199800f0012005c2eb802102ba06b2010c3b9075609f200ec01d0485007e00b800f0012172c7be9219237e1ff200cc017003a003c004801902ca007c01085e317ad008600481e70012177441f8bc52502190c2088e98803f003c00b8019003a059401080090bc617240118b9d003e43f2011c1e707d63afc20c8e9a8043007400c800f00120f4c1ea85e1004210048fc8b3e804300740078009002e178c0b285c903ce00643a98c3f12f225d45ce8b5d0fba1c6418580eb033a1b1c0808c7f128e04ac0108c89008606840388b11225602f40578001044a08a429c80cd0389008629f873b06f2208c47f859f038211541ad80570065007600c8b95003a056c1998019001e002438c8bcf18f60c2c1ec86550e460674639401d803a00640078009179e2e5410b914908022d5200ec019002e003c00485b706562f3c69c8b95189e085c18587190be61d740d08323161246f4023891101f5006600b800f0012170c00c801d02b617a45c48bc7229210045a6401d801e175c0044019801e00242f7800f002e170c00480190cfe00842eb8ba70e32433c2f48885110621f4631884910163e8429f801d071225fc32e819d0e7641a4649401d801e002400b81550b86006401085d7174e19fc2f48c630a7e433c43e882f110a212439e801d07aa2d9c3978799098e1f740ce82590cba198c2c18c93022a1bec2da4019801e002400c80218bae2f8200cc00f001200642eb8ba68033024400c401d801e)) (q (ReplayFast.packedGroup 4 0x10241228015061a106400b801d0022003c05a8c6723aa04b44aa86cc801f005c20c8409082a0054006824500020074008830d00c201dc0118025067204242a880f30ab6206ca0f9067231e077c1ab802701e212f404e800f04d601f425940278ab6245c1028044804b091400a8bfb01ca024c04b80ad04e9008e0408bfa8023004403080a117f5007693286148037000420a8409002e1e0c12281f917f5004e1a0949c8003003420a8409002a0c3420b8419002e007400081e100261e0c43f801b048a019c00a81c5066e008c43c8d31044632f40608d0e8047077c08e8169010609e48d2824500ce0054186872f038a1c3401182af01b2009414f848b293a009c35f8094804b387484280c10309008e296874b0536335a009c409001a1054122801d000200540cd80b523aa1cd48fc805d00260714157842d066e0fd2000c015066e0714000807b02d605a407e80fe803b003420a8409002a105c20c801d0656280c18f81c522f2000403d816b02d203bc3808e1d0312008c09d401d801a0cac20480170832006c0cd8415082e077c0f080f5004a020400e81c5283e32c46988d19197a01b468740258812018420a824517f5006e50192fb03bd002e00580150035008e15884d08043071434a8044803f066c00dc02d101100361de800c8033) (q (ReplayFast.packedGroup 3 0x93405a80390a69000e0058c77000500260048001002a0fa41b8842300e200c41f48371084601c4273800f001a02d2007cc6712aa04b2006c3e906e2108c273824b061a52e40b1837d03fa00340ef81ab01a60b242d38013166100361f491cd023a0dc439784e72972058c0fe830d06fa108c491827902d205ec041800d243a043c00c86470b4e2cc2006c3e9239a04741b8872f09ce52e40b181fd0f06108c038913b061a019c00680c701ae008401f806a801b1cbc1f4842300e203640fc801901b61622000c0010013002400f800280031054204824500ce000400d800d0eba035c0828bfa801b006c000800d082a) (ReplayFast.packedGroup 0 0x14000800b09ce0024210800307d2001c0fa822f239a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29154 : (runProg 6 (evenMask 217) (s29154,get4 s29154 0) p29154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h47 h64 h78 h91 h96 h106 h109 h112 h114 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29154 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4838 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1597 91),Z5677,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u47 Z2461 47),Z6992,(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1098,(R Z4971 u109 109),Z1098,Z1098⟩,⟨(R u68 Z1854 68),(R Z5832 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7193,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,Z4210,Z440,Z440⟩,⟨(R u96 Z1223 96),(R Z5158 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2026,Z6425,Z2026,Z2026⟩,⟨(R u57 Z2927 57),Z7455,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z663,(R Z4664 u112 112),Z663,Z663⟩,⟨(R u96 Z1433 96),(R Z5366 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2235,Z6781,Z2235,Z2235⟩,(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z944,(R (R Z4869 u78 78) u112 112),Z944,Z944⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5721,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2613,Z7058,Z2613,Z2613⟩⟩,⟨⟨Z302,(R Z3988 u78 78),Z302,Z302⟩,⟨Z1121,Z5009,Z1121,Z1121⟩,⟨(R u117 Z1913 117),Z5865,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),Z7301,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4390 u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1289,Z5192,Z1289,Z1289⟩,⟨Z2057,Z6544,Z2057,Z2057⟩,⟨(R u57 Z3002 57),Z7522,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z708,(R (R Z4744 u78 78) u112 112),Z708,Z708⟩,⟨Z1497,(R Z5399 u112 112),Z1497,Z1497⟩,⟨(R u106 Z2272 106),Z6825,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4888 u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5745,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u114 Z2696 114),Z7086,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u4 Z340 4),Z4052,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1143,(R Z5039 u112 112),Z1143,Z1143⟩,⟨Z1957,Z6112,Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z7354,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4535,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1339 u122 122),(R Z5261 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6715,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3074 u64 64),Z7656,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4765 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u96 Z1530 96),Z5538,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2357,Z6886,Z2357,Z2357⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3831,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),Z4926,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1815,(R Z5800 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z7132,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4104,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨(R u128 Z2896 128),Z7419,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4620,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1392 91),(R Z5294 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6743,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3158,Z7757,Z3158,Z3158⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4791 u78 78) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1581 96),(R Z5571 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u47 Z2410 47),Z6928,(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R Z4845 u78 78),Z885,Z885⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5685 u109 109),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2469,Z7005,Z2469,Z2469⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1103,Z4977,Z1103,Z1103⟩,⟨(R u68 Z1862 68),(R Z5836 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),Z7251,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4238,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1235,(R (R Z5165 u109 109) u112 112),Z1235,Z1235⟩,⟨Z2030,Z6469,Z2030,Z2030⟩,⟨(R u121 Z2937 121),Z7464,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z667,(R Z4672 u112 112),Z667,Z667⟩,⟨Z1448,(R Z5383 u112 112),Z1448,Z1448⟩,⟨Z2239,Z6785,Z2239,Z2239⟩,(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z954 91),(R Z4874 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1689 65),(R (R Z5725 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z7064,Z2645,Z2645⟩⟩,⟨⟨Z317,(R (R Z4020 u78 78) u109 109),Z317,Z317⟩,⟨Z1125,(R Z5022 u112 112),Z1125,Z1125⟩,⟨Z1931,Z5872,Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z7311,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4470,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,Z5224,Z1302,Z1302⟩,⟨Z2066,Z6552,Z2066,Z2066⟩,⟨(R u121 Z3026 121),Z7535,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4749 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1505,Z5413,Z1505,Z1505⟩,⟨(R u106 Z2284 106),Z6842,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4900 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1782,Z5749,Z1782,Z1782⟩,⟨Z2701,Z7093,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z351 4),Z4068,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1161,Z5050,Z1161,Z1161⟩,⟨Z1964,Z6148,Z1964,Z1964⟩,⟨Z2859,Z7360,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z589 68),Z4548,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1372 91),Z5267,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2163 106),Z6722,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3086,Z7678,Z3086,Z3086⟩⟩,⟨⟨Z734,(R Z4773 u78 78),Z734,Z734⟩,⟨(R u96 Z1537 96),Z5554,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2364,Z6895,Z2364,Z2364⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),Z4933,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z5812,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z7146,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4114,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,Z5111,Z1198,Z1198⟩,⟨(R u47 Z1986 47),Z6316,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u128 Z2903 128),Z7429,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4624 u109 109) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1410,Z5306,Z1410,Z1410⟩,⟨Z2191,Z6749,Z2191,Z2191⟩,⟨(R Z3182 u64 64),Z7783,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z771,(R Z4796 u78 78),Z771,Z771⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5580,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u47 Z2414 47),Z6940,(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z897 114),(R (R Z4851 u78 78) u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5691 u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7022,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z258,Z3883,Z258,Z258⟩,⟨Z1110,(R Z4995 u112 112),Z1110,Z1110⟩,⟨(R u53 Z1874 53),(R Z5845 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),Z7293,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z515,Z4270,Z515,Z515⟩,⟨(R u121 Z1270 121),(R Z5171 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2040,Z6496,Z2040,Z2040⟩,⟨(R u121 Z2944 121),Z7479,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨Z1471,Z5388,Z1471,Z1471⟩,⟨Z2248,Z6791,Z2248,Z2248⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z4879 u78 78) u109 109),Z970,Z970⟩,⟨Z1712,(R Z5731 u109 109),Z1712,Z1712⟩,⟨(R Z2660 u113 113),Z7071,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z327,(R Z4032 u78 78),Z327,Z327⟩,⟨Z1129,(R (R Z5029 u109 109) u112 112),Z1129,Z1129⟩,⟨Z1942,Z6016,Z1942,Z1942⟩,⟨(R u53 Z2821 53),Z7328,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4508,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1319,Z5230,Z1319,Z1319⟩,⟨(R Z2078 u112 112),Z6588,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3036 121),Z7574,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z716,(R Z4754 u78 78),Z716,Z716⟩,⟨Z1509,Z5521,Z1509,Z1509⟩,⟨(R u47 Z2310 47),Z6850,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),Z4905,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1797,(R Z5791 u109 109),Z1797,Z1797⟩,⟨(R u114 Z2707 114),Z7112,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u68 Z365 68),Z4080,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,Z5056,Z1172,Z1172⟩,⟨Z1968,Z6172,Z1968,Z1968⟩,⟨(R Z2880 u64 64),Z7373,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z599,(R Z4592 u109 109),Z599,Z599⟩,⟨(R u91 Z1379 91),Z5282,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2169 106),Z6732,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3102 u122 122),Z7701,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z742,(R Z4779 u78 78),Z742,Z742⟩,⟨(R Z1551 u78 78),(R Z5561 u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u47 Z2402 47),Z6908,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3859,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1067 117),Z4941,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z5816,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z7173,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4122,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u32 32),Z5129,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2007,Z6332,Z2007,Z2007⟩,⟨(R u57 Z2914 57),Z7439,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z655,(R Z4642 u109 109),Z655,Z655⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5335,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2198,Z6767,Z2198,Z2198⟩,⟨(R u128 Z3200 128),Z7833,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4815 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1589 96),Z5585,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u47 Z2418 47),Z6953,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,(R Z4856 u78 78),Z911,Z911⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5707,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7049,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3976 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1116,(R Z5004 u109 109),Z1116,Z1116⟩,⟨(R u117 Z1900 117),(R Z5849 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z7297,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z526,Z4308,Z526,Z526⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5188,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2050,Z6520,Z2050,Z2050⟩,⟨(R u57 Z2953 57),Z7506,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z678,(R Z4735 u78 78),Z678,Z678⟩,⟨Z1479,(R Z5394 u109 109),Z1479,Z1479⟩,⟨(R Z2264 u42 42),Z6814,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4884 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u114 Z1744 114),(R Z5736 u112 112),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2671,Z7077,Z2671,Z2671⟩⟩,⟨⟨Z332,(R Z4042 u78 78),Z332,Z332⟩,⟨Z1134,(R Z5034 u109 109),Z1134,Z1134⟩,⟨Z1949,Z6077,Z1949,Z1949⟩,⟨(R u117 Z2835 117),Z7343,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4520,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1331,Z5234,Z1331,Z1331⟩,⟨(R Z2082 u112 112),Z6657,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7633,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4760 u78 78) u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨Z2350,Z6874,Z2350,Z2350⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,Z4917,Z1023,Z1023⟩,⟨Z1805,(R Z5795 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z7123,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4093 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,Z5074,Z1177,Z1177⟩,⟨Z1973,Z6220,Z1973,Z1973⟩,⟨(R u128 Z2890 128),Z7393,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z615,(R Z4596 u112 112),Z615,Z615⟩,⟨(R u91 Z1388 91),(R Z5289 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2177 106),Z6737,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7748,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z752,(R Z4783 u78 78),Z752,Z752⟩,⟨Z1569,(R Z5567 u112 112),Z1569,Z1569⟩,⟨(R u47 Z2406 47),Z6919,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3866,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1079,Z4950,Z1079,Z1079⟩,⟨(R u4 Z1837 4),(R (R Z5821 u109 109) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7184,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4174,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1216 96),(R Z5141 u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2016,Z6377,Z2016,Z2016⟩,⟨(R u57 Z2920 57),Z7447,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z659,(R Z4647 u109 109),Z659,Z659⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5352,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2223,Z6773,Z2223,Z2223⟩,(R u128 Z3242 128)⟩,⟨⟨(R u1 Z814 1),(R Z4822 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1593,Z5660,Z1593,Z1593⟩,⟨(R u47 Z2455 47),Z6972,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4840 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1598 91),Z5679,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u47 Z2463 47),Z6995,(R u47 Z2463 47),(R u47 Z2463 47)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1099,(R Z4972 u112 112),Z1099,Z1099⟩,⟨(R u68 Z1857 68),(R Z5833 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z7198,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z461,(R Z4225 u112 112),Z461,Z461⟩,⟨(R u96 Z1226 96),Z5161,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2027 u111 111),Z6453,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2928 57),Z7456,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z664,(R Z4667 u112 112),Z664,Z664⟩,⟨(R u96 Z1438 96),Z5368,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2236 u111 111),Z6782,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z945 91),(R Z4871 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1653 96),Z5722,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2634,Z7059,Z2634,Z2634⟩⟩,⟨⟨Z303,(R Z3993 u78 78),Z303,Z303⟩,⟨Z1122,Z5010,Z1122,Z1122⟩,⟨(R Z1919 u109 109),Z5866,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2808 53),Z7302,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z538 91),Z4406,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1291,(R Z5200 u109 109),Z1291,Z1291⟩,⟨Z2059,Z6545,Z2059,Z2059⟩,⟨(R u57 Z3010 57),Z7525,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4746 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1498,(R Z5400 u112 112),Z1498,Z1498⟩,⟨Z2276,Z6833,Z2276,Z2276⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4896 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5746,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2698,Z7087,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z345 4),Z4056,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,(R Z5040 u112 112),Z1146,Z1146⟩,⟨Z1959,Z6129,Z1959,Z1959⟩,⟨(R u117 Z2846 117),Z7356,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4538,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1340 u122 122),Z5263,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6716,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3075 u64 64),Z7661,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4766 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1531,Z5541,Z1531,Z1531⟩,⟨Z2358,Z6888,Z2358,Z2358⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3832,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R Z4929 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,(R Z5801 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z7133,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z4106,Z384,Z384⟩,⟨Z1186,Z5087,Z1186,Z1186⟩,⟨Z1978,Z6276,Z1978,Z1978⟩,⟨Z2897,Z7424,Z2897,Z2897⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4621 u109 109) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u91 Z1393 91),(R Z5295 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6744,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3179 u64 64),Z7759,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4792 u78 78) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1582 96),Z5577,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u47 Z2411 47),Z6934,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z890 u50 50),(R Z4847 u78 78),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 Z1637 96),(R Z5686 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2472,Z7009,Z2472,Z2472⟩⟩,⟨⟨Z250,Z3880,Z250,Z250⟩,⟨Z1105,Z4978,Z1105,Z1105⟩,⟨(R u68 Z1863 68),(R Z5837 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7252,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u106 Z482 106),Z4246,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1242 57),(R Z5167 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,Z6471,Z2032,Z2032⟩,⟨(R u121 Z2938 121),Z7470,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z668,Z4708,Z668,Z668⟩,⟨Z1450,Z5385,Z1450,Z1450⟩,⟨(R Z2240 u111 111),Z6787,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z958 91),(R Z4875 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1698 65),(R Z5728 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z7066,Z2647,Z2647⟩⟩,⟨⟨Z321,(R (R Z4021 u78 78) u112 112),Z321,Z321⟩,⟨Z1126,Z5025,Z1126,Z1126⟩,⟨Z1935,Z5989,Z1935,Z1935⟩,⟨(R u53 Z2818 53),Z7316,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4486 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,Z5226,Z1305,Z1305⟩,⟨Z2068,Z6556,Z2068,Z2068⟩,⟨(R u121 Z3027 121),Z7540,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z713,(R Z4750 u78 78),Z713,Z713⟩,⟨Z1506,Z5414,Z1506,Z1506⟩,⟨(R Z2293 u112 112),Z6843,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z4901 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1787,Z5750,Z1787,Z1787⟩,⟨(R u114 Z2704 114),Z7098,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u4 Z352 4),Z4077,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1165,Z5052,Z1165,Z1165⟩,⟨Z1965,Z6152,Z1965,Z1965⟩,⟨Z2866,Z7364,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z590 68),Z4550,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1373 91),(R Z5277 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2164 106),Z6724,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z3095 128),Z7688,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z736,(R Z4775 u78 78),Z736,Z736⟩,⟨(R u96 Z1539 96),Z5555,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2368,Z6897,Z2368,Z2368⟩,Z3488⟩⟩,⟨⟨⟨Z175,Z3839,Z175,Z175⟩,⟨(R u117 Z1062 117),Z4936,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),Z5813,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z7159,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),Z5112,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z1995 47),Z6320,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2904,Z7430,Z2904,Z2904⟩⟩,⟨⟨(R Z651 u109 109),(R Z4630 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5311,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2194 47),Z6760,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3183,Z7787,Z3183,Z3183⟩⟩,⟨⟨Z773,(R Z4797 u78 78),Z773,Z773⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5582,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u47 Z2415 47),Z6941,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z899 114),(R (R Z4852 u78 78) u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1644 96),(R Z5692 u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7023,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z264,Z3884,Z264,Z264⟩,⟨Z1113,Z4999,Z1113,Z1113⟩,⟨(R u53 Z1879 53),(R Z5846 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7294,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4278,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1271 121),(R Z5175 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,Z6509,Z2044,Z2044⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7484,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨Z672,Z4730,Z672,Z672⟩,⟨Z1472,Z5389,Z1472,Z1472⟩,⟨Z2250,Z6800,Z2250,Z2250⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4880 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1734 u42 42),(R Z5733 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2661 u113 113),Z7072,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z328,(R Z4034 u78 78),Z328,Z328⟩,⟨Z1130,(R Z5031 u109 109),Z1130,Z1130⟩,⟨Z1945,Z6040,Z1945,Z1945⟩,⟨(R u53 Z2822 53),Z7333,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4510,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1320,Z5231,Z1320,Z1320⟩,⟨Z2079,Z6608,Z2079,Z2079⟩,⟨(R u121 Z3037 121),Z7588,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z717,(R Z4756 u78 78),Z717,Z717⟩,⟨Z1510,(R Z5524 u109 109),Z1510,Z1510⟩,⟨Z2313,Z6852,Z2313,Z2313⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),Z4907,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1799,(R Z5792 u109 109),Z1799,Z1799⟩,⟨Z2717,Z7114,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z366 68),Z4088,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,(R Z5065 u109 109),Z1174,Z1174⟩,⟨Z1969,Z6176,Z1969,Z1969⟩,⟨(R Z2881 u64 64),Z7379,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z602,(R Z4593 u112 112),Z602,Z602⟩,⟨(R u91 Z1381 91),Z5284,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2171 106),Z6733,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7735,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z743,(R Z4780 u78 78),Z743,Z743⟩,⟨Z1553,(R Z5562 u109 109),Z1553,Z1553⟩,⟨(R u47 Z2403 47),Z6910,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R Z4944 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R (R Z5818 u109 109) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z7176,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4142,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1210 96),(R Z5130 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2009,Z6333,Z2009,Z2009⟩,⟨(R u57 Z2916 57),Z7440,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z656,(R Z4644 u109 109),Z656,Z656⟩,⟨(R u91 Z1424 91),Z5336,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2200 47),Z6768,(R u47 Z2200 47),(R u47 Z2200 47)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u96 Z790 96),(R (R Z4818 u78 78) u109 109),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u91 Z1590 91),Z5586,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 Z2419 47),Z6961,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4857 u78 78),Z917,Z917⟩,⟨(R u96 Z1649 96),(R Z5717 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7053,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3980 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1118,(R Z5005 u112 112),Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R Z5850 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z7298,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4310,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 Z1279 121),Z5189,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z6536,Z2052,Z2052⟩,⟨Z2999,Z7513,Z2999,Z2999⟩⟩,⟨⟨Z705,(R Z4737 u78 78),Z705,Z705⟩,⟨Z1481,(R Z5395 u109 109),Z1481,Z1481⟩,⟨(R Z2268 u42 42),Z6819,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4885 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z5737 u112 112),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u114 Z2693 114),Z7078,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z333,(R Z4044 u78 78),Z333,Z333⟩,⟨Z1135,(R Z5035 u109 109),Z1135,Z1135⟩,⟨Z1950,Z6080,Z1950,Z1950⟩,⟨(R u117 Z2836 117),Z7344,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4522 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1336 u122 122),Z5247,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7643,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4761 u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1520,(R Z5534 u109 109),Z1520,Z1520⟩,⟨Z2351,Z6876,Z2351,Z2351⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),Z4919,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,(R Z5797 u112 112),Z1808,Z1808⟩,⟨(R u53 Z2728 53),Z7124,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4094 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1179,Z5079,Z1179,Z1179⟩,⟨Z1974,Z6236,Z1974,Z1974⟩,⟨Z2891,Z7400,Z2891,Z2891⟩⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u91 Z1389 91),(R Z5290 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2180 106),Z6738,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7749,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4785 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1573,(R Z5568 u112 112),Z1573,Z1573⟩,⟨(R u47 Z2407 47),Z6920,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3868,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1087,Z4951,Z1087,Z1087⟩,⟨(R u68 Z1848 68),(R (R Z5822 u109 109) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7190,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4182,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1217 96),Z5145,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2022,Z6379,Z2022,Z2022⟩,⟨(R u57 Z2921 57),Z7448,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z660,(R Z4648 u109 109),Z660,Z660⟩,⟨(R u91 Z1429 91),(R Z5356 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2224,Z6774,Z2224,Z2224⟩,(R u128 Z3246 128)⟩,⟨⟨(R u1 Z823 1),(R Z4823 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1594,Z5662,Z1594,Z1594⟩,⟨(R u47 Z2456 47),Z6973,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u113 113),(R (R Z4841 u78 78) u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1599,(R (R Z5680 u109 109) u112 112),Z1599,Z1599⟩,⟨Z2465,Z6997,Z2465,Z2465⟩⟩,⟨⟨Z225,Z3877,Z225,Z225⟩,⟨Z1100,Z4974,Z1100,Z1100⟩,⟨(R u68 Z1859 68),(R Z5834 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z7248,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4226 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1228 96),Z5163,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2028 u111 111),Z6456,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2929 57),Z7457,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,(R Z4668 u112 112),Z665,Z665⟩,⟨(R u96 Z1439 96),Z5372,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2237 u111 111),Z6783,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z948 91),(R Z4872 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z7062,Z2635,Z2635⟩⟩,⟨⟨Z315,(R Z3995 u78 78),Z315,Z315⟩,⟨Z1123,Z5011,Z1123,Z1123⟩,⟨Z1924,Z5870,Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z7303,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z541,Z4416,Z541,Z541⟩,⟨Z1299,(R Z5201 u112 112),Z1299,Z1299⟩,⟨Z2060,Z6548,Z2060,Z2060⟩,⟨(R u57 Z3011 57),Z7527,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,(R Z4747 u78 78),Z710,Z710⟩,⟨Z1499,(R Z5401 u112 112),Z1499,Z1499⟩,⟨Z2278,Z6835,Z2278,Z2278⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4897 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,Z5747,Z1765,Z1765⟩,⟨Z2699,Z7089,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z346 4),Z4058,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,(R Z5041 u112 112),Z1153,Z1153⟩,⟨Z1961,Z6132,Z1961,Z1961⟩,⟨(R u117 Z2847 117),Z7357,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4539,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1369 91),Z5265,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2123 121),Z6717,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3083 128),Z7673,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z732,(R Z4767 u78 78),Z732,Z732⟩,⟨Z1533,(R Z5551 u109 109),Z1533,Z1533⟩,⟨Z2362,Z6891,Z2362,Z2362⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4930 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,Z5810,Z1817,Z1817⟩,⟨(R u53 Z2736 53),Z7139,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z4108,Z387,Z387⟩,⟨Z1192,(R Z5108 u112 112),Z1192,Z1192⟩,⟨(R u47 Z1979 47),Z6280,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u128 Z2899 128),Z7425,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4622 u109 109) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1394,(R Z5296 u112 112),Z1394,Z1394⟩,⟨(R (R u106 Z2188 106) u122 122),Z6746,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3180 u64 64),Z7772,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z758,(R Z4794 u78 78),Z758,Z758⟩,⟨(R u96 Z1583 96),Z5578,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u47 Z2412 47),Z6936,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z894 114),(R Z4848 u78 78),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5689 u112 112),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2480 u64 64),Z7010,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨Z1107,Z4991,Z1107,Z1107⟩,⟨(R u68 Z1864 68),(R Z5843 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),Z7253,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4248,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5168 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2033,Z6472,Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z7474,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,Z4714,Z669,Z669⟩,⟨Z1469,Z5386,Z1469,Z1469⟩,⟨(R Z2241 u111 111),Z6788,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z961 91),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1700 65),(R Z5729 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7068,Z2649,Z2649⟩⟩,⟨⟨Z322,(R (R Z4023 u78 78) u112 112),Z322,Z322⟩,⟨Z1127,Z5026,Z1127,Z1127⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z7320,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4498,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1308,(R Z5227 u109 109),Z1308,Z1308⟩,⟨Z2072,Z6577,Z2072,Z2072⟩,⟨(R u121 Z3028 121),Z7553,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4751 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨(R u47 Z2299 47),Z6844,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4902 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1793,Z5752,Z1793,Z1793⟩,⟨(R u114 Z2705 114),Z7107,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u4 Z353 4),Z4078,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1167,Z5053,Z1167,Z1167⟩,⟨Z1966,Z6153,Z1966,Z1966⟩,⟨Z2869,Z7366,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z592 68),Z4552,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1375 91),(R Z5278 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2166 106),Z6725,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z3097 128),Z7691,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z737,(R (R Z4776 u78 78) u109 109),Z737,Z737⟩,⟨(R u96 Z1541 96),Z5558,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2391 106),Z6901,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),Z4938,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z5814,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z7163,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4118,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u32 32),Z5113,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2000,Z6324,Z2000,Z2000⟩,⟨(R u128 Z2905 128),Z7434,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z653,(R Z4634 u109 109),Z653,Z653⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5332 u109 109),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u47 Z2195 47),Z6764,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u128 Z3198 128),Z7797,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4798 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1587 96),Z5583,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u47 Z2416 47),Z6942,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z903 114),(R Z4854 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5705,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u114 Z2602 114),Z7038,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨Z1114,Z5001,Z1114,Z1114⟩,⟨(R u53 Z1885 53),(R Z5847 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7295,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4282 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5176 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2046,Z6512,Z2046,Z2046⟩,⟨(R u57 Z2947 57),Z7501,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,Z4732,Z675,Z675⟩,⟨Z1473,(R (R Z5390 u109 109) u112 112),Z1473,Z1473⟩,⟨Z2259,Z6802,Z2259,Z2259⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4881 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z5734 u112 112),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R Z2665 u113 113),Z7073,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z329,(R Z4036 u78 78),Z329,Z329⟩,⟨Z1131,(R Z5032 u109 109),Z1131,Z1131⟩,⟨Z1946,Z6044,Z1946,Z1946⟩,⟨(R u117 Z2833 117),Z7334,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4511,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1322,Z5232,Z1322,Z1322⟩,⟨(R Z2080 u112 112),Z6632,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7593,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4757 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1517,(R Z5525 u112 112),Z1517,Z1517⟩,⟨Z2320,Z6869,Z2320,Z2320⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z4913 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1802,(R Z5793 u109 109),Z1802,Z1802⟩,⟨(R u53 Z2721 53),Z7119,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4090 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,(R Z5066 u112 112),Z1175,Z1175⟩,⟨Z1971,Z6184,Z1971,Z1971⟩,⟨(R Z2883 u64 64),Z7384,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z603,(R Z4594 u112 112),Z603,Z603⟩,⟨(R u91 Z1386 91),(R (R Z5285 u109 109) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2173 106),Z6734,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7737,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z745,(R Z4781 u78 78),Z745,Z745⟩,⟨Z1567,(R Z5564 u109 109),Z1567,Z1567⟩,⟨(R u47 Z2404 47),Z6917,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3861,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1070,(R Z4945 u112 112),Z1070,Z1070⟩,⟨(R u4 Z1834 4),(R (R Z5819 u109 109) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7178,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5131 u112 112),Z1212,Z1212⟩,⟨Z2010,Z6336,Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z7444,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z657,(R Z4645 u109 109),Z657,Z657⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5338,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u47 Z2207 47),Z6769,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3211⟩,⟨⟨(R u96 Z792 96),(R (R Z4819 u78 78) u112 112),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u91 Z1591 91),Z5654,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u47 Z2420 47),Z6965,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R Z4858 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5718 u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7056,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3984 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1119,Z5007,Z1119,Z1119⟩,⟨(R u117 Z1907 117),(R Z5851 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z7299,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4374,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1280 121),Z5190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,Z6537,Z2055,Z2055⟩,⟨(R u57 Z3000 57),Z7516,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z706,(R Z4740 u78 78),Z706,Z706⟩,⟨Z1495,(R Z5396 u109 109),Z1495,Z1495⟩,⟨(R u106 Z2270 106),Z6823,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4886 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z1749 106),Z5743,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u114 Z2694 114),Z7080,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z334,(R Z4046 u78 78),Z334,Z334⟩,⟨Z1137,(R Z5037 u112 112),Z1137,Z1137⟩,⟨Z1952,Z6088,Z1952,Z1952⟩,⟨(R u117 Z2843 117),Z7349,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4524 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1337 u122 122),(R Z5251 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2095 57),Z6668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3052,Z7646,Z3052,Z3052⟩⟩,⟨⟨Z722,(R Z4763 u78 78),Z722,Z722⟩,⟨(R u96 Z1527 96),(R Z5535 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2352,Z6879,Z2352,Z2352⟩,Z3451⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),Z4920,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,(R Z5798 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z7128,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4095 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1180,(R Z5081 u112 112),Z1180,Z1180⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,⟨(R u128 Z2893 128),Z7401,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z637,Z4617,Z637,Z637⟩,⟨(R u91 Z1390 91),(R Z5291 u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6739,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7754,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4788 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5569 u112 112),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u47 Z2408 47),Z6922,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3873,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1088,Z4967,Z1088,Z1088⟩,⟨(R u68 Z1851 68),(R Z5828 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z7191,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z431 65),Z4184,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1219 96),Z5147,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2024 u111 111),Z6380,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2922 57),Z7449,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z661,(R Z4658 u112 112),Z661,Z661⟩,⟨(R u91 Z1430 91),Z5364,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2225,Z6775,Z2225,Z2225⟩,Z3255⟩,⟨⟨(R u65 Z840 65),(R Z4824 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1595,(R Z5672 u109 109),Z1595,Z1595⟩,⟨(R u47 Z2458 47),Z6978,(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z4842 u78 78) u112 112),Z864,Z864⟩,⟨(R u96 Z1635 96),(R Z5683 u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2467,Z7001,Z2467,Z2467⟩⟩,⟨⟨Z248,Z3878,Z248,Z248⟩,⟨Z1101,Z4975,Z1101,Z1101⟩,⟨(R u68 Z1860 68),(R Z5835 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z7250,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4227 u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1231,Z5164,Z1231,Z1231⟩,⟨(R Z2029 u111 111),Z6457,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2935 121),Z7462,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z666,(R Z4670 u112 112),Z666,Z666⟩,⟨Z1447,(R Z5382 u109 109),Z1447,Z1447⟩,⟨(R Z2238 u111 111),Z6784,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z952 91),(R Z4873 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u1 Z1672 1),Z5724,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2639,Z7063,Z2639,Z2639⟩⟩,⟨⟨Z316,(R Z3996 u78 78),Z316,Z316⟩,⟨Z1124,(R Z5021 u109 109),Z1124,Z1124⟩,⟨Z1928,Z5871,Z1928,Z1928⟩,⟨(R u53 Z2810 53),Z7305,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨Z1300,Z5205,Z1300,Z1300⟩,⟨Z2062,Z6549,Z2062,Z2062⟩,⟨(R u57 Z3013 57),Z7533,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z711,(R Z4748 u78 78),Z711,Z711⟩,⟨Z1500,(R Z5402 u112 112),Z1500,Z1500⟩,⟨(R u106 Z2282 106),Z6839,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4899 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1771,Z5748,Z1771,Z1771⟩,⟨Z2700,Z7091,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z347 4),Z4060,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1158,Z5047,Z1158,Z1158⟩,⟨Z1963,Z6145,Z1963,Z1963⟩,⟨(R u117 Z2848 117),Z7358,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4546,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1370 91),Z5266,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2125 121),Z6721,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3084 128),Z7674,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z733,(R Z4768 u78 78),Z733,Z733⟩,⟨Z1535,(R Z5552 u112 112),Z1535,Z1535⟩,⟨Z2363,Z6892,Z2363,Z2363⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z4932,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z5811,Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z7141,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4112,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,Z5110,Z1195,Z1195⟩,⟨(R u47 Z1982 47),Z6312,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u128 Z2902 128),Z7428,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4623 u109 109) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1409,(R Z5297 u112 112),Z1409,Z1409⟩,⟨Z2189,Z6748,Z2189,Z2189⟩,⟨(R Z3181 u64 64),Z7782,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z762,(R Z4795 u78 78),Z762,Z762⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5579,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u47 Z2413 47),Z6937,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,(R Z4850 u78 78),Z895,Z895⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5690 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7018,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z257,Z3882,Z257,Z257⟩,⟨Z1108,Z4993,Z1108,Z1108⟩,⟨Z1871,(R Z5844 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2782 117),Z7261,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4250,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1268 121),(R Z5169 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,Z6480,Z2038,Z2038⟩,⟨(R u121 Z2941 121),Z7475,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,Z4718,Z670,Z670⟩,⟨Z1470,Z5387,Z1470,Z1470⟩,⟨Z2242,Z6789,Z2242,Z2242⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R (R Z4878 u78 78) u109 109),Z966,Z966⟩,⟨(R Z1706 u113 113),(R Z5730 u109 109),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2658,Z7070,Z2658,Z2658⟩⟩,⟨⟨Z323,(R (R Z4024 u78 78) u112 112),Z323,Z323⟩,⟨Z1128,Z5028,Z1128,Z1128⟩,⟨Z1939,Z6013,Z1939,Z1939⟩,⟨(R u53 Z2820 53),Z7323,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4506,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,(R Z5228 u112 112),Z1313,Z1313⟩,⟨(R Z2077 u112 112),Z6580,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7568,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4752 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨Z2302,Z6846,Z2302,Z2302⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4903 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,(R (R Z5789 u109 109) u112 112),Z1796,Z1796⟩,⟨(R u114 Z2706 114),Z7108,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u68 Z361 68),Z4079,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1169,Z5055,Z1169,Z1169⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨Z2878,Z7368,Z2878,Z2878⟩⟩,⟨⟨Z595,(R Z4590 u109 109),Z595,Z595⟩,⟨(R u91 Z1377 91),Z5281,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2167 106),Z6727,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3098,Z7693,Z3098,Z3098⟩⟩,⟨⟨Z739,(R (R Z4777 u78 78) u112 112),Z739,Z739⟩,⟨Z1544,(R (R Z5559 u109 109) u112 112),Z1544,Z1544⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6902,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3858,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z4940,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),Z5815,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z7168,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4120,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),Z5114,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2004,Z6328,Z2004,Z2004⟩,⟨Z2908,Z7438,Z2908,Z2908⟩⟩,⟨⟨Z654,(R Z4638 u109 109),Z654,Z654⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5333 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 Z2196 47),Z6766,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u128 Z3199 128),Z7819,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z780,(R Z4814 u78 78),Z780,Z780⟩,⟨(R u96 Z1588 96),Z5584,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 Z2417 47),Z6949,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z908 114),(R Z4855 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5706,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7042,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R Z275 u78 78),Z3886,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1115,Z5003,Z1115,Z1115⟩,⟨Z1893,(R Z5848 u112 112),Z1893,Z1893⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7296,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4286 u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5177 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2047,Z6516,Z2047,Z2047⟩,⟨(R u57 Z2950 57),Z7502,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z676,(R Z4733 u78 78),Z676,Z676⟩,⟨Z1475,(R Z5393 u109 109),Z1475,Z1475⟩,⟨Z2261,Z6812,Z2261,Z2261⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4882 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1743 106),(R Z5735 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,Z7076,Z2666,Z2666⟩⟩,⟨⟨Z330,(R Z4040 u78 78),Z330,Z330⟩,⟨Z1132,(R Z5033 u109 109),Z1132,Z1132⟩,⟨Z1948,Z6064,Z1948,Z1948⟩,⟨(R u117 Z2834 117),Z7339,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4512,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,Z5233,Z1326,Z1326⟩,⟨(R Z2081 u112 112),Z6656,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z3039 121),Z7601,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z719,(R Z4759 u78 78),Z719,Z719⟩,⟨Z1518,Z5527,Z1518,Z1518⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1018,(R Z4914 u112 112),Z1018,Z1018⟩,⟨Z1803,(R Z5794 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z7122,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4092 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,Z5070,Z1176,Z1176⟩,⟨Z1972,Z6212,Z1972,Z1972⟩,⟨(R Z2885 u64 64),Z7388,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z609,(R Z4595 u112 112),Z609,Z609⟩,⟨(R u91 Z1387 91),(R Z5288 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2175 106),Z6736,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7742,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z748,(R Z4782 u78 78),Z748,Z748⟩,⟨Z1568,(R Z5565 u109 109),Z1568,Z1568⟩,⟨(R u47 Z2405 47),Z6918,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3862,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R (R Z5820 u109 109) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z7179,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4158 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1213 96),Z5137,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2013,Z6364,Z2013,Z2013⟩,⟨(R u57 Z2918 57),Z7445,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z658,(R Z4646 u109 109),Z658,Z658⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5339,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2219,Z6770,Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4821 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u91 Z1592 91),(R Z5655 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2421 47),Z6967,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u27 27),(R (R Z4868 u78 78) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5720,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7057,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨Z301,(R Z3986 u78 78),Z301,Z301⟩,⟨Z1120,Z5008,Z1120,Z1120⟩,⟨(R u117 Z1909 117),(R Z5852 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z7300,Z2806,Z2806⟩⟩,⟨⟨Z532,Z4378,Z532,Z532⟩,⟨Z1288,Z5191,Z1288,Z1288⟩,⟨Z2056,Z6540,Z2056,Z2056⟩,⟨(R u57 Z3001 57),Z7518,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z707,(R (R Z4743 u78 78) u109 109),Z707,Z707⟩,⟨Z1496,(R Z5398 u112 112),Z1496,Z1496⟩,⟨(R u106 Z2271 106),Z6824,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3762,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4887 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u114 Z1750 114),Z5744,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2695 114),Z7083,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4048 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1138,(R Z5038 u112 112),Z1138,Z1138⟩,⟨Z1954,Z6108,Z1954,Z1954⟩,⟨(R u117 Z2844 117),Z7353,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4526 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1338 u122 122),(R Z5260 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6713,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3073 u64 64),Z7648,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4764 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u96 Z1528 96),Z5537,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2356,Z6885,Z2356,Z2356⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),Z4923,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,(R Z5799 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2731 53),Z7131,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4096 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1181,Z5084,Z1181,Z1181⟩,⟨Z1976,Z6260,Z1976,Z1976⟩,⟨(R u128 Z2894 128),Z7407,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z639,Z4619,Z639,Z639⟩,⟨(R u91 Z1391 91),(R Z5293 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6742,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7755,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4790 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5570 u112 112),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u47 Z2409 47),Z6923,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3874,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1090,Z4968,Z1090,Z1090⟩,⟨(R u68 Z1853 68),(R Z5831 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z7192,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,Z4186,Z436,Z436⟩,⟨(R u96 Z1222 96),(R Z5157 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2025 u111 111),Z6412,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2926 57),Z7451,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z662,(R Z4662 u112 112),Z662,Z662⟩,⟨(R u96 Z1431 96),(R Z5365 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2230,Z6777,Z2230,Z2230⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z843 65),(R Z4825 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1596 91),(R Z5673 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u47 Z2459 47),Z6986,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29154 ok29154)

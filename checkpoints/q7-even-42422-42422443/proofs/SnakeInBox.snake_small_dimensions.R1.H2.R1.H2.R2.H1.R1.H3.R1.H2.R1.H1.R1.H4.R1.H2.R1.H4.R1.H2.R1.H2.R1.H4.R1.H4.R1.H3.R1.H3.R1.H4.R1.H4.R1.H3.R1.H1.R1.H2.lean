import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s15430 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9298185928430976794668) (lf 155659) (lf 155659)) (node (lf 93696104730989123407855638) (lf 8117414150532183326740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 843875) (lf 3375437)) (node (node (lf 918828891447050372) (lf 9371927876426256826426) (lf 918828891447050372) (lf 918828891447050372)) (lf 4765294659) (lf 9224444023323630321834) (lf 116559776374828)) (node (node (lf 1548437) (lf 9372081009808703979598) (lf 1548437) (lf 1548437)) (lf 44535388872717) (lf 2056419) (lf 138547525812288)) (node (node (lf 1417387) (lf 1022438071625023508) (lf 1417387) (lf 1417387)) (lf 999917328870719638) (lf 3293443) (lf 1144052852877934716))) (node (node (node (lf 7158066364012550996100) (lf 117661435002932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1531963) (lf 6936723459416915230756) (lf 1531963) (lf 1531963)) (lf 128108474179749) (lf 3514795)) (node (node (lf 1812127763) (lf 1144027563506122816) (lf 1812127763) (lf 1812127763)) (lf 7822338331541218279556) (lf 16980484325) (lf 14362386484)) (node (node (lf 52228882882575) (lf 1144046260975550576) (lf 52228882882575) (lf 52228882882575)) (lf 1695823) (lf 2023543) (lf 14363033735)) (node (node (lf 97318390243469) (lf 1022420480512458788) (lf 97318390243469) (lf 97318390243469)) (lf 104576584816600607743361050) (lf 3260687) (lf 139646432968734))) (node (node (node (lf 1368199) (lf 1144052852273938484) (lf 1368199) (lf 1368199)) (node (lf 68723570860085) (lf 7010609521500759752752) (lf 68723570860085) (lf 68723570860085)) (lf 1908841) (lf 3457393)) (node (node (lf 1237015) (lf 1080990361923141696) (lf 1237015) (lf 1237015)) (lf 8486466157489704943750) (lf 1974511) (lf 102258876825605)) (node (node (lf 1368103) (lf 9372081023002843512934) (lf 1368103) (lf 1368103)) (lf 1712209) (lf 135256306679992) (lf 125358687969380)) (node (node (lf 1071961176731369614) (lf 1022438074309378108) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 139103053766869) (lf 3260711) (lf 1135039055815114782))) (node (node (node (lf 1006739467) (lf 1135009369000771642) (lf 1006739467) (lf 1006739467)) (node (lf 69823350956063) (lf 8117504244514963456060) (lf 69823350956063) (lf 69823350956063)) (lf 8855486620552901755048) (lf 3539327)) (node (node (lf 10404368998033136959498) (lf 8412697194487219961932) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1044949476249747652) (lf 958547) (lf 14228168768)) (node (node (lf 3825606697) (lf 1044959917515800588) (lf 3825606697) (lf 3825606697)) (lf 14698586323) (lf 1139548161054572732) (lf 1135032459349426276)) (node (node (lf 12550824099) (lf 6936714439023520940044) (lf 12550824099) (lf 12550824099)) (lf 69825364451359) (lf 3391803) (lf 1135001672419377196)))) (node (node (node (node (lf 1138821) (lf 102258876825652) (lf 1138821) (lf 1138821)) (node (lf 105015777091735) (lf 6936714444521079078934) (lf 105015777091735) (lf 105015777091735)) (lf 1892579) (lf 3457359)) (node (node (lf 9961593097067841052678) (lf 9298239979323086733370) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 14161584323) (lf 7584194637) (lf 1080958476085460997)) (node (node (lf 1810621) (lf 138552828133500) (lf 1810621) (lf 1810621)) (lf 100344827885064449117683724) (lf 1728691) (lf 117661435486284)) (node (node (lf 1532075) (lf 1022420479572934678) (lf 1532075) (lf 1532075)) (lf 9076798001593970114710) (lf 3383707) (lf 138546787024926))) (node (node (node (lf 303109) (lf 125358553464884) (lf 303109) (lf 303109)) (node (lf 94905178124558541550600218) (lf 7231970443788607258660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892455) (lf 3506533)) (node (node (lf 14161191059) (lf 131955623329856) (lf 14161191059) (lf 14161191059)) (lf 8412670172896167501956) (lf 16980484269) (lf 138546787024901)) (node (node (lf 2886000675) (lf 1144034166481862746) (lf 2886000675) (lf 2886000675)) (lf 100949364644900102929465358) (lf 2023655) (lf 126458065108997)) (node (node (lf 8707709976289488486540) (lf 1022438072698765348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9224371956933029675162) (lf 3326229) (lf 1135020364117164062))) (node (node (node (lf 335897) (lf 1080980471016194102) (lf 335897) (lf 335897)) (node (lf 68723839311917) (lf 846773492874969136) (lf 68723839311917) (lf 68723839311917)) (lf 15638257893) (lf 3449251)) (node (node (lf 118209782145171) (lf 1144052852273938496) (lf 118209782145171) (lf 118209782145171)) (lf 5436416069) (lf 2089199) (lf 117660227526714)) (node (node (lf 12282290339) (lf 1022401787203895308) (lf 12282290339) (lf 12282290339)) (lf 12396716465226540187664) (lf 1040507) (lf 138552827502716)) (node (node (lf 62126769446957) (lf 1022425980218163268) (lf 62126769446957) (lf 62126769446957)) (lf 14832804045) (lf 3457325) (lf 94562295382060))) (node (node (node (lf 10403029131) (lf 9298077849736501100602) (lf 10403029131) (lf 10403029131)) (node (lf 69823216672799) (lf 8560280145480326545468) (lf 69823216672799) (lf 69823216672799)) (lf 614443) (lf 126452897726469)) (node (node (lf 14698111115) (lf 9298239989218691383372) (lf 14698111115) (lf 14698111115)) (lf 6107521091) (lf 811091) (lf 14362386496)) (node (node (lf 12416524455) (lf 1022420479036063758) (lf 12416524455) (lf 12416524455)) (lf 14430134467) (lf 8523604031) (lf 1080990361923141637)) (node (node (lf 93089501971846011145191444) (lf 8117414146134136815628) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 17114587355) (lf 3522875) (lf 8855355984270085161004)))) (node (node (node (node (lf 1204359) (lf 1144016568389681204) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 8117414151631694954518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 59930430971941) (lf 3277145)) (node (node (lf 5435957263) (lf 117661435002944) (lf 5435957263) (lf 5435957263)) (lf 55530505150531) (lf 7315693613) (lf 1144008872412823596)) (node (node (lf 14832607373) (lf 1135026967092887642) (lf 14832607373) (lf 14832607373)) (lf 114912724033677) (lf 8389566517) (lf 1144026463994478597)) (node (node (lf 26941055082509) (lf 1022420479841370138) (lf 26941055082509) (lf 26941055082509)) (lf 189121973256216) (lf 3293449) (lf 102258876825630))) (node (node (node (lf 1351813) (lf 131955757547572) (lf 1351813) (lf 1351813)) (node (lf 9224227824150620029082) (lf 855774095059959844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731273252903) (lf 3457383)) (node (node (lf 14161240211) (lf 131955757547584) (lf 14161240211) (lf 14161240211)) (lf 12027736546106405347334) (lf 8523751535) (lf 139647037456436)) (node (node (lf 55528894275619) (lf 8855464095949909688410) (lf 55528894275619) (lf 55528894275619)) (lf 114912858267791) (lf 17114783927) (lf 138552693268604)) (node (node (lf 11879637135) (lf 1130506872374657072) (lf 11879637135) (lf 11879637135)) (lf 1810525) (lf 3277079) (lf 139652204838942))) (node (node (node (lf 1106053) (lf 8855419040162426601526) (lf 1106053) (lf 1106053)) (node (lf 16980091053) (lf 7231979464182001549372) (lf 16980091053) (lf 16980091053)) (lf 15638257865) (lf 3416479)) (node (node (lf 1677910037) (lf 1080980472492589132) (lf 1677910037) (lf 1677910037)) (lf 7047094345) (lf 7583965233) (lf 1135009369605242938)) (node (node (lf 1384489) (lf 1022420478901846028) (lf 1384489) (lf 1384489)) (lf 14027432137) (lf 2089211) (lf 1035947767908483077)) (node (node (lf 132503030833321) (lf 1022439174357893188) (lf 132503030833321) (lf 132503030833321)) (lf 2072797) (lf 3244337) (lf 954865387127128108))) (node (node (node (lf 1155085) (lf 1035944475010842682) (lf 1155085) (lf 1155085)) (node (lf 17114325175) (lf 936856480538820676) (lf 17114325175) (lf 17114325175)) (lf 1941707) (lf 138546786844677)) (node (node (lf 1269901) (lf 1135023668155351118) (lf 1269901) (lf 1269901)) (lf 13758980235) (lf 2056437) (lf 125351036977157)) (node (node (lf 15637749925) (lf 1022438071222370318) (lf 15637749925) (lf 15637749925)) (lf 1098999269653364932) (lf 1148555360443547838) (lf 1135039055815114757)) (node (node (lf 93091568025196665124454420) (lf 8117243010447808053262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122610245099727) (lf 3359043) (lf 1144030865128407084)))) (node (node (node (node (lf 1597579) (lf 119852807749684) (lf 1597579) (lf 1597579)) (node (lf 31339772813337) (lf 6936768489915630878746) (lf 31339772813337) (lf 31339772813337)) (lf 107598382910851810972958756) (lf 3490139)) (node (node (lf 1204243) (lf 1135019264605519936) (lf 1204243) (lf 1204243)) (lf 117111747322053) (lf 16175177957) (lf 9060220980)) (node (node (lf 52228882915351) (lf 1144039663905783908) (lf 52228882915351) (lf 52228882915351)) (lf 8707800064226900869260) (lf 2007253) (lf 1135020364117164037)) (node (node (lf 90673421238059478307651620) (lf 1044959918455324698) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 52233044189211) (lf 3244301) (lf 14227603486))) (node (node (node (lf 319495) (lf 1080983764853276724) (lf 319495) (lf 319495)) (node (lf 35738222026805) (lf 6936768496512700645414) (lf 35738222026805) (lf 35738222026805)) (lf 135805324288167) (lf 3359083)) (node (node (lf 1243006692703223812) (lf 1080983764853276736) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 127008023109831) (lf 8523735119) (lf 1035927976698888197)) (node (node (lf 125905692565667) (lf 9372081016405773746266) (lf 125905692565667) (lf 125905692565667)) (lf 8781650092566125297862) (lf 16443580601) (lf 139652204896382)) (node (node (lf 12819161231) (lf 1022421581634715708) (lf 12819161231) (lf 12819161231)) (lf 14832853197) (lf 3195173) (lf 139652339056670))) (node (node (node (lf 1646725) (lf 117660226945082) (lf 1646725) (lf 1646725)) (node (lf 35738356244511) (lf 7674728343549600366652) (lf 35738356244511) (lf 35738356244511)) (lf 15638241481) (lf 3383707)) (node (node (lf 1269787) (lf 1035945575730430028) (lf 1269787) (lf 1269787)) (lf 15638012103) (lf 1085498367919587504) (lf 112155286831109)) (node (node (lf 7046766631) (lf 1022431474018287628) (lf 7046766631) (lf 7046766631)) (lf 1728595) (lf 8389369917) (lf 1144034161046044762)) (node (node (lf 3959873587) (lf 1022439175163199568) (lf 3959873587) (lf 3959873587)) (lf 16980353229) (lf 3522869) (lf 116559775793196))) (node (node (node (lf 11610988683) (lf 1035945574522470458) (lf 11610988683) (lf 11610988683)) (node (lf 4362592305) (lf 8191345269503022563398) (lf 4362592305) (lf 4362592305)) (lf 1958059) (lf 94566925991980)) (node (node (lf 12684845197) (lf 1144031966921736270) (lf 12684845197) (lf 12684845197)) (lf 8043708269824413548682) (lf 2056439) (lf 131948912050181)) (node (node (lf 1400875) (lf 1022420479438716948) (lf 1400875) (lf 1400875)) (lf 9003002017000365523092) (lf 8389533761) (lf 1144046255808168048)) (node (node (lf 34638441930775) (lf 8191201123528620867598) (lf 34638441930775) (lf 34638441930775)) (lf 1827025) (lf 3162439) (lf 8855419034664868462636))))) (node (node (node (node (node (lf 548883) (lf 9371972904725949218860) (lf 548883) (lf 548883)) (node (lf 101717107957927) (lf 8117450179329202356244) (lf 101717107957927) (lf 101717107957927)) (lf 811075) (lf 3440973)) (node (node (lf 43432789811215) (lf 8855473085556978401338) (lf 43432789811215) (lf 43432789811215)) (lf 97322144410151951708749891) (lf 1941613) (lf 117659288002604)) (node (node (lf 1810581) (lf 119861130461274) (lf 1810581) (lf 1810581)) (lf 51132727140365) (lf 2056403) (lf 139646903238720)) (node (node (lf 11611234467) (lf 1044959918052671508) (lf 11611234467) (lf 11611234467)) (lf 1108007568553951382) (lf 3416479) (lf 117659287257118))) (node (node (node (lf 1089541) (lf 1080976068271767604) (lf 1089541) (lf 1089541)) (node (lf 34638576050203) (lf 6936768495413189017636) (lf 34638576050203) (lf 34638576050203)) (lf 9003074085041039229124) (lf 3375461)) (node (node (lf 10134659219) (lf 14363033664) (lf 10134659219) (lf 10134659219)) (lf 8412634141899923931268) (lf 15906676941) (lf 125351036878853)) (node (node (lf 52231030431767) (lf 1144052858045317244) (lf 52231030431767) (lf 52231030431767)) (lf 52232238784583) (lf 8523800679) (lf 119860995244037)) (node (node (lf 103915728511117) (lf 1022421580024102948) (lf 103915728511117) (lf 103915728511117)) (lf 104576584825607806998102042) (lf 3178773) (lf 116561923375134))) (node (node (node (lf 1630343) (lf 837769590544482358) (lf 1630343) (lf 1630343)) (node (lf 68723570860077) (lf 7231970450385677025328) (lf 68723570860077) (lf 68723570860077)) (lf 62129454243941) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 1144040757645852736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1646665) (lf 16040911055) (lf 102263507386426)) (node (node (lf 10846928731713944436742) (lf 9372081028500401651824) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 62127843434573) (lf 16510681272) (lf 131955757736048)) (node (node (lf 1071961176731336846) (lf 1044959920737026108) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 14832853205) (lf 3309863) (lf 1144046255204073502))) (node (node (node (lf 1812045835) (lf 1144016568389730362) (lf 1812045835) (lf 1812045835)) (node (lf 34638576148511) (lf 8560226102284798001212) (lf 34638576148511) (lf 34638576148511)) (lf 892971) (lf 112159246352389)) (node (node (lf 12550627475) (lf 9298140910026889052236) (lf 12550627475) (lf 12550627475)) (lf 5302231115) (lf 974947) (lf 14227603463)) (node (node (lf 7046832169) (lf 1022398488803180558) (lf 7046832169) (lf 7046832169)) (lf 14295916739) (lf 1139548160517701820) (lf 1144039658134208517)) (node (node (lf 12550824083) (lf 8117306059743079727116) (lf 12550824083) (lf 12550824083)) (lf 69825364353055) (lf 3440955) (lf 1144008871808335916)))) (node (node (node (node (lf 1204357) (lf 116560715268148) (lf 1204357) (lf 1204357)) (node (lf 135802505339063) (lf 7010501420816051503126) (lf 135802505339063) (lf 135802505339063)) (lf 1859779) (lf 3244369)) (node (node (lf 113259295359110) (lf 9372026955618059157562) (lf 113259295359110) (lf 113259295359110)) (lf 13624729795) (lf 7584194605) (lf 1135001673023848492)) (node (node (lf 12684796045) (lf 139652339761278) (lf 12684796045) (lf 12684796045)) (lf 100344827939109294114947084) (lf 9224480056518695862450) (lf 1026932871938015237)) (node (node (lf 12550758563) (lf 1022424877619511318) (lf 12550758563) (lf 12550758563)) (lf 23086178376) (lf 3211529) (lf 837769590141796382))) (node (node (node (lf 565253) (lf 131955623329844) (lf 565253) (lf 565253)) (node (lf 94905178115550791936065562) (lf 7674692301558441803812) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 65428391796839) (lf 3539301)) (node (node (lf 10403111059) (lf 138552693194816) (lf 10403111059) (lf 10403111059)) (lf 1630279) (lf 15906480301) (lf 138547391594548)) (node (node (lf 87650737709102135901454371) (lf 1135039061855010928) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 100949364644899552838074382) (lf 2023639) (lf 131955623329797)) (node (node (lf 8707709974640019669132) (lf 1044959919126413348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9224371956933029609626) (lf 3162391) (lf 14363033630))) (node (node (node (lf 598041) (lf 1144030865799495734) (lf 598041) (lf 598041)) (node (lf 68723570810925) (lf 8117414165925346115632) (lf 68723570810925) (lf 68723570810925)) (lf 16175145191) (lf 3187075)) (node (node (lf 100065692762246) (lf 963883583645794380) (lf 100065692762246) (lf 100065692762246)) (lf 5973286981) (lf 1974385) (lf 1035930177802911802)) (node (node (lf 15503515811) (lf 1022407284762116108) (lf 15503515811) (lf 15503515811)) (lf 14027448525) (lf 1007707) (lf 139652339056645)) (node (node (lf 11215908654132547092496) (lf 1022431477776384068) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 16980353237) (lf 3506477) (lf 116559775694892))) (node (node (node (lf 10403045515) (lf 9298086856935755857978) (lf 10403045515) (lf 10403045515)) (node (lf 12819325111) (lf 8117459209618201296958) (lf 12819325111) (lf 12819325111)) (lf 109412288176133264657432618) (lf 131950455947269)) (node (node (lf 14698373275) (lf 9372026965513663807564) (lf 14698373275) (lf 14698373275)) (lf 13893214411) (lf 679987) (lf 14362402880)) (node (node (lf 15637749927) (lf 1022424877082640398) (lf 15637749927) (lf 15637749927)) (lf 14430134419) (lf 115457101795695841518534718) (lf 1135033558256893957)) (node (node (lf 93091568025198314593337380) (lf 8560136003903971360780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14967038159) (lf 3350935) (lf 981901278542774316)))) (node (node (node (node (lf 1597575) (lf 112155286831156) (lf 1597575) (lf 1597575)) (node (lf 9076653868811560468630) (lf 8191201127926667378710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 57731139018789) (lf 3342681)) (node (node (lf 3288473613) (lf 981896874993221696) (lf 3288473613) (lf 3288473613)) (lf 55530505183301) (lf 8389501005) (lf 102263641554996)) (node (node (lf 990895282450497676) (lf 1144034166347645018) (lf 990895282450497676) (lf 990895282450497676)) (lf 130305886822541) (lf 7852564533) (lf 1144026464464650316)) (node (node (lf 33538393350157) (lf 1022421579353014298) (lf 33538393350157) (lf 33538393350157)) (lf 189121973256216) (lf 3326217) (lf 116560715268126))) (node (node (node (lf 1613957) (lf 138552827412532) (lf 1613957) (lf 1613957)) (node (lf 9224218816401005428890) (lf 8117450188125295378468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108203214782563847118798918) (lf 3178857)) (node (node (lf 7748434236364146507923) (lf 138552827412544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 118211393167559) (lf 7584211023) (lf 100059853537285)) (node (node (lf 55528894341157) (lf 9371972930014716657754) (lf 55528894341157) (lf 55528894341157)) (lf 122609573945487) (lf 16577781975) (lf 138552693194759)) (node (node (lf 12819243151) (lf 1022424879364341808) (lf 12819243151) (lf 12819243151)) (lf 68725718605901) (lf 3244315) (lf 119861129461790))) (node (node (node (lf 1384583) (lf 9298239977124063477814) (lf 1384583) (lf 1384583)) (node (lf 138551150198956) (lf 7674701321951836094524) (lf 138551150198956) (lf 138551150198956)) (lf 15638257833) (lf 3441021)) (node (node (lf 5972893719) (lf 1135023668021133388) (lf 5972893719) (lf 5972893719)) (lf 7047159881) (lf 111225344864161882050265136) (lf 1135009369739460666)) (node (node (lf 2751782949) (lf 1022421578413490188) (lf 2751782949) (lf 2751782949)) (lf 16174948557) (lf 2056411) (lf 1080983764853276677)) (node (node (lf 131953275011240) (lf 1044959921273897028) (lf 131953275011240) (lf 131953275011240)) (lf 139103053717709) (lf 3375413) (lf 9297996777246626889772))) (node (node (node (lf 9887652990688889487364) (lf 1080980471284629562) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 139650796044470) (lf 8560226106682844512324) (lf 139650796044470) (lf 139650796044470)) (lf 1941675) (lf 138547391594526)) (node (node (lf 1548443) (lf 1144030867410108494) (lf 1548443) (lf 1548443)) (lf 14698537163) (lf 2007267) (lf 125353251864640)) (node (node (lf 12416589993) (lf 1022399588717477908) (lf 12416589993) (lf 12416589993)) (lf 990909030104334484) (lf 8523849841) (lf 1135039056553410672)) (node (node (lf 93091568025198314593222676) (lf 8117261024846317568014) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 140202699612375) (lf 3178821) (lf 981902378054402092)))) (node (node (node (node (lf 1335443) (lf 131948912050228) (lf 1335443) (lf 1335443)) (node (lf 11511056563710617518104) (lf 7010609509406131847194) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 107598678058756990325784612) (lf 3539291)) (node (node (lf 1543675923) (lf 1144026463994478656) (lf 1543675923) (lf 1543675923)) (lf 125907840344261) (lf 16980517101) (lf 14227505157)) (node (node (lf 34636696870927) (lf 1135033564162654310) (lf 34636696870927) (lf 34636696870927)) (lf 8707854109071898132620) (lf 16980549861) (lf 1144027563506122757)) (node (node (lf 90673421238057828838834188) (lf 1022408385884373028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 52232909905947) (lf 3260685) (lf 14361821214))) (node (node (node (lf 581639) (lf 1144034160575987764) (lf 581639) (lf 581639)) (node (lf 35738222026797) (lf 846767995316830246) (lf 35738222026797) (lf 35738222026797)) (lf 9076870068535266394310) (lf 3441003)) (node (node (lf 10182836929063844724740) (lf 1135026961187029056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8486430125394151096454) (lf 16175194343) (lf 1135007169977434117)) (node (node (lf 8412490009117514285188) (lf 9372026978707803340900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8781587041621250719886) (lf 16510779624) (lf 139652204838919)) (node (node (lf 855780697633505422) (lf 1022424880169648188) (lf 855780697633505422) (lf 855780697633505422)) (lf 16980353243) (lf 3260709) (lf 1026940568519524382))) (node (node (node (lf 1646761) (lf 981886979388473402) (lf 1646761) (lf 1646761)) (node (lf 69823350956091) (lf 8117450201319434911804) (lf 69823350956091) (lf 69823350956091)) (lf 15638241449) (lf 3408255)) (node (node (lf 50031738740763) (lf 1080981572004216908) (lf 50031738740763) (lf 50031738740763)) (lf 14027399365) (lf 1085498367919390896) (lf 112159112134720)) (node (node (lf 3288670245) (lf 124803965714444) (lf 3288670245) (lf 3288670245)) (lf 6107586627) (lf 114852565098911132447113276) (lf 1035953265466703877)) (node (node (lf 12550856883) (lf 124809334456408) (lf 12550856883) (lf 12550856883)) (lf 1826911) (lf 3424567) (lf 117659287420972))) (node (node (node (lf 13758472331) (lf 1135024766324801594) (lf 13758472331) (lf 13758472331)) (node (lf 4362575921) (lf 1044949469739286608) (lf 4362575921) (lf 4362575921)) (lf 1859787) (lf 918828887084204037)) (node (node (lf 14832328845) (lf 8412697195586731589710) (lf 14832328845) (lf 14832328845)) (lf 1679437) (lf 2023651) (lf 131950455947328)) (node (node (lf 3959791659) (lf 1022421578950361108) (lf 3959791659) (lf 3959791659)) (lf 1098999269653250196) (lf 3162371) (lf 1144052852273938437)) (node (node (lf 31339772698647) (lf 8117423154432903200782) (lf 31339772698647) (lf 31339772698647)) (lf 1810641) (lf 3227975) (lf 9298140892434703007788))))) (node (node (node (node (node (lf 548899) (lf 9372026947921477763116) (lf 548899) (lf 548899)) (node (lf 101717107957911) (lf 6936669408524805292054) (lf 101717107957911) (lf 101717107957911)) (lf 811043) (lf 3457357)) (node (node (lf 43432789794827) (lf 9298194943326812946490) (lf 43432789794827) (lf 43432789794827)) (lf 13356277955) (lf 7584194661) (lf 1026915279751708677)) (node (node (lf 1548429) (lf 125358688600164) (lf 1548429) (lf 1548429)) (lf 51132458639373) (lf 1859795) (lf 139647037456448)) (node (node (lf 12550774955) (lf 1022407285433204758) (lf 12550774955) (lf 12550774955)) (lf 1108003719927611542) (lf 3514795) (lf 102258474123294))) (node (node (node (lf 106501) (lf 1135020364117164084) (lf 106501) (lf 106501)) (node (lf 94905178124558541550665770) (lf 6936804524210208047140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9003074085041039229092) (lf 3424613)) (node (node (lf 10403094675) (lf 119860995244096) (lf 10403094675) (lf 10403094675)) (lf 8412670170696942895236) (lf 15906676909) (lf 126450682724357)) (node (node (lf 2617548835) (lf 1080983771698561114) (lf 2617548835) (lf 2617548835)) (lf 44535523106831) (lf 8523800631) (lf 125358553464837)) (node (node (lf 8707709976289488486564) (lf 1022424878559035428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410684874907) (lf 3195157) (lf 1135019264605519902))) (node (node (node (lf 204817) (lf 9371783759039157452854) (lf 204817) (lf 204817)) (node (lf 35738221977645) (lf 7305757426680649449520) (lf 35738221977645) (lf 35738221977645)) (lf 57731273498665) (lf 3359091)) (node (node (lf 10256524826167014998022) (lf 1135039055815114816) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 5436416071) (lf 1958119) (lf 102263641604154)) (node (node (lf 10847144912192706764806) (lf 1022395190134030348) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 44535523155985) (lf 16376463544) (lf 138552827412485)) (node (node (lf 1071961176328683662) (lf 1022424880303865918) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 14832853197) (lf 3375405) (lf 1144052852273938462))) (node (node (node (lf 1812062219) (lf 963882482926190650) (lf 1812062219) (lf 1812062219)) (node (lf 69823216705591) (lf 990895278289256508) (lf 69823216705591) (lf 69823216705591)) (lf 909355) (lf 14362402821)) (node (node (lf 14698111123) (lf 8855464088253328293964) (lf 14698111123) (lf 14698111123)) (lf 6107537483) (lf 974931) (lf 14228185152)) (node (node (lf 7046897705) (lf 1022399588314824718) (lf 7046897705) (lf 7046897705)) (lf 14295916691) (lf 9335178535360133824700) (lf 1144039658604183652)) (node (node (lf 31339638464533) (lf 6936768482219049484300) (lf 31339638464533) (lf 31339638464533)) (lf 14967070935) (lf 3473723) (lf 954875282731925548)))) (node (node (node (node (lf 1335429) (lf 1080966172666970164) (lf 1335429) (lf 1335429)) (node (lf 101717107859607) (lf 6936768487716607623190) (lf 101717107859607) (lf 101717107859607)) (lf 1859747) (lf 3178841)) (node (node (lf 1140973581) (lf 9372080998813587701818) (lf 1140973581) (lf 1140973581)) (lf 14161600707) (lf 8389501029) (lf 1144008871808172037)) (node (node (lf 14832279693) (lf 1026940576035799130) (lf 14832279693) (lf 14832279693)) (lf 100344827939107644646129676) (lf 2007157) (lf 1035940071326973957)) (node (node (lf 12550758539) (lf 1022431474689376278) (lf 12550758539) (lf 12550758539)) (lf 189121973256216) (lf 3227913) (lf 100059853537310))) (node (node (node (lf 1155205) (lf 138552693194804) (lf 1155205) (lf 1155205)) (node (lf 105016045559963) (lf 8117414159328276348964) (lf 105016045559963) (lf 105016045559963)) (lf 61029942616103) (lf 3359079)) (node (node (lf 14161207443) (lf 139652204838976) (lf 14161207443) (lf 14161207443)) (lf 12027628456416746422278) (lf 1957999) (lf 138547525812276)) (node (node (lf 11208532131) (lf 1144046261109768304) (lf 11208532131) (lf 11208532131)) (lf 114912858300615) (lf 2023607) (lf 131955623501936)) (node (node (lf 12819243179) (lf 1022424878693253158) (lf 12819243179) (lf 12819243179)) (lf 9224362949183415074970) (lf 3211543) (lf 119860995244062))) (node (node (node (lf 598057) (lf 1080981570527821878) (lf 598057) (lf 598057)) (node (lf 12685107373) (lf 8191201142220318539824) (lf 12685107373) (lf 12685107373)) (lf 132506789404873) (lf 3219847)) (node (node (lf 117657878806662) (lf 117661972922444) (lf 117657878806662) (lf 117657878806662)) (lf 7047028805) (lf 62129856913457) (lf 1035930177937129530)) (node (node (lf 15503646887) (lf 1022413881831981068) (lf 15503646887) (lf 15503646887)) (lf 132505178595533) (lf 1007675) (lf 139652339114110)) (node (node (lf 11216124835161333628944) (lf 124807723810884) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1810645) (lf 3522861) (lf 1135001672419278892))) (node (node (node (lf 13624270987) (lf 117661972774970) (lf 13624270987) (lf 13624270987)) (node (lf 140200551866551) (lf 8117504245614475083838) (lf 140200551866551) (lf 140200551866551)) (lf 1958125) (lf 8926003230)) (node (node (lf 981886983751221386) (lf 9372081008709192351820) (lf 981886983751221386) (lf 981886983751221386)) (lf 13758980291) (lf 111830139851395718072385586) (lf 119852807749637)) (node (node (lf 11879653541) (lf 1022431474152505358) (lf 11879653541) (lf 11879653541)) (lf 14698569923) (lf 1148555360443678942) (lf 1135033558861054054)) (node (node (lf 93091568025198314593337364) (lf 8117450174931155845132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 17114587351) (lf 3522881) (lf 1080980470345105452)))) (node (node (node (node (lf 1204363) (lf 14227603508) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 8117423158830949711894) (lf 1515577) (lf 1515577)) (lf 107598678076773038304280644) (lf 3359067)) (node (node (lf 5435957261) (lf 1026932871938015296) (lf 5435957261) (lf 5435957261)) (lf 11953832472922519257092) (lf 8389500973) (lf 4295393285)) (node (node (lf 17044242358287) (lf 1080989269122482276) (lf 17044242358287) (lf 17044242358287)) (lf 8707854109071898132676) (lf 2072821) (lf 1026933971449659397)) (node (node (lf 33538124849165) (lf 1022424877887946778) (lf 33538124849165) (lf 33538124849165)) (lf 1794139) (lf 3178765) (lf 1135009369000722462))) (node (node (node (lf 122887) (lf 139652339056692) (lf 122887) (lf 122887)) (node (lf 9224227823600260169882) (lf 8117504231320823922724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108203214782563847118798886) (lf 3260777)) (node (node (lf 1220629) (lf 139652339056704) (lf 1220629) (lf 1220629)) (lf 127007486189767) (lf 8523735143) (lf 100064484130870)) (node (node (lf 88253503491431971867082756) (lf 9298239996915272777818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 122609439662223) (lf 16577781943) (lf 138552693284988)) (node (node (lf 16040583345) (lf 124806381633584) (lf 16040583345) (lf 16040583345)) (lf 191323345494092) (lf 3359011) (lf 131955757547550))) (node (node (node (lf 1646727) (lf 918836583665762362) (lf 1646727) (lf 1646727)) (node (lf 1564735) (lf 8117423179721670639676) (lf 1564735) (lf 1564735)) (lf 16175145189) (lf 3473789)) (node (node (lf 3825410069) (lf 1144030867275890764) (lf 3825410069) (lf 3825410069)) (lf 13490512069) (lf 132506789224625) (lf 1144016568860000314)) (node (node (lf 3288670247) (lf 1022424876948422668) (lf 3288670247) (lf 3288670247)) (lf 16174948553) (lf 2056379) (lf 1135026961791287386)) (node (node (lf 3691421747) (lf 124808529117264) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 3424565) (lf 9371783753541599313964))) (node (node (node (lf 9887797105876965343236) (lf 1135023666813173818) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35738356228145) (lf 1044942872669519940) (lf 35738356228145) (lf 35738356228145)) (lf 1958115) (lf 94567060111404)) (node (node (lf 1810587) (lf 981902380336103502) (lf 1810587) (lf 1810587)) (lf 14698504387) (lf 2007251) (lf 126450682822661)) (node (node (lf 15637815465) (lf 1022407285298987028) (lf 15637815465) (lf 15637815465)) (lf 1098999269653364884) (lf 8523849793) (lf 1144046255204073477)) (node (node (lf 1499191) (lf 6936768483318561112078) (lf 1499191) (lf 1499191)) (lf 1144036915530088654) (lf 3260741) (lf 1026938374328188972)))) (node (node (node (node (lf 1597587) (lf 138546787123252) (lf 1597587) (lf 1597587)) (node (lf 12416639145) (lf 8191201130125690634266) (lf 12416639145) (lf 12416639145)) (lf 107598678076771388835266596) (lf 3244381)) (node (node (lf 1812111379) (lf 117661569237056) (lf 1812111379) (lf 1812111379)) (lf 125908377215173) (lf 16175177933) (lf 14228185140)) (node (node (lf 52231030431771) (lf 1144040763417411686) (lf 52231030431771) (lf 52231030431771)) (lf 8707854107422429315212) (lf 16980549845) (lf 14363033605)) (node (node (lf 90673421238059478307602444) (lf 1022413883442593828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 104576584825608357357961290) (lf 3326221) (lf 131948912050206))) (node (node (node (lf 1171591) (lf 1135039055815114804) (lf 1171591) (lf 1171591)) (node (lf 68723839311931) (lf 8117414160427787976742) (lf 68723839311931) (lf 68723839311931)) (lf 9076870068535266394278) (lf 3457387)) (node (node (lf 14295408787) (lf 1144034160575987776) (lf 14295408787) (lf 14295408787)) (lf 8486466154191170060422) (lf 17114734831) (lf 1135007170581987382)) (node (node (lf 1026913085091496068) (lf 9372081021903331885156) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8781650092566125297806) (lf 135256306679992) (lf 139652204912766)) (node (node (lf 1071961176731369638) (lf 1022431477239513148) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1810651) (lf 3162407) (lf 1135026961187029022))) (node (node (node (lf 109962438164612) (lf 1035930175722225722) (lf 109962438164612) (lf 109962438164612)) (node (lf 35738356211743) (lf 8191237177614407335996) (lf 35738356211743) (lf 35738356211743)) (lf 16175145161) (lf 3441023)) (node (node (lf 50031738707987) (lf 1135024767532761164) (lf 50031738707987) (lf 50031738707987)) (lf 15638012101) (lf 1085498367650955440) (lf 113258623778880)) (node (node (lf 3825541157) (lf 1022438071088152588) (lf 3825541157) (lf 3825541157)) (lf 6107586579) (lf 1139548161054703836) (lf 1080989262411497477)) (node (node (lf 12282388643) (lf 127558583386200) (lf 12282388643) (lf 12282388643)) (lf 69825364451407) (lf 3277113) (lf 981879282807078956))) (node (node (node (lf 112711552835723) (lf 8412697184591615311930) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362543153) (lf 999920069864292440) (lf 4362543153) (lf 4362543153)) (lf 1859755) (lf 927836086473162757)) (node (node (lf 14832607387) (lf 9298140911126400680014) (lf 14832607387) (lf 14832607387)) (lf 42336231399437) (lf 2023635) (lf 138546787123205)) (node (node (lf 3959775267) (lf 1022424877485293588) (lf 3959775267) (lf 3959775267)) (lf 122609976533143) (lf 3227907) (lf 1144052852743716988)) (node (node (lf 34638307581975) (lf 7010501419716539875348) (lf 34638307581975) (lf 34638307581975)) (lf 14899970256) (lf 3260743) (lf 9371927868729675431980))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9372080991117006307372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015777091751) (lf 8117261029244364079126) (lf 105015777091751) (lf 105015777091751)) (lf 1876195) (lf 3490125)) (node (node (lf 9961376916589078724614) (lf 9371981919621785370682) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 13624713411) (lf 8389533805) (lf 1035922479140667397)) (node (node (lf 1810573) (lf 131955758366832) (lf 1810573) (lf 1810573)) (lf 100344827939109294114947140) (lf 1859763) (lf 116561923375109)) (node (node (lf 1400995) (lf 1022413882503069718) (lf 1400995) (lf 1400995)) (lf 1108007568553853078) (lf 3547567) (lf 4295393310))) (node (node (node (lf 172037) (lf 119860995244084) (lf 172037) (lf 172037)) (node (lf 94905178124558541550665754) (lf 7010591500505180471332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9003074083391570215076) (lf 3457381)) (node (node (lf 12013707411) (lf 125358553464896) (lf 12013707411) (lf 12013707411)) (lf 8412670172895966150788) (lf 16980484301) (lf 131948911951877)) (node (node (lf 2885984291) (lf 1135026967227105370) (lf 2885984291) (lf 2885984291)) (lf 52232104501263) (lf 2089207) (lf 125358553751652)) (node (node (lf 8707655931444491223180) (lf 124805576327204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9224371956933029675210) (lf 3277077) (lf 117661569237022))) (node (node (node (lf 598033) (lf 1144014369366474806) (lf 598033) (lf 598033)) (node (lf 68723839311925) (lf 7674692308155511570480) (lf 68723839311925) (lf 68723839311925)) (lf 13282160193960214593576) (lf 3252619)) (node (node (lf 10256632912558071889926) (lf 1144046255204073536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 5973286983) (lf 17114718415) (lf 116560715898938)) (node (node (lf 127005875314855) (lf 1022399588180606988) (lf 127005875314855) (lf 127005875314855)) (lf 12396576851988690042896) (lf 1024123) (lf 138552827486332)) (node (node (lf 1450033) (lf 124807321157694) (lf 1450033) (lf 1450033)) (lf 16980353243) (lf 3440941) (lf 837764092583641132))) (node (node (node (lf 9597722763) (lf 8855355991966666555450) (lf 9597722763) (lf 9597722763)) (node (lf 69823216705567) (lf 8191345264005464424508) (lf 69823216705567) (lf 69823216705567)) (lf 1007659) (lf 119855827861509)) (node (node (lf 12550627467) (lf 9371972922318135263308) (lf 12550627467) (lf 12550627467)) (lf 6107553867) (lf 974899) (lf 14361821189)) (node (node (lf 11342766245) (lf 1022407284896333838) (lf 11342766245) (lf 11342766245)) (lf 14698602707) (lf 2089087) (lf 1144039658738401380)) (node (node (lf 33538661720085) (lf 7010609501709550452748) (lf 33538661720085) (lf 33538661720085)) (lf 14967070927) (lf 3506491) (lf 963882481986666540)))) (node (node (node (node (lf 1597573) (lf 1135009369000722484) (lf 1597573) (lf 1597573)) (node (lf 135802102669463) (lf 7010609507207108591638) (lf 135802102669463) (lf 135802102669463)) (lf 1876069) (lf 3211609)) (node (node (lf 3288473615) (lf 116561923375168) (lf 3288473615) (lf 3288473615)) (lf 1613893) (lf 7315693645) (lf 1144008872278605868)) (node (node (lf 14832607381) (lf 1080983771564343386) (lf 14832607381) (lf 14832607381)) (lf 112713566560397) (lf 8389566565) (lf 1080976068271767557)) (node (node (lf 1417261) (lf 1044959918186889238) (lf 1417261) (lf 1417261)) (lf 23086178328) (lf 3260681) (lf 1144014369366392862))) (node (node (node (lf 1220741) (lf 139652204838964) (lf 1220741) (lf 1220741)) (node (lf 9224227824150620029098) (lf 7231979450987862016036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 65427989127239) (lf 3424615)) (node (node (lf 12013756563) (lf 119861129461824) (lf 12013756563) (lf 12013756563)) (lf 12027736542807803314182) (lf 7584211047) (lf 139646903238708)) (node (node (lf 1351717) (lf 1144052858179534972) (lf 1351717) (lf 1351717)) (lf 122609573945543) (lf 17114783959) (lf 138552693194757)) (node (node (lf 12819243175) (lf 1022420481317765168) (lf 12819243175) (lf 12819243175)) (lf 9224371956382669815962) (lf 3227927) (lf 138552693194782))) (node (node (node (lf 79791760605869320014184452) (lf 1135024766056366134) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16980091067) (lf 8560136023695180660784) (lf 16980091067) (lf 16980091067)) (lf 132506789404841) (lf 3375485)) (node (node (lf 117659959222406) (lf 981901280690257996) (lf 117659959222406) (lf 117659959222406)) (lf 5973352521) (lf 7584161841) (lf 1080966172666970117)) (node (node (lf 8486322021408760414342) (lf 1022418279878557708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16174948559) (lf 2072827) (lf 139652339130494)) (node (node (lf 16174686381) (lf 1022438074846249028) (lf 16174686381) (lf 16174686381)) (lf 1810637) (lf 3211569) (lf 837764092986343468))) (node (node (node (lf 7453250302387237781643) (lf 981901279482298426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17114325179) (lf 8191291221909447508030) (lf 17114325179) (lf 17114325179)) (lf 1941731) (lf 14362402846)) (node (node (lf 1269909) (lf 981901280824475726) (lf 1269909) (lf 1269909)) (lf 14698520779) (lf 2023669) (lf 119855693643840)) (node (node (lf 12416524453) (lf 124804099932174) (lf 12416524453) (lf 12416524453)) (lf 14698569875) (lf 1148555360443678910) (lf 1144040757645852677)) (node (node (lf 93091568007182266614972436) (lf 6124994650483552600078) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 17114587343) (lf 3547567) (lf 1135023665873649708)))) (node (node (node (node (lf 1335435) (lf 14361821236) (lf 1335435) (lf 1335435)) (node (lf 35737953558581) (lf 8191345243114743496726) (lf 35737953558581) (lf 35737953558581)) (lf 107598678076773038304280612) (lf 3391835)) (node (node (lf 5436219409) (lf 1080976068271767616) (lf 5436219409) (lf 5436219409)) (lf 11953940559313576148996) (lf 7315497005) (lf 8926003252)) (node (node (lf 34636696870935) (lf 1135032464651026532) (lf 34636696870935) (lf 34636696870935)) (lf 8117504253868195217548) (lf 2007269) (lf 1080977167783411717)) (node (node (lf 90671650296583557193433100) (lf 1022431474957811738) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 52233044189267) (lf 3195149) (lf 1144016568389681182))) (node (node (node (lf 188423) (lf 1026940568519524404) (lf 188423) (lf 188423)) (node (lf 1548349) (lf 8191345250811324891172) (lf 1548349) (lf 1548349)) (lf 108203214782563297027211302) (lf 3309929)) (node (node (lf 10182836929063844724740) (lf 1026940568519524416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 127008023060679) (lf 7449927759) (lf 117659959091254)) (node (node (lf 88255274414891845003001860) (lf 9372026973210245202010) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 131406606491791) (lf 16577650871) (lf 139652204838917)) (node (node (lf 12819193999) (lf 1022424879901212728) (lf 12819193999) (lf 12819193999)) (lf 14832853205) (lf 3457315) (lf 138552827412510))) (node (node (node (lf 1384581) (lf 116560715317306) (lf 1384581) (lf 1384581)) (node (lf 35738356244535) (lf 8191210156016643063868) (lf 35738356244535) (lf 35738356244535)) (lf 132506789388489) (lf 3359103)) (node (node (lf 5972893717) (lf 981902380201885772) (lf 5972893717) (lf 5972893717)) (lf 14027399367) (lf 1085498367919587536) (lf 1144016568994218042)) (node (node (lf 3825541159) (lf 1022425976460066828) (lf 3825541159) (lf 3825541159)) (lf 1080978823360118984) (lf 2072701) (lf 1144034160575987717)) (node (node (lf 3959857203) (lf 1022438075651555408) (lf 3959857203) (lf 3959857203)) (lf 16980353237) (lf 3473717) (lf 918828887084367916))) (node (node (node (lf 9887797121270329483268) (lf 1144030866067931194) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362592313) (lf 8191345268403510935620) (lf 4362592313) (lf 4362592313)) (lf 1958091) (lf 94562295316485)) (node (node (lf 12684845205) (lf 1026938376609890382) (lf 12684845205) (lf 12684845205)) (lf 14698504331) (lf 2007219) (lf 126452763508800)) (node (node (lf 15637881001) (lf 1022413882368851988) (lf 15637881001) (lf 15637881001)) (lf 1098995421161226388) (lf 8523751489) (lf 1144046255673950320)) (node (node (lf 34638441930791) (lf 8117414147233648443406) (lf 34638441930791) (lf 34638441930791)) (lf 1827037) (lf 3342661) (lf 1144031964640034860)))) (node (node (node (node (lf 1597603) (lf 139646432968756) (lf 1597603) (lf 1597603)) (node (lf 12416630952) (lf 8117423161029972967450) (lf 12416630952) (lf 12416630952)) (lf 134705812644005) (lf 3318163)) (node (node (lf 5570207763) (lf 1135020364117164096) (lf 5570207763) (lf 5570207763)) (lf 125908377247941) (lf 16175177901) (lf 14361722885)) (node (node (lf 34636696838159) (lf 1135039061720793200) (lf 34636696838159) (lf 34636696838159)) (lf 8707854109071898083468) (lf 16443547861) (lf 14363033733)) (node (node (lf 103915728511141) (lf 1022418281489170468) (lf 103915728511141) (lf 103915728511141)) (lf 104576584825608357357895706) (lf 3211535) (lf 138546787123230))) (node (node (node (lf 1237127) (lf 1144046255204073524) (lf 1237127) (lf 1237127)) (node (lf 33539064504365) (lf 6936804530807277813808) (lf 33539064504365) (lf 33539064504365)) (lf 9076843046387410583718) (lf 3285391)) (node (node (lf 116558232961156) (lf 1144039658134208576) (lf 116558232961156) (lf 116558232961156)) (lf 8486466157489772093574) (lf 16175194319) (lf 1144014369836744758)) (node (node (lf 1026915284316102788) (lf 9298240003512342544486) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8781650092016033906830) (lf 16510779576) (lf 119861129830490)) (node (node (lf 1071953479747289230) (lf 124807186939964) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 121510733455565) (lf 3211559) (lf 1144034160575987742))) (node (node (node (lf 1138699) (lf 1080966172667019322) (lf 1138699) (lf 1138699)) (node (lf 69823350956087) (lf 8560172059089269456956) (lf 69823350956087) (lf 69823350956087)) (lf 16175145129) (lf 3473791)) (node (node (lf 50031738707979) (lf 1144031966787518540) (lf 50031738707979) (lf 50031738707979)) (lf 15638077641) (lf 1085497268139327664) (lf 14227603461)) (node (node (lf 7046766629) (lf 1022439170599796748) (lf 7046766629) (lf 7046766629)) (lf 14430150867) (lf 1139548161054703804) (lf 1135032458745249797)) (node (node (lf 12282388627) (lf 1022439175968505948) (lf 12282388627) (lf 12282388627)) (lf 52232909873183) (lf 3359035) (lf 1026915279751872556))) (node (node (node (lf 13758734477) (lf 8855419042361449857082) (lf 13758734477) (lf 13758734477)) (node (lf 11806208975238779568176) (lf 8560289170271767347292) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1663147) (lf 116559775629317)) (node (node (lf 1220749) (lf 9298239990318203011150) (lf 1220749) (lf 1220749)) (lf 51132727140421) (lf 2023603) (lf 138547391594560)) (node (node (lf 3959775243) (lf 124804502585364) (lf 3959775243) (lf 3959775243)) (lf 1108007568553951430) (lf 3260675) (lf 1144052852273938439)) (node (node (lf 93696104730989123407855654) (lf 6936768486617095995412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 827491) (lf 3342663) (lf 8855464070661142249516))))))
set_option maxRecDepth 524288 in
private def p15430 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27f45178a271416086404d8af3146108b602b84f102f203b401984230de62c3433c81330012087c35a800b00a200c402c80cb04ee08b4204899f130a00340fd899a84ef14ac374422d81da19b427881790066108c3798b0d0cf204cc004800b00a2032c02b821f0d6a092c24683ff0a2200c402c85030dee003425a8211045a10d454c86570cb2188c31684168423289450481fb144100260c484c10062076c135822f046a03ac07e86ef0c12002436d8481001f0ecc4d440098dde00b4004800f006200cc30482f90db60d3c1d98a33146a0c044f140ed82f2091c2888b0d0a8e00cc21184f10422094c2ba80ed0a4e1d94246827681db15d429c8ad7005e00b4005800907d20fdc07681128a732c3401984230eca091c2888547091a15d413bc6d50d1e14e40eb813302f609dc13c81eb033218562eb85c98c86172229cc6d50d1e075c099817b044a177c32c85c50ba6066413e81ea842305e402b84f10312189c10f8673042213fc30a421182f200cc2118ac30a722b0c0bc8b0d0aea015c10f82108ce709bc339852b0aea1d32339cb0d0066108c29c85750421140e260844b087a06bc28142118d7e1a3c108862d8882150a313c18909e2076c1358615845e03cc11a4609805a00cc1a9831e8bdb112c2948af88a7315d43b24503889612ec26c443587b60f841f186ef0dba2a2437441bd8c8618220bcc1790a06110401984230ec213c437f8b0d0d1606f435e86ab042304cc29c41bd8d161bfc27d8475006218e43be86ab026609144d0825304d6268c130867282f300cc2118761161a1304281844b0eda13c458786ab0dfe1a2c248844107fe144c29c8245082e1af431186270a5a18e410886590c861df40e385df0c5a175c2a48523096a10d40a08615037a05e40c485ed0da1185613586d104fa075c0f5453989220ffc289824503aa085c20b846783d60e9631386430bad084629686ff0d16124422083ff04221aac2898245082e188c31286590c9218542e3819902f2119c234817b09021b440ed8ac304d608d4285877d01b20e941ac87550ce60f841d142118a5a124422083ff09ee143429c84170d56188c31282450cb2192431685c7033211940bd86d1158609ac3be82110a46050421a4b0f961a1a2c01984230ec204cc3554b09805e00cc5844b0d805a00c40e78181034d2c2e31286490b8d07fe0ea821703fd2c261e681e2960f13cc27d853a960b04cc4d04b0383662712281c5030a321cc2580c24d03552bfe1a984d695fb130426c4afb897a15ba57cc4bb08792bae293853a8e8f12fc1a784d68c5f14ac29d45038a7614ac3a344f98a5a14f2211c4070a2e115421144f189f218bc01780330a0613c4575462f8c5e13e401780330aa2140c27883770aea1ce2575c3770e612ba632186268c5f13e401780330a0613c41bb86e089f32bac574845f0c5e13e402e484384d2210a2c6c6470b1a013a57bc6250c92194a3e7c60d0b57192c2d544f98aa2140c27c803f00860e143a785750dd51f2640487cf04821f22404c2430496202257ac02b15e72bcc05c864d8c1e169632685a495e70b2c1c94af1807a01040df4aef813603122edc6490bb518be5748aeb15dd10ce29184b5070a0e0c1ed82ab0ad618bc2194aef88be13e4281805d154200fc1c287488b2f19342cb4aed847a1a4a575c4f909e2117429d458f8726013c2c7861095d313e4278853a8ecf1d943b3805c95cf073c5574ae5839e2b8e26081c086f7153c1eb8a8486e708a457083a283c70dcc27a837a83c3078c0f082f0958715442648ac295c317a42f7861a9577154c55d4ab98a9e2ae256fc5ef0bd118c63218630957b15341328abc83b315340ec826304492b76528864e9537153412c80db15ba089c2348a9a95bb09645434adb88f614141d6434d869a0cea540c2dd00b90efe1778361077e0eb20c6c58f009d062e2aa847f0316063454045898b12171256cc49d09ad18f631e846a95af12f42b64ac7893e0bcc5634ad58776158427a83a695a706242404ad186be0e0a567c185049a01fc0d44acd8cb21852565c51d07ae1582564c51d06e90e1e1b1836500410e061c384fd07012b1e25f8480886f100421b4ac58a5e15b2561c26f0add18e6138856e8c33162431c846a8b0b161430c4ac180fe06aa178c2f105da00822c1c5830c2d18be317865c957f102c20680208c0b190c302462f8c9218ba55ec1d904492aee28e83c10ab92ae61e5851d0ab92ade30a86590c9d177605180be8437086c02785dd0b1f18fc2c74ab5850a0aea559c209043d2ac61b383a8814f02a4053850a955f0fe426d4aad805e0172555c12d02752aa62aa818509012a9e1758480954b01040b4805c954713241394aa180860b6402e4a9f8346074a2dcc64d0b710036020800c953b01040b4800d829e003402e45f98c9617e21a8c35100b92a6e27583a09533152429282690ad52a5e16f805c95230d841db8a538aa60f9c5484a518cb2177a2c1c5830cb5279e52889e70602294a545c3ff0a2612445454a958a9e12a412885150abd2a4e2038422951b14dc28545ed84b62a322c3c5870bd90fc62a9836707e22a4617983a6951f101c14f84268bc319442f04a8d83ae0892545c13308392a261798367075d2a1e2a580db04512a1628e856495070eb4284823295030eb41b6836f0041) (q (ReplayFast.packedGroup 6 0x36c5554acb82f60892553c29f08450c7e22f800900b90c5e18f8471062d0a8615282a109462a9a2f5c5af0afd167614a85eb0b392b1627784fd06e9108623684770635053629a84c5029a10f220fc0d70136031a107c4210549029e0b8801b014e107c09e4205841e081428545b38c4216b42d7c5a50171038605080e1018a16bc2d94ac380ce022a560c16d02792a060b7813a8fc3075410b81ea806700cc54047d3903a1f8411f88608f9b203c11d87cc848b091411c87d2956f019c0404ab5879e27f24d5c36707051f2610480ce8b6f162c2db8446826b049409a41a1834204ea3e3c98303ce26aa312c7c90c4a08f412387c6951b15540ed8a8c8f9f076c3e74ab18aea22e2555c1d70472089a3e7c26b031208d21c8c7cf07212a66293875481fb076c135818901f92a26133885e950b076c2854a83898614cc15c843a94ff04cc289841689cf139c2b54a37830206a251ac181038109c62988271099215ba519c0db0455289e2888495144d03f611a80fd045d28c60338020945f12e454c4a278496156a0ecc17b04860762512c37503c6147c1514a2188d20e8a505c35f06e91db6126876c9413062411943b985de0ee24fec4ab00fe0c6a4f1c36106e126a61af8370933f128428d855c93370b6429d429b89460a6c54948098146032a230c17708c11db60c282328ec305cc10f47558a2a14ea3a6c4ef09fa0f341ba41878382070c0c3814e8dff062411746f78dee0e7a2f4c2670bd2185a37bcab70ab51bce1e4829f06be147c1b846ef87a21582374c4a70ab91b76035808a8db711c42ae46d589921b46293856c8d87132434b46bf8946147c14f8a928cb3129c1ec855c8c970b941ce43b987720e9a324c17508c1191e250851b0c8b0f442ae464385ce0e72320c01d019518fe172839e8c7b0e041bf836b019518ee1f28367074d189e246855a898f131c31344338a9210ca1b9c54d06e518de2a98ad48c6b1554541462584922022076c4fd01d9188601b8aee8c3f05cc02e46138a560e1220ac4ab158108a62a68228855f0ffc20a4137805204da09ac02902690a560158294852f00ac14b4073804a01ca03ac02500e901de0128076818f00dc06340c5806e0312061c037018502ee01380ba810f00d40434089806a02220a1c0390285051601c81448173009c05c403b80760aba156c03b05590ac601d82b089db196427642838cb20a0a2c8c6590b21001e31f80068beb18fc2fa45c18c7e17022ddc63f0b75166e31f859a8bfb18fc31a45a18c7e16822fdc63f0bf915f6323857c8b5f191c2d745ef8c8e17ea2ecc5ef0bb117362f785cc8c0f188430345ff8c8618f2095c643025517de32186408bab19242ea45f18c9218922f5c5eb0bed170e2f586128b7b17ac2ff45b78c3e18da2dac61f0b8515ee325857a8b27192c2de44ed8c8a13b2235c63b08d50a0e2f88282825716dc09545918b6a04aa027c593009d162e2c8804e8aff162c02740078afe001a2c0c581000d15f62be80068bd317a42f786518cc215aa30bc3e104ce036c11384eb0a9208a423484e708ca15ac32d86510c2e0e8a112c54d0449089e2a6822684571534115455b8a8e156a2b5c5490ad50e7e2a5839e8747152c1d1439d8a960e721d0c54b0741105e1ff841688370ffc20d441987fe106220ec3ff08390a2e021828a80db00f403640518aa2014235ec55115f51ad62048af88c1312ac567454f893a1822278c54f09e11aae0c08ae48d43154456b46978aa22b12345c54f150919e62a78aca8bbb00bc2ee467380862ad2336c5531561195e0b38aaa829f01040a742bd80860af2160c04305810aee02182ba857f010c15f45718aa215c22b7c5510add15b62a8856c827700c409d43ab8aa60eaa1d4c553075108d62aa8234875f154c1d743a78aa60e9a1d6c553075915862a78560819b00fc06640cf807e033a045c03d011502060168080817f00bc05f40cb807e032a212c407084910fe204843e887b102421e443b881210ea09fc031027d04f6018813c854700cc15142a180660a82153c033054d0a9601982a4855300cc154422f8aaa08ba118c555046108ce2aa8232884f101c21345658a9e15922b1c54f0ac5157e2a7855e8abb153c2ae43bf8aa60efa211c499084518e624f8b0c8c5b154c56d457b8af6001a313c5510a4e0fbc2b640b7809e02dc2d2858a851b0af4205828d0a1501be28580b308fa01ba196c0d715e901be23d806f157d07ee51c8a3f03f62832145c32d05160aea036c06d011517b6204814d0bd9177e28b858988aa14ea2a2c491026606622a1ca7f146e104c53b45398a56140e28c853e886b14641bb42f98a8613bc2a24277843a0172116c03f0082084a10dc5190a750866295837e8423035410d41798b12177a076c4f50a7d003620485ec80130024006869680a3149c57d400d82f215d400484f10d5e149c56b83ed0d41002658684c102f2151c019842309e2144407686f30cf2123412581330012094c36181d702f6003438180510cb2177c11282670cd901461ff86230b8a105c0cc8441038e1362006c03113421304005805100ae0164293863915f6140c35a821f001a032c108400981da002438180238a4e2b0a004cb0d09e203b40bc86790066108c379813300121ad402b821f045a00bc011800b00a200c4065866d04d2) (ReplayFast.packedGroup 6 0x10140954295880a1642149c46f158106860b681a085170f8c517420982e62a7a0fdc4a707a507e616b828a83cb0b5433941e18062195a071c2f103c2038c11941c381b21db20ddc1cf146d06e61288562836f149c350419d88ae0a6a0b8c0d305022be2025c38b00960e3a0b4c03701a616320b3c5170849055e19986dc82a3004c152413788da11e40d2413585920bfc2fa829481c31db455480c781ce038c55f40bd85c60c1a05bc5150cb102c616b82ba815f1ee447c83df1251029e24d8ab88147070c23c81ba80cb14542b0406389422c3a027c1db0dfd01362058407054901261b383f3074d004627e84f50a75002e10480ca800b00145068a49014627fc00580110c1d006e20989048017002c52782d31491002e00e8005141a013452380470022028c4ff80ab1432002c0248099002a05ac0b881771472288c51f81e5149202ec2d3859b0b7604d409b818f02ae2d2c16589e514860c440404011800a283405180a6800b002c04c80051492034c0088a3f02ee293c169804f13fe029450c801b0721013e0088a3f1492034c00581770726293a01dc4a3151d004652480d3000a00444ff80a5020603fc50c8a4b13ca018c00d80e107320fe4526401b822a046402789f506662932008ca4901a6026405c85a30b56085452480d30182002c04c80c703f605ac21c8a4e800b291c0088099000a27fc0528a19003600ec027c015022a2d5200dc00513fe0264190801b148600ec0528a190016016c00e89af1362045408c811713ea29345208337036e02f4150401b803600144ff80a5143200dc0248099005605442d880c5009e031a00dc00513fe025407f89e4800b001400d80950122279456189f48037009c01b800b0092026400d806502d2059c0b58a3f1446293c0f282d1016d006e2d685b10b4a006a032c027006e030400580490132031c03281fb0b3205dc2c682d1149d006e013804900360632032c005002a188404589f5022a019450c80f101ea27945a78a4a8037002c04c82d10035001601380370016012404c80b1000a02bc0c685ad05a2169400dca4f02e205dc511819d147d001604a89e516a202c42fd85c10642001404c85b2800b02444fa80470016012400a81170036290452281b903f22d2451c8005028502c604c8b2c815f026406386210642009c0278a19016202bc149404f806e002c0248015022a006c4fa8a45058a013c0fc4293816a009c01b80c1009202cc026858d0c160c841a380f101ea27941818a4a83f30304158842903f228e40fd843102ee293a0fcc1f500b62a740dc81f882bb04940a1415180560b240c6400b80162cf2026c2cf149100460698a48801729240058a4702ba028c50680a5143200540088a450036028c50680d3013200ee06285ad0b2e2d3200dc119022a0132008c15d0146283406982c30016291c0528a190132005400d803b14860b7452780110bf216ac06280c7022a07d44fa829301160c84158403b8586005414080110bf2054415640118b2a2d32005c15d01462834008800b0b5e292402e8a4301a60b0c16f82d7149e2914140803b0be60a5a01dc15d0146283404c801b0bf216ac01d80c703ea0a4a14bc01b052e103c209813d144510e6169864c87270b4c307404f8b7a013a0fcca4103f228fa149c42908622d4a053c0a713fd05764ff80a7149202644ff80b90b52170c1c7415785f60b0c20782930546290a0a8c321064a2d52053c0d7149101364fa8aff149901261c98a3f02ca293c0ae8a2302ae28e40a8801b135e26c402480a7087214b40a7404993fe292402680490c1f026432645f58bea0e321c9c393141a013402481510132183a5abc2dd05490af616c82bc95ff0cd4045460f95fe29222d7c01100160b6c02e4393949201340248393014627fc02480990b5e183a5aac08b13e92d4e0a78a3880cb018403289e516a303c450c4b4d82062d345254075812a0c0403a4b4f860601d25a6c0ff01de279450c809506062d2e031807496930b141564b4782ee01725a2c3c316870d841d64b4182d2087a550c17115412cfe1b083a8967b002c008805c850f0a1c151420f85ba083a2f5c0270bd5147628e856085130a24153419d83ca02ea0cbc19708c6067259dc0d70c9b02e4326838c815b02b4066413782a6049409b4b3982ee05bc2124b37866a1b7259ac4a909e62cce128855e958311f40d58ac10351030e068809b01852cc60598abe965f079c09a4b2d8b4e02e2595c06300e52b06203840d15812ca60f38828964f13542304b25813a0cb2591c4cb08c12c862ff85e504550e461c880c49633101c2068b18865f13ec282840908160e141c1832f05752c7e0e8817709b12c460178b10963b117426b4b1b89f613cc16f853a933713ec279899a963305bc09e4b178a26104c0f54b15839e1362589c177043d2c460528069157d2c3e28d8564961b03a4072802095ff087c0fa8391018d2bee236847303812be61c682970beb17d43084af582d2053a549c42702e22a4a09fc16f027d2bae00d813c89bf146457544dd89be11b426e4af3893a2bfa577c36706fd0ae615c853306fd0f4e1e9868a855f0a3c1574a858aaa2a12547c51f151d19b61f2866c87730f941dc4ae583920662117c1db045d2b6e25e869695af181c3144ad587d215b21b1c4fd06c614ec16e82a2959f))) (q (q (ReplayFast.packedGroup 6 0x1abc3be87650eb21c4c099800e8acb036c43b423b880e23244038841111a08ec2b289a09383201c446823b119126e60638232934711d423784da933b0b9c5264991818e08d2402c47508de135c58d82768eef073c0d345fb88de17ea2b2c93d0266201a07dc40d081603ea064c0c90aca15e454f8409080e2c1c23082dd0eee191449147778a0a13cc368464588de13cc3224565960e2a7c2038505081213cc23082dd0da222b2111c1d7048207aa0cfc46f09e604140838564821f041c18a410d8812102c51f40fb961a18b2072c407081a067c070c16d0275032641f8a9f0eee0324445877908ea11ec283846f043a038454f8b190192222c4638407127620140e98133133a09e413589a281932a7c41f84071276231c55082150192071c5518805166a250c0878293163205cc3bc87770a0a11f4283840d0816105403c88eb004203941d880fb1322270408680b304462acc4dc49c1880e24ec24688c715422aa40c340e593820ecc49b80e50c59043e08780c89547075c289817b0266151430a81ea821f043c4ccc441160d043e0b987790eee1414279805d13320b744908371021e0dda4ccc47b0a0a042407983ad133224dc06d87c281932a8c10a88c71542101c49d8b19107e144c0eb80c9100a04cc0f585d314a20e4c554c2590f8503263bc877708fa141c237840d0816069c07c807902160084064892c95472a8c4634aa1847608f45504aa3880e24ec23e846f163220fc0d28239160a2012550c805166a250a54fc4fb09e614fa54ec8ad0af2248254bc47308f21362370c35f0dc12a3e1af8ac8869b117422f805c85d712fc021803d05d60d32374c5150dd100c60188aa083ff149412f81fe94ff15d442f41dd8a6e077428546e18a322a32174c2e90745084637086e500b9058e32d85e10cba175432f85c915d212440bd81d7047e0e4c28981330f722af40cc81eb145e07c412d841d059a058c1084a5386960ff22b8c3ed0ae1170e1f4836e830f075c2888186875f154c2e183ae949f148c2b54a4d87be0e7a185c49307660c2a525c65514932ba43dc4a47891e143c522c3b30ab5290e25e8ad89483090c3f14a3f85b20aea0ddc49f0375044618a811106310f1617783c494730ef431d4a378f560f844814a35897e0ce2517c19b01260662511c4c1039e23e2273c3af07ee0eb21e2c3c5062908962a484b905c617fc2f2865f09ce089250cc3bd14a526be25e8ad4910f13d427783e9135e2b52442c52b0bbd220e25e88718a4e2b52365c6cb10e121e629385de90bb14ac2a046d186e2040c1bb46cb8d961b4443c46cd8a3e0a7c18b8a9306a11b2e36888870d961b341e684df0a4e14641fe86570a7d1b4636888850aea2172368cab908da28643688883110d28664418879910e0fb443c4883814e220c2bb885c941b0d841db83a693ff126c4fac5150c89162628f852b0b11021e030808693cb126c2aec5150ab926c61af851906e118d6296821e831718d41e3818a91f3127447c41d1848208f440f413783a204da15cc3eb057118de29186368b830f942e047b9892229fa31ac3c7049e03ac11984f70f7218d2233c49114fe04cc233468b87ae0944254868a8d2f0fb434b45f3839e17ca4d7c3bd08ee0e9a0dcc4a9037126ae1a9831b062e10841768b5715e524162608af291f30d4c26d47ed87da14bc3f641d9892a07623f6c56d154615c23dcc4710ac91db61f68ada8dff0a1415146f7893e130458a433b897e0cea157c441055d0f0e1e18b3e8723034c1c846db8a9a05ec24585fe8b070eac1ee85828d870a3c1bc46b587d60ff2201c3bb08050ae61af82b8875712e41ee856a87530ea41d584f50db514ce04b857e897706040df444d88e211dc26c443b86a6137214bc44d0a6612ec15b843a830f061c11241d9848607640c3cadd0ab505ae0b98aac826f05bc09b82968147028c0b581868ce72c2c2a243a5874a07c232cc26707250fce12783f28caf05dc54b464d8952158a311ca510c450bde24f81a681d303a417b83ae8c87127c0d44637896a10da310c2a705c10d1e1e383468ac3126c2ae43f3878e158427a84f70c410126024847707e5188607583c7046611fc1d645358a6a1ad22c1c5830c8510a6260842886d30e0c1c083690575183e2a884c915a517ee279855e831703ac0c543f387e61a5a2fac259159d0aa616d82a88be7060451a859b158604b40d345e985de0c6a1b5c58102850326064836b0165170e23d850a8b8314ac4d545bd8a5210ea2ddc21703d90c2e172830a8b0316d42c042f385e60f9c1d540bd868602f2200c401096e17fa2d9c3e515dd16be1d0846904510a9615283168b57029405f45a985d60c6a189c2e306190c3e18783130901169e294843c809f09ac027459b811607122cac0190115164624f84da894f0fb43614417891a143c20b436f877a0db617a8b0d07520eac1b782f700410bd61b682f5074d115e2a68b2082f308e4242843102f20e4a21cc49b09521fb2219c5270add10c6099817b15c910a60c0849f090110961a582eb15690ee61b383b8880b0b941d986f68807158c238863687a70d5402e439383ae08fc565431f88ba0c7a1c7c40108650a36021828c82e30b1c0b8438b87c217a21a3c49b03710cde01f805c8623034c06242a182a62cba14bc49f163d0a0e20182828257) (ReplayFast.packedGroup 6 0x4544a9894501c2256404b81b3129900be4a384fb0a0a0aac017806b07b60e240078281008a011c147850509e6256c1bb87ab071a0464090860d129225142fc80610db901ae0078281008a257c061895907ee01aa017c00f050200bc4ac8045001e040c035c95d026a256a017c02f128a023c4a680c300d225844a282ab001e13ec23a847b0a0a101c1ed832707120cfc47b84130d1e01aa017c2ab09f6141428384f3005e25241fc895f07120ebc081800f051e1414279895d07320dc448140e18662102420580b080d30b7c03440d1813a17aa063c177006501ae4a58b19129d019e033806b0225024e0bb8aac801f003c026c40708162c1c16e82a301260b7423d8505080e11bc20584f3009a0a8c1e6837501fe0c6a062c47d0381030e1fc895e817703bc1ba409389f6101c20484f306a6118429f4069880e102426a864880631e8c3d783b30f59003e04989cf006225f423d850508fa141c23780ff01de0404273831d132a26ec2fd823300d2003c2ac88e310d2036c3d2406992aa26ec0348093139e13ec23a83f913a215b41cc8559001222ec3fd8577037624d2049c031020625f2044c4fb0a0a021e01f8043070901de01e8a30805f00f40174069831e06540c989a5018e26ca018c0310d1e26da030c3210559017e03080728063021c4d9807700d200c42cb80b509f6141427980f301e203d44dd895506f2064c049807300be01844b5815701160cc41bf827b1145021e070806880ef01a40188597132a021c4aa8077012602245954087932a1914311809d0062169405d81e701c901de07089b280d301a44d980310b72021c4d680c31396165c23a846f00ee25540cf8105020e26ec4e784db04f613442ac88c480ef01c40448b2b00ee265400780f5139d0226203840d031e064454089a480d300c42dc8087135a030c2cb808912d601a44aa806100e6063c06380c5134901a6082840d080e06844d2808902e6021c4d680310b72169423a847d1376079c150818f021a01a44ca809d017603444c58ab30389043623d846f021e0202044cb19006216e404389ad134a02244aa80c5818a26ec0ca82a0818b255401885b9010e26b4061859701e604244ca89cf001e2d2a044c105051a02244dd40c39396101c2068097012202544d9896b12aa04140d0828d13762694044c18f0541021e06189cb010e025c04889b3036225aa043c087047608344c580d1040e271418180270b1a06342e885b1029e07344d940878476081c4e2820d1316101c20680c50b6216840aa89b3036225ac08f8087011225541908325034227244d2810d02be274a0aac15b01cb2c644d240318b5a00c4062c23b041a07d44c5841f139900c60188955005a26b40aa898b01a2039401380390b5a03142bf809b016a141428389cd083e0c440fe89c50c7226cc047896b007a019c0788b30818b030c16184fb0a0e140420484f3139a0b1c197825c818709e44e54031935a05544c580d101ca026c01c8027006226cc2d680c50126173c29989d10232265407989bb032609ec0e5403182aa262c2cf803112d60234043811f0c722712018cb03135a05544c580d101ca00e42df85ad004e07f40a180c3024a045c09189a5132a274401881570d2215fa0aac1550cea26ca0aac2c508fa11d40e381bf0196005404580cf066626b40aa8039004e13ec1f589cd0c7a035c198857f059e272a199c4fb012e022c4e58333066218f213cc2cf1399073604b827909a2073233ac173058a087a070c0e1160d0b1616289ac8c8b035c4e642c58c8a0396203840d02a605540ac89a51366274c07281a1058a2552322c1f50b7e2c640ae89a48a670fe44e689cb059e14ca31cc639016a11ec282846f09e6048408a89d1132a03cc07880f50c8a0fe44dd8319139e0dd4007855911a5053e0b98409081a053c0d7820d036207d44e2898b12d6047c0614303807200dc4d6820d13150b164dd817300e211bc279855f16320a4c4d281d3032a079c33a831e80630c0c4e980e1139600c41624691812a272a347c215153d0b1616289c88c7306cc4b54623820a26ea146c47b08de043c55b425d851a272212bc03d00820712052c25d04ae1e5a017c02f081a102c03580a5004100260048a9e8a9f016c10f4303859a0b4c4e6423b8812103457a400980122c1a116c8eb0af223b20d1ca9d124503e623e8507137100260bb8009043d0386203840905be2c9a064c7b90c460e4a063c407081a0382007c9550606272a004c645001e1c0c3828009069a0322004ca9f001e03243828008801f031c3c080c908de0c7c0638a9f10822c640078999019211d423781a30f8e03e44e141a3818e21043c0800f13322c44085847d0a0e270c11982391119031e0638b0681f313640d180f90f9e094a063c0c7009e031c00780f90f9d031e54f8177001e00b410a80c9080e117411681c704ee1d9c0e786b10d221b5c0638aa2845b2a7c007802d08ea11f45788276818f08f412487d4801f003c54f89990192101c2378b19043a031c0c78253047609244e189a108ba0c7c3b381330d61031e0648a9f001e2c6423e846f0eee031a004c46f00122012063c999019211bc3488253100e0c7c31289c2801f032427d850704d61f3c116800f018e18e4347400f89f6141c135822d0f9e2a7c064840701fa03ac063854f1632)) (q (ReplayFast.packedGroup 6 0x9f6012802b05c612241a183088217018c38c844104fa1d7c3388745058e1aec085865f0516129c3bd410b805200ac08542c7896e00ac01482710ef6148c13083e30ad6197c085cae90216106a13ec4550ee209f4146c5770ef509f6253874483f711dc50641e98a5616ca0c5c02500560b941d9830c8217144c354408f805200ac221841880c71bd435280630ede09f4334810b0ea20a343b5818b0d960f1c11c808f0c9a1a1a031c6a503f60a343b5810b0ea20f1c13e80630eb619a40c586cb005200ac01381d7047207a42eb8ae915160ba43438485068e1da213ec66902161d44146876b03161b2c1e380290056009c11b82510d4a1a1c0eb808f0ede07ec0f485d715d22a2c16341fb842e09c435c408f83ae00940148027011e17942f185c90baa065c13e81e882171ca408583b1051a1dac28e86a502160ec4146876b03f6144c16341fb846e0a343b58029004e07ec0f881d7049e1b2a0fdc10b07620a343b585d715d207ec163c99f0eb507ee146876b00562a2c128868682170a343b580290056009c16386cb0d4a075c16f870d02161d6c28987290d1607ec3438237074a2a2a085c28d0ed60b7c38683d900c6042c14f872882170094015802713da042c50142df8d4a0a343b5802500560b9416f830d0c0617c4174875b09422ae439442e9805200ac289841c85bf0a343b58483091e125c3ad86870a362cca163c28d0ed60b1c3458728858f0a343b5824f0d0e1a94394828d0ed6009401583d706f607ec03184830e1a1d6c172830d15ae2a2a162c1f10c2a066a150caf701f10a3614687690af21bd2146c2a105190af6012802b06250a8637a82470d490a36150828d0cd21bd42ba876f097a21c43a883b30e1a12741a988f914860ab658e817500b90a8624682a0851b0a3432a8ae901f20a863ad88790ede15d437a428d8ab614443524281893211543a340f9805200ac287841c80af015c07c427b80ae2d1a07dc05701f509e602b834c84ef015c2e1427580ae1b320c5c0570315097602b836e8477015c1a8422380ae0db210cc05707a5038e02b80e280df015c037421180ae09da0fec0570c3d079e02b838683bb015c55f41cd80ae2a9202ec05700b9072e069858e83831414361800e8343143c3134193893e064a0c3c241030d067e2888222814b097c052418d881a07720aec18d0511054e0a9815c833314bc2b8419586b60ba20abc35f02ad064e26085f2832312744d5418d89ea0d8a05ec489017901f602b829f06ca0e1c178807d063902b6056821282cf015c23e899082c313bc27a838482af010c01f861281070b8c1a280830651055602b8656829f009404a858a826b05bc57580be82431dc4254868882270d7c10c40bb86c202ec1e1410f94d627ec1928a6c821b0f8c3d940e58a320dd2070c52b0435034648c81d701a2011c45640d1847e05ec48c81330922110406888ad01c2175c2e481990862071c490849b15f9038645681d71232144c0f587e1042a212c28a84f881a3246449180d109221cec0618a27088208fc0bd81330bae2ba42e48a8b0332066c0e384cf060a248421d88d481a3248c22081330a26088c10a82f8818708fc0bd81d70266144c24886550ca6193c57485c90baa29445458199145e088c0f8822b059a058406a80d0808f144c11f817b008e119c13a80c881432b345288a9a8137015c1a889fc812f126422a81668123015c19b406189220182035c5150ddd016628a82370ddd015e035805700b22c24048872d0aee0842048cb09012227fc3984091961201ac02b80590aea0842047c25b072501ee58b8a8a80d72c24035407789261012035c739094e1c7a034c4c910e101861ff86190b8a1512023c7b9047e19ca022c041007a11fc23b81c4805f126c1dd855c805b010c01f838080430b5437f401b801e0a3c2828507080e1034279802f0036041c07f80f1020a25cc1bc80b3131201dc4b2808f0042261c4c781a100c22612010c01b0122023c4c68069130d006e01780ff005e00b4007828f08f6141423e8507080e103420584f306ee011c0d0806b01e202cc0838105033e0eb4119801b12c625c44b4896703ce1a744058827105a008412183b300f201ec3f2401b805e011c07881050a0a041c279840d080e06840cf800f051e0ddc048804500d2006c4ee897f134e26fc030c41316510116282847b075a003c147846f062a275c4cb81150061006e206802f080e0684282800f051e13cc1bb804500d201844ba801b130501ae01785050a0e01dc07880b280c3026c0354047805e141428380f1016601dc0238061011e258c04d806b12dd01de016840d081601da035c047167501864da897701362cea022c4fb0a0a01841c2402f89f61414204840b005e0e141c183eb13360aea017c02f008a01ac007828f08f611bc1fd831c80d7003c14784fb08ea11ec28284f307f20fec2b683a706e2002404b8a3713bd0116022802f011a0254007828f08ea11ec2378319131a25b44ea80a107ee276419c806a8143003c147850509e6275c1b88097860a2332035c04700d61b744cb40458812102c04b402f928e00bc4ab804509f61414204840b0706025e15e8b0680d7028408c8390808b003c147847b0a0a11bc27983f707f20c744ae837112b20bfc0488945166e1e8c022894880c30b5c1974045822e) (ReplayFast.packedGroup 6 0xb2600782c90596275220fc00f13b6275c4c0800112b90c3e37285750e6901be27d8501156606cc03742d9801e271c4bd8b2513250a7629d829d0a7d028e57d80a283cf079c1ba420b841609ca089c49d0bd102ce059830e8123095c070811305b2024220dc575122110661a783fc881714ac076838487070e14010837085a70d7c1c242cf89de13d41c142cd859e0b4c53d82cd14e10b3e16782c905a229d2204c3190b4d0b4e16582d314e50c662288318861f0c3c0f1419b826612440cd40278932009a14dc51708b20a6a202c8990aee23a21d4c57507510c6e1a9849d06350f662bb886687a715dc45243c78aee22221e1c8ab0aee247a1d7c7010aee1dca15ac4c3056a11442de43a98ae622c21d2c575111d0e762ba8890873315d445143918af2218a1c6c57710c10e262b98ab080fb12ac03e438782de16ba1bdc54f05f10de62888076809b13ec02643778982073c2c8430193c20c04514436f88e211dc26b4325864a298a026c4f30a0e1414026411b823627ec50a8115143d046e08d89f3022e27c21b2c8b310b2090440b434d86ca0d3411e82470f090db628c86d085b7078c16d8a2486cb1e1c3cf82410f2104e6252813886c713f41b843518a1e144441442438486092c40542a5892a0a921a6c79504721e221a3c2790a7508060af8200868b154c56343058a5a177a0a8c45d02a10bfe007830505fe256208dc11b023e281a051c4c10146136219fc5750f5d0ce6238847709b50cde2ba88a485db099c43042a5891a07ca061c65501862922112c4b9092e05ec1c9822515be138c328415188aa054413c41b586360bb41524193835a06d424040ad8a1202b200bc0170325080e1308202821b0f7408641678a0e059a199c52b0ea9038e23f80e2866318943e9432f913e0c9e4358239104904e609c8426864b297c18089ea80df13cc283850500dd023e092808e863b132421941a1834222aa18cc45300b90c4e237847b062900e6283850500710c4611e880a835711bc23e81aa860702943c5825b0f1d080e1338842833b036c0ce41c19456298c2098a58818b080c062850a816713cc0e040398166077201ac037007200d44f742658f2209943d042f185e215cc2bc870485e31e042bb8700850b0b74142802108920aea0e5c04305aa017203ac0370395000e2b9886080030cb4000800300e90ba62368473037d0b7e28a82c78a4e14fc29d8177057b09c410f42a181b62b345288a21150d0a760aa83fc851b13dc284837085170eec1d4428987822aec2388b4284fb11c4236803d00860cfa03dc23f00f5095e2958ad081a320bc3f880d110ed08a6239846d04ad01ee0eb80c9072611042f285e305f22ba42ea821500f5080620982cd0b6d07ce3ef81f3100615d42bb880113fe1ffa0f9c6d507da1fd2026c50b009a0dc2023c1d7008d07be1f3825c834322941d9888e81532d0c1d680a9017d01d603a83010b3906760bd86db0bca08a2060c5250a5614e41af80e1042a110410080c1071d062e29484490a2e14f20b7c4eb044d051e25a8a4e81f30084144837e8177051c2278534811f00e42c08152804f115426b4025804a02ec04786df011e009c36c86e70a320f3c1af80e10a720dc40bb829902dd009e047802b001e03e436f860303161a5428882410d82009c35986e10dcd009e2ea8029004e07540f782150a721b9a0c5c0f90c0a19541d984930ab6144434a40f98926062a047c08f01f2117422f857502de1cdc3b6871c82df01740ab866481f315e40b78029004e1d74246850f01f218ac2ec872b0aea1dd40cb82150d4e091c0f9408f8af2023c39584df0aea1dd2047c905011e1c1c26f819c82df023c0b7419d8aea1c420b7c51702de1c1c0d0872b033a115421d81fd05f10686029866b08aa177c31a82f882df068438786630846025c22a85df05f20a743a6816f1559068628b829f0d7e128c5538a9308b219ac02e41978a32042e293853e811f15e4249818b0c0617c407c808f048e1a9c34d86a308aa038434f408f8926062c30185f101f2181432a8601159a0b941d9855b09c215d41ce83db032e023c36a810a811f023c3954197832e1c6c3b182810ee9065e26385270d421c5a085c74b0ec616243ba40bb8216146401283cd032e2a444f181e503d202ec373412182de087a05dc3cd01760fa409040bb8a3202ea090c1e90241065e37681970af21d4a0cbc6ed0cce09e426f81968217042c01241978aea1d5a090c5750e95042e36f87230af215d439588830e6d023e24982bd0c0617c407c87250aea21e439b4063891a0a840d0402580c6042c0128197011e2a5433f408f816e0f2c0538ab9133e12a409086850cf6023c314860704fa19f426385770d19065e36f868b0ced0096012802913fe065c37c86df09160f2c33c899f046e1bc4047862b0b9a066c0bd824f0d81065e02c89ff051a125c01280290c8e065c395875d0cf20a2c31585cd033605ec12786ce851700ac54586a6832f009401481c9032e171c2e585f10c0e023c13e8715098e0a2a146c0b7004a00a4383870f00b20f2c0e48197133e171c38585f1011d0a2e2bb8762840b127c13c87468217042c39787450a321bf4015800f0a560fac1af8ad105161dc4278821b0a72081422f821e8517131c146408f890a023a085c6fd0e8a042c295821b0e5d)))) (q (q (ReplayFast.packedGroup 6 0xccc070862f05f213dc2868151001601dc167803109ba0dbc1fe817307622acc51c80f5021208c449181d10192193c48981110f6101de3b683db07ca0fe426e80771246244c3d88565009501de0c487608097244c456882f048e01da005c02d0c5e0be40a884f701c222143b6800b00960f941fc84dd0ec2062413a83b30185012e295802d0c5e0be40a884f701c20ccc442801309960b3c07c803109ba0ff416681730ec22acc0fa820d020e03d4084823106ee04fc122832513ce021c058810f02be111c31985fd0b2618440a9804b1475043e1808a2a81630c940e084130601021e2b48a5c801700b431784f50a56004c442833301c20be40a8808700160b3c27b803109ba0dbc1fe817303fa044c55980f5021202c40d4823111561ebc416808f10ea08e452b40b186de28e44884031805a0be4295862f09ea021c1aa834f0422073400680b080171db41f283eb07ee0fe448b891109ba1d840fa84f5010e07f414b81c707b60854455800b006220b448d8261028e19842c3827f046e08e4027887480170b9424784f5010e13740fe85490f5e23c41308129054e0b5400c801d02c2022c005810e825312e41ff87330e5e0f6c14b82e1123602cc155837d0a460e3c222865f0b0606f431885ff06b60d741958637010a04a41b54151805a03843b6801311aa00b40708333002605420c4c18904d6064611a80f3045d05461d288d282270fac1598a348193124c1a8855a8167248c0a3891a805b11740c8876d02ae00b439e83f713ca0c3a009c013120a117422f80b300ba00fc0218b13081502ce1e780b30192241422e845f06a612741fe805d01e20bac1fa82ef078a2d140a840b38a4e1af425e88f9019206dc278876d120a117422f83f700ba03fc0d680b30e410326009835301920f2418d833902261d840cb411386a603241e483fd022612742d481b502ae0fd20dac35301920f241fe8421093a0a82064c90508aa0322009c01304f224120c8c45f00b9004e009890508ba11541a9849d05d60f3c1fe81b50226055c13883f481930f3c0c84013920a117422f845506a61274511827101e201741e787cf05d60ff40098157077e0fd2009c01308822d5c18a80450d021a7439386c704aa0322132c26504d2098c43142a1955e0fe415684d682df294406d825902de0a8215dc2390a9a05ec0e48060849f093c03542878aee27fc411416782ce237414389ff11b50a1e14388df0aee2242143c2710a4e2334116c5031626137a0b3c167045a236a0b3c821073a237c0b387e7050e131c4654287873a237c29382bb10ca05ec24a839d11be151c35e89af04aa235c1c982e70bca233420088d90896137a0b3c39d11be15440b3839d11be1c242938879119a0f3428184df08ba024c14381e285770e7401188de827714ac28c835f02750436086879a854b29044314293897e0cf2086c10d115d06ae1d4892c821b0f8445a40af815e06ac057810d07c21e9a061c3770185090e123831081870d4412182a50ab615d445388150dc6215c06187d884f701dc06d886c83a3074443182471021090e12187d104821f2a13ac337122509b61cc890a844b08fc112422d8af2224210fc5791149082611e8247101902c631e82d7016219041b442018aee223a0eec441068612cc26940bb869e0d5429b8aef01760aea0d5c10d11e90246070853902ee02420d4c3e1034f0f743d4400180020d120c9c0010325068600086e082eb00043074167800210a20adc001150905560008a8c8277000428540bb81760862088c8ad014221da082c579103d03ee2bb88ba818b15e445e4099896212d449f408988e611e426b4057811202642b980568137026c49740ad84c20bb204dc3e1124d02663e0879d0aea1f0a047c26704c2215a044c7c50f8615e43d04075878601be2ba85731151015e2bb879e809b1e6419f87b0807300e420285750ae6225a01cc22d113500ae2bc888e800b0f24002401b89fa02b2007c029040100261e7809a800b128c13a40038052023a000c50509e6003c14786d1000202243904001800213ec279806f0a75000627d84f30a7e13ec279853b04f611740bb8099001211bc2b1800103a6000c58c81aa8007002402b80ff01e201e4001803903b9000604c800900ae13ec279853b02ee11bc2b182c908fa101c20680c5035204ec0008501009a003c01580bf048a177400289bf1312268400d815b00e900061228000818b002404c84fb09e614ec0bb8b19001e0a3c189850109f611d4282847d08de13cc0d2821f156e03140df409989f613cc29d8177013209ec22e81d30012041c149409989e60024237855f08fa040c02b8107000206a41224009960e002427d84f300df055429f4009960e13ec279853f0202041427984fb068e08240ba81090132003c14783130a020134164847501e603ec037856f0011041658384fb09e614fc4d182c9001e0a3c23d850508fa11bc2798b19162603cc08081050da20444084862d034e1574129816704da0026004841f05fe06842bb88d081332cd44f281d28073026401c42458662189412287cc80030b2400789bf137a254400089788073003c4df832d12f1000e0bb8505001e0a3c21a84750072000c55984330011000e0bb846f00722acc18f82d9069a098413380031151081e362869904821c02062c2070189) (q (ReplayFast.packedGroup 6 0x4c420880290266063c2078acd11aa0b9439d806302560ecc12080c906f2192c32a80dd01be0d6c03940638e7620bc0a58133000e235452884130262104401481d7031e144c20783ff0a96018c276835b06ba0e6c1cb812b05ca075c12080c9045619540bf80738c0a15f4183830d0b32025403940638e760b9456684e502560ecc06483a10caa037406f8605060e0c341688095165616642f7857d05060c8c21782b0800f23540a98acd00c605f40bf846908c620bc0eb8513081e1cec39b812b0766090406486550ca62ba42ea841d03e207ac14880d5000e027c04e83a0800f001c5964063905e103c01580630c9e0542031c0630056123c17287370e760d741ad882f03ae052c289840f07fe152c528861902560ecc12081870ab608ac32980df0baa067c0f8816501aa02e42d185930af60a5421681f70289018e41781d70a260ffc2a5815300c613b20a9c82f081e193c46a8151825603261d982410191018e46a85210296103c1ff854b05ca123c30c842b00c604ae0a8892280c7123c2a583ff05ca1864256882f159a075c0a584410a26103c1d9824101920e8403186550ca6037406f8ae90baa10740f881eb0e76247414880d5017210f42d18141025615ea099c40f01a223540a58441105e144c3f8824f115a248c099824b0766289c32985d50fc2212c0a6814f923a110c485800b1241050e0a185b5029d052e0a5840f02a2132c0d1414b905e144c015848f02a6248c1d9814b115a091c2ad865515d2105c097802b076622b4123855b0caa181449087f1039e060417b807106160d041bb4153881e05461278a9501a1052e5258a26827f09c4096c527045904a625382c70a3221b2089c37502ba078a087c3eb06fd041e1cf82e5005503e6244848511c1010e1308a88805703e4015820111a900ae466802b11a60fb429780430ad900ae01580f991a2054446640e981d2243c07c821f122103e607c89ff121d03e607c83d3122503e605b88a50a2a03e443788cf098e0f44477899f0aba1584171890d0952243c3f584b30576209a07cc8a50046244c127841a81d3002c48140b1889614a410d4027804e02c2004c027001102ee01380ba81c7009c0f340a9804e1022049c027063101f6013816a80f3009c1a34077804e0812036c02700f90176013809280ab009c13c4005804e0012029c027043100ce0138032808b009c1084041804e07f201fc027155900f602e8027807a009c0228575007e01b40204045807a159c022804100f21c02022c027007f27d424d83f9007d01061d780410ae61bea020c041007900fe02a803e808711b44fa40418aee15d43b9403d807a011413880410fda01da020c02707f206da01ec03d0e7900fe05b827d06ad00f60ab874e804f009c01f804305e2014c1e881b903a60bc4020803d05d227d2021c041007a014c021877300d627d4128846d08e6074c0df40438df615d43bc403f804e01dc021803f07da0e0203bc7430dd615e416f8748808b09bc022822902e9014612a831c804f01dc013805100f1009e05480770026220c00584bd004e1d040b3866f0e7e09bc1bb82710a1e0ecc364868303b21ada054c07700f301e42ba800b0dd501e6005874e80ef27fc036c00b0e91019e5628a0b03c60dfc28f802080930ff40778076802f0f8c1ef89388003012403380e901f2019c02480e9048a08dc0c0801701c61304000832f021e01e412e823900d9005e03380a90092005c13980e90aee0d942a9836707ca09740c68519115503a63568239040d038e41e8239118902a608e88408093019c05483bd009221ea054c06710c202a4407406780ce04440338247047a041c34980e901c5041e0338247020e038e2bc80e2820f019c11e82470d26041a074c245046e043c13b4067840e019c07c81d0815b12cc17183430651019e018824100ce02b42b9885e815b08dc12283bd040e043c111806d87ca0d92033c0310482081c2b9810710bd005e00b83bd015a08e408c8067104a0fc44194067848a0ef411b832100ce1aac03640ad848a06041a683bd046e1c0446480ad0226019c44f86ab07c623141b28367077228e41f280e9113211dc12e859b0686052c53781f903d1044e1de83f106c901b62bb80e2802f223443082450da6203c036825d0226005c1e34113877a044a054c11d0472091c1de80a9064e044e1f8887a815308dc12285771112127c0e784c1155e044a036c23907ce091c43583e9023a04a41e3406781161b7403680a900cd04a61908245046e06040e781bb15862b8a08ec1d1111a08e4464411983a22102089c6d306420974087c18303761304561811880f309140898079064200c408782370116047412e818302310476122849f15cd046624f81cf097604b40d24113846e06ec12241118aea0742087caed0d59041e1228001030607ba07cc527077a0fa4443829c8063207401880e30ae6207c076c4a7102d038e41e82091035032e08e8119141d031e12c8aaa81870d7c1c140b18a320dd40f18011018e03b2055c0ab0195021e277836280ff0dbc51a407786be0b6a004c24d030a10540048077079e182400f816d00fe017411d8317041e0934027837a80ef0f3c1268185082a18240b6807f00ba08ec14c8316801309340718185082a18240b680088063002c40b402d9252002e3b68885005a) (ReplayFast.packedGroup 6 0x27fc3ec88a902f612c401f4029805222fa012c019005e191c2ab812b049e016404780b700aa036c01283b1028a15dc08b882b00f6245202ac6470aae04ac12789ff00c500be127805507a21e4c19984410016191c2ab802f0255018e2bb887280ab191c2ab812b13fe15dc483402f8aee045c4158047122900961f0861715c2041a00cca9507a2279400c8647049e009402a802f0f7e20ec3fe8881006e24da02ac7bb00aa20da017c3d1004a093c54a89e50032191c2bb87f900c621fa012c24f152a0f444f280190c8e22f445b8819003a216c3ee88b90cb2179405b802511250066017806b00ca0f9400c4065851603cc2014019877600640798064803301dc0b3801907e62a5403c83bb05e60a2c1ed89070aee007444e8859013a1f6a02dc05b06ad01e603c83bb0aba11c431d881680f30eec4f2855d08e218ec2bb883080ef0eec374406b952a0fcc323801901a1018e12d8577126201ec41c4061896612c4450405580aa21f403081c900c50186030806393fe24c2030c259016e238407c8055072615dc2f289330bee131c54c81dd11f5015654a81f2802f015400b88fd0352240202ac7bd034e1f12029c05300aa031449c40558ae603ea029c937071224d2026c0630ae60e32020c17b033a13a41b9403f87fe122c030846b099e17c43dc403784b205e201ac5c1077a02ac336402b9012019c06740258b922ba41ff817b047e2a2c3dc85450336133417e86da803b0074007879c800300040cb401d8f361e6428c801d0996015c08580e10332037c0bb8ab2803f0d7c5058155101100763cd879907ae2a3c080806a80330d841e08679159203dc144401587b61b52009c88b14fe2222003c00711cd003e0008132801b0294181878c80030034007800100f1003e02a81b707f2046426e400d80aa003c3a6821a800300342f68055001a0874029808909ba14b429d84f7060a011400a89ff007e004c005802b0032007404580cd000206bc1bb809b0322094c00f83f701ea032a00fca551422047c4fb4001801a0874182800b0026015400a804500a600ac00f813d003a033400c808b06de0b0c0fa89ff001e00fc01a8025077a053c07580f101e600045348a0114c2299451e89e9145a035c0ac81250285009602a821d00a60dbc26e801513fe002c1fa80af07fa03d4084802480570b04310402589e200dc0d98193093e026c50989f9022a2872006c01500aa004401f80130016153c3b08b410242033c26e844d001a025c1fd83f9057e0aa41d380af14ee29e450b8a7d0a8605c200ac0550022003c009800b069e0a0426e836f0082005419d807f05c206c40d983f701ca0a9c00e80cd0161005602a834f09ba05cc00884c713fe072c1b6804d00aa0d3c26e808900ee002c01287c9019e27fc04d80cd03be06441298013002a0204008817303960db450c84c7050200ac07480b9011e279a012c05500220d3c26e817303960db402082b5004a0b0c25f8089143201dc2638281064227fc01f80130016132c03e808d005603a405f83f7066a028c04a8255014e082c29d850d017209ec0594095838a046c0f080f101e6025205fc055069e1374020836f052606c40d980b1806e153a053c26b0ec1028e4ff809b846e1d840278244811b0d3c02a836f09ba004450c8077098e27fc00583db021a026c08e84190526092407a81090366032a03ec05500220d3c26e817303960db4263807993fe013201bc52d0a7613dc109400f80f203bc00980ff0bba00fc26589ff0206040402a807d0a76177c05f84f7026a007400a82a7014628240918245142200dc5168a6914ca27a452d89f701a6023400740a381160d3c20c833509ba05cc0a5407d82060154008810113fe01e4296807d026102565168a6114d2299450889e9012a0d240af810480fb13fc07785271412015401f800b06aa0d3c1fc805300fa02bc09b80b080f300fc00580a70a32028c081810101fe03bc02a807909be004426e844d152e13fc1a783f9075a190c11980af0163091453340a38a3205cc051403f826600fc0b981450a32028e31a8078807f015401f8133028a02c41d8821b09be2a5c27f852d158a03bc08082330416028a01fc133028a14641d8801300aa01e426e808706aa0d3c01f8595054500fe28c84990bbe2ce401f8ac4828b0ec44f28145001624220a7c0110759052e170803c828b004c01583b301d2002c441826c82631d8426e407d80fa16ac098413380aa0be2098c44d0759048e02a86f6823b1e0c3fb83e10fe5046617c81730579045e2bb84390ab902ce48b80b3105a1ccc397887502c61fba03ac0750345032e0658a13143a045c52b40cb8196286c0918a0481bf0fb406f410582d2182a06fc52f15a1037605a80e480cf0d7c03340a5814a099206ac4b109662402064c5770fd102e60148918813f26a40f282d2813b099c1124049876e0f9433682f5009101ce08e811880c70e44446404b907e04144204029881e04ac00380131539001e3d8802b000e21dc41781330052076c0a584410a26242c02583df11e62a0c0a7404b872a093c49181c3009500a6099800710ee20bc0a5802b1096075412789230766123c1728513115a091c10b8a470caa194c30285d503d62c5c097830d034601c40c2849f1601001e46a80070c9e20bc2078150800f052c0038413105e))) (q (q (ReplayFast.packedGroup 6 0x11428c88b51352038429c82991646004402340038006018411080210fc6016445082e7115a05ec00083cf003e151c40f803f117e0a7c00281e280070004001834b079e007c2b986b51169000e1e7804a8003007c0058003004600ac006800101da007406d83b30a2200d43278acd14a201441c3402b8062000c009c4a7115d003600180230251000e00f8573001600c401688ad001a1f8c00f83b3103e289c3278a510496144432a86310ca617545668003002622d429581a107d600aa009c01f0766207c51388b50caa181445080bd079a0102006c021006200b44568013003e218c000800b0766207c28884870ab6195431886530baa193c5668a510007218c0eb800b05ca007406d8a33133a22d41d0838708ca05fc450835f07d60f3415c84e506b60d74006826300ce230c29b80b506fe07c41558003086d004e01088ad002622d2019c03d116900c601e8069005f007c2b988b4804315cc00fc0a70a56018c28c83cd008614fa009c3cd0a3214ac0d08009003e004c023818b15a20fac04f4015802a008406484af014600c40554021802a01240588015005e002c01c835f0a6e043c1e68519019a26a42a0802108b600ca01cc3cd003a00f404780170072010614789b0807300f403e835f0686029403b81d7079a036c17280bf018a1224072809500e602d412c8aab02de01042f285e70ba618040de85850072020c05683a3032a021402f84e109d20d742cc81f108ae049c2be4049802a00bc295804901620f341af80470a3203941b8885d1012033a024c52b07d602c4015c3cd00562b42018c2b9016100be0558015894e01a405b8015094e00c418e8255003a04a41388049014e00bc30d8adf155601aa017c00b05ca013c1d183b1009a0d64270806b047205bc2e980dd00a5002e0058065005e0232032c00f0af2002c44d802f894e059a009c5190a5600ba005c1670016159c009405d8c3a05f40bf857c80af003c2bc82710093129c05d404181b60102018c01d01b604a2000c001048200c2022c3d500d900e61728308803b007401c8579001d00e605c80d2806b124c52240078996001a009c4cb0071003e00780128017002c0094025899601d2009c013004a129c4834025802609c409680138026009429c8078804b004c01a8025076201e4021c519008e03844d482dd008900d603280010069004e0098920806b004c4634025802624b400980251242015c01a806506be20fc288855b0c9e231c28c85390a560284023815b11150096009806509261234024401380ba159c03a801b002601942ba805d00ae00d41f08043028e22c400888c0802701942ba85671036015c01a865b0bc201bc00980db04820092037c06500ba159c03a81a107510176037805500e222c202bc05d00ad012649088eb007624ea01ac03500d2012201ac03500f306ac0324049924a00d62538035126e0e240324035809207d401a404980f201ec02484a700e901261dc804880f301e403dc85104e2001a03cc079109a01940d5853107d207ec56a4079909201bc138892080df01bc03240718aea019202ec4a70f6900ee01d829f0792078a01dc29b053e147c1e480870a7e017435f400582f6125405a803b025e14440eb82c500e20012032c089013a129c045809700f2148c04c80b301aa01ec057806500fe08e41c54065813a02440d08064802314dc049801105f2011415b80d1041a10fa04bc09101260532048c0d500f6027404d84a701161494044825f0166024404b83ab0cba176c0ff8141018201e426280a88183176c0ea809d01820192048c09d07d6024403240d5807a0272027c63f02cd006e3e7804f01ee03f428c81a100360dd2014c0290059034e007805681a30adc1c240b989921a5c05c40cf850a0b4a066c3eb04ae0d7c295810f05661ad41a583fb008a00aa00dc7cf04d6013c07b80e700360524071404b87de294a000c0010046091c2ba804b001620d2000c0010af20822000c1110002090a065c1a100a901b628f829f027201b41b8402d805a001a029c1d50b75001e0038052802f001c00b4039800e00e2064c00701a9012e003804a80e7001c0394031800e00c204cc007013101d6003807480af001c02b40c5800e1dfa061c007127902fe003877a8177001c42740b9800e1eda05bc007124d02ce003883c8163001c49140af800e1f02055c007125d029e00388b2814b001c44640a3800e250204ec0071255026e0038852812f001c47f4095800e2322047c0071201023600388ec8117001c4a14089800e2312040c007100d01fe003888880fb001c49c407b800e24d203cc007127d01de003884080d7001c4194065800e247a031c0071155013600389088027001c026801280b7001c0a2807480b3001c15289c0807b0f941de803505ea0d9c50c853707720dfc1fe80bb05ae016c01e400d814a0034101884504b2211a02ac539008f2c4c070402f803e030a012c1d704ce089a003c2df0c8e145405b80070796044c08086788033140c17c82af010d001e05b80190c8e0094003802f00aa011c4ff857711c9015605b8286808f093c0178019016e00943238007016e2a544ff816706661104064804707b100be32380b7003200940038813112a2a5412787d710aa01ec133801c804b00642a5864705ca0094014824f102a229c42b8059152a) (ReplayFast.packedGroup 3 0x30c1ff8485006e020421280c9011e005c173899d032a0e8c2ff83b506ba0172002c0b100060054000801d014a01dc03980d9018e17942f18ae90baa00ec0618513090a0f3c0eb8019042a07b405a8026800700042bc80230162006c01180b100aa02aa000c01f0ae6000400180328003000c00080068007000403480128003000c000802110c6129c42c4001803e15cc011800100121f8c002801f103e002c51380cb00b5002e0118001000a1954574881f00121f8c1e78555072a002c45f8029151604ec147828c80171bcc4564005804600ba001c005027e000a002c003094e228a001c01f0ae600041e78003004a)) (q (ReplayFast.packedGroup 1 0x402b81f50a4e1fb411680010af20132002c0010af2000c00e8001018a02fc03b80a5002a153417d80b1000a0efc01685f501b617942f385850076) (ReplayFast.packedGroup 0 0x1e00042bb8003000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15430 : (runProg 6 (evenMask 217) (s15430,get4 s15430 0) p15430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h42 h43 h64 h78 h80 h87 h90 h108 h112 h124
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u78 Z788 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z797 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z799 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z800 78) 80) 112)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15430 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5181,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1364,Z7133,Z1364,Z1364⟩,(R u57 (R u53 Z2518 53) 57),Z3671⟩,⟨⟨(R Z277 u72 72),Z5565,(R Z277 u72 72),(R Z277 u72 72)⟩,(R u1 Z1663 1),(R u117 Z2752 117),(R Z4152 u42 42)⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5752,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,Z1937,(R u121 Z2939 121),(R Z4464 u96 96)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z6154,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,(R Z2237 u108 108),Z3325,Z4732⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5354 u43 43) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1447,Z7491,Z1447,Z1447⟩,Z2602,Z3763⟩,⟨⟨(R u1 Z398 1),(R Z5607 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1760,(R u117 Z2784 117),(R (R Z4278 u43 43) u90 90)⟩,⟨⟨Z723,(R Z5785 u42 42),Z723,Z723⟩,Z1977,Z2999,(R (R Z4556 u42 42) u43 43)⟩,⟨⟨Z1114,Z6362,Z1114,Z1114⟩,Z2320,Z3386,(R (R Z4990 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5417 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1507,Z7643,Z1507,Z1507⟩,Z2666,Z3829⟩,⟨⟨Z493,(R Z5643 u96 96),Z493,Z493⟩,Z1817,(R u117 (R u87 Z2836 87) 117),(R Z4369 u96 96)⟩,⟨⟨Z917,Z5868,Z917,Z917⟩,Z2030,(R u124 (R Z3102 u108 108) 124),(R Z4600 u43 43)⟩,⟨⟨(R u87 Z1179 87),Z6554,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2380,Z3503,(R Z5052 u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5519 u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1563,Z7755,Z1563,Z1563⟩,Z2715,Z3886⟩,⟨⟨(R Z621 u14 14),Z5681,(R Z621 u14 14),(R Z621 u14 14)⟩,(R Z1865 u108 108),(R u57 Z2917 57),(R (R Z4430 u42 42) u96 96)⟩,⟨⟨(R u4 Z987 4),Z6022,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u121 Z2115 121),(R Z3207 u128 128),Z4686⟩,⟨⟨(R u121 Z1279 121),Z6796,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2417,Z3591,(R Z5125 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5327 u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1373,Z7205,Z1373,Z1373⟩,(R u121 (R u117 Z2544 117) 121),Z3684⟩,⟨⟨(R Z306 u23 23),Z5582,(R Z306 u23 23),(R Z306 u23 23)⟩,(R u65 Z1694 65),(R u53 Z2756 53),Z4173⟩,⟨⟨(R u80 (R u78 Z694 78) 80),(R (R Z5759 u42 42) u43 43),(R u80 (R u78 Z694 78) 80),(R u80 (R u78 Z694 78) 80)⟩,Z1947,(R u121 Z2944 121),(R Z4480 u43 43)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z6194,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,Z2241,Z3341,(R (R Z4950 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5376 u42 42) u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1471,Z7523,Z1471,Z1471⟩,Z2613,Z3782⟩,⟨⟨(R u65 Z422 65),(R (R Z5613 u42 42) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1764,(R u117 Z2788 117),(R Z4305 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5795 u43 43),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2001,(R u124 (R u121 Z3027 121) 124),(R Z4569 u42 42)⟩,⟨⟨Z1126,Z6386,Z1126,Z1126⟩,Z2344,Z3420,(R Z5010 u79 79)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5469 u42 42),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1515,(R Z7647 u108 108),Z1515,Z1515⟩,(R u124 Z2694 124),Z3861⟩,⟨⟨Z535,(R Z5652 u96 96),Z535,Z535⟩,(R u4 Z1831 4),(R u117 (R u87 Z2847 87) 117),(R Z4388 u43 43)⟩,⟨⟨(R u87 Z954 87),Z5966,(R u87 Z954 87),(R u87 Z954 87)⟩,(R Z2055 u48 48),(R u57 (R u53 Z3116 53) 57),(R Z4616 u43 43)⟩,⟨⟨Z1197,Z6602,Z1197,Z1197⟩,(R u112 Z2385 112),Z3531,(R (R Z5075 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5530,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1572,Z7764,Z1572,Z1572⟩,(R u53 Z2735 53),Z3954⟩,⟨⟨(R u78 Z634 78),Z5703,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u53 Z1888 53),(R u57 Z2926 57),(R (R Z4434 u43 43) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z6062,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u121 Z2123 121),(R u64 Z3221 64),Z4693⟩,⟨⟨Z1309,Z6844,Z1309,Z1309⟩,(R u112 Z2430 112),Z3596,Z5134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5339 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,Z7253,Z1389,Z1389⟩,Z2573,Z3729⟩,⟨⟨(R u4 Z341 4),(R (R Z5589 u43 43) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1718,(R u53 Z2760 53),Z4188⟩,⟨⟨(R u78 Z698 78),(R Z5766 u42 42),(R u78 Z698 78),(R u78 Z698 78)⟩,Z1963,(R u57 Z2953 57),Z4509⟩,⟨⟨Z1088,Z6254,Z1088,Z1088⟩,(R (R (R Z2266 u42 42) u43 43) u60 60),Z3357,(R (R Z4966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5386 u43 43) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1496,(R Z7534 u108 108),Z1496,Z1496⟩,Z2623,Z3789⟩,⟨⟨(R u65 Z431 65),(R (R Z5621 u43 43) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1790 u43 43),(R u53 Z2808 53),(R Z4312 u90 90)⟩,⟨⟨Z873,Z5824,Z873,Z873⟩,Z2010,(R u121 Z3038 121),(R Z4582 u42 42)⟩,⟨⟨(R u87 Z1161 87),Z6456,(R u87 Z1161 87),(R u87 Z1161 87)⟩,Z2348,Z3427,(R (R Z5020 u42 42) u79 79)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5484,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u78 Z1546 78),Z7733,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u124 Z2700 124),Z3875⟩,⟨⟨(R u4 Z548 4),(R Z5668 u42 42),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1837 4),(R u64 Z2879 64),Z4414⟩,⟨⟨Z970,Z5990,Z970,Z970⟩,(R u112 Z2067 112),(R u121 (R u117 Z3142 117) 121),Z4629⟩,⟨⟨Z1221,Z6618,Z1221,Z1221⟩,(R u112 (R u78 Z2390 78) 112),Z3547,(R Z5105 u42 42)⟩⟩,⟨⟨⟨Z228,(R Z5546 u42 42),Z228,Z228⟩,⟨(R u87 Z1597 87),(R Z7803 u108 108),(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u117 Z2740 117),(R Z4113 u79 79)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5715 u42 42),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,(R u117 Z1907 117),(R u121 Z2931 121),(R Z4445 u96 96)⟩,⟨⟨(R u68 Z1012 68),Z6086,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2183 u108 108),(R Z3260 u128 128),Z4713⟩,⟨⟨Z1313,Z6913,Z1313,Z1313⟩,Z2438,Z3621,(R Z5156 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5344 u90 90) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1397,Z7333,Z1397,Z1397⟩,Z2583,Z3739⟩,⟨⟨Z387,(R Z5596 u96 96),Z387,Z387⟩,Z1749,(R u117 Z2780 117),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨Z718,(R Z5778 u42 42),Z718,Z718⟩,Z1973,(R u124 (R u121 Z2975 121) 124),Z4545⟩,⟨⟨Z1098,Z6286,Z1098,Z1098⟩,Z2299,Z3375,(R (R (R Z4981 u42 42) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5393 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1501,Z7568,Z1501,Z1501⟩,Z2648,Z3801⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5628 u96 96),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,Z1808,(R u53 Z2820 53),Z4349⟩,⟨⟨Z897,Z5837,Z897,Z897⟩,Z2024,(R u124 Z3093 124),(R Z4586 u42 42)⟩,⟨⟨(R u87 Z1172 87),Z6534,(R u87 Z1172 87),(R u87 Z1172 87)⟩,(R u112 Z2376 112),Z3489,(R (R Z5028 u43 43) u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5512 u43 43) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1556,Z7742,Z1556,Z1556⟩,(R u124 Z2706 124),Z3881⟩,⟨⟨Z599,(R Z5675 u43 43),Z599,Z599⟩,(R u68 Z1854 68),(R Z2907 u128 128),(R Z4421 u96 96)⟩,⟨⟨(R u4 Z980 4),Z6006,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2083,(R u64 Z3174 64),Z4646⟩,⟨⟨(R u57 Z1248 57),Z6662,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u78 Z2394 78),Z3570,(R (R Z5117 u42 42) u96 96)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z5554 u43 43),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u64 Z1615 64),Z7827,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u117 Z2745 117),(R Z4138 u96 96)⟩,⟨⟨(R u78 Z686 78),(R Z5724 u43 43),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1919,(R u121 Z2935 121),(R Z4453 u96 96)⟩,⟨⟨Z1023,Z6130,Z1023,Z1023⟩,Z2187,(R u64 Z3279 64),Z4720⟩,⟨⟨Z1347,Z6998,Z1347,Z1347⟩,(R u112 (R u80 Z2489 80) 112),Z3642,Z5168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5182,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1369,Z7148,Z1369,Z1369⟩,(R u57 (R u53 Z2524 53) 57),Z3674⟩,⟨⟨Z290,Z5577,Z290,Z290⟩,Z1680,Z2753,(R Z4156 u43 43)⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R (R Z5753 u42 42) u43 43),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,Z1939,(R u121 Z2940 121),(R Z4466 u96 96)⟩,⟨⟨(R u117 Z1056 117),Z6162,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2238 u108 108),Z3331,(R (R Z4912 u43 43) u79 79)⟩⟩,⟨⟨⟨Z35,(R Z5359 u90 90),Z35,Z35⟩,⟨Z1461,Z7502,Z1461,Z1461⟩,Z2607,Z3775⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5608 u42 42) u43 43) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1761,(R u117 Z2785 117),(R Z4289 u90 90)⟩,⟨⟨Z724,(R Z5788 u42 42),Z724,Z724⟩,Z1982,(R u57 Z3010 57),(R Z4557 u42 42)⟩,⟨⟨Z1116,Z6366,Z1116,Z1116⟩,Z2321,Z3412,(R (R Z4992 u42 42) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5418 u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1509,Z7644,Z1509,Z1509⟩,Z2667,Z3830⟩,⟨⟨Z514,(R Z5646 u96 96),Z514,Z514⟩,Z1818,(R u117 Z2844 117),(R Z4370 u96 96)⟩,⟨⟨(R Z938 u23 23),Z5871,(R Z938 u23 23),(R Z938 u23 23)⟩,Z2033,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z4608 u43 43)⟩,⟨⟨(R u87 Z1180 87),Z6562,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u78 Z2381 78),Z3505,(R Z5053 u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5520 u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1565,Z7757,Z1565,Z1565⟩,(R u53 Z2725 53),Z3926⟩,⟨⟨(R u78 Z631 78),Z5685,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u53 Z1874 53),(R u57 Z2920 57),(R (R Z4431 u42 42) u96 96)⟩,⟨⟨(R u4 Z989 4),Z6030,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u121 Z2117 121),(R Z3208 u128 128),Z4689⟩,⟨⟨(R u121 Z1280 121),Z6802,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2421,Z3593,(R Z5126 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5330 u42 42) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1374,Z7206,Z1374,Z1374⟩,(R u121 (R u117 Z2550 117) 121),Z3691⟩,⟨⟨(R (R Z329 u72 72) u79 79),Z5583,(R (R Z329 u72 72) u79 79),(R (R Z329 u72 72) u79 79)⟩,(R u65 Z1698 65),(R u53 Z2757 53),Z4182⟩,⟨⟨(R u78 Z695 78),(R (R Z5760 u42 42) u43 43),(R u78 Z695 78),(R u78 Z695 78)⟩,Z1948,(R u121 Z2945 121),Z4489⟩,⟨⟨(R u117 Z1067 117),Z6202,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R (R (R Z2263 u42 42) u43 43) u48 48) u60 60),Z3352,(R Z4952 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5378 u42 42) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1472,Z7525,Z1472,Z1472⟩,Z2618,Z3783⟩,⟨⟨(R u65 Z424 65),(R (R Z5615 u42 42) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1765,(R u117 Z2789 117),(R Z4306 u90 90)⟩,⟨⟨Z833,(R Z5812 u43 43),Z833,Z833⟩,Z2003,(R u124 (R u121 Z3028 121) 124),(R Z4573 u42 42)⟩,⟨⟨Z1127,Z6394,Z1127,Z1127⟩,Z2345,Z3422,(R (R (R Z5012 u42 42) u43 43) u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5472 u42 42),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1518,Z7648,Z1518,Z1518⟩,(R u124 Z2697 124),Z3866⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5654 u43 43),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,(R u4 Z1833 4),Z2859,Z4402⟩,⟨⟨(R u87 Z956 87),Z5974,(R u87 Z956 87),(R u87 Z956 87)⟩,(R u112 Z2058 112),(R u57 (R u53 Z3122 53) 57),(R Z4617 u43 43)⟩,⟨⟨(R Z1203 u23 23),Z6606,(R Z1203 u23 23),(R Z1203 u23 23)⟩,(R u112 Z2386 112),Z3533,(R (R Z5078 u42 42) u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5540,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1590 87),Z7778,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u53 Z2736 53),Z3958⟩,⟨⟨(R u78 Z635 78),Z5704,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u117 Z1900 117),(R u57 Z2928 57),(R (R Z4436 u43 43) u96 96)⟩,⟨⟨(R u68 Z1006 68),Z6070,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u121 Z2125 121),Z3237,Z4701⟩,⟨⟨Z1310,Z6846,Z1310,Z1310⟩,(R u112 Z2432 112),Z3613,(R Z5149 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5340 u90 90) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1393,Z7254,Z1393,Z1393⟩,Z2576,Z3732⟩,⟨⟨(R u4 Z346 4),(R Z5590 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1724,(R u53 Z2761 53),(R Z4260 u90 90)⟩,⟨⟨(R u78 Z703 78),(R Z5767 u42 42),(R u78 Z703 78),(R u78 Z703 78)⟩,Z1969,(R u57 Z2955 57),Z4510⟩,⟨⟨Z1090,Z6258,Z1090,Z1090⟩,(R (R (R Z2268 u42 42) u48 48) u60 60),Z3359,(R (R Z4969 u42 42) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5388 u43 43) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1498,Z7542,Z1498,Z1498⟩,Z2634,Z3793⟩,⟨⟨Z436,(R (R Z5623 u43 43) u96 96),Z436,Z436⟩,Z1796,(R u53 Z2809 53),(R Z4317 u96 96)⟩,⟨⟨Z882,Z5827,Z882,Z882⟩,Z2012,(R u121 Z3039 121),(R Z4583 u42 42)⟩,⟨⟨(R u87 Z1163 87),Z6462,(R u87 Z1163 87),(R u87 Z1163 87)⟩,Z2356,Z3445,(R (R Z5021 u43 43) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5504,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1548 u90 90) u96 96),Z7735,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u124 Z2701 124),Z3876⟩,⟨⟨(R u4 Z555 4),(R Z5670 u42 42),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1838 4),Z2882,Z4416⟩,⟨⟨(R u4 Z973 4),Z5994,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u112 Z2070 112),(R u121 (R u117 Z3148 117) 121),Z4633⟩,⟨⟨(R (R Z1234 u72 72) u96 96),Z6622,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,Z2391,Z3563,Z5113⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5547 u42 42),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7806,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2741 117),(R Z4114 u79 79)⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5716 u42 42),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,(R u117 Z1911 117),(R u121 Z2932 121),(R Z4446 u96 96)⟩,⟨⟨(R u68 Z1013 68),Z6102,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2184 u108 108),(R u64 Z3266 64),Z4716⟩,⟨⟨Z1314,Z6928,Z1314,Z1314⟩,Z2439,Z3632,(R Z5157 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5348 u90 90) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1419 u60 60),Z7353,(R Z1419 u60 60),(R Z1419 u60 60)⟩,Z2584,Z3741⟩,⟨⟨(R u1 Z389 1),(R Z5597 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1750,(R u117 Z2781 117),(R (R Z4273 u42 42) u90 90)⟩,⟨⟨Z719,(R Z5781 u42 42),Z719,Z719⟩,Z1974,(R u121 Z2977 121),Z4549⟩,⟨⟨Z1101,Z6350,Z1101,Z1101⟩,Z2308,Z3376,(R (R (R Z4982 u43 43) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5396 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1502,(R Z7592 u108 108),Z1502,Z1502⟩,Z2660,Z3805⟩,⟨⟨(R Z464 u42 42),(R Z5630 u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1814,(R u117 Z2833 117),Z4361⟩,⟨⟨Z913,Z5859,Z913,Z913⟩,Z2026,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z4587 u42 42)⟩,⟨⟨(R u87 Z1176 87),Z6538,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u112 Z2377 112),Z3493,(R Z5030 u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5513 u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1557,Z7744,Z1557,Z1557⟩,(R u124 Z2707 124),Z3882⟩,⟨⟨Z615,(R Z5676 u43 43),Z615,Z615⟩,(R u68 Z1857 68),(R Z2909 u128 128),(R Z4422 u96 96)⟩,⟨⟨(R u4 Z982 4),(R Z6010 u108 108),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u57 Z2100 57),Z3183,Z4673⟩,⟨⟨(R u121 Z1274 121),(R Z6674 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2401,Z3575,(R (R Z5118 u43 43) u96 96)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5557 u43 43),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u64 Z1621 64),(R Z7835 u108 108),(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R u117 Z2747 117),Z4141⟩,⟨⟨(R u78 Z687 78),Z5726,(R u78 Z687 78),(R u78 Z687 78)⟩,Z1924,(R u121 Z2936 121),(R Z4456 u96 96)⟩,⟨⟨(R u53 Z1032 53),Z6134,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2188 u108 108),Z3317,Z4729⟩,⟨⟨Z1349,Z7005,Z1349,Z1349⟩,(R u112 (R u80 Z2495 80) 112),Z3645,Z5170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5189,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1370,Z7178,Z1370,Z1370⟩,(R u57 (R u53 Z2525 53) 57),Z3675⟩,⟨⟨Z296,Z5579,Z296,Z296⟩,(R u65 Z1689 65),(R u53 Z2754 53),Z4165⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z5755 u42 42) u43 43),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,Z1942,(R u121 Z2942 121),(R Z4468 u96 96)⟩,⟨⟨(R u117 Z1058 117),Z6178,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2239 u108 108),Z3337,(R (R Z4938 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5371 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1469,Z7512,Z1469,Z1469⟩,Z2608,Z3778⟩,⟨⟨(R u65 Z418 65),(R (R Z5609 u42 42) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1762,(R u117 Z2786 117),(R Z4293 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5792 u43 43),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1984,(R u57 Z3012 57),(R Z4565 u42 42)⟩,⟨⟨Z1124,Z6370,Z1124,Z1124⟩,Z2339,Z3413,(R Z5000 u79 79)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5430,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1511,Z7645,Z1511,Z1511⟩,Z2670,Z3833⟩,⟨⟨(R Z515 u43 43),(R Z5648 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u4 Z1825 4),(R u117 (R u87 Z2845 87) 117),(R Z4372 u96 96)⟩,⟨⟨(R Z942 u23 23),Z5954,(R Z942 u23 23),(R Z942 u23 23)⟩,Z2034,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z4613 u43 43)⟩,⟨⟨(R u87 Z1181 87),Z6570,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u78 Z2383 78),Z3527,(R Z5056 u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5523 u43 43),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1566,(R Z7759 u108 108),Z1566,Z1566⟩,(R u53 Z2729 53),(R Z3938 u43 43)⟩,⟨⟨(R u78 Z632 78),Z5694,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u53 Z1879 53),(R u57 Z2921 57),(R (R Z4432 u42 42) u96 96)⟩,⟨⟨(R u4 Z990 4),Z6034,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u121 Z2119 121),Z3209,Z4690⟩,⟨⟨Z1302,Z6819,Z1302,Z1302⟩,(R u112 Z2428 112),Z3594,(R Z5128 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5336 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1375,Z7228,Z1375,Z1375⟩,(R u121 (R u117 Z2551 117) 121),Z3725⟩,⟨⟨(R u4 Z335 4),Z5586,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u65 Z1700 65),(R u53 Z2758 53),Z4185⟩,⟨⟨(R u78 Z696 78),(R Z5762 u42 42),(R u78 Z696 78),(R u78 Z696 78)⟩,Z1949,Z2946,Z4493⟩,⟨⟨(R u117 Z1069 117),Z6210,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R (R Z2264 u42 42) u43 43) u48 48),Z3353,(R (R Z4953 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5380 u42 42) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1476,Z7527,Z1476,Z1476⟩,Z2620,Z3784⟩,⟨⟨(R u65 Z428 65),(R (R Z5616 u42 42) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1787 u43 43),Z2806,(R Z4308 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5813 u43 43),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2004,(R u124 (R u121 Z3029 121) 124),(R Z4574 u42 42)⟩,⟨⟨(R u87 Z1157 87),Z6418,(R u87 Z1157 87),(R u87 Z1157 87)⟩,Z2346,Z3424,(R (R Z5013 u42 42) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5477 u43 43),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u78 Z1534 78),Z7649,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2698,Z3868⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5663 u42 42) u43 43),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,(R u4 Z1834 4),Z2866,Z4404⟩,⟨⟨(R u87 Z961 87),Z5982,(R u87 Z961 87),(R u87 Z961 87)⟩,Z2059,(R u57 (R u53 Z3123 53) 57),(R Z4618 u43 43)⟩,⟨⟨(R Z1207 u23 23),(R Z6610 u108 108),(R Z1207 u23 23),(R Z1207 u23 23)⟩,(R u112 (R u78 Z2387 78) 112),Z3534,(R Z5086 u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5542 u42 42) u43 43),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1592,Z7783,Z1592,Z1592⟩,(R u117 Z2737 117),(R (R Z4070 u79 79) u96 96)⟩,⟨⟨(R Z651 u79 79),Z5707,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u117 Z1903 117),(R u57 Z2929 57),(R Z4437 u96 96)⟩,⟨⟨(R u68 Z1008 68),Z6078,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 Z2126 121),(R Z3258 u128 128),Z4702⟩,⟨⟨Z1311,Z6859,Z1311,Z1311⟩,(R u112 Z2433 112),Z3619,(R Z5153 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5342 u42 42) u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1394,Z7261,Z1394,Z1394⟩,Z2581,Z3733⟩,⟨⟨(R u4 Z347 4),(R Z5592 u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1734 u42 42),(R u53 Z2762 53),(R (R Z4261 u90 90) u96 96)⟩,⟨⟨Z716,(R Z5775 u42 42),Z716,Z716⟩,Z1971,(R u124 (R u121 Z2973 121) 124),Z4529⟩,⟨⟨Z1093,Z6262,Z1093,Z1093⟩,Z2295,Z3372,(R Z4977 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5389 u43 43) u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1499,Z7553,Z1499,Z1499⟩,Z2635,Z3797⟩,⟨⟨Z440,(R (R Z5624 u43 43) u96 96),Z440,Z440⟩,Z1797,(R u53 Z2817 53),(R Z4318 u96 96)⟩,⟨⟨Z885,Z5833,Z885,Z885⟩,Z2021,(R u121 Z3040 121),(R Z4584 u42 42)⟩,⟨⟨(R u87 Z1164 87),(R Z6474 u108 108),(R u87 Z1164 87),(R u87 Z1164 87)⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),Z3477,(R (R Z5025 u43 43) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5509 u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1553,Z7737,Z1553,Z1553⟩,(R u124 Z2703 124),Z3877⟩,⟨⟨(R u4 Z560 4),(R Z5671 u42 42),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1848 68),Z2904,Z4418⟩,⟨⟨(R u4 Z976 4),Z5998,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u112 Z2073 112),(R u121 (R u117 Z3149 117) 121),Z4642⟩,⟨⟨(R u57 Z1239 57),(R Z6654 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u78 Z2392 78),Z3566,Z5114⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5549 u42 42),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1611,(R Z7810 u108 108),Z1611,Z1611⟩,(R u117 Z2742 117),(R Z4128 u90 90)⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z5717 u43 43),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,(R u117 Z1914 117),(R u121 Z2933 121),(R Z4449 u96 96)⟩,⟨⟨(R u68 Z1015 68),Z6114,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2185 u108 108),(R u64 Z3268 64),Z4717⟩,⟨⟨Z1341,Z6972,Z1341,Z1341⟩,(R Z2453 u79 79),Z3637,(R Z5159 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5350 u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u124 Z1429 124),Z7359,(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2585,Z3745⟩,⟨⟨(R u1 Z392 1),(R (R Z5599 u43 43) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1752,(R u117 Z2782 117),(R (R Z4276 u42 42) u90 90)⟩,⟨⟨Z721,(R Z5782 u42 42),Z721,Z721⟩,Z1975,(R u121 Z2978 121),(R (R Z4553 u42 42) u43 43)⟩,⟨⟨Z1102,Z6354,Z1102,Z1102⟩,Z2316,Z3380,(R (R Z4987 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5413 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1504,Z7593,Z1504,Z1504⟩,Z2661,Z3806⟩,⟨⟨(R u78 Z473 78),(R Z5631 u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,Z1815,(R u117 Z2834 117),Z4362⟩,⟨⟨(R Z914 u90 90),Z5862,(R Z914 u90 90),(R Z914 u90 90)⟩,Z2027,(R (R u124 Z3100 124) u128 128),(R Z4588 u42 42)⟩,⟨⟨(R u87 Z1177 87),Z6546,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u112 (R u78 Z2378 78) 112),Z3498,(R Z5034 u79 79)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),(R Z5516 u96 96),(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1559,Z7745,Z1559,Z1559⟩,(R u124 Z2709 124),Z3883⟩,⟨⟨Z618,(R Z5678 u43 43),Z618,Z618⟩,(R u68 Z1860 68),(R Z2910 u128 128),(R Z4426 u96 96)⟩,⟨⟨(R u4 Z984 4),Z6014,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u57 Z2102 57),(R Z3205 u128 128),Z4677⟩,⟨⟨(R u121 Z1276 121),(R Z6682 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2415,Z3585,(R Z5119 u96 96)⟩⟩,⟨⟨⟨Z264,Z5560,Z264,Z264⟩,⟨(R u64 Z1624 64),(R Z7843 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u117 Z2748 117),Z4145⟩,⟨⟨(R u78 Z688 78),Z5730,(R u78 Z688 78),(R u78 Z688 78)⟩,Z1931,(R u121 Z2937 121),(R Z4461 u96 96)⟩,⟨⟨(R u53 Z1041 53),Z6138,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2233,Z3321,Z4730⟩,⟨⟨Z1358,Z7086,Z1358,Z1358⟩,(R (R u112 (R Z2501 u108 108) 112) u128 128),Z3647,Z5171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1372,Z7184,Z1372,Z1372⟩,(R u121 (R u117 Z2538 117) 121),Z3677⟩,⟨⟨(R Z302 u23 23),Z5580,(R Z302 u23 23),(R Z302 u23 23)⟩,(R u65 Z1692 65),(R u53 Z2755 53),Z4169⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z5757 u42 42) u43 43),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,Z1945,(R u121 Z2943 121),(R Z4473 u42 42)⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z6186,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,(R Z2240 u108 108),Z3339,(R (R (R Z4939 u79 79) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5374 u42 42) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1470,Z7513,Z1470,Z1470⟩,Z2611,Z3780⟩,⟨⟨(R u65 Z421 65),(R (R Z5611 u42 42) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1763,(R u117 Z2787 117),(R Z4297 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5794 u43 43),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1995,(R u124 (R u121 Z3026 121) 124),(R Z4568 u42 42)⟩,⟨⟨Z1125,(R Z6382 u108 108),Z1125,Z1125⟩,Z2342,Z3417,(R (R Z5003 u43 43) u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5442 u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1513,Z7646,Z1513,Z1513⟩,(R Z2692 u60 60),Z3854⟩,⟨⟨(R Z517 u43 43),(R Z5649 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,(R u4 Z1827 4),(R u117 Z2846 117),(R Z4384 u42 42)⟩,⟨⟨Z952,Z5962,Z952,Z952⟩,(R Z2052 u48 48),(R u57 (R u53 Z3110 53) 57),(R Z4614 u43 43)⟩,⟨⟨Z1182,(R Z6582 u108 108),Z1182,Z1182⟩,(R u78 Z2384 78),Z3530,(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5528,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1569,Z7763,Z1569,Z1569⟩,(R u53 Z2734 53),Z3942⟩,⟨⟨(R u78 Z633 78),Z5697,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u53 Z1885 53),(R u57 Z2922 57),(R (R Z4433 u43 43) u96 96)⟩,⟨⟨(R u68 Z999 68),Z6046,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u121 Z2121 121),Z3211,Z4692⟩,⟨⟨Z1305,Z6839,Z1305,Z1305⟩,(R u112 Z2429 112),Z3595,(R Z5129 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5338 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1377,Z7248,Z1377,Z1377⟩,Z2560,Z3726⟩,⟨⟨(R u4 Z340 4),(R (R Z5588 u42 42) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1712,(R u53 Z2759 53),Z4186⟩,⟨⟨(R u78 Z697 78),(R Z5764 u42 42),(R u78 Z697 78),(R u78 Z697 78)⟩,Z1957,(R u57 Z2951 57),Z4497⟩,⟨⟨Z1076,Z6226,Z1076,Z1076⟩,(R (R (R (R Z2265 u42 42) u43 43) u48 48) u60 60),Z3355,(R Z4965 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5381 u42 42) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1495,Z7531,Z1495,Z1495⟩,Z2621,Z3787⟩,⟨⟨(R u65 Z430 65),(R (R Z5617 u43 43) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1789 u43 43),(R u53 Z2807 53),(R Z4310 u90 90)⟩,⟨⟨Z864,(R Z5816 u43 43),Z864,Z864⟩,Z2008,(R u121 Z3037 121),(R Z4581 u42 42)⟩,⟨⟨(R u87 Z1160 87),Z6454,(R u87 Z1160 87),(R u87 Z1160 87)⟩,Z2347,Z3425,(R (R Z5019 u42 42) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5479 u43 43),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u78 Z1536 78),Z7650,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2699,Z3873⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5664 u42 42),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,(R u4 Z1836 4),(R u64 Z2877 64),Z4405⟩,⟨⟨Z967,Z5986,Z967,Z967⟩,(R u112 Z2064 112),(R u121 (R u117 Z3136 117) 121),(R Z4620 u43 43)⟩,⟨⟨(R u87 Z1212 87),Z6614,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u112 (R u78 Z2389 78) 112),Z3546,(R Z5102 u96 96)⟩⟩,⟨⟨⟨Z225,(R Z5543 u42 42),Z225,Z225⟩,⟨(R u87 Z1594 87),Z7784,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u117 Z2738 117),(R (R Z4088 u43 43) u79 79)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5709 u42 42),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,(R u117 Z1905 117),(R u121 Z2930 121),(R Z4438 u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z6082 u108 108),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u121 Z2128 121),(R Z3259 u128 128),Z4705⟩,⟨⟨Z1312,Z6904,Z1312,Z1312⟩,(R u112 Z2435 112),Z3620,(R Z5155 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5343 u43 43) u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1395,Z7287,Z1395,Z1395⟩,Z2582,Z3735⟩,⟨⟨(R u4 Z353 4),(R Z5594 u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1736 u42 42),(R u53 Z2763 53),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z717,(R Z5777 u42 42),Z717,Z717⟩,Z1972,(R u124 (R u121 Z2974 121) 124),Z4537⟩,⟨⟨Z1097,Z6270,Z1097,Z1097⟩,Z2296,Z3373,(R Z4978 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5391 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1500,Z7561,Z1500,Z1500⟩,Z2639,Z3799⟩,⟨⟨(R Z461 u14 14),(R Z5626 u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1799,(R u53 Z2818 53),(R Z4336 u43 43)⟩,⟨⟨Z888,Z5834,Z888,Z888⟩,Z2023,(R u121 Z3041 121),(R Z4585 u42 42)⟩,⟨⟨(R u87 Z1169 87),Z6502,(R u87 Z1169 87),(R u87 Z1169 87)⟩,(R u112 Z2375 112),Z3483,(R (R Z5027 u43 43) u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5511 u42 42) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1554,Z7738,Z1554,Z1554⟩,Z2704,Z3880⟩,⟨⟨(R u4 Z561 4),(R Z5672 u43 43),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1851 68),(R Z2906 u128 128),Z4420⟩,⟨⟨(R u4 Z978 4),Z6002,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2079 u72 72),Z3158,Z4645⟩,⟨⟨(R u57 Z1242 57),Z6658,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u78 Z2393 78),Z3568,(R Z5115 u96 96)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z5550 u42 42),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u64 Z1613 64),Z7812,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u117 Z2744 117),(R Z4137 u96 96)⟩,⟨⟨(R u78 Z684 78),(R Z5719 u43 43),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u117 Z1917 117),(R u121 Z2934 121),(R Z4450 u96 96)⟩,⟨⟨(R u68 Z1016 68),Z6122,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2186 u108 108),(R u64 Z3273 64),Z4718⟩,⟨⟨Z1346,Z6997,Z1346,Z1346⟩,(R u112 (R u80 Z2484 80) 112),Z3641,(R Z5164 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5351 u90 90) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z7366,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,Z2601,Z3756⟩,⟨⟨(R u1 Z396 1),(R Z5606 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1755,(R u117 Z2783 117),(R (R Z4277 u43 43) u90 90)⟩,⟨⟨Z722,(R Z5784 u42 42),Z722,Z722⟩,Z1976,(R u121 Z2980 121),(R (R Z4554 u42 42) u43 43)⟩,⟨⟨Z1113,Z6358,Z1113,Z1113⟩,Z2319,Z3384,(R (R Z4989 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5414 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1505,Z7633,Z1505,Z1505⟩,Z2663,Z3823⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5642 u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1816,(R u117 Z2835 117),Z4366⟩,⟨⟨(R Z916 u90 90),Z5864,(R Z916 u90 90),(R Z916 u90 90)⟩,Z2029,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z4592 u43 43)⟩,⟨⟨(R u87 Z1178 87),(R Z6550 u108 108),(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2379,Z3500,(R Z5035 u79 79)⟩⟩,⟨⟨⟨Z175,(R Z5517 u96 96),Z175,Z175⟩,⟨Z1560,Z7746,Z1560,Z1560⟩,(R u124 Z2710 124),Z3884⟩,⟨⟨Z619,(R Z5679 u43 43),Z619,Z619⟩,(R u68 Z1863 68),(R Z2911 u128 128),(R (R Z4429 u42 42) u96 96)⟩,⟨⟨(R u4 Z986 4),Z6018,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u121 Z2112 121),(R Z3206 u128 128),Z4685⟩,⟨⟨(R u121 Z1277 121),Z6690,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2416,Z3589,(R Z5121 u96 96)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z5562,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1627 u16 16),Z7849,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u117 Z2751 117),(R Z4149 u42 42)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5748,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,Z1935,(R u121 Z2938 121),(R Z4462 u96 96)⟩,⟨⟨(R u53 Z1043 53),(R Z6150 u108 108),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R Z2236 u108 108),Z3323,Z4731⟩,⟨⟨Z1363,Z7108,Z1363,Z1363⟩,(R u57 (R u53 Z2512 53) 57),Z3651,Z5179⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15430 ok15430)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s12965 : Store4 := (node (node (node (node (node (lf 155659) (lf 1614019) (lf 3359079) (lf 138546787385402)) (node (lf 98966248267908) (lf 1876195) (lf 8456159237) (lf 1022435872064864268)) (node (lf 15637749925) (lf 7449927759) (lf 131948912230428) (lf 1022435875017654328)) (node (lf 93091568007182266614972436) (lf 14020088513050675347516) (lf 1135002771931267118) (lf 891816085010497596))) (node (node (lf 581639) (lf 14027399365) (lf 3408249) (lf 138546787385422)) (node (lf 2214830101) (lf 9076870068535266394278) (lf 1035922479140667420) (lf 1022413882368851988)) (node (lf 33538393350181) (lf 16175145137) (lf 126451891093532) (lf 666609712812425228)) (node (lf 34638307581975) (lf 3293449) (lf 1080962874132086836) (lf 34638307581975))) (node (node (lf 1646745) (lf 12396644407632502259728) (lf 3539327) (lf 126452293746784)) (node (lf 12013887651) (lf 1049465172316979368) (lf 98959939239964) (lf 127558583386134)) (node (lf 34637904994343) (lf 8389599349) (lf 94564442914860) (lf 118753161641998)) (node (lf 11585104750433446281258) (lf 3424547) (lf 1135006070466347060) (lf 11585104750433446281258))) (node (node (lf 2214731789) (lf 48934106587159) (lf 131948911755271) (lf 126452293894246)) (node (lf 1384489) (lf 8389501029) (lf 5234966556) (lf 1022413883576811558)) (node (lf 132503030849709) (lf 8523800679) (lf 1135001672554086444) (lf 936839987327189024)) (node (lf 138551150149804) (lf 3522875) (lf 125352782102582) (lf 138551150149804)))) (node (node (node (lf 106501) (lf 109964519030918) (lf 3309929) (lf 125352782102586)) (node (lf 2214797335) (lf 107598678076773038304280644) (lf 9060401230) (lf 15233974286)) (node (lf 8560118009301034123428) (lf 16175194343) (lf 125351037239324) (lf 1044959920737026108)) (node (lf 103915996995733) (lf 1720444884832141374) (lf 9298194936729743179822) (lf 972891874627551294))) (node (node (lf 79791760605869320014184452) (lf 15638077641) (lf 3187075) (lf 138546787582030)) (node (lf 4093878293) (lf 62129454243941) (lf 94566456066076) (lf 1022425976996937748)) (node (lf 95119232770189) (lf 974965) (lf 131949851967516) (lf 666609714825691148)) (node (lf 1515577) (lf 3244301) (lf 1135006070466068532) (lf 1515577))) (node (node (lf 5033287691) (lf 16174948553) (lf 131950455947269) (lf 138546787582048)) (node (lf 99517413531813) (lf 909355) (lf 1080962874132037660) (lf 124807186710560)) (node (lf 91277957943850287122169894) (lf 8389566517) (lf 1135001672419639340) (lf 936852081955274766)) (node (lf 33539064504349) (lf 3244337) (lf 138546787074102) (lf 33539064504349))) (node (node (lf 5436219409) (lf 12691792317210438467608) (lf 9060728860) (lf 1135039055949430896)) (node (lf 7046766631) (lf 1974509) (lf 126450682773532) (lf 1022425978204897318)) (node (lf 16174686381) (lf 7986798647) (lf 95663954509870) (lf 972874282441244704)) (node (lf 69823216672815) (lf 3342661) (lf 138546787582006) (lf 69823216672815)))) (node (node (node (lf 1155205) (lf 7047028807) (lf 3408241) (lf 126452293746746)) (node (lf 3825410069) (lf 9003074085041039229124) (lf 138546787581959) (lf 124807857881102)) (node (lf 3959808043) (lf 62129454063665) (lf 138546787385372) (lf 1044959921408114758)) (node (lf 103915996881045) (lf 3162371) (lf 1135002771931463726) (lf 103915996881045))) (node (node (lf 1646727) (lf 15839396036) (lf 3416479) (lf 131949449314390)) (node (lf 1297089471455658008) (lf 66527500754985) (lf 95663954444316) (lf 124805575901206)) (node (lf 103915460010125) (lf 111830139851395718072385586) (lf 9297942734051098345516) (lf 846753699786391564)) (node (lf 11511025036863824265240) (lf 3227925) (lf 1135006070466150452) (lf 11511025036863824265240))) (node (node (lf 11611021453) (lf 5839151123) (lf 3892543495) (lf 1080989262948466788)) (node (lf 8412526040113556504708) (lf 1941675) (lf 5234933788) (lf 127558583386144)) (node (lf 1071953480082866342) (lf 2007269) (lf 1026915281496997932) (lf 846758097832902676)) (node (lf 68723570860061) (lf 3473717) (lf 6443155510) (lf 68723570860061))) (node (node (lf 1543675923) (lf 8389402653) (lf 95666571952174) (lf 124803965173772)) (node (lf 3825606697) (lf 2072813) (lf 8456192028) (lf 124806381420592)) (node (lf 3959873587) (lf 13872496543863466164312) (lf 95663954542638) (lf 108856349278240)) (node (lf 1515697) (lf 3227993) (lf 138546787237946) (lf 1515697)))) (node (node (node (lf 1105927) (lf 7047159881) (lf 3359091) (lf 8456699962)) (node (lf 12416393365) (lf 108203214782563847118798918) (lf 94561624227868) (lf 124804502044692)) (node (lf 11611234467) (lf 16175194289) (lf 125352379449372) (lf 666609712007069708)) (node (lf 9002857884217955877012) (lf 3178761) (lf 1135006070465806388) (lf 9002857884217955877012))) (node (node (lf 1253521) (lf 44535523106831) (lf 3383707) (lf 1135032458745249888)) (node (lf 87650737709102135901454371) (lf 132506789404901) (lf 95665565057052) (lf 15234220054)) (node (lf 8707709976289488486540) (lf 2023603) (lf 810742499382820908) (lf 91262015504398)) (node (lf 101716906541208) (lf 3211553) (lf 1035926878798266420) (lf 101716906541208))) (node (node (lf 1140973581) (lf 16376332484) (lf 125353251864604) (lf 1135032458879664228)) (node (lf 127005338427555) (lf 130857723248810) (lf 131948911968284) (lf 124805576114212)) (node (lf 26941189365777) (lf 8523817079) (lf 1080958476622889004) (lf 4161011734)) (node (lf 12685058221) (lf 3359035) (lf 8053850166) (lf 12685058221))) (node (node (lf 10182728842672787832836) (lf 53332287299617) (lf 1135002772669693998) (lf 1022413881831981068)) (node (lf 11879653543) (lf 8523751535) (lf 138546787237916) (lf 1022420481854636088)) (node (lf 33538930286613) (lf 1040507) (lf 95663954706478) (lf 7969786164642314584102)) (node (lf 13356277955) (lf 3375461) (lf 125351037239354) (lf 13356277955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1646789) (lf 3408231) (lf 8456503354)) (node (lf 10256632912558071889926) (lf 1892579) (lf 8456159239) (lf 1044959917515800588)) (node (lf 12416589993) (lf 7449927727) (lf 8053768220) (lf 1044959920468590648)) (node (lf 93091568025196665124454420) (lf 139104597409980) (lf 95665968119854) (lf 936852081955291196))) (node (node (lf 1368199) (lf 14564270277) (lf 3424633) (lf 8456503374)) (node (lf 2214830093) (lf 8781695141208057757862) (lf 1080958476085461020) (lf 1022418280415428628)) (node (lf 26941055082509) (lf 132506789224625) (lf 126452293746716) (lf 6493920523659648335884)) (node (lf 93696104730989123407855654) (lf 3326217) (lf 1135006070465839156) (lf 93696104730989123407855654))) (node (node (lf 1646761) (lf 12396716465226540187664) (lf 9060335621) (lf 131949449314400)) (node (lf 1351717) (lf 1080992018976014504) (lf 98962489376796) (lf 124805575901216)) (node (lf 26941189316623) (lf 8121131109) (lf 1026915279751823404) (lf 972868784883023886)) (node (lf 11585104751532957909034) (lf 3457325) (lf 1135006070600597556) (lf 11585104751532957909034))) (node (node (lf 3288473613) (lf 48934106488855) (lf 9060679708) (lf 1135033558391292006)) (node (lf 2751782949) (lf 7315693613) (lf 5771837468) (lf 1022418281623388198)) (node (lf 16174686383) (lf 8523800663) (lf 810743596881182766) (lf 972868784883023904)) (node (lf 34638576148527) (lf 3211583) (lf 126452293746742) (lf 34638576148527)))) (node (node (node (lf 172037) (lf 1035937878814244998) (lf 3391851) (lf 1080990361923141690)) (node (lf 3825410071) (lf 107598678076773038304280612) (lf 9060728928) (lf 124805575901198)) (node (lf 1400875) (lf 16175194287) (lf 126450683084828) (lf 127558583386174)) (node (lf 99517816152213) (lf 1720444884832075838) (lf 1035923580263383086) (lf 99517816152213))) (node (node (lf 1187975) (lf 15638143177) (lf 3219847) (lf 138546921832526)) (node (lf 4093878285) (lf 66527500755045) (lf 810743593928343580) (lf 1022431474555158548)) (node (lf 103915460059277) (lf 958515) (lf 138546787581980) (lf 76967961608204)) (node (lf 66524279136309) (lf 3162383) (lf 1026919677798645812) (lf 66524279136309))) (node (node (lf 9887580933094851559428) (lf 16174948497) (lf 95666571690012) (lf 8456700000)) (node (lf 125906229502117) (lf 109412288176133264657432618) (lf 98964099989532) (lf 124807857881120)) (node (lf 91277957943849737030778894) (lf 7852564533) (lf 94566456492076) (lf 972891874627551246)) (node (lf 68723570860085) (lf 3309873) (lf 8456192054) (lf 68723570860085))) (node (node (lf 11879456909) (lf 12691900403601495359512) (lf 94567060160556) (lf 138546921832568)) (node (lf 3288670245) (lf 16175177901) (lf 131948912001052) (lf 1022431475763118118)) (node (lf 1466419) (lf 7986667575) (lf 95665565122606) (lf 103358254252064)) (node (lf 1432213954964668462) (lf 3244369) (lf 8456699958) (lf 1432213954964668462)))) (node (node (node (lf 1220741) (lf 7047028805) (lf 3441009) (lf 131949449314362)) (node (lf 3825475609) (lf 9003074085041039229092) (lf 138547525812344) (lf 124808529051662)) (node (lf 3959775267) (lf 13577312605488510992464) (lf 8456503324) (lf 1022435876628267088)) (node (lf 9002857885867424759972) (lf 3195139) (lf 95665968316462) (lf 9002857885867424759972))) (node (node (lf 1187973) (lf 13960249484) (lf 3441021) (lf 138546787582038)) (node (lf 1297089471455658000) (lf 66528037642341) (lf 1026916379263352860) (lf 124805710135318)) (node (lf 130303739076749) (lf 2007267) (lf 783720901618548780) (lf 76969974956044)) (node (lf 11511308765289750265880) (lf 3277077) (lf 98964503003188) (lf 11511308765289750265880))) (node (node (lf 94567664820356) (lf 16443449541) (lf 9060171804) (lf 1080989263351119972)) (node (lf 1368103) (lf 1958115) (lf 5771804700) (lf 1022408385884373028)) (node (lf 130853696299178) (lf 16443547829) (lf 8855473077860397006892) (lf 81368021467156)) (node (lf 68723570810925) (lf 3424567) (lf 138546787303478) (lf 68723570810925))) (node (node (lf 5570224147) (lf 6510288977) (lf 95666572017710) (lf 124803965255692)) (node (lf 7046832169) (lf 16980484269) (lf 6443089948) (lf 1022425978875985968)) (node (lf 12148170915) (lf 13872496543863466164280) (lf 95665565155374) (lf 114354578505760)) (node (lf 12617973936) (lf 3277145) (lf 6443155514) (lf 12617973936)))) (node (node (node (lf 122887) (lf 13490512069) (lf 3424627) (lf 138546921832506)) (node (lf 14563877013) (lf 108203214782563847118798886) (lf 94561892663324) (lf 124804502126612)) (node (lf 11745452195) (lf 16175177937) (lf 1135032458745249820) (lf 76967961542668)) (node (lf 34638441930791) (lf 3211529) (lf 98964502659124) (lf 34638441930791))) (node (node (lf 1384593) (lf 1712209) (lf 3408255) (lf 125352782102624)) (node (lf 11208532131) (lf 1080992019110461640) (lf 1135002771930857500) (lf 124807857881110)) (node (lf 8707709974640019669132) (lf 1859763) (lf 94564442882092) (lf 96760244731918)) (node (lf 94905178124558541550665770) (lf 3244321) (lf 1080962874669400116) (lf 94905178124558541550665770))) (node (node (lf 2214731791) (lf 14497120404) (lf 125353386082332) (lf 9298240003512342544486)) (node (lf 783718705347707014) (lf 7584194661) (lf 8053506076) (lf 1022425978070679588)) (node (lf 62125695688749) (lf 8121147495) (lf 9298239971626505338924) (lf 103358254252054)) (node (lf 16980091061) (lf 3391803) (lf 138546787385398) (lf 16980091061))) (node (node (lf 10182836929063844724740) (lf 827491) (lf 95666572345390) (lf 1022418279878557708)) (node (lf 12416524455) (lf 7584211023) (lf 8456355868) (lf 124806918291512)) (node (lf 31339638464533) (lf 1007675) (lf 1135002771931119662) (lf 7969930279830390702118)) (node (lf 124258103099587) (lf 3391845) (lf 126450683084858) (lf 124258103099587))))) (node (node (node (node (lf 1335431) (lf 1876165) (lf 3424615) (lf 1035953265466703930)) (node (lf 10256777027746147745798) (lf 1859779) (lf 9060483130) (lf 124804502028302)) (node (lf 15637815465) (lf 8523735119) (lf 138546787303452) (lf 124807186726972)) (node (lf 101716973740181) (lf 1720444884832141422) (lf 9298185929530488422446) (lf 972880879511126076))) (node (node (lf 1630343) (lf 15638012101) (lf 3449251) (lf 1080990361923141710)) (node (lf 4093911069) (lf 9076870067985174806694) (lf 94566053412892) (lf 1022420479438716948)) (node (lf 90673421238059478307651620) (lf 16174948529) (lf 131949449314332) (lf 6789068428839538032652)) (node (lf 93696104703966975552176150) (lf 3178765) (lf 98964502691892) (lf 93696104703966975552176150))) (node (node (lf 7379454317793767374980) (lf 101553901350691461298454544) (lf 125353386082309) (lf 1135039055815114848)) (node (lf 55528894341157) (lf 909421) (lf 1026919677798285340) (lf 124806381305888)) (node (lf 34637904994319) (lf 8121131061) (lf 94566456180780) (lf 972874282441244686)) (node (lf 1548349) (lf 3457327) (lf 6442926134) (lf 1548349))) (node (node (lf 3288604689) (lf 1777753) (lf 8455946245) (lf 1135039055815180400)) (node (lf 3288670247) (lf 8389500973) (lf 6442926108) (lf 1022420480646676518)) (node (lf 11879686313) (lf 8523800631) (lf 9297969756748374245422) (lf 96761184387104)) (node (lf 69823216705591) (lf 3350935) (lf 1135039055815114806) (lf 69823216705591)))) (node (node (node (lf 303109) (lf 5436416071) (lf 3285391) (lf 126451891093562)) (node (lf 5972893719) (lf 107598678076771388835266596) (lf 1035953267681312868) (lf 124806381305870)) (node (lf 3154485291) (lf 16040911023) (lf 131948912312348) (lf 1022431477910601798)) (node (lf 103916265447573) (lf 2072817) (lf 9298239972726016966702) (lf 103916265447573))) (node (node (lf 1253511) (lf 14027366541) (lf 3375485) (lf 8456503382)) (node (lf 1297054836503805968) (lf 57731273498665) (lf 95661135872028) (lf 1044959918052671508)) (node (lf 97318390243469) (lf 974899) (lf 8456699932) (lf 792710503452639244)) (node (lf 66524279136297) (lf 3211535) (lf 1035926877187604532) (lf 66524279136297))) (node (node (lf 9887652990688889487364) (lf 131955422724240) (lf 9060139036) (lf 138546921832544)) (node (lf 8412490009117514285188) (lf 1958125) (lf 98964502642716) (lf 124808529051680)) (node (lf 96768768688294) (lf 2072821) (lf 1026915281094344748) (lf 792714901499150356)) (node (lf 33539064438813) (lf 3375413) (lf 6443089974) (lf 33539064438813))) (node (node (lf 14026940557) (lf 12691900407449987383320) (lf 1135001672419213317) (lf 124803965108236)) (node (lf 3825541157) (lf 1941733) (lf 8053538844) (lf 1022435873809694758)) (node (lf 3691421747) (lf 2023654) (lf 1135002771930923054) (lf 936852081955274784)) (node (lf 1548473) (lf 3260753) (lf 138546921832502) (lf 1548473)))) (node (node (node (lf 1351813) (lf 5973352521) (lf 3457393) (lf 1135039055815114810)) (node (lf 5972959257) (lf 9003074083391570215076) (lf 783720896249823260) (lf 124809065988110)) (node (lf 3959775243) (lf 13577312605488510992432) (lf 1035953265466703900) (lf 1044959922079203408)) (node (lf 9002857885867424759956) (lf 3416479) (lf 1135002772065714222) (lf 9002857885867424759956))) (node (node (lf 1384581) (lf 15839395980) (lf 3473789) (lf 138546921832534)) (node (lf 1297089471455625232) (lf 66527500738601) (lf 1035923578652311580) (lf 124806918242326)) (node (lf 6936768500368374268044) (lf 2007219) (lf 810742497369554988) (lf 972854491232059404)) (node (lf 12416622761) (lf 3211543) (lf 8855473082258443518004) (lf 12416622761))) (node (node (lf 9961448974183116652550) (lf 14564237461) (lf 9060335644) (lf 1135032458745413732)) (node (lf 56628540203047) (lf 1958059) (lf 6442893340) (lf 1022418281489170468)) (node (lf 130853696299174) (lf 2007221) (lf 9298194935630231552044) (lf 936830091722489876)) (node (lf 68723570810909) (lf 3227961) (lf 125351037239350) (lf 68723570810909))) (node (node (lf 1220629) (lf 6510288929) (lf 1026916381612605486) (lf 1022407284762116108)) (node (lf 7046897705) (lf 1941677) (lf 131948912164892) (lf 1022435874480783408)) (node (lf 1482805) (lf 13872496543863466033208) (lf 1135002771930955822) (lf 118753161887776)) (node (lf 5570601027) (lf 3342681) (lf 126450683002938) (lf 5570601027)))) (node (node (node (lf 188423) (lf 14564270279) (lf 3252619) (lf 6443155534)) (node (lf 14564139161) (lf 108203214755541699262988326) (lf 94564442800156) (lf 1022407285298987028)) (node (lf 95669055742114) (lf 16175177905) (lf 125352782102556) (lf 792710503452491788)) (node (lf 34638441930775) (lf 3227913) (lf 98962489425972) (lf 34638441930775))) (node (node (lf 1646737) (lf 62128917192783) (lf 3441023) (lf 126451891093600)) (node (lf 11476967587) (lf 1080992019110461608) (lf 95665967710236) (lf 124808529051670)) (node (lf 8707709976289488437388) (lf 135256306630834) (lf 1026915279751790636) (lf 4161011726)) (node (lf 11585104751533025091634) (lf 3277089) (lf 9298239976024551850036) (lf 11585104751533025091634))) (node (node (lf 3288473615) (lf 16376332436) (lf 126452897726492) (lf 1080990362862747750)) (node (lf 1035920284480454790) (lf 8389533805) (lf 138546787041308) (lf 1022431475628900388)) (node (lf 11216124826914795094032) (lf 8121147479) (lf 1080958477025542188) (lf 90164114522144)) (node (lf 16980091053) (lf 3440955) (lf 8456503350) (lf 16980091053))) (node (node (lf 10182836931263069331460) (lf 843875) (lf 98965106835508) (lf 1022420478901846028)) (node (lf 15637749927) (lf 7584210991) (lf 6443155484) (lf 1022425979412856888)) (node (lf 33538661720085) (lf 2072701) (lf 1026916379263762478) (lf 972874282441359408)) (node (lf 1613893) (lf 3424613) (lf 131948912312378) (lf 1613893))))) (node (node (node (node (lf 106663500628100) (lf 56630687948871) (lf 3457383) (lf 1135032458745249850)) (node (lf 1677910037) (lf 1859747) (lf 138547525812282) (lf 15233892366)) (node (lf 15637881001) (lf 8523735087) (lf 8456421404) (lf 1022431477239513148)) (node (lf 103915996995749) (lf 14093884496544902529086) (lf 1026916381008625710) (lf 7969930291925018607676))) (node (node (lf 204817) (lf 14564335817) (lf 3473785) (lf 131949449314382)) (node (lf 1946329101) (lf 1908841) (lf 1135001672419213340) (lf 1022424877485293588)) (node (lf 90673421238057828838834188) (lf 8892402629997261095088) (lf 1135039055815114780) (lf 6936642381429482881036)) (node (lf 93696104730988573316399126) (lf 3195149) (lf 1135006070466002996) (lf 93696104730988573316399126))) (node (node (lf 1006739467) (lf 12396716473473078722576) (lf 126452897726469) (lf 131949851967584)) (node (lf 99517413499043) (lf 892971) (lf 1035926877187244060) (lf 124806918242336)) (node (lf 34637770711055) (lf 8389566565) (lf 94566053838892) (lf 103358254252046)) (node (lf 33539064504365) (lf 3178801) (lf 8053538870) (lf 33539064504365))) (node (node (lf 5436088337) (lf 66526963769431) (lf 8455946247) (lf 131949852033136)) (node (lf 3825541159) (lf 16175177957) (lf 125351036928028) (lf 124805710331942)) (node (lf 11879686289) (lf 7986798679) (lf 810743598894448686) (lf 936845484885409824)) (node (lf 69823216705583) (lf 3547567) (lf 131949851967542) (lf 69823216705583)))) (node (node (node (lf 565253) (lf 5973286983) (lf 3375473) (lf 1135033558256894010)) (node (lf 2214797333) (lf 128108474179749) (lf 138546787581957) (lf 15234220046)) (node (lf 3959791659) (lf 1974385) (lf 8053850140) (lf 1022435875957178438)) (node (lf 101716973625493) (lf 2064624) (lf 1080959576537169966) (lf 101716973625493))) (node (node (lf 1384583) (lf 15906414733) (lf 3391869) (lf 1080990361923141718)) (node (lf 10625756950164750401552) (lf 66528037642343) (lf 95661404307484) (lf 15233974294)) (node (lf 103915728511117) (lf 679987) (lf 138546921832476) (lf 828739301008474124)) (node (lf 66524279136281) (lf 3195157) (lf 98964100350004) (lf 66524279136281))) (node (node (lf 9887652997286160605188) (lf 5839151171) (lf 3892543493) (lf 1035953267077333092)) (node (lf 8412526037914533249156) (lf 1941731) (lf 3892756508) (lf 124809065988128)) (node (lf 1071953480082866342) (lf 16980549813) (lf 9298185928430976794668) (lf 828743699054985236)) (node (lf 68723570860077) (lf 3424565) (lf 138546787237942) (lf 68723570860077))) (node (node (lf 14027202705) (lf 14564262040) (lf 1135001673158066220) (lf 1022398488668962828)) (node (lf 7046766629) (lf 15906676909) (lf 138546787074076) (lf 1044959919260631078)) (node (lf 3959857203) (lf 66527500640313) (lf 95665967775790) (lf 972880879511109664)) (node (lf 1548465) (lf 3342673) (lf 6443089978) (lf 1548465)))) (node (node (node (lf 1613957) (lf 7047094345) (lf 3482023) (lf 138546787582010)) (node (lf 5973155865) (lf 57731273252903) (lf 810742494416699420) (lf 127558583386126)) (node (lf 11745468587) (lf 16175194321) (lf 1080989262411497500) (lf 1044959922616074328)) (node (lf 9002839869819446395028) (lf 3383707) (lf 98962489393204) (lf 9002839869819446395028))) (node (node (lf 1646725) (lf 15839297676) (lf 3359103) (lf 125352379449440)) (node (lf 10625756950164750401552) (lf 108807751488355205353373736) (lf 1080959575597105180) (lf 124807186710550)) (node (lf 8707709976289488486564) (lf 2023651) (lf 9297969755648862617644) (lf 81366008102926)) (node (lf 12416622745) (lf 3227927) (lf 9298194940028278063156) (lf 12416622745))) (node (node (lf 9961593089371192508422) (lf 16443285653) (lf 9060401180) (lf 125352782266468)) (node (lf 96218610196643) (lf 1859755) (lf 125351036895260) (lf 1022420480512458788)) (node (lf 1450033) (lf 2023543) (lf 1035922480751755308) (lf 846758097967349780)) (node (lf 68723570745373) (lf 3277113) (lf 131948912312374) (lf 68723570745373))) (node (node (lf 83417800140907063963435012) (lf 6510223393) (lf 1135002772535476270) (lf 1022408384273760268)) (node (lf 11342766245) (lf 7584211047) (lf 8053702684) (lf 1044959919931719728)) (node (lf 33538930286629) (lf 1024123) (lf 95665967808558) (lf 972867685371592740)) (node (lf 5033746499) (lf 3318163) (lf 138546787303482) (lf 5033746499)))) (node (node (node (lf 319495) (lf 15638012103) (lf 3375481) (lf 8053850190)) (node (lf 18143888187405) (lf 108203214782563297027211302) (lf 1026915279751708700) (lf 1022408384810631188)) (node (lf 1417261) (lf 16175145169) (lf 1080990361923141660) (lf 666609712141336588)) (node (lf 31339772698647) (lf 3260681) (lf 1035926877187293236) (lf 31339772698647))) (node (node (lf 1384601) (lf 62128917192777) (lf 3473791) (lf 1135033558256894048)) (node (lf 11476983971) (lf 8855486620552901755048) (lf 98959670804508) (lf 124809065988118)) (node (lf 1433647) (lf 2007157) (lf 94566456148012) (lf 114354578259982)) (node (lf 11585104751533025091626) (lf 3326241) (lf 1080962875072053300) (lf 11585104751533025091626))) (node (node (lf 5435957263) (lf 16376168596) (lf 131948911755269) (lf 1135033558257041510)) (node (lf 1035923583015338118) (lf 7584194605) (lf 8456159260) (lf 1044959919126413348)) (node (lf 11879702701) (lf 8121147447) (lf 1135001672419835948) (lf 792724797103849504)) (node (lf 139100905971885) (lf 3473723) (lf 1135032458745249846) (lf 139100905971885))) (node (node (lf 12147957909) (lf 811043) (lf 1035926879402246196) (lf 1022425976460066828)) (node (lf 11879653541) (lf 8523735143) (lf 126450683002908) (lf 1022431476971077688)) (node (lf 93091568025198314593337380) (lf 8389500989) (lf 95665565466670) (lf 7969930285327948841008)) (node (lf 1459205866317692932) (lf 3457381) (lf 8053850170) (lf 1459205866317692932))))))
set_option maxRecDepth 524288 in
private def p12965 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc41fb81fe90231edc16481ba901f0fbc209480d821e06ea405c2a708311ffe17c835905661ffc3db4425887e10f41de83ef05160dcc061842490130d544044807900e10fa14ac20505da0a540c8825e8197032c177813687f70fec20847eb8fd610f2144c2b3051110ae21584268fcb0ef43f2480981960bbc3cd480787ea0c52402c78b0709200e1a481cb07012006102825e8f8b0bbc3e247ff881e0c4a1dfc067077e09023fec2d10469027e04f80788ff700fc13747f9807209ba3fbc06d04991fd6108839c8fe706d40f947f185e60d3c1c143b581da003400e808b0f91094e129833c875b05cc0dc42bd80e201e2042c1dd0579015e023805700960e9c1d6407780ee0ed404247ef8f6e1fb63cc81ba8fd70fbc1b947dd8fba0a221d1c2150e290e6e38786ed052e1c5a15bc39b07460ada3f4c64b055618ea3d6c21b0f591f9e1f7843c825b04b406643b5875e0ed23f2c0c305151f8e062834b05151f860e583d88faf0d6c20d47d383a2072c26447cf822e054a3e5c0c502fd1f160658292880b10141b447b5854e0a823d8c3ef06e91e460b881bc8b4316842de81c90c2916860ea81d10b41154e10082588873043c0b781c0886306a41ba40c7818e04da215c3bd051110a6153826506e108263da838083f307e41044291883a0a44102822b04de026c12f43e587021f340de400f801e0f9401443f787ee107a212c1a90325108e1a182ab06e50ff60a9815502360372148c2ed05210e861cd83a102b9039e07a80e707f91076102825888330bb41a88291840a0a4215fc105057d105e1338370882b0aac1b8404f8012013a204c0670fa50d9e1b387ca880307942a943fd84fa1f5a1ecc37b07b10de60f187b0853b0de43e2409981321e4214cc27d053906fe1bd81be851309ec1444077801601da0ffc27d0531003e00781fe809b0024026404b8012012a042c01d0109020e00e808280f7002c03d40558036015203ec00b00f901e6005807887130de41c4429b84fa0a6a1fdc43107f50cc621c833087ef10e420043b7883a0eda1d8c41d07610fd620b84148173109405c43ef884a108a1e7c425079d0fa621283fc87cb0f941f443cb87ca0fd21e0c3e507dd0e8e1fb840887430fdc1e540038856000a1c8c42907210cc620c833081730f0405c4029874600a21cdc3a100510e661cd802887270e6401440038726000a0ddc37b0375070e1bd81c2837b0dec0de41c186f60702145c27b05150a3613d828c8f5f0a143d743ed85060fb21ebc1170f9d03de07b83d680a701ac02947bd85021ef23d6c0250f591f7e18287b88f4f03dc3d347a180261e8206dc02301b5037601180dc81bf008c06f420b804a082a104c0250411033600a80cc83f70a140fd408180260202152c28305490a4e140829285470a0c15142a185060a82067c015019d034600a80d08f2b0ddc3ca429585020a521c8c39100051f5e17f829a8f7f0b8c06281248f5f087411181fa8e7b1ccc053875287cf1dc439e82390ee50f861f083e70f7d0e5e1bb839686d309f4181836901aa0a6a196c377065906ce04881b28f270d1c170838186ee0e021e1c41707850f660888792865b0e043d7832c872f0e5c1ec47bf88821efa1ffc17f07a30ffc20b83d0881b031436b40e381c61bba027c0290fae013a1f6c30905410ef620b83fe80af006c02b4245848a02d605a83ed081a0ef21cec41d073a00a21dfc3ef015e0f941df47dd87fa109421947db8472098c24443af88560eba3ecc1cb0a81151629c81cb0a891f5e1d3839a8fab05bc0b8859887a710941e9441b884a106c19843f1883a0fc21d5c42907550e9e21583a6873f00a41cf83f28fa7085404a827904da091c1f8841d07d51f4604e80448f9f058418581528f670dec0f287c4886f0f9c1f04407882e101a1c3c37b03ca1eca196c43707b20de41c3832d03751f362da842c8f97081c14c47c9873e00a21eac3bb083a0f52217c2f907090e561ca842e872f0e5c21683808f8f099412e47c586ca0e223e1c34d04b91f06183837906ca07a41c347bf86f20d8417f8386853f09f414f47bd81fa03dc1494405880a10f23ddc285050e001a3dcc3630709103e3c5840e8f6f0de41c347b58f5e10da202c42508091ece0b881ba8f6304440b881c2870b0de41c247af887210b21e2c41707890f5e01180db061a18920d9c1b300520f5c1cfc40d073d1eb60fc820a825f005407b80bb019d014e008812f00a51eae1d7842b07711ea6009809900891e9e05d80cc8f4b0d540ca47a38d96083436647a1813202023cfc11705ea0b623cec1310cb51e460c780808cb70044029462581ee008c05d80dc8b6b10e41ec43db87b619722a9c37902e20d940e18799070d0f6e28f860b06f2189421d839507b609c432d82f1057a07140ee81db0aa616d4087816f03810e2e1bc81e7060e04441c58799037d18be13d834b05c61e42148c281052118961bc862f0c4a0d8c18283848f370a0410282948f2b0d2417281d30701102e1bc8795072e10b420583db072a10ec1c4838b06520b141c0440b837a0cac205479988761e5e21883da8f2b0de41ec8437037a0cb41c4479382de06ea3c8c0c505191e3e1a6878d85e20e0a205c1bf058e0e02165c379060e04341c382cb087610c4205478b887210da15ec34d07050aee15d80430579) (q (ReplayFast.packedGroup 6 0x42c16381110f6604ec21f83bd07b605a409b813901860324028823f0966112c14584c505560fda11fc2f502d208fa1edc2f50a2e12dc0af813701860a2c28f82ab0f3e0c341ed44c586aa0a2c14682a703fa213412f824910e512ae22c85b50fa605a42da81d103960bd41a082c906be02cc08581110f6604dc255843f087a030c41983bd07de0a0c2628865098d11661af81e501960d0431c8825087a0fbc2da81cb03a21314404835f068216d40e881cb01960794412843d07de18e4262830f0592116422d82f50166042c08884b302be04e409b8051019214341328371055e0f844208514898b1314214c3790852106231cc825087a0fbc3ff82731025032e0d680cb0c430c3c1c7401d803e00740d3450d86aa096412e820310e5032e06585b503a2143406585b503a207d4164849d02d20bac20084b1022e08fe09b816110660a0c31240cb835a19141af81e5035a08fc2a482eb0c4210f41e7843f080e05a416481710a221f1c31c87eb0b02045c06581370b62030c0d58345039205fa3f5c1710fde07242d887c5054e0ae41b4863e8f8f0d7c0f281ad047e15241758621087e0ef40b482c9068602cc200810b058e160409b883301860a0c42d828a8c4318843db423f835a14440e687c683eb073c2da41af90da0f720d6c2c90f1d01a61a287a6801f0794412843f077a10f41af817106f609ec1a188070fd61ffc144841b00d206bc0d6823f03ea003a218c43103e521d6144881303fa099412c48138686204a298c22304bd086e0b881c30436043c298487380fe01123e3c10f0f361886182862082c3045c1858161029d16d61af83410b691e463e38374859307140f2835f01660b243db843b0f2e1e42438c3050f6d15ee183857a8b6b05c40f282c5070216d4437457b860a15ea29bc3090545129e29b81c9094d100618384008ea71d4c052875690df0b1410445b5885a0b242da838690db0f3c0bf47958a821e542ce486b846e08841264869837207ca433c15f0195218e0e686be869f0d3c0ed878c816707940b88863071102c6087879a804f02c401380b28197045c065486585562142431c799038510be1ac842e879b05bc08780c503820f340c147ef83ce0c1c08887ee87f316d41fc486185aa04e242fc16903e50a7e17f829e8fd30ccc1408015032504be0978150830f061c19e46418fd219022bcc3070af120461ee843d102115e6182857890670c2c419485d85720c9a42dc2ab0c7d1dfe13b877e90b30ba411a47d784fa1f5a42bc2db05660c4a3dac3c507ea052418a80d30f69215617482d887f70fec18a473d85fa0c52394c73d0142028c394406d80da196a429c2af0c9d1f96159834305b6201c4128157087e1f9409b40c78232031a428c2e1068e0a2a3f5c2b30fd62092403c2f905b62094159880690970aac1b448458616045c0b082eb029e04bc09b483f885a0b244284833822e0bac16c420984121eda40ac2a906d120360b781c710191e9e0d5835f06e50b0e08282c2832b0b3c0ca479b86ca1e6a1a9c35910890a561a9829485230d4414846bf82e2214a211c09110950136031804c883b025435f409f811e027a02bc05900ad09fe1ad8422817309fc05c436786020d9a080c101107d0a2616d8288878f0c0440a412d81fe04b2073c36101cd0de61a8841c84370dec1bc4099802602620fcc05d02ba20cc1e340f7843607e205dc0bb01ed005600a87a68f3707943cd838690a7043c0f281ba90a316d40dd42c5858a0b1c3f747d1869e076c1c1410382061f4241fc225107d095e12b833c909f0074046839c909b0bac19342c386460bb4161484b82f601f2424c2cd05aa04da3fcc173000d055612d825906aa020201ec03d0ff105360aa82d50299210e4218230908f0b7440148458682205a200c1110801210e17a865b04650af604382bc85270b9c14944b5808e210a176c2ed0969210e02c804a825304a416c4841861a0b6209ec36f04d504d609a82d1027920fe14782c0907b02740dc483b877202b203cc08f00f120e61dc80b680f301c403c47f580421fd241bc18d0f4120d600588348fe3139c26281cb0a35077e0ef87f0809b048c02647ab849a02be174823680f3028405787ab00f1209e13186c08a13209c284417982f21b5437c817d0d451a4e02d86928da70c4436640e38da6038c36f48358f920ecc03c413b802a004409d419585ae0cec1408287066604dc2908195019d05e60bc86a502ee1a720bcc17902f61b5a369c0ef01d21b4a285c50b0a1d1b86179833303ba0e0a072c6e10dee039437746e181e603a4370420b843a082a3ffc2db0ffd0f86140828307c11afe04486be87c30f8428f82af05661452419c3ab00a9142e14082830a160aac28443cd8b6a0f32418c021003a1aea28fc2810506147c1558516905f09dc13a8712905b0a041438101019d082e14182850415148600987ba87c30a0414185190a4a0aa429043d983ce0f841ec482b8da202843dd86ad005a0202414c0a1014619ba413c50b05521432412c2f906b21eda3e2c3530f890e7e1cf8268904703ec06e482180d6196a40fc09b01010a261a18288903b0c940f947b18f6210f2402c805083d206e1708819855610923e3c0750f8d205e1048384902b09f41b3481385660dc23cdc43708821eda25ac3510f350fde18484b483ff) (ReplayFast.packedGroup 6 0xa0c31282d305ae0a04143802f08f603340af815086030fec42840b385060a1c09f80df060202cc14182f287f30a0c140838d04360aec38540b389f20cec14082830666131428f80b30dc20e342ab83f90cba0aec0ed819302b612dc37b451f85060a1c09f80df0603035437340b382e20a0c140864f0cc6147c18080b287f30a04141864f0aae0fe42dc451f8506074429144c585060a1c09f80df04360e3426286e705020a0c06a866304e20cb227cc5150aaa156427c81e30a3e1b9a27cc4f905a607c416b8515029e156e14082830b16161c15585928ab313e414082830c120bcc15586188a3f0a0c16981f105ae14540a7851f0aaa153c37881430d1d155627c8281050617842f182ab0bd5153e0f185468a3f13e416981f105ae14540a782810506162c2c382ab0a3d151e17980d50aed13e616b82d303e214540a784f90dde1bdc38581410ade0684360454589d212a229cc2810506162c2c782a90b0d147e33085eb01aa164a1d1c51f0e19086e21c8281050605fc10d865c842f0e8c10c82170e250e8e1d187168a4b084410787168a3f1c5414b86ea8a2b0a0c1438822882b194c20a85be8197032c2d2450f8bda166c0e585ca89f3041c114817708d913a6274861b03ae13c2274c1cf039a14ba1fcc2c907f22032220c441099904160828360898b0a041418640896f0a0414380fe89570e543c944a78a8a074c0e785a482ef0a041418107044a0b02090c2cf05ae04dc37b83330676064c38186df0e1205dc0908538892b09dc386446d859e08c222cc1d30819110625480c50a390bf617e82f70b1510e6141843905660aa4330443985020a0c429865681ff03fc06644378da21b4c3624415818a157204fc001013d0ffe113824c845308a41b0438785d208c411b824b0cb50cb6296851d0556148a146c35b082906ce18283fe830705143bc417f8c2606cc332818308761e5c0bf878e8367060c21d839508b21e4c14886508307199c31887df0c4d05fe0e281dd03b6156421c85ba824b10ec3cb843d079e10fc1e183bd05c6043c0b781c7069603141648387024a05fc0938183051a084c07981b28653073c08781e7037f0c1c19441bd8c9617fc236832d0c9217fc32584370f1a0714255843b0f2e06fc0de810f02de151c0ef85ae886f192c28785ff06aa16bc0b781c9037a10dc22084aa86570cac1c042fb901a1e6417d4397872e07021b0c28305020b020c5c18b04bd0cb619682e10c6e0b942a388090b5e0a04262864306c220cc2bf43618bfe072c0b7832d05c218dc26286430c961fbc1b0823d0c790cb62ff84950c9617fc236864b065a0c1430f432d8c9617fc194832d085a1e2c25387b6865b17fc0878547100612dc2d74329865a0ca419587ec86531edc194832c898b192c2ec82f90bfe07941b287b708761e5c1ca88470b5e13142a384b78a1e17fc0e884b6898b073c35f44bb85ba0e0225bc793101218da259c32b038106be0b787e103960d240d744ab853a1762253c3650bb10b16162886f107e0e02180c7cd0f2507fe1ae8207060207fa20bc35d082d128e2fb800f0ba507fe15581fe824f049c0318124894317c400785ce87ab185400785e4848b025403382448363024c05b83d50361127e00784dc892f0d6421787e7102512560e8850e88ef15ac0f2857288db07942ec43c7878e197a22cc1d10a490f1e15483c688970c2c42a442b836e09ba212c3a101e203cc1b942f38bf610943c582f3071a1834308842f0c15109617985f5083e0d3c1c6860d0b3e1844305835904ce204c1a2860510160dc2179c60f05e617ea1ffc35907090bce13884e8810b0bcc0424055808e015213fc27f055610aa1fbc72f014e1d3a039c0730fad0f6e038883486cf0cec3f4431385ce0fda186c1d910cd0bee1b18870853f0d8414f42c985c61f8a145c343084908fe17187e3018a0ffa11ec2b90831086e15586528387071c2b041ad86120c9c0c0c169104104ee1598813101e0bec11e83128197078c2b3407780e201da059c1110375007617d823d10ad003e3d981e5027606b40c0800f08761e5c10d400f8f66060409d81ad0166043c23682c70216070c1a1817106be079421e83d3003a10ec3cb80cb0592003c14581bd0616129c42a835505060cec40c855481670d7c05941c388761e5c0c0813b035a0f6c185823f03ca05c40e1428b8ab6218c293423f8216043c42a82810a9d06063d9817103020d0c1af82f508761e5c21f83bd047e04ec0d682c903ca02cc20081bd02160b1c25d847708f207243f283670b1a05a409c813700a2030c064828b098a0aac1848588830308fc0c0813b035a10042c2423f859206b411f838e83eb0a0c186879e830306043d981f5027606b44048367880215920fac345087a0fbc40587a683030b244338281027606b40f2835f0302169c18287b7087e101c419879f0b7a0c342db827d055e0d9c2d4418185de04ec0d681e506be05c40fa8351030107d621e88110f6e072418284f883030d140d582c9022e057c09b80c306be05c41e783ef0f22060209dc0cb027616d40e581d103ea125c1a082c903ca0d7c1aa80b3021604443d98495087a0fbc214849f0c72128c185885505060cec40d84a087ef0c2442e423f822e08fa1edc1ad071d04ee25584590b6a07441a080cb05920d7c17a88090166))) (q (ReplayFast.packedGroup 6 0x34340801b00c202341d3805700121c5c03f813d0dda1074034408d896a1a5203fc00d0d02015c38b870f00361a54030800905060a1c25a83a901ba038407d81530fe9015e02b80128053053c006c01b002608b40838333001a097200cc0a10d55003603f8013045a006c290802503f2003434b8097011a1222006c025083a085c417800d032a00641e083cb048e1c4c38686bd04c609a200cc0190502083c15582b1088a00a2107c01905020a0c2468447056a00a20cac28105060acc157848c801b009420e8217105e00341e083cb04da1c4c34a870f04720902006c2d3004a008c00c841d042e0b3c141800d064e039401484430892111c0ca83a2801b10741408287025a014c0718029014a003436b41f9804a008c140828308ba116c22b839b0746025c15582a9081101fe009822500fe14840178360834301940308678833709d4340413d8a4a1c3c10c871081df04f441886970d2a1a2c33686870d22086404a827501de0184131839e832b0c4434682390de5007e010801f0dd106461a1827e82a702540498700827b00340048674820f019c34940eb8d0a1aa43558239077d037e005800d0d39025e38b88270e2101c6269800f09c500fe1408283020d006e3448013003601c401f408d8e2a08e43884087897e003c260407b88a6118c007844c80e30a0c3d686cb04721b34110822d0ce6002402c84b507520ec41f8807104aa1b3c10786af04c6213c04684ff01c209ac15883610da101c634d82bd0d5d015e14187ac807f006c009803f00ad017e04383da809b0a04141804c80af1b3411680570ce5013619182be807f006c01f845501bd00fe11d814e803700fc009801b045a013200dc03f00360a0416782830d361b3402f809704161e8c36586af046a02a411c808700e21b2402986c500f60fac121830f057610da03dc00b05020a1c1d8839d00f603840758175019e1b0a04bc03f00ff0ccc12e404d8d36029c339403f8026005c12a803f0f761b3436780250d5e1f6c365403f84aa0a0c110822d0f5a006c14082870d9e19cc365804700b202ac10786c9106e1b1c04b804d007e01fc06786af0d86098c1da836107e604f4368404d906e1b1c04b820f001202040c886af0d86098c07683b5073a0fcc1d4826b009a0dbc36282c30da1053e167823480eb05140fc401380ea1a9c0908013013609bc01887ba827f026c113826e82430ccc12c4107863e0aea074c2cf046d037e14382850022001a068c0f30fe901d603a80cb8666097a059c107045101a600f80e9073100d60688069027e00d409080b309f20b4c16b81c30196034c0cd814f03de1be2065c13f006a01a40e180cb082a0b4c1c180d08197034416982d70196053a068c0df050e04fc140806901a2048405984f903361b540a982830242153c05940df85060a1c06f8121016613e40d04069824202cc27c8283050e065406f80690a8e0686371819d0d65032e0f786e480d302cc090819503c6086c09f80cb006a16540e5828103421e4c21983ef00d2164a10dc1950ab5068630481e30b0d0656169815f0f9d054e1fd8566827f0a0c09f828701be13e40a986e3016604840d086b482a70a0c143813f01be0484059819d03361aca09fc2d305ae054c27c815f03de0b4c16b833b06660d9c0c984b7029d00d63708121016613e41408283006a0e340ed82bb04360d9c381819b0ddd00d614386e10502034409080b309f20a0c1c682bb04361b7c381819b0dde037401a882b0881048627c833b066604840ca86e10a7e12dc0f78193027e172c0e3859a832b17b409081ef0b9606542f381690a7e12dc0e7813e832b04840f782830bc606542b78303050217842f682e102ae13e419d833305520c54209841107d20e5442887930186064c2874195824213e419d833302be14fc25b81ef0326143c09fc2810bc213e419d833303261032090c3f90506178c24084830502178427c8287024217b41a381950bd60aac1ad87030dee0a6c06980df0c4a04fc21c81c50f261b4421a84330126019420383ef084a0a641078370832b04842f682830bc60a042f082a9053606541ad85ea85370fe437b80b305a60b5c0a786ef028215ba0cac2830bc60bdc14085e10552034c312829b0872100c0e284aa82430fe427c82d305ae0a0c370838d0a7e179c10d86f702b615bc0a786250dbe065409043f985020a0c22c85ed071a0aea059c0b307f217b422cc4590bb910e614085e109f20b5c19d82cf066610e2206c40d0b35116613884de887304dc0c9853f08b2166a0cac2810bc21b840ed853f018a166a059c19503de02ca20ac283050e03e406e438385ae054a059c2d705a6054c05983830b2a160c13884bc870706540ed838287f7161c062853287070e0c27c86fa87070a1c370828101a21b6435c819f0dce0c041c6870b08721052180c283050e03f406e41958e0a06541fc82fd0b8616940e884cc85fb0bf40ea81c90c350bf629781cb09e1070e253861b0386170a0cac0b309f20cec199819307f6065417e83010a66075c3c7859486030ccc27c833b032612dc141862506010bf617e84f0852f1acc36082970d750c0616982d7029d0bf60ca82fd059e0ccc1c1852e85fb073c2544195866613e419d8193018603240ca86e105020a0c0ab815f02d2161c2ca858f0a720b8417e830087f7) (q (ReplayFast.packedGroup 6 0x3cc0e281d903b612a4297810f05ca14b41a0839681e703cc07dc78f071d03ce01981e503c612f407d80f3095103ee19d883281e700cc0f2852d071a14bc1a0816b021e13a4172839681df016c3a440338066136426f81e7095a0c2c2268173067603b63cf800704020e1a019c4d509b6134414884d30066135a075c1cf021e0b9419581ba81d30a0417782d881cb0d540c340e385ca0ca2070c10f039e1e6a06fc4050f81037639f876102861d9a068c16f02e2166a067c0410102024a065c01b07a218ba05dc5cd03ca188a05bc0b70c0617740f18582816f02dc2b881e90b8902de0f381e50ad102d60ad810d0f6902ce2e5816d0b4902b629e85510a9a003c2a1409f867a09640fe8008812f06ac1af8374812b1ef406d40938a620972026c1cb0099023e27381cf0a3502360ad873c80230044286408980221fe2041c0110f75001e0088006808b0044022407f88ee07a40f385c680fb022c0414077842a0912025c2e5009501be1a181fe809f071c027406b86aa064a034c3550331017e1aa828a80af0d6431c4055869608fa027c34b079901361ca879702de200c16381ba8097043c0e784b3070100fe1aa8196806f08b412d403385b60d74133813a805f0d7413388128053057c3e7814d01762122010c16d0356006a00fc73b028e1d7a00dc34b0f9500660b787ee802f079c08881be802300cc0088017006e1eac119401589c20cfc27684f109c60d8c2728267036610f41f7835509820dd40d584ce802700240fe8120801b00240fe80ca801700240fe80e88013004c00d8015001201340d040098016006c004808f014202b2005c01b00120ee405080130012006c1d7800b003e0af4338822d04ee1af2005c01b0012023c00580150026003412a8019045a0684414802100ae00a41dc83bb003e19e4068867e8053006c009800d04aa00641168829002a0684004808f016d008600d8013001a095400c822d105200540d08009011e00a401088390036004c0068255105200540d08009011e0ebc00f807d0cf605d40bd882d0ce9008600d8013001a095400c822d105200540d08009011e0082014c01b0026003412a8019045a20a400a81a10012023c05980218d0620e400fc3a7075e027c0254019803e00fc00d80090032015401080a1005d0086004801b00520284010820d009d015600a8283050e038406e80e4809f002402f86c0805f0b4c1678015003e0c9c1f04029801a082c3884019801a0b4c1678015003e0c9c0098255003600641f08714803f004c0bb803f00360024047800b00260034111825505020a0c08082c101c203f43d6801f00520ec41ce802f041a006437f84230db900be004801b0db61bf40508422805300fc00d8009011e0eec05080b68013004c14187ad0036004c00682550d52002434c8089002a1a8403286ab041a09dc01480b5048d00a600a8013001a0954350828105060c3c18882bb0d590026009800d04aa00243568013001a095400d822d105219bc05986a301261a1400d80150026003412a86a100ca12d41d3883a8013004c0068255045a19bc00d8829002a1a8403280090d46145434f8685096a050c1d283ab00a9002600a8013001a095435080f3045a19bc004801b1052019404987f5075212d4342402780de009a00ac2cf0026003400a823500de088c013c32504990056029806b050e0a040968013045a0054006822304aa006c00b833b0666066401480270206041c012804f00d200bc35d86870d621adc11c817d08f900be00d808f005e0af2034c01b020e01e435e404f804a006c0478013001a0954199833b03320a0c24a804f0dba1c1c35e817d00ee11fc103847c809f09dc00d40278036009c13b801b0052023c1438281025a004c006825502f2005403e804f0766037c11682230dfe1b74076820b020a105400f870d0e2a08443e4404f80260136116803f820e006a013c013001a00a400a801b011e0a1c140812d04aa05e403e83af0772009a017c3af107100a600d8013001a095411686ab00ce09dc1438281025a1a7400a8699005205e4351841501da1a7c0cf81b08053006c0448013001a095411686ab04ee01ac00a8223002e040c01286a9041a03aa00ac013001a095400d882900a6005405286a4802b028400d400d8036003400a80290146066a014c0150036028c00a833300520974006801b014a19f441b803f0cf61a04341836f03790056014803f009a00a4006801b05060a1c00a803b00de038c06e802f00d1005600d804d012a004c0068283050e025c0d0804f01ba0384046807f0f5a04f44188014809f025c026800d00360234017c0e5003600340d0804d012a004c00b828300121eb409e801f0732013c1d3811f096a1eec1408287005e03340774097809a00341408283082a033c012845d08b6115c14b809704c60ab407d867e819f10540268013001a006c00b80cf011a03ee20a801b009a0254009800d0506002403087ad027a007c1cc804f074e047c25a84b701dd01fe03f86f681c70a04141806f04961bdc13a8508819f0a0414380e101c61434067408d8d0601fe13a850a802b0024140839d009e0ea408f8123096a0054345406985ae0b4c0ab81510cda19dc13a81430961013600980290442003400d8681011a0e941d58069009a1bd434a806106021bb40a1805480d3) (ReplayFast.packedGroup 6 0x26c03340af807a0e3c1ff80850153196c08240a584a608da020c0410072093204cc0bd01fd023e07b80ae80fb0b4416a832680f3067403e40778026005202ec553000d00ee159805e802b1e3c00a4037806e075c0e88540806f15240e686008053039c02e80e703a207542ce4015802a00a401b838f00ee00ec055851309fa127427284f309aa130c0f282fa80ef0ba411a808f103900ee3d081f302c602dc01d4063825a06f202dc31d03e500ee0a081bd01d6016a01bc03706aa00a412e803b02ca059c008403b826a063c0f94037805200dc0b4816705ea21ac05a403781aa02cc09a80c3002a07cc0d48099015613942888513098612c40f381ae8053005401b8029104201b41aa82590aa60de40fe822f0112001c04f80f7071e035c05b81bd06da01e4083812d027606b405282a700c500a601b801506aa096411680f7071e00ec01480b7061e01e43c187850e8e1e0411c8076807700a405b81bd00f202940964037806e196c01c803b104221a202dc10d0c0500de00a803700b61e840f98169071d01e63ba87590ee20f9c03c405b837a04b401480b70ea602a402d4037845a00dc0aa87a1008220743fb407984c6187202dc76b0eb61d5c02d80788283050c0a081d30fb1050e2d8859d039e14d20a0c549038e1802075c35901d504be1a4816f072d04660a281410e85037603080dd04ee09cc3a081430ec504161788234802b1e3c00a407180e2140a030c061020a1d9a08bc2fd0b4a07442e140dd81ba018413a877b02861d2a082c2730ed103a62d084c90a4e072c2754015802a0e3a02ac05504e609d43b940b382be045c09a80e9025d023e0db81b5008901a617e84cc80ab1e2413b8774802b0e3408c82e906f20e1c1008015046a196c410803b007204f400381f302360eb402a81b906aa0cf41ab836d035a0a9c13881050a8a03f4182808f039e0b941c2805f09d901560f981a9075a04f41c681b906aa0cf4099836d035a0a9c02a81590af6056c1a1816a80ab02b40e68606802b04641c3820304020de4125822d01ee001c08d8325103a06a41c68317063e048406080bd017e0a8c0bb825d015601a40b6801502f205ec05984cd09521474196805482f7102c0f2838b095905e60e181cf01f905de3d087f30f5105b6055813282b313a42b0413389de04cc295411985d605a41c6883306f207cc0d4816d000e031c08c87a110aa048412d825d061207f419f813d02b209c41bf80150fe2037c0e58191098d05660ab815902b505b62a9820106aa1e8412d416b86b220141b9415b8c2e164420085e882b305642bd83590f620e120acc27504e6099c3aa80a90a09055e33586350cb2198c315826700dd054e04b85ec82a30d8c1b285d08237046c225404584960924022413d827a09d413b8786829f0464003414b823204a20a4c347102d04f63b782730ed9041e083860082430c5c090404982fe13ac02484d8827718ec2fc800f0ba904ce24f852e820f041c32641318c8e17f400785d6825b144c26a800f09c904a611a831705b1048618d82d8821b19342d9810d0a9503ae1c4843b0f2e0e540908129009a03ac29a41298b6220342a441218f2a180208fc22b044e0c9a086c34105ca05bc06cc10f072d035e0a6830b01b2035c1fe4109801e1f543f7856c820f003c2ed40f981f21d92068c0d10b01041627d84f709c2003c26840d18c9a18042d883d90c7d01de13c807680c70b8403140b381a202ca081c0bf017a042207ec4a50936003c24c40a78e36029c39b40f98e66048c3ae40f386a2200203fc07f01e618640f185ea81e701fc2c9407b80f611a2066c1310f3a00ec0664065904202aa02ec601039216c202cc05900ca017204ac031005a09ba045c09501460284391407380e6022a077c0890f4903b60e481d50b91010e02187fa81cf130c28881cb09c9037e29584ed0396132a06dc141028a1ce204ac0950e99035616688608157036c06a80a901561c8206dc0a50142028c39340d58e62029c3a840b984aa04fc11940b585ea08d204ac0a70e5902360998128811707ec0034067843a09ba02dc06701dd016602d873b00b21cb2030c2750efd016e030805b0e39018e3c983470fb9017602e80630e35015e07b825e8093003c294403381fa139401984e7066a0bb4102818a806700cc2788057009205cc229833b061603b2039c201000d012601984cf09e20a7421f83f5095e02d4273808d09d6012415382b901be0bca024c0b509ce0cd40b984f10066133c14e843f07ea12bc04684eb05ce0254183843d07a6101c1e2836506ee113c228833902d60fb43e2829305e6126c061827d01aa0da414f82e5021a02e416581a7034605240a5821103ee039c045815900920adc1c98391068201ca046c2dd10160234404849a816b12bc0b98033099e13c414e843b072a10fc203845306720cd43c981c501b603cc17980b505a20b5415282a1000e047410f820104be08c411b8185103a014412640b58066133c278829d087e101c07982f305c20c1c05a830900af13ac02b84ec81e7212c27640b5880e0cec19c885505b213ac17a8815093602d417940db82e6036c07c87f2806700cc272803309e200cc27184ed04ce03cc275849702030a4427340fd869e13ba079c033067605cc26784f103d212bc185845301d900ce0b5803303ca)))) (q (q (ReplayFast.packedGroup 6 0x3617084190a39000e278824f04a20cbc1a08003005612a4087805a800713c41a0837d08ce119426680690356011400683e503d6044c08a800280570a9c1aa87c503b21474159852905d605a406380070056080412c806700ad011602284f080e301c4283401f803e1d2c13b874080bf071c00c404582220032000c001029d00c60008076805b0004022402b800201ca008c0010021001e0008006803f09d4139873e800301ec000805f00f6005c015834f003d00ae005802b005a00c4137813c80bf01ec00b805f03be0e3a00fc07b003e11ac0eb848680cb0d3c00b402b80be00ac018824c80bf001403d405d802e132a02dc1cf072d016625e84af095a003c25c401f83a20734237400981b6007a002c0090009014e00480a4808f002408d40438012048201fc009025100d6004808c804b002442a402380120b62010c17109bd00561ac836509b5004e17c830509e900360e5812e801300240fe846d002604fc0064005800a060401a800b002e00041aa838d03e6061419e802106ae0db4189803f002a096402a8023029a009406e847308ea11c403f82a708f211ec3ef82e100bd00fe12a803d108500d6000803502d2019201ac00103e6005c1aa825d012600a604e826e800b00140f88001002e00140b4816300b60c64190802900d6106401a402580ee009429b836d04ad00d604c82d8805305cc08e82d8800b000400281f3002e061442c8021863e000400b8355027e096412b80f700ee0db40118536800b02ac000c001066e0cec1438285002e0d540038095013d00060008017031200140ed838f002e0d5442a802906790006000801703b60e3a000c017000a020c00081ed0cb601b4174885504620c2405a8034800b005c01f8083000a014c0ed82d100da08c412a865b0056005c1aa805d00160e3c08d80bf04e20374010403f81060014036865b00a6005c0ed838f05a208c403e81ed006a02f414780cc806b00ac00b803f04020222002c017000206340ed808303de0b4400b8355071e00d411a824b063e001408e814d00460172002c0050206004201ac2d505a20342000c01703de076c1c7830f000207b40564001806a1ca40458145008603c400080748087022c078872900b200d40ae80750792011c1db807900861caa041c1d9002d00d601a80a68087028438f40378e6a1df40918776806b028c0508718804300dc2ca40178042005c1a680cf006a00e401e80810f8500d6178824d016608d2010c38d002f005c05b85a30086170a00bc017016e18d42518632802f002c01a8363016e00843ef843d07de005c1a2826706ea06a4041809702c607cc1eb81e0812f0d8c1a287df087a0fbc0058267012e1724076810881071f7c21e8017068a0fbc20b82a704ce025c2f284970832177a00bc43f080e0d8c30b80170926124424782910caa020c092855f106607d41e3817e806b02dc335803500160e3c08b861b02de02e41848855021607041ee83ef0016099c1a2815281730a440ab40b784e2002a057c345012d00de01b8574802f005c30b40ad87ee02840518724811f0d041b840438b32003c2e040378ada003c2c84021894218a200bc5c10b22072400c400380060f8a005c0630016180c00b85f306c60d341c681bd0bfa10bc21f843d077a0fbc43a80208017002c1c680168017005c1a6800b04b207f40048085006e122c2a581cd0bba05c402185b303b60052021c5dd0a9606f40d580cb015900de00b834d001609640fe81bd001e06f409885d10b9a1f7c21f83bd05120a4409d401780860e3c00b83d7006d005e00b86010be6180c0108793085a1e2c3ef85ee8087005c2b884850016010c0e280768087180c2e287c108760e54300879300430a442fc40178086005c2ee862d071e002c0de808f004202b6148863a80430d041b58171006a122c0e8837b04f61e4c21983cf07a60fbc20d80210b660d5408d805c80430dac0d58097004209842a580af0349023e1a085dd02e2160c04783790c75023e08881d101c9005e0478151002e07441c781bd001e0d042e68305102e0b94056830d0a75023e00b838f017605440de808f001e0d042e880b7017102ee0a8801703a20e3c0de800f068217442cb816f058a02e411e80ac817307441c0842d0f161f7c05d40b7852202b617082e507ae02b2057c0d302c1023e0de834103a20b14047816f05c20a442d5408f858a08240b782ff0b59005e0e88151016e023c0de800f0ad2005c07182e10a76202409d408f811e05bc0b88596811f1fbc16283490ac5010e08381bc801706f4005812c80530c241b6400b815e0e3401e80290cb6002c05c80aa801700f4014865b015e02540f681e105d2035c047800b05d204a40398173017a00fa014c0af05d606f406180d701e6035442280290086193430185b30b0618ec1a0816f02220396170839681af04fc12a823081ab0d5404a809304be09bc100809d01dd010e0de8359015e05a413280431012041c09d83410f2610cc1f78430808702bc0218169107a07ca068c09b023e09ba061c0af012a06f40e281d9103e003406880c301e6193430185b30c760d040b782e1072e0444419858281a3003404782eb029601ca061c1c503b2207c00680af037a04ac079883310aa15e418480d106a60b842be838b0bf102d61b680e481671e3c0ee865a80cf) (q (ReplayFast.packedGroup 4 0x196a009c2e9008608b418f80bf0182014c29b836c80130ba40098859007e009c05f80bd0036002400a8275028e060a00dc0f904ea00da00ac00904ea04643a2401380da208402a8061028a007a008c0fb0022004c1a7834d019e0054040826f04b9005601c80410151004e0e281e1052a0b7c099802b05f2005400d8012805714bc28e84df09e20d1c0b880d88027146c1a98518802314a400984eb002200c40e280b109b1004627585010a52004c0088023069e149c07084d880370b8c0a44011821e0d8c230845f02ea071c02f816f103e070407983df07ba145c1de83c3079e0b8c062862f0592013c00d87bf024e084c07a8091074100061aa855300020bd409b813901920144008402380ba021c266401d8366103c00e402186860a32006c4cf097e072c26e400386820df4133835d0006105c1ba82a70352003427884190a3a0cb4017852906120ba401184df021605c41cb81c509d207cc0b484a8800713c420f800306820ddc1ae82910a3a09ec010833080070d041be826706ba13c40018375084e10841fa8797072a012c254829105ea147427d8793003a01bc0e280690a52148c01881690612047c21581f2800713c4133835d0352000c047842708420fd43cb8395009612a4148851d09f61e4c00e81c510be14a2001c2a70006) (ReplayFast.packedGroup 3 0x36275802b068201c41338359038a002414883d709ce016418387b9087a0fbc1ba802103520bcc18480250022008c057800c802300cc03587a5006a0324008802d0ff9007601e81cb09c200f40e5802f003a018a013c42909cd007600e8100802b1ebc0144003804e000c296400d802a003201ec015026500e600a83d4806f00540744031802a037a017c01505f900ae00a84ee804f0054297401f802a19a200dc0150c41004e15382b30f8a004a00bc38f002b0bc404287d1002e0022009c4d70baa09c403285de8023026c0184009801203f425440098022002c1c382030402001c07b804700b200240098859007a))) (q (ReplayFast.packedGroup 2 0x5c01e8049001e100426d400f86c6003c1338013011d005e0068023003200dc00e8030802300241eb8016801b002c278800909da0d640158341004210f421d83ef072a00343c98026801b0d64010800d08760e5401583410976071400e80110066008a010c1b309c10046015801d05ba008c404803b09cd) (q (ReplayFast.packedGroup 1 0x3c175800d002201640f38363060e1edc21d803d009a008c0ec8169018e0004003801503e5003e0058363001a004402c81e7060e1edc21e83ef0012) (ReplayFast.packedGroup 0 0x400d80050016000c13880008007007c01c817e800301c400580030012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12965 : (runProg 6 (evenMask 217) (s12965,get4 s12965 0) p12965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h91 h95 h96 h102 h106 h109 h124 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u111 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u110 110) u125 125)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u13 := (R u77 Z599 77)
  have u73 := (R u109 (R u79 (R u77 Z638 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z640 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z641 77) 79) 109)
  have u80 := (R u111 (R u79 (R u77 Z735 77) 79) 111)
  have u75 := (R u111 (R u79 (R u77 Z744 77) 79) 111)
  have u71 := (R u111 (R u79 (R u77 Z746 77) 79) 111)
  have good : Claims4 f s12965 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u106 (R u102 Z1743 102) 106),Z3784,(R (R Z5570 u93 93) u112 112)⟩,⟨(R (R Z487 u73 73) u78 78),(R u121 (R u117 Z2538 117) 121),(R (R Z4365 u91 91) u127 127),Z6010⟩,⟨(R u68 Z1012 68),(R u53 Z2818 53),(R (R Z4872 u78 78) u107 107),Z6514⟩,⟨Z1312,(R Z3180 u64 64),(R Z5296 u112 112),(R Z7734 u95 95)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u68 Z1857 68),Z3859,(R (R Z5736 u103 103) u112 112)⟩,⟨(R u46 Z665 46),Z2661,(R Z4763 u78 78),Z6122⟩,⟨Z1087,(R u128 Z2903 128),(R (R Z4895 u78 78) u124 124),(R Z6733 u80 80)⟩,⟨Z1358,Z3357,(R Z5336 u93 93),Z1358⟩⟩,⟨⟨(R u68 Z172 68),(R Z2052 u38 38),Z3886,(R (R Z5846 u112 112) u127 127)⟩,⟨(R u65 Z854 65),(R Z2716 u124 124),(R (R Z4785 u78 78) u93 93),(R Z6226 u75 75)⟩,⟨Z1134,(R u57 Z2947 57),(R (R Z5108 u93 93) u112 112),(R (R Z6941 u71 71) u80 80)⟩,⟨(R Z1472 u13 13),Z3481,(R Z5415 u124 124),(R Z1472 u13 13)⟩⟩,⟨⟨(R u4 Z345 4),Z2193,(R Z4035 u78 78),(R (R Z5867 u124 124) u127 127)⟩,⟨Z970,(R u53 Z2758 53),(R (R (R Z4815 u78 78) u93 93) u103 103),Z6402⟩,⟨Z1212,(R u57 Z3010 57),(R Z5192 u127 127),(R Z7417 u80 80)⟩,⟨(R (R Z1551 u78 78) u93 93),Z3596,(R (R Z5498 u91 91) u127 127),(R (R Z1551 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z1813 u103 103) u107 107),Z3799,(R (R Z5576 u93 93) u127 127)⟩,⟨(R u4 Z551 4),Z2581,(R (R Z4520 u103 103) u107 107),(R (R Z6042 u71 71) u80 80)⟩,⟨Z1018,(R u117 Z2833 117),(R (R Z4883 u78 78) u112 112),Z6562⟩,⟨Z1320,(R (R Z3234 u47 47) u64 64),Z5305,(R Z7782 u95 95)⟩⟩,⟨⟨(R u4 Z158 4),(R u68 Z1863 68),Z3866,(R (R Z5750 u103 103) u124 124)⟩,⟨(R u46 Z671 46),Z2667,(R (R Z4767 u78 78) u127 127),Z6142⟩,⟨Z1108,(R u57 Z2914 57),(R (R Z4900 u78 78) u127 127),(R Z6739 u95 95)⟩,⟨Z1394,Z3375,(R Z5388 u107 107),Z1394⟩⟩,⟨⟨(R u1 Z188 1),(R u102 Z2068 102),Z3958,(R (R Z5850 u112 112) u124 124)⟩,⟨Z901,(R u53 Z2729 53),(R Z4795 u78 78),(R Z6310 u80 80)⟩,⟨Z1151,(R u57 Z2953 57),(R Z5176 u112 112),(R Z6995 u71 71)⟩,⟨Z1506,Z3547,(R (R Z5429 u91 91) u93 93),Z1506⟩⟩,⟨⟨(R u4 Z353 4),(R Z2264 u42 42),(R (R Z4048 u78 78) u127 127),(R Z5871 u127 127)⟩,⟨(R u4 Z980 4),(R u117 (R u102 Z2782 102) 117),(R (R Z4821 u78 78) u93 93),Z6422⟩,⟨(R u96 Z1223 96),(R u57 Z3014 57),(R (R Z5215 u91 91) u112 112),(R Z7429 u80 80)⟩,⟨Z1571,Z3641,(R (R Z5506 u91 91) u124 124),Z1571⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u4 Z1828 4),Z3827,(R (R Z5580 u93 93) u127 127)⟩,⟨(R u4 Z560 4),Z2607,(R Z4723 u124 124),(R Z6074 u71 71)⟩,⟨(R u53 Z1038 53),Z2878,(R (R Z4887 u78 78) u112 112),Z6646⟩,⟨Z1331,Z3317,(R Z5310 u124 124),Z1331⟩⟩,⟨⟨(R u68 Z163 68),(R (R u102 (R Z1971 u101 101) 102) u110 110),Z3875,(R (R Z5811 u107 107) u124 124)⟩,⟨(R (R Z781 u15 15) u32 32),Z2675,(R (R Z4777 u78 78) u112 112),(R Z6178 u75 75)⟩,⟨Z1119,(R u57 Z2929 57),Z5071,(R Z6783 u80 80)⟩,⟨(R Z1415 u32 32),Z3415,(R Z5401 u112 112),(R Z1415 u32 32)⟩⟩,⟨⟨(R u102 Z270 102),(R u57 Z2099 57),(R (R Z3995 u78 78) u93 93),(R Z5857 u124 124)⟩,⟨Z915,(R u117 Z2741 117),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z6342 u80 80)⟩,⟨(R Z1178 u71 71),(R u121 (R u106 Z2980 106) 121),(R Z5182 u127 127),(R Z7072 u80 80)⟩,⟨Z1510,Z3568,(R (R (R Z5474 u91 91) u107 107) u112 112),Z1510⟩⟩,⟨⟨(R u1 Z389 1),(R u46 Z2364 46),(R Z4212 u103 103),(R Z5962 u75 75)⟩,⟨(R u4 Z987 4),(R u117 (R u102 Z2787 102) 117),(R (R (R Z4825 u78 78) u93 93) u127 127),(R Z6458 u95 95)⟩,⟨(R u57 Z1248 57),(R Z3073 u64 64),(R (R Z5228 u93 93) u112 112),(R (R Z7454 u80 80) u95 95)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3727,(R (R Z5540 u93 93) u103 103),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨Z88,(R u4 Z1838 4),Z3833,(R (R (R Z5585 u93 93) u124 124) u127 127)⟩,⟨(R u68 Z586 68),Z2634,(R (R Z4753 u78 78) u91 91),(R Z6102 u75 75)⟩,⟨(R u117 Z1056 117),(R u128 Z2894 128),(R (R Z4891 u78 78) u124 124),(R Z6713 u71 71)⟩,⟨Z1339,Z3351,(R Z5325 u91 91),Z1339⟩⟩,⟨⟨(R u68 Z168 68),Z1984,Z3881,(R Z5841 u112 112)⟩,⟨Z833,Z2693,(R (R Z4781 u78 78) u124 124),(R (R Z6198 u75 75) u95 95)⟩,⟨Z1126,(R u121 Z2938 121),(R Z5087 u127 127),(R (R Z6933 u71 71) u80 80)⟩,⟨(R (R Z1444 u91 91) u124 124),Z3470,(R Z5411 u127 127),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z335 4),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z4026 u78 78),(R Z5862 u127 127)⟩,⟨Z956,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R Z4809 u78 78) u91 91),(R Z6366 u95 95)⟩,⟨Z1185,(R u57 Z3000 57),(R Z5187 u124 124),(R (R (R Z7193 u75 75) u80 80) u95 95)⟩,⟨(R u96 Z1537 96),Z3589,(R (R (R Z5491 u91 91) u112 112) u124 124),(R u96 Z1537 96)⟩⟩,⟨⟨(R Z462 u42 42),Z2472,Z4248,Z5982⟩,⟨(R u68 Z1002 68),(R u53 Z2808 53),(R (R Z4857 u78 78) u103 103),Z6494⟩,⟨Z1300,(R u57 (R u53 Z3116 53) 57),(R (R Z5261 u103 103) u112 112),Z7573⟩,⟨(R u65 Z1689 65),Z3775,(R (R Z5566 u93 93) u112 112),(R u65 Z1689 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u106 (R u102 Z1749 102) 106),Z3786,(R (R (R Z5571 u93 93) u112 112) u127 127)⟩,⟨(R Z514 u15 15),(R u121 (R u117 Z2544 117) 121),(R (R Z4367 u91 91) u127 127),Z6022⟩,⟨(R u68 Z1013 68),(R u53 Z2819 53),(R (R (R Z4873 u78 78) u107 107) u124 124),Z6526⟩,⟨Z1313,(R (R Z3209 u110 110) u125 125),(R (R Z5297 u112 112) u127 127),(R Z7735 u95 95)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u68 Z1859 68),Z3860,(R (R (R Z5737 u103 103) u112 112) u127 127)⟩,⟨(R u46 Z667 46),Z2662,(R Z4764 u78 78),Z6126⟩,⟨Z1088,Z2904,(R (R Z4897 u78 78) u127 127),Z6736⟩,⟨Z1363,Z3359,(R Z5338 u93 93),Z1363⟩⟩,⟨⟨(R u68 Z173 68),(R Z2053 u38 38),(R Z3930 u103 103),(R (R Z5847 u112 112) u124 124)⟩,⟨Z864,(R Z2718 u124 124),(R (R Z4792 u78 78) u112 112),(R Z6294 u80 80)⟩,⟨Z1135,(R u57 Z2948 57),(R Z5109 u93 93),(R Z6966 u71 71)⟩,⟨(R Z1473 u13 13),Z3531,(R Z5417 u127 127),(R Z1473 u13 13)⟩⟩,⟨⟨(R u4 Z346 4),Z2198,(R (R Z4040 u78 78) u124 124),(R Z5868 u127 127)⟩,⟨(R u4 Z973 4),(R u53 Z2760 53),(R (R (R Z4817 u78 78) u93 93) u107 107),Z6406⟩,⟨(R u96 Z1217 96),(R u57 Z3011 57),(R Z5201 u112 112),(R Z7418 u80 80)⟩,⟨Z1564,Z3608,(R (R Z5502 u91 91) u127 127),Z1564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z1814 u103 103),Z3803,(R Z5577 u93 93)⟩,⟨(R u4 Z554 4),Z2582,(R (R Z4672 u112 112) u127 127),(R Z6046 u71 71)⟩,⟨Z1023,(R u117 Z2836 117),(R (R Z4884 u78 78) u112 112),(R Z6594 u95 95)⟩,⟨Z1322,(R (R Z3235 u47 47) u64 64),(R Z5306 u127 127),Z1322⟩⟩,⟨⟨(R u68 Z160 68),(R u68 Z1864 68),Z3868,(R (R Z5752 u103 103) u127 127)⟩,⟨(R u46 Z672 46),Z2668,(R Z4768 u78 78),Z6146⟩,⟨Z1110,(R u57 Z2918 57),(R (R Z4901 u78 78) u124 124),(R (R Z6749 u75 75) u80 80)⟩,⟨Z1398,Z3382,(R Z5397 u112 112),Z1398⟩⟩,⟨⟨(R Z250 u38 38),(R u102 Z2072 102),(R Z3984 u78 78),(R (R (R Z5851 u112 112) u124 124) u127 127)⟩,⟨Z908,(R u53 Z2736 53),(R (R Z4796 u78 78) u124 124),(R Z6322 u80 80)⟩,⟨Z1155,(R u57 Z2955 57),(R (R Z5177 u112 112) u127 127),(R Z7022 u71 71)⟩,⟨Z1507,Z3550,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1507⟩⟩,⟨⟨(R u68 Z372 68),(R Z2266 u42 42),(R Z4136 u93 93),(R (R Z5872 u124 124) u127 127)⟩,⟨(R u4 Z982 4),(R u117 Z2783 117),(R (R Z4822 u78 78) u93 93),Z6426⟩,⟨Z1235,(R u57 Z3015 57),(R (R Z5219 u91 91) u124 124),(R (R Z7444 u80 80) u95 95)⟩,⟨(R (R Z1578 u15 15) u32 32),Z3691,(R (R (R Z5507 u91 91) u124 124) u127 127),(R (R Z1578 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u4 Z1834 4),Z3828,(R (R Z5581 u93 93) u124 124)⟩,⟨(R u4 Z563 4),Z2608,(R Z4724 u124 124),(R Z6078 u71 71)⟩,⟨(R u53 Z1041 53),(R Z2880 u64 64),(R (R (R Z4888 u78 78) u112 112) u127 127),Z6654⟩,⟨Z1336,Z3319,(R (R Z5311 u124 124) u127 127),Z1336⟩⟩,⟨⟨(R u68 Z164 68),(R (R u102 (R Z1972 u101 101) 102) u110 110),Z3876,(R (R Z5814 u107 107) u124 124)⟩,⟨(R (R Z782 u15 15) u32 32),Z2677,(R Z4778 u78 78),(R Z6182 u75 75)⟩,⟨Z1121,(R u121 Z2932 121),(R Z5072 u127 127),(R (R Z6784 u80 80) u95 95)⟩,⟨(R Z1419 u32 32),Z3417,(R (R Z5402 u112 112) u127 127),(R Z1419 u32 32)⟩⟩,⟨⟨(R (R Z275 u69 69) u78 78),(R u106 Z2176 106),(R (R Z3996 u78 78) u93 93),(R Z5859 u127 127)⟩,⟨Z917,(R u117 Z2742 117),(R (R (R Z4804 u78 78) u91 91) u107 107),Z6350⟩,⟨(R (R Z1179 u71 71) u95 95),(R u121 Z2981 121),Z5183,(R (R Z7073 u80 80) u95 95)⟩,⟨Z1518,Z3575,(R (R Z5479 u91 91) u107 107),Z1518⟩⟩,⟨⟨(R u1 Z402 1),(R u46 Z2465 46),(R Z4220 u107 107),(R Z5970 u80 80)⟩,⟨(R u4 Z989 4),(R u117 Z2788 117),(R (R (R Z4852 u78 78) u103 103) u112 112),Z6466⟩,⟨(R u121 Z1270 121),(R Z3074 u64 64),(R (R Z5232 u93 93) u124 124),(R (R Z7455 u80 80) u95 95)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z3729,(R (R (R Z5552 u93 93) u107 107) u112 112),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u68 Z1848 68),Z3837,(R (R Z5586 u93 93) u127 127)⟩,⟨(R u68 Z587 68),Z2635,(R (R Z4754 u78 78) u93 93),(R Z6110 u80 80)⟩,⟨(R u117 Z1062 117),(R u128 Z2899 128),(R Z4892 u78 78),(R (R Z6716 u71 71) u80 80)⟩,⟨Z1346,Z3352,(R (R Z5326 u91 91) u127 127),Z1346⟩⟩,⟨⟨(R u68 Z169 68),Z2030,Z3882,(R (R Z5842 u112 112) u127 127)⟩,⟨(R u65 Z840 65),(R Z2713 u124 124),(R Z4782 u78 78),(R Z6206 u75 75)⟩,⟨Z1127,(R u121 Z2943 121),(R (R Z5095 u91 91) u112 112),(R (R Z6934 u71 71) u80 80)⟩,⟨Z1469,Z3471,(R Z5412 u124 124),Z1469⟩⟩,⟨⟨(R u4 Z339 4),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z4028 u78 78),Z5864⟩,⟨(R Z964 u91 91),(R u53 Z2754 53),(R (R (R Z4810 u78 78) u91 91) u124 124),Z6374⟩,⟨Z1186,(R u57 Z3001 57),Z5188,(R (R Z7248 u75 75) u95 95)⟩,⟨(R u96 Z1539 96),Z3591,(R (R Z5492 u91 91) u112 112),(R u96 Z1539 96)⟩⟩,⟨⟨(R Z464 u42 42),(R u57 (R u53 Z2512 53) 57),(R Z4252 u127 127),Z5986⟩,⟨(R u68 Z1004 68),(R u53 Z2809 53),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z6498 u95 95)⟩,⟨Z1302,(R u57 (R u53 Z3123 53) 57),(R Z5266 u103 103),Z7618⟩,⟨(R (R Z1706 u101 101) u105 105),Z3776,(R (R Z5567 u93 93) u112 112),(R (R Z1706 u101 101) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u106 (R u102 Z1755 102) 106),Z3787,(R Z5572 u93 93)⟩,⟨(R Z515 u15 15),(R u121 (R u117 Z2550 117) 121),(R (R Z4396 u93 93) u112 112),(R Z6030 u71 71)⟩,⟨(R u68 Z1015 68),(R u53 Z2820 53),(R (R Z4874 u78 78) u107 107),(R Z6534 u95 95)⟩,⟨Z1317,(R (R Z3232 u47 47) u64 64),Z5301,(R Z7736 u95 95)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u68 Z1860 68),Z3861,(R Z5743 u103 103)⟩,⟨(R u46 Z668 46),Z2665,(R (R Z4765 u78 78) u124 124),Z6130⟩,⟨Z1098,(R u128 Z2905 128),(R (R Z4898 u78 78) u124 124),Z6737⟩,⟨Z1365,Z3372,(R (R Z5339 u93 93) u127 127),Z1365⟩⟩,⟨⟨(R u68 Z174 68),Z2055,Z3950,(R Z5848 u112 112)⟩,⟨Z882,(R u53 Z2721 53),(R Z4793 u78 78),(R Z6302 u80 80)⟩,⟨Z1137,(R u57 Z2950 57),(R (R Z5114 u93 93) u127 127),(R Z6977 u71 71)⟩,⟨Z1500,Z3540,(R (R (R Z5424 u91 91) u93 93) u112 112),Z1500⟩⟩,⟨⟨(R u4 Z351 4),Z2242,(R (R Z4045 u78 78) u127 127),(R Z5869 u124 124)⟩,⟨(R u4 Z976 4),(R u53 Z2762 53),(R (R (R Z4819 u78 78) u93 93) u112 112),Z6410⟩,⟨(R u96 Z1219 96),(R u57 Z3012 57),Z5206,(R (R Z7425 u80 80) u95 95)⟩,⟨Z1566,Z3613,(R Z5504 u91 91),Z1566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u4 Z1825 4),Z3823,(R (R Z5578 u93 93) u124 124)⟩,⟨(R u4 Z555 4),Z2585,Z4676,(R Z6054 u71 71)⟩,⟨(R u53 Z1027 53),(R u117 Z2845 117),(R (R Z4885 u78 78) u112 112),Z6630⟩,⟨Z1326,(R u128 (R u96 Z3305 96) 128),Z5308,Z1326⟩⟩,⟨⟨(R u68 Z161 68),(R u102 Z1963 102),Z3873,(R (R (R Z5801 u107 107) u112 112) u127 127)⟩,⟨(R (R Z779 u15 15) u32 32),Z2670,(R (R Z4769 u78 78) u91 91),Z6162⟩,⟨Z1114,(R u57 Z2922 57),(R (R (R Z4902 u78 78) u124 124) u127 127),(R Z6781 u80 80)⟩,⟨Z1403,Z3384,(R Z5398 u112 112),Z1403⟩⟩,⟨⟨(R Z251 u38 38),(R (R Z2081 u103 103) u112 112),(R (R Z3992 u78 78) u91 91),(R (R Z5852 u112 112) u127 127)⟩,⟨Z913,(R u117 Z2737 117),(R (R Z4798 u78 78) u127 127),(R Z6326 u80 80)⟩,⟨(R (R Z1176 u71 71) u95 95),(R u121 (R u106 Z2978 106) 121),(R Z5180 u124 124),(R Z7070 u80 80)⟩,⟨Z1508,Z3563,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1508⟩⟩,⟨⟨(R u68 Z373 68),(R Z2268 u42 42),Z4181,(R Z5954 u71 71)⟩,⟨(R u4 Z984 4),(R u117 (R u102 Z2785 102) 117),(R (R (R Z4823 u78 78) u93 93) u124 124),Z6430⟩,⟨(R u57 Z1239 57),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R Z5220 u91 91),(R Z7447 u80 80)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3692,(R (R Z5508 u91 91) u127 127),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u4 Z1836 4),Z3829,(R Z5582 u93 93)⟩,⟨(R u4 Z564 4),Z2611,(R Z4751 u78 78),(R Z6082 u71 71)⟩,⟨(R u53 Z1043 53),(R Z2881 u64 64),(R Z4889 u78 78),Z6666⟩,⟨Z1337,Z3331,(R Z5312 u127 127),Z1337⟩⟩,⟨⟨(R u68 Z166 68),(R (R u102 (R Z1974 u101 101) 102) u110 110),Z3877,(R (R Z5816 u107 107) u127 127)⟩,⟨(R (R Z783 u15 15) u32 32),Z2681,(R Z4779 u78 78),(R Z6190 u75 75)⟩,⟨Z1123,(R u121 Z2934 121),(R Z5081 u112 112),(R Z6851 u95 95)⟩,⟨(R u96 Z1431 96),Z3424,Z5408,(R u96 Z1431 96)⟩⟩,⟨⟨(R Z302 u15 15),(R u106 Z2177 106),(R (R Z4008 u78 78) u103 103),(R Z5860 u124 124)⟩,⟨Z935,(R u117 Z2745 117),(R (R (R Z4806 u78 78) u91 91) u112 112),Z6358⟩,⟨(R (R Z1180 u71 71) u95 95),(R u121 (R u106 Z2982 106) 121),Z5185,(R Z7076 u80 80)⟩,⟨Z1519,Z3583,(R (R Z5488 u91 91) u112 112),Z1519⟩⟩,⟨⟨Z440,(R u46 Z2467 46),Z4232,Z5974⟩,⟨(R u4 Z990 4),(R u117 (R u102 Z2789 102) 117),(R (R Z4855 u78 78) u103 103),Z6474⟩,⟨Z1288,(R Z3075 u64 64),(R Z5233 u93 93),(R (R Z7456 u80 80) u95 95)⟩,⟨(R u1 Z1668 1),Z3732,(R (R Z5554 u93 93) u107 107),(R u1 Z1668 1)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u68 Z1853 68),Z3854,(R (R (R Z5718 u103 103) u107 107) u112 112)⟩,⟨(R u68 Z592 68),Z2637,(R (R Z4761 u78 78) u112 112),Z6114⟩,⟨(R (R Z1070 u69 69) u93 93),(R u128 Z2900 128),(R (R Z4893 u78 78) u127 127),(R Z6719 u71 71)⟩,⟨Z1347,Z3353,(R (R Z5333 u93 93) u112 112),Z1347⟩⟩,⟨⟨(R u68 Z170 68),Z2038,Z3883,(R (R Z5844 u112 112) u124 124)⟩,⟨(R u65 Z843 65),(R Z2714 u124 124),(R (R Z4783 u78 78) u127 127),(R Z6210 u75 75)⟩,⟨Z1128,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z5096 u91 91),(R (R (R Z6937 u71 71) u80 80) u95 95)⟩,⟨(R Z1470 u13 13),Z3472,Z5413,(R Z1470 u13 13)⟩⟩,⟨⟨(R u4 Z340 4),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R Z4032 u78 78),(R Z5865 u127 127)⟩,⟨(R Z967 u91 91),(R u53 Z2755 53),(R (R Z4811 u78 78) u91 91),Z6378⟩,⟨(R Z1207 u32 32),(R u57 Z3002 57),(R Z5189 u127 127),(R (R Z7402 u80 80) u95 95)⟩,⟨(R u96 Z1541 96),Z3593,(R (R (R Z5493 u91 91) u112 112) u127 127),(R u96 Z1541 96)⟩⟩,⟨⟨(R Z466 u42 42),(R u57 (R u53 Z2518 53) 57),(R Z4272 u103 103),Z5990⟩,⟨(R u68 Z1006 68),(R u53 Z2810 53),(R (R (R Z4869 u78 78) u107 107) u112 112),Z6506⟩,⟨Z1305,Z3158,(R Z5292 u112 112),(R Z7655 u95 95)⟩,⟨Z1712,Z3778,(R (R Z5568 u93 93) u112 112),Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z1782,Z3789,(R Z5575 u93 93)⟩,⟨(R u4 Z548 4),(R u121 (R u117 Z2551 117) 121),(R Z4416 u93 93),(R (R Z6034 u71 71) u75 75)⟩,⟨(R u68 Z1016 68),(R u53 Z2821 53),(R (R (R Z4875 u78 78) u107 107) u127 127),Z6546⟩,⟨Z1319,(R Z3233 u64 64),(R Z5302 u127 127),Z7754⟩⟩,⟨⟨(R u4 Z152 4),(R u68 Z1862 68),Z3862,(R (R Z5747 u103 103) u124 124)⟩,⟨(R u46 Z670 46),Z2666,(R Z4766 u78 78),Z6138⟩,⟨Z1101,Z2908,(R Z4899 u78 78),Z6738⟩,⟨Z1367,Z3373,(R Z5371 u103 103),Z1367⟩⟩,⟨⟨(R u1 Z176 1),(R Z2056 u38 38),Z3954,(R (R Z5849 u112 112) u127 127)⟩,⟨Z895,(R u53 Z2725 53),(R Z4794 u78 78),(R Z6306 u80 80)⟩,⟨Z1146,(R u57 Z2951 57),(R (R Z5175 u112 112) u124 124),(R (R Z6992 u71 71) u95 95)⟩,⟨Z1505,Z3545,(R (R (R Z5428 u91 91) u93 93) u124 124),Z1505⟩⟩,⟨⟨(R u4 Z352 4),Z2248,(R (R Z4047 u78 78) u127 127),(R (R Z5870 u124 124) u127 127)⟩,⟨(R u4 Z978 4),(R u117 Z2780 117),(R (R Z4820 u78 78) u93 93),(R Z6414 u95 95)⟩,⟨(R u96 Z1222 96),(R u57 Z3013 57),(R Z5207 u127 127),(R Z7428 u80 80)⟩,⟨Z1568,Z3620,(R (R Z5505 u91 91) u127 127),Z1568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u4 Z1827 4),Z3826,(R Z5579 u93 93)⟩,⟨(R u4 Z557 4),Z2602,(R Z4721 u124 124),(R (R Z6066 u71 71) u95 95)⟩,⟨(R u53 Z1032 53),Z2859,(R (R (R Z4886 u78 78) u112 112) u124 124),Z6634⟩,⟨Z1328,(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128),(R Z5309 u127 127),Z1328⟩⟩,⟨⟨(R u68 Z162 68),(R u102 Z1969 102),Z3874,(R Z5807 u107 107)⟩,⟨(R Z780 u15 15),Z2671,(R (R Z4770 u78 78) u93 93),(R (R Z6174 u75 75) u80 80)⟩,⟨Z1116,(R u57 Z2928 57),(R (R Z4903 u78 78) u127 127),(R Z6782 u80 80)⟩,⟨Z1404,Z3413,(R (R Z5400 u112 112) u124 124),Z1404⟩⟩,⟨⟨(R Z254 u38 38),(R u57 Z2097 57),(R (R Z3993 u78 78) u93 93),(R Z5856 u127 127)⟩,⟨Z914,(R u117 Z2738 117),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z6330 u80 80)⟩,⟨(R Z1177 u95 95),(R u121 Z2979 121),Z5181,(R Z7071 u80 80)⟩,⟨Z1509,Z3566,(R (R Z5462 u91 91) u103 103),Z1509⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z2293 u107 107) u112 112) u124 124),Z4184,Z5958⟩,⟨(R u4 Z986 4),(R u117 Z2786 117),(R (R Z4824 u78 78) u93 93),Z6442⟩,⟨(R u57 Z1242 57),Z3072,(R (R Z5221 u91 91) u127 127),(R Z7448 u80 80)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3696,(R (R (R Z5535 u93 93) u103 103) u112 112),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u4 Z1837 4),Z3830,(R (R Z5584 u93 93) u124 124)⟩,⟨(R u4 Z566 4),Z2623,(R Z4752 u78 78),(R Z6094 u71 71)⟩,⟨(R u117 Z1053 117),(R u128 Z2893 128),(R Z4890 u78 78),Z6682⟩,⟨Z1338,Z3341,(R (R Z5320 u91 91) u112 112),Z1338⟩⟩,⟨⟨(R u68 Z167 68),(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3880,(R (R Z5840 u112 112) u124 124)⟩,⟨(R Z784 u32 32),Z2692,(R Z4780 u78 78),(R Z6194 u75 75)⟩,⟨Z1124,(R u121 Z2936 121),Z5086,(R (R Z6886 u71 71) u80 80)⟩,⟨(R u96 Z1432 96),Z3425,Z5410,(R u96 Z1432 96)⟩⟩,⟨⟨(R Z303 u15 15),(R u106 Z2182 106),(R (R Z4016 u78 78) u107 107),(R (R Z5861 u124 124) u127 127)⟩,⟨Z944,(R u117 Z2748 117),(R (R Z4807 u78 78) u91 91),Z6362⟩,⟨Z1182,Z2999,(R Z5186 u127 127),(R Z7128 u95 95)⟩,⟨Z1520,Z3585,(R (R Z5490 u91 91) u112 112),Z1520⟩⟩,⟨⟨Z461,(R u46 Z2469 46),Z4246,Z5978⟩,⟨(R u68 Z999 68),(R u53 Z2807 53),(R (R (R Z4856 u78 78) u103 103) u124 124),Z6486⟩,⟨Z1299,(R u57 (R u53 Z3110 53) 57),(R (R Z5234 u93 93) u127 127),(R Z7534 u95 95)⟩,⟨(R u1 Z1672 1),Z3756,(R (R Z5557 u93 93) u107 107),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u68 Z1854 68),Z3858,(R (R (R Z5735 u103 103) u112 112) u124 124)⟩,⟨Z663,Z2639,(R Z4762 u78 78),Z6118⟩,⟨Z1076,(R u128 Z2902 128),(R Z4894 u78 78),(R Z6731 u75 75)⟩,⟨Z1349,Z3355,(R Z5335 u93 93),Z1349⟩⟩,⟨⟨(R u68 Z171 68),Z2047,Z3884,(R Z5845 u112 112)⟩,⟨(R u65 Z849 65),Z2715,(R (R Z4784 u78 78) u91 91),(R Z6214 u75 75)⟩,⟨Z1129,Z2946,(R (R Z5101 u91 91) u127 127),(R (R Z6940 u71 71) u80 80)⟩,⟨(R Z1471 u13 13),Z3475,(R Z5414 u127 127),(R Z1471 u13 13)⟩⟩,⟨⟨(R u4 Z341 4),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z4033 u78 78),(R Z5866 u124 124)⟩,⟨(R Z969 u91 91),(R u53 Z2757 53),(R (R (R Z4812 u78 78) u91 91) u127 127),Z6394⟩,⟨(R u96 Z1210 96),(R u57 Z3003 57),(R Z5190 u124 124),(R Z7411 u80 80)⟩,⟨Z1544,Z3594,(R Z5497 u91 91),Z1544⟩⟩,⟨⟨(R u106 Z482 106),(R u57 (R u53 Z2525 53) 57),Z4296,Z6002⟩,⟨(R u68 Z1008 68),(R u53 Z2817 53),(R (R Z4871 u78 78) u107 107),Z6510⟩,⟨Z1310,(R u46 Z3178 46),(R (R Z5295 u112 112) u124 124),Z7673⟩,⟨(R (R Z1734 u38 38) u42 42),Z3780,(R (R (R Z5569 u93 93) u112 112) u124 124),(R (R Z1734 u38 38) u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12965 ok12965)

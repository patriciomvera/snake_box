import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s32193 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 136347495694364) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 1022435872735952918) (lf 13758980291) (lf 13758980291)) (node (lf 2089199) (lf 8191201142220318539824) (lf 2089199) (lf 2089199))) (node (node (lf 1384593) (lf 1035914784774340638) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 918828888426643500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 1022425980218163268) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872496543863466164280) (lf 1153042463637340222) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1543675923) (lf 1035940073407561804) (lf 1543675923) (lf 1543675923)) (node (lf 135252279607446) (lf 112156629106752) (lf 135252279607446) (lf 135252279607446)) (node (lf 69825498701911) (lf 7969840193544191967244) (lf 69825498701911) (lf 69825498701911)) (lf 3178765)) (node (node (lf 6375858207) (lf 1116979577059786780) (lf 6375858207) (lf 6375858207)) (node (lf 35738222010417) (lf 1144050653250650208) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273498697) (lf 8117243013746342936596) (lf 57731273498697) (lf 57731273498697)) (lf 3293509))) (node (node (node (lf 1204359) (lf 126452897726469) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 783713200876404766) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 140752723410980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248919761) (lf 8560280138883256778800) (lf 17248919761) (lf 17248919761))) (node (node (lf 1663115) (lf 837765197128482862) (lf 1663115) (lf 1663115)) (node (lf 131404458762415) (lf 9371783754641110941742) (lf 131404458762415) (lf 131404458762415)) (node (lf 14497120404) (lf 1044959922079203408) (lf 14497120404) (lf 14497120404)) (node (lf 1153058410315055288) (lf 8560280160873489334360) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777027746147745798) (lf 1144027563976278094) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751533025091626) (lf 139646433230912) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 17114587295) (lf 8560280119092047478796) (lf 17114587295) (lf 17114587295)) (lf 3211543)) (node (node (lf 6509813789) (lf 95661806960668) (lf 6509813789) (lf 6509813789)) (node (lf 13490495683) (lf 1022421578413490188) (lf 13490495683) (lf 13490495683)) (node (lf 136904835899561) (lf 1153035863748902932) (lf 136904835899561) (lf 136904835899561)) (lf 3260753))) (node (node (node (lf 1220741) (lf 113258757996572) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 9298077834343338311710) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1022425978875985968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 1153042463234687032) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 1144016568860000314) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215908654132681342992) (lf 1135002771931267118) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976533143) (lf 8190993956846249820172) (lf 122609976533143) (lf 122609976533143)) (lf 139104060407996)) (node (node (lf 466969) (lf 138547391594592) (lf 466969) (lf 466969)) (node (lf 68723839311901) (lf 9371981929517390020684) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876195) (lf 8117315068041846112270) (lf 1876195) (lf 1876195)) (lf 3162407)) (node (node (lf 2886000675) (lf 1035930175722176540) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 1022424877082640398) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 7674728322658879438870) (lf 1941675) (lf 1941675)) (lf 3473761))) (node (node (node (lf 204817) (lf 139647037456412) (lf 204817) (lf 204817)) (node (lf 95119232770189) (lf 9371981904228622581790) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 1022439173552586808) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 8117540273311982485564) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 126452897726528) (lf 3288473615) (lf 3288473615)) (node (lf 12617973908) (lf 927843784262795322) (lf 12617973908) (lf 12617973908)) (node (lf 1827037) (lf 6493992581253686394892) (lf 1827037) (lf 1827037)) (lf 141304359002361)) (node (node (lf 1532043) (lf 1144040758250029158) (lf 1532043) (lf 1532043)) (node (lf 69823216705567) (lf 1117010363385905238) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273252903) (lf 7674728318260832927758) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 15369281699) (lf 1026932871938015260) (lf 15369281699) (lf 15369281699)) (node (lf 7047094345) (lf 1022424877485293588) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 8117423166527531106340) (lf 2072813) (lf 2072813)) (lf 3391851)))) (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 1117018059967332380) (lf 3288670245) (lf 3288670245)) (node (lf 1695947) (lf 140752723296278) (lf 1695947) (lf 1695947)) (node (lf 16040911055) (lf 8117423173124600873008) (lf 16040911055) (lf 16040911055))) (node (node (lf 1646761) (lf 1134993976576671774) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 9150548925446248644652) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448521) (lf 1022439174357893188) (lf 14027448521) (lf 14027448521)) (node (lf 141303956300009) (lf 1153035867104346182) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1220755) (lf 1135019265209892940) (lf 1220755) (lf 1220755)) (node (lf 1405158271937216536) (lf 1144026463994478656) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 69825498701855) (lf 7231979437793722482700) (lf 69825498701855) (lf 69825498701855)) (lf 3293453)) (node (node (lf 12819095703) (lf 837764092583575580) (lf 12819095703) (lf 12819095703)) (node (lf 11806208975238779568176) (lf 9372081021903331885156) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500738633) (lf 7010555462912068419604) (lf 66527500738633) (lf 66527500738633)) (lf 3260743))) (node (node (node (lf 1335435) (lf 94560953008133) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 837756398552432670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114897932) (lf 1022421580158320678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248886961) (lf 7674692312553558081592) (lf 17248886961) (lf 17248886961))) (node (node (lf 81000833945388945089052676) (lf 1026916381478387758) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 1144009971319963694) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775720983) (lf 1044959922616074328) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 1153043565162250332) (lf 1007675) (lf 1007675))) (node (node (lf 10671546515) (lf 1026938371845161046) (lf 10671546515) (lf 10671546515)) (node (lf 12685107371) (lf 1144050653250650176) (lf 12685107371) (lf 12685107371)) (node (lf 1144036915261587614) (lf 8117234003248553295886) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326231)) (node (node (lf 6509797401) (lf 95663954444316) (lf 6509797401) (lf 6509797401)) (node (lf 15369576645) (lf 1022435872064864268) (lf 15369576645) (lf 15369576645)) (node (lf 909421) (lf 1153042460818767892) (lf 909421) (lf 909421)) (lf 3178841))) (node (node (node (lf 122887) (lf 9060483100) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 9150512888952648220702) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 1022439173015715888) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 7969849227131725791292) (lf 811059) (lf 811059))) (node (node (lf 96217938927759) (lf 113254932676613) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702697) (lf 9372062977818008420398) (lf 11879702697) (lf 11879702697)) (node (lf 1108004270018969750) (lf 6493920523659648335884) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14093884496544902529086)) (node (node (lf 12416393367) (lf 139647037456480) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021037) (lf 963883576398102606) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 8117360104038119899150) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 11476983971) (lf 112155286831132) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1022435872199081998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 8191291199919214952470) (lf 1859787) (lf 1859787)) (lf 3391845))) (node (node (node (lf 598041) (lf 86870478815262) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 837764092986343468) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439662223) (lf 1022425979681292348) (lf 122609439662223) (lf 122609439662223)) (node (lf 16712130791) (lf 8560280145480326545468) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 138547391594560) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 9371909862027747311674) (lf 12819308695) (lf 12819308695)) (node (lf 1810525) (lf 7010555458514021908492) (lf 1810525) (lf 1810525)) (lf 141304291885304)) (node (node (lf 6241361941) (lf 1144052852743716988) (lf 6241361941) (lf 6241361941)) (node (lf 17114325179) (lf 9371972927815693402198) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 8117459183229922230286) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955)) (node (node (lf 1368103) (lf 963883575726948380) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1022438071625023508) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 1153018272770555942) (lf 15906676941) (lf 15906676941)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 1135033558256893980) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1022420480512458788) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 1153029268558086192) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 837764097751072812) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1135001672419639340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 941365585509941392) (lf 1022435875957178438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775456441) (lf 8191327260602071187536) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243006692703223812) (lf 963883579015348302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515689) (lf 117654187327552) (lf 1515689) (lf 1515689)) (node (lf 69825364353055) (lf 1153029266142167052) (lf 69825364353055) (lf 69825364353055)) (lf 3260687)) (node (node (lf 14966841503) (lf 963864884028997660) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1022395190134030348) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757233557544) (lf 8117396136133673811988) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490125))) (node (node (node (lf 1597603) (lf 102263641554972) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 963857187447767070) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1022435873809694758) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362330144944) (lf 8117423177522647384120) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 774698310208405636) (lf 102258876825605) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 927837187193028654) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 140752723869788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675216444)) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 9150548943038434689100) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338129) (lf 7305586271203111387150) (lf 6510338129) (lf 6510338129)) (lf 3244321)) (node (node (lf 6510092313) (lf 1135002771930857500) (lf 6510092313) (lf 6510092313)) (node (lf 56630687899719) (lf 140752723214348) (lf 56630687899719) (lf 56630687899719)) (node (lf 909411) (lf 1153018271696814102) (lf 909411) (lf 909411)) (lf 3293529))) (node (node (node (lf 1171591) (lf 126452897726492) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 9371909846634584522782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 140749300523056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2015458) (lf 8117450201319434911804) (lf 2015458) (lf 2015458))) (node (node (lf 6420178585566483398790) (lf 6442975237) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 963872580610555962) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691792317210438467608) (lf 7674512144379207122956) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304358953183)) (node (node (lf 14564139161) (lf 1144039658134208517) (lf 14564139161) (lf 14564139161)) (node (lf 35738356244527) (lf 1035941170838765646) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678058756990325784612) (lf 1153022669206519822) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178801)) (node (node (lf 55528357437477) (lf 125351036977180) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 140752723230734) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1153043560464629782) (lf 1941613) (lf 1941613)) (lf 3408231))) (node (node (node (lf 1253511) (lf 927828393717252126) (lf 1253511) (lf 1253511)) (node (lf 130304812884133) (lf 918828887084367916) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 1022439173821022268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783959) (lf 1153049060572987452) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956877) (lf 139646432968711) (lf 9731956877) (lf 9731956877)) (node (lf 16577405079) (lf 1135009369001033786) (lf 16577405079) (lf 16577405079)) (node (lf 68725718491165) (lf 8117360102938608271372) (lf 68725718491165) (lf 68725718491165)) (lf 3547567)) (node (node (lf 33537050976269) (lf 837756396002066460) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325151) (lf 9372081014206750490710) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 8191291195521168441358) (lf 128108608413863) (lf 128108608413863)) (lf 3350935)) (node (node (lf 10847144907794660253702) (lf 117654187327516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012101) (lf 1022407285433204758) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 8117423167627042734118) (lf 15906480301) (lf 15906480301)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1144052852273938460) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1022431475628900388) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248936113) (lf 1153035865627951152) (lf 17248936113) (lf 17248936113))) (node (node (lf 1171595) (lf 94567060471852) (lf 1171595) (lf 1171595)) (node (lf 105015240155303) (lf 9372062976718496792620) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832672917) (lf 140752723689542) (lf 14832672917) (lf 14832672917)) (node (lf 141303956054201) (lf 8560280156475442823248) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1253525) (lf 1035941173053407310) (lf 1253525) (lf 1253525)) (node (lf 16711622809) (lf 125351037239360) (lf 16711622809) (lf 16711622809)) (node (lf 17114587351) (lf 1153035863212032012) (lf 17114587351) (lf 17114587351)) (lf 3227925)) (node (node (lf 122608365592719) (lf 1116987273641295900) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953832472922519257092) (lf 1022408384273760268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257833) (lf 8117423157731438084116) (lf 15638257833) (lf 15638257833)) (lf 3490127))) (node (node (node (lf 172037) (lf 9060220956) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 1116979577060065310) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 1022418282294476848) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153051262549885104) (lf 1153035866164822072) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1171471) (lf 102263641866298) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9371909855430677545006) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 5460875833932270125068) (lf 122610110881943) (lf 122610110881943)) (lf 141304224522429)) (node (node (lf 5972893719) (lf 126450683084805) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 1135019264605683788) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517712) (lf 1153003977508569102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173)) (node (node (lf 10625756967207314849808) (lf 927843783054671900) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 98531217821732469624815622) (lf 1022408384407977998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 1153024868766679062) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277151))) (node (node (node (lf 57349) (lf 138547391594524) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 1134993975838244894) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 1022425979412856888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 7969930291925018607676) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574514024582) (lf 125351036977157) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685090965) (lf 1135009369000771642) (lf 12685090965) (lf 12685090965)) (node (lf 16711885015) (lf 7674521151578461880332) (lf 16711885015) (lf 16711885015)) (lf 1153061708850118878)) (node (node (lf 12550660235) (lf 1135033558861054054) (lf 12550660235) (lf 12550660235)) (node (lf 69823350956079) (lf 9371972923417646891086) (lf 69823350956079) (lf 69823350956079)) (node (lf 1062977070778040484) (lf 8117423154432903200782) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309873)) (node (node (lf 10773348923201055662084) (lf 139646432968732) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 8117396144929766834212) (lf 8389501005) (lf 8389501005)) (lf 3228009))) (node (node (node (lf 1253509) (lf 86870479077406) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 1026915279751872556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 1022425979815510078) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023639) (lf 8117504245614475083838) (lf 2023639) (lf 2023639))) (node (node (lf 14026940557) (lf 112156629106695) (lf 14026940557) (lf 14026940557)) (node (lf 16577257623) (lf 9372062984415078187066) (lf 16577257623) (lf 16577257623)) (node (lf 16980353229) (lf 7231952416195958210572) (lf 16980353229) (lf 16980353229)) (lf 3227913)) (node (node (lf 4228112407) (lf 963857187447488540) (lf 4228112407) (lf 4228112407)) (node (lf 4362592317) (lf 1117019159478976608) (lf 4362592317) (lf 4362592317)) (node (lf 8781695141208057757862) (lf 8191345238716696985614) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178821)) (node (node (lf 15503515811) (lf 1135024762163740700) (lf 15503515811) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 1022421579084578838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735119) (lf 8117396151526836600880) (lf 8523735119) (lf 8523735119)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 138546787385372) (lf 3288670247) (lf 3288670247)) (node (lf 1679563) (lf 1022438071759241238) (lf 1679563) (lf 1679563)) (node (lf 1958095) (lf 1153024870511509552) (lf 1958095) (lf 1958095))) (node (node (lf 1646737) (lf 1116979577932939294) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1022431477776384068) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872496543863466033208) (lf 1153043563148984382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3422740499) (lf 1035940073541779532) (lf 3422740499) (lf 3422740499)) (node (lf 135252682260630) (lf 1035940071326974016) (lf 135252682260630) (lf 135252682260630)) (node (lf 53332690001951) (lf 8117414146134136815628) (lf 53332690001951) (lf 53332690001951)) (lf 3195149)) (node (node (lf 34636696838159) (lf 1134993975837704220) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575929) (lf 1144052852273938528) (lf 4362575929) (lf 4362575929)) (node (lf 57731273498665) (lf 8191029990041315360788) (lf 57731273498665) (lf 57731273498665)) (lf 3342661))) (node (node (node (lf 1335431) (lf 139646903238663) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 783713203023888414) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 1022413883576811558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248919729) (lf 1153042462697816112) (lf 17248919729) (lf 17248919729))) (node (node (lf 1155085) (lf 95666437619758) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 918829986595995694) (lf 131403519221903) (lf 131403519221903)) (node (lf 14765555860) (lf 140752723771472) (lf 14765555860) (lf 14765555860)) (node (lf 1121531562716496056) (lf 1153042465382170712) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777031044749778950) (lf 1144027564110495822) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11585104750433446281258) (lf 1144039658134208576) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122609976598687) (lf 1153042460281896972) (lf 122609976598687) (lf 122609976598687)) (lf 3227927)) (node (node (lf 6509813785) (lf 918829986595848220) (lf 6509813785) (lf 6509813785)) (node (lf 13758931139) (lf 1022424876948422668) (lf 13758931139) (lf 13758931139)) (node (lf 16712016073) (lf 1153040261795479572) (lf 16712016073) (lf 16712016073)) (lf 3293521))) (node (node (node (lf 1351813) (lf 117656804573212) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 7896134291938117009438) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1022431476434206768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1153043562746331192) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590043142) (lf 112155286831109) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11215908654132681310224) (lf 1144009971320225838) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568621101254) (lf 1152999579327774732) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2089087)) (node (node (lf 729113) (lf 138547525812320) (lf 729113) (lf 729113)) (node (lf 68723570745373) (lf 9298276018015710412876) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892579) (lf 1153012773601722382) (lf 1892579) (lf 1892579)) (lf 3211559)) (node (node (lf 3422871587) (lf 1116994970222805020) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 1022425976594284558) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 8117459187627968741398) (lf 1958115) (lf 1958115)) (lf 3490145))) (node (node (node (lf 335889) (lf 86865713807365) (lf 335889) (lf 335889)) (node (lf 103915460059277) (lf 9372062969021915398174) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945487) (lf 1044959920468590648) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800663) (lf 8191327249606954909756) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 136347495432197) (lf 5435957263) (lf 5435957263)) (node (lf 12349374612) (lf 963872581281824826) (lf 12349374612) (lf 12349374612)) (node (lf 1810635) (lf 7231862344203410636812) (lf 1810635) (lf 1810635)) (lf 17249067261)) (node (node (lf 102265185779850) (lf 1135043454465704056) (lf 102265185779850) (lf 102265185779850)) (node (lf 69823216607263) (lf 1135024762163822678) (lf 69823216607263) (lf 69823216607263)) (node (lf 61029808136231) (lf 1153029266276384782) (lf 61029808136231) (lf 61029808136231)) (lf 3309881)) (node (node (lf 11611218085) (lf 1035940071326973980) (lf 11611218085) (lf 11611218085)) (node (lf 7047159881) (lf 1022425976996937748) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 1153042461892509732) (lf 1941709) (lf 1941709)) (lf 3457387)))) (node (node (node (node (lf 286727) (lf 3506557) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 1135032458745249820) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1022408385884373028) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 1153025970023153712) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767374980) (lf 1144001175697211422) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 1026915279752134700) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 1044959921273897028) (lf 14027448465) (lf 14027448465)) (node (lf 141303956299993) (lf 8191345269503022563398) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1237139) (lf 1135019265344110668) (lf 1237139) (lf 1237139)) (node (lf 1405189058262794264) (lf 963883575726948416) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364418639) (lf 7969849200743446724620) (lf 69825364418639) (lf 69825364418639)) (lf 3162383)) (node (node (lf 14966579351) (lf 94562295316508) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 9372063008604333998182) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 8117360107336654782484) (lf 66527500738601) (lf 66527500738601)) (lf 3342663))) (node (node (node (lf 1597579) (lf 94567060045852) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9297996769550045495326) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 1022424878693253158) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638077617) (lf 8117414170323392626744) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000834017446539126980612) (lf 1035923580733145134) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 918829987938271278) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106488855) (lf 140752723837016) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 1153049062720471132) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 1035945571099918422) (lf 14429642899) (lf 14429642899)) (node (lf 12819325099) (lf 1144052852273938496) (lf 12819325099) (lf 12819325099)) (node (lf 6510338141) (lf 8191020979543525720078) (lf 6510338141) (lf 6510338141)) (lf 3490077)) (node (node (lf 4362313745) (lf 1026916379263352860) (lf 4362313745) (lf 4362313745)) (node (lf 15369609413) (lf 1022438071088152588) (lf 15369609413) (lf 15369609413)) (node (lf 893027) (lf 1153043560330412052) (lf 893027) (lf 893027)) (lf 3211609))) (node (node (node (lf 188423) (lf 125353251864604) (lf 188423) (lf 188423)) (node (lf 33538393350157) (lf 9371873817837565493278) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 1044959919931719728) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 8117423179721670639676) (lf 679987) (lf 679987))) (node (node (lf 113810124972175) (lf 113258757996608) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 9372080992216517935150) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568553853078) (lf 6789068428839538032652) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093884496544902398014)) (node (node (lf 14563877015) (lf 1035953267547095140) (lf 14563877015) (lf 14563877015)) (node (lf 16980091053) (lf 9150548944137946316878) (lf 16980091053) (lf 16980091053)) (node (lf 57731139018789) (lf 1153018271159943182) (lf 57731139018789) (lf 57731139018789)) (lf 3326247)) (node (node (lf 1017906985415508131) (lf 113254932676636) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8486466157489772093574) (lf 1022438071222370318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 8191345243114743496726) (lf 1859755) (lf 1859755)) (lf 3424613))) (node (node (node (lf 598057) (lf 918821194328277022) (lf 598057) (lf 598057)) (node (lf 103915728511117) (lf 837764095133827116) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297862) (lf 1022431477239513148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130775) (lf 1153042463503122492) (lf 16712130775) (lf 16712130775))) (node (node (lf 401425) (lf 138547525812288) (lf 401425) (lf 401425)) (node (lf 16577454265) (lf 1026922976333529146) (lf 16577454265) (lf 16577454265)) (node (lf 68725987057741) (lf 7231916387398939181068) (lf 68725987057741) (lf 68725987057741)) (lf 3227907)) (node (node (lf 4093878285) (lf 1144052852877934716) (lf 4093878285) (lf 4093878285)) (node (lf 140200551866543) (lf 9150621006130030886998) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 1153030365788028942) (lf 131407277777063) (lf 131407277777063)) (lf 3473723)) (node (node (lf 10846892702916925472774) (lf 113256140750876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 1022439171136667668) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 1153022670817132582) (lf 15906676909) (lf 15906676909)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 1144040757645852700) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 1022421580024102948) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936169) (lf 1153030368069730352) (lf 17248936169) (lf 17248936169))) (node (node (lf 1155211) (lf 94562295316485) (lf 1155211) (lf 1155211)) (node (lf 97318524510375) (lf 1144008871808598060) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836805) (lf 1022438074980466758) (lf 14832836805) (lf 14832836805)) (node (lf 136905775325369) (lf 8560262142076933308496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1243008891927830532) (lf 113258623926350) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1515673) (lf 1117010363385823296) (lf 1515673) (lf 1515673)) (node (lf 12913153249393488019486) (lf 7969885229540465754124) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293455)) (node (node (lf 105014031999119) (lf 94564442800156) (lf 105014031999119) (lf 105014031999119)) (node (lf 1017924579749298371) (lf 1022398488668962828) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 15638257893) (lf 7969840197942238478356) (lf 15638257893) (lf 15638257893)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 4295196677) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 86867861569566) (lf 11745468587) (lf 11745468587)) (node (lf 130306960662733) (lf 1022438072832983078) (lf 130306960662733) (lf 130306960662733)) (node (lf 1071986469257216176) (lf 1153025970560024632) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 918813498284261508) (lf 102263507386426) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 963865984212058158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215052822) (lf 1044959923018727518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14020088513050138345532)) (node (node (lf 1677910037) (lf 125351037239301) (lf 1677910037) (lf 1677910037)) (node (lf 35738222026781) (lf 1026932871938179148) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321753) (lf 8117243010447808053262) (lf 6510321753) (lf 6510321753)) (lf 3277089)) (node (node (lf 6510092305) (lf 1144009971319816220) (lf 6510092305) (lf 6510092305)) (node (lf 56630687948871) (lf 1022398488803180558) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 8117396137233185439766) (lf 909355) (lf 909355)) (lf 3342681))) (node (node (node (lf 1237127) (lf 136348368306204) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1026907583170740254) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364581849158054887438) (lf 1022420481854636088) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389599349) (lf 1153029269363392572) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600770206283894702214) (lf 8926265408) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959840803) (lf 102261024358458) (lf 3959840803) (lf 3959840803)) (node (lf 12691900403601495359512) (lf 8191020978444014092300) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304358953151)) (node (node (lf 972878684850667668) (lf 1144039658604183652) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356244511) (lf 1117005965339394126) (lf 35738356244511) (lf 35738356244511)) (node (lf 107598678076771388835266596) (lf 8117414147233648443406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211569)) (node (node (lf 10773096719422698307588) (lf 126450682822684) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416071) (lf 1022399588717477908) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 8117360116132747804708) (lf 8389501029) (lf 8389501029)) (lf 3424615))) (node (node (node (lf 1384583) (lf 963857190602063902) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 927836086473326636) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1044959920737026108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2089207) (lf 7969885257028256448574) (lf 2089207) (lf 2089207))) (node (node (lf 11879456911) (lf 139647037456448) (lf 11879456911) (lf 11879456911)) (node (lf 12819161239) (lf 1144016568389992506) (lf 12819161239) (lf 12819161239)) (node (lf 12839492374438441746460) (lf 8560081960708442816524) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3383707)) (node (node (lf 10478164998020038557708) (lf 86865713807388) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200551768223) (lf 1035953265466703968) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805726941383) (lf 1153035863346249742) (lf 135805726941383) (lf 135805726941383)) (lf 3375425)) (node (node (lf 10847144907794593103878) (lf 1026938369496236060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335817) (lf 1022408384944848918) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 1153043561538371622) (lf 8523735143) (lf 8523735143)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 774706001621647390) (lf 15637749927) (lf 15637749927)) (node (lf 59929625468997) (lf 1022435873675477028) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040730801) (lf 8117540266714912718896) (lf 16040730801) (lf 16040730801))) (node (node (lf 11476787339) (lf 1026915281966759980) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 9372080991117006307372) (lf 97318524477583) (lf 97318524477583)) (node (lf 14765719748) (lf 1022435876628267088) (lf 14765719748) (lf 14765719748)) (node (lf 136904835801273) (lf 1153042464845299792) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 1117005966212005966) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 126450683084864) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 8117540246923703418892) (lf 14967038111) (lf 14967038111)) (lf 3277077)) (node (node (lf 999903581552427150) (lf 1135001672419213340) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 1022413881831981068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016101) (lf 1153025968144105492) (lf 16712016101) (lf 16712016101)) (lf 3178833))) (node (node (node (lf 303109) (lf 112155286536197) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 1134993975837982750) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1022420481317765168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 8560262128882793775160) (lf 974965) (lf 974965))) (node (node (lf 43433863667727) (lf 1026922978548154426) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 1026916379263762478) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415303) (lf 6493893502061884063756) (lf 135804250415303) (lf 135804250415303)) (lf 140754468831452)) (node (node (lf 204821) (lf 126452763508832) (lf 204821) (lf 204821)) (node (lf 68723570860061) (lf 1144026463994642508) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859683) (lf 1153011674090078222) (lf 1859683) (lf 1859683)) (lf 3227941)) (node (node (lf 10625756967207180632080) (lf 963872580610506780) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 98531217821735768226848774) (lf 1022413881966198798) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 8117423158830949711894) (lf 1958125) (lf 1958125)) (lf 3318163))) (node (node (node (lf 139271) (lf 138547525812252) (lf 139271) (lf 139271)) (node (lf 103915728511147) (lf 1144001175227203614) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 1022431476971077688) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523817079) (lf 8117504244514963456060) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 125353251864640) (lf 1187857) (lf 1187857)) (node (lf 12416491669) (lf 1144016568389730362) (lf 12416491669) (lf 12416491669)) (node (lf 16711885001) (lf 8117243009348296425484) (lf 16711885001) (lf 16711885001)) (lf 1153061708850118846)) (node (node (lf 1302667) (lf 1144040757645852677) (lf 1302667) (lf 1302667)) (node (lf 69823350956063) (lf 9372062995410194464846) (lf 69823350956063) (lf 69823350956063)) (node (lf 1044961022799544484) (lf 8191210130727875624974) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3178809)) (node (node (lf 11342749859) (lf 927853678659469340) (lf 11342749859) (lf 11342749859)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 8117414159328276348964) (lf 8389500973) (lf 8389500973)) (lf 3309929))) (node (node (node (lf 1384581) (lf 1026907585385365534) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 1116987273641459756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292552) (lf 1022435875420307518) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2039929) (lf 8117540274411494113342) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 112159246516300) (lf 14027202705) (lf 14027202705)) (node (lf 104465954029718) (lf 9372080998813587701818) (lf 104465954029718) (lf 104465954029718)) (node (lf 16980353229) (lf 7305739392490930634764) (lf 16980353229) (lf 16980353229)) (lf 3260681)) (node (node (lf 6375596055) (lf 86867861291036) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228145) (lf 1135033558256894048) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076870067985174806694) (lf 1153042460416114702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)) (node (node (lf 15503581351) (lf 1144031961552699420) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1022424877619511318) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1153022671488221232) (lf 8523735087) (lf 8523735087)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 139646433230876) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 1022439171270885398) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 7674701315354766327856) (lf 1958063) (lf 1958063))) (node (node (lf 1384601) (lf 1116979578067157022) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 9371864818334892130348) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632368042000) (lf 1022435875822960708) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13872496543862660726840) (lf 1153035866970128452) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5570224147) (lf 1117004866700378188) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 1117004865827602496) (lf 1515577) (lf 1515577)) (node (lf 69825498701903) (lf 8191201122429109239820) (lf 69825498701903) (lf 69825498701903)) (lf 3244301)) (node (node (lf 52228882882575) (lf 1144001175226662940) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575921) (lf 9371981942711529554020) (lf 4362575921) (lf 4362575921)) (node (lf 66527500755017) (lf 1153003977911222292) (lf 66527500755017) (lf 66527500755017)) (lf 3162439))) (node (node (node (lf 1597575) (lf 86870344319004) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 837756396404949022) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1022418281623388198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906513073) (lf 1153043562209460272) (lf 15906513073) (lf 15906513073))) (node (node (lf 42334217805837) (lf 918829990421299246) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 95663954591790) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1022438076188426328) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 1153043564893814872) (lf 1024123) (lf 1024123))) (node (node (lf 10671562903) (lf 117656670437462) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 1144040757645852736) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699579551) (lf 1153043559793541132) (lf 140202699579551) (lf 140202699579551)) (lf 3277079)) (node (node (lf 6510092319) (lf 927837185984806940) (lf 6510092319) (lf 6510092319)) (node (lf 15369543875) (lf 1022425976460066828) (lf 15369543875) (lf 15369543875)) (node (lf 16712016041) (lf 8191345242015231868948) (lf 16712016041) (lf 16712016041)) (lf 3342673))) (node (node (node (lf 1613957) (lf 8926265372) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 927828391100006430) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1022435874480783408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 7305766440476973973564) (lf 974899) (lf 974899))) (node (node (lf 87420906365067) (lf 112159112134720) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 9371972905825460846638) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 999917878962077846) (lf 5534689831825006821388) (lf 999917878962077846) (lf 999917878962077846)) (lf 69826975227999)) (node (node (lf 5973155865) (lf 139646903238752) (lf 5973155865) (lf 5973155865)) (node (lf 12685107373) (lf 9372062994310682837068) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779)) (lf 3227943)) (node (node (lf 11208532131) (lf 1135009369000722460) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 936826794463068174) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 8191246163922941165590) (lf 1958091) (lf 1958091)) (lf 3514795))) (node (node (node (lf 598033) (lf 86870344597534) (lf 598033) (lf 598033)) (node (lf 103915728511141) (lf 9372080983420424912926) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967695) (lf 140752723574840) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798679) (lf 1153040264479834172) (lf 7986798679) (lf 7986798679))) (node (node (lf 139277) (lf 136348368306240) (lf 139277) (lf 139277)) (node (lf 12617810068) (lf 9150548933142830039098) (lf 12617810068) (lf 12617810068)) (node (lf 1827019) (lf 1153011673955860492) (lf 1827019) (lf 1827019)) (lf 17249067257)) (node (node (lf 1946329101) (lf 1144050653720461432) (lf 1946329101) (lf 1946329101)) (node (lf 12819325103) (lf 1144031961552781398) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 7674737325460087685134) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035)) (node (node (lf 15369347237) (lf 1117004865827602460) (lf 15369347237) (lf 15369347237)) (node (lf 13490512069) (lf 1022431474555158548) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 7969786164642314584102) (lf 1941677) (lf 1941677)) (lf 3506539)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 1144039658134208540) (lf 7046766629) (lf 7046766629)) (node (lf 1663171) (lf 1022413883442593828) (lf 1663171) (lf 1663171)) (node (lf 17114718415) (lf 7674728336952530599984) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 1144001175831429150) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 1035922479141093420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432137) (lf 140752723673156) (lf 14027432137) (lf 14027432137)) (node (lf 141303956299961) (lf 1153043563685855302) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 1144026464464650316) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242289688) (lf 113256140750912) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 52232641437727) (lf 8117423153333391573004) (lf 52232641437727) (lf 52232641437727)) (lf 3211535)) (node (node (lf 12819095695) (lf 918828887084204060) (lf 12819095695) (lf 12819095695)) (node (lf 4765294659) (lf 9372081023002843512934) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 1153018271562596372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375437))) (node (node (node (lf 1335443) (lf 95666437472284) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 918821190502973470) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 1022425978204897318) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248690353) (lf 1153024871048380472) (lf 17248690353) (lf 17248690353))) (node (node (lf 81000834017453136398098436) (lf 1035923580867362862) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7010555477762724118670) (lf 9298077843139431333934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641372183) (lf 1022439175968505948) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675347548)) (node (node (lf 14429708439) (lf 1117010364392734806) (lf 14429708439) (lf 14429708439)) (node (lf 104466222637226) (lf 927853679867445324) (lf 104466222637226) (lf 104466222637226)) (node (lf 53332690018385) (lf 1153002877996924942) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)) (node (node (lf 6509797393) (lf 1035923578652311580) (lf 6509797393) (lf 6509797393)) (node (lf 8412634141899923931268) (lf 1022439170599796748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 6789194535126662774806) (lf 893003) (lf 893003)) (lf 3227993))) (node (node (node (lf 319495) (lf 125353386082332) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 963857188119035934) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 140749300326448) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 8191210156016643063868) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124955787) (lf 117653516058629) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686313) (lf 918836583665762362) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 7010429357724455305228) (lf 1777753) (lf 1777753)) (lf 14093884496544365527102)) (node (node (lf 12416393365) (lf 1035953267681312868) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198956) (lf 9298122896727891165262) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280644) (lf 7674674275065304383502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 1351717) (lf 117653516058652) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1022439170734014478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1663147) (lf 1153042460952985622) (lf 1663147) (lf 1663147)) (lf 3457381))) (node (node (node (lf 79791760605869320014184452) (lf 918821194462494750) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 9297996777246626889772) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 1022435875286089788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2040055) (lf 8560289152679581302844) (lf 2040055) (lf 2040055))) (node (node (lf 663569) (lf 139646432968709) (lf 663569) (lf 663569)) (node (lf 12416508055) (lf 1035930175722487866) (lf 12416508055) (lf 12416508055)) (node (lf 53332555702301) (lf 7674638245168773726220) (lf 53332555702301) (lf 53332555702301)) (lf 3416479)) (node (node (lf 6241361933) (lf 774706000279355420) (lf 6241361933) (lf 6241361933)) (node (lf 12819226783) (lf 9298276023513268551766) (lf 12819226783) (lf 12819226783)) (node (lf 135805324288199) (lf 7969930266636251168782) (lf 135805324288199) (lf 135805324288199)) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 1117005965339246620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 1044959918052671508) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 8117414160427787976742) (lf 16980484301) (lf 16980484301)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 1135043453861691420) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 1022424878559035428) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927409) (lf 7969930285327948841008) (lf 16040927409) (lf 16040927409))) (node (node (lf 11476770955) (lf 918828890909671468) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 9371972904725949218860) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832836757) (lf 1022439174492110918) (lf 14832836757) (lf 14832836757)) (node (lf 141303956185305) (lf 1153040265822011472) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268876947) (lf 113258758144078) (lf 10268876947) (lf 10268876947)) (node (lf 2039993) (lf 1135024762163740736) (lf 2039993) (lf 2039993)) (node (lf 105785658228184424395685918) (lf 8117459182130410602508) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178773)) (node (node (lf 122606218043535) (lf 1026915279751708700) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 1022399588180606988) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 8191201126827155750932) (lf 136904835916005) (lf 136904835916005)) (lf 3408207))) (node (node (node (lf 1089541) (lf 8926003228) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 1026907583170478110) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 1044959919260631078) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153052362329948336) (lf 7969930289725995352120) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 918828891447050372) (lf 918836587491065914) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 9150548926545760272430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 140752723886174) (lf 122610110881991) (lf 122610110881991)) (lf 114852565098911132447113276)) (node (node (lf 204823) (lf 125353251864672) (lf 204823) (lf 204823)) (node (lf 68723839311931) (lf 1035940071327137868) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 8191029986742780477454) (lf 6510321745) (lf 6510321745)) (lf 3326241)) (node (node (lf 10625612833327407104016) (lf 102258876825628) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 98530627489893313900199942) (lf 1022399588314824718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 7010609507207108591638) (lf 811051) (lf 811051)) (lf 3244381))) (node (node (node (lf 1368199) (lf 136347495137287) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1035914782559698974) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465358) (lf 1022421581366280248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131109) (lf 8117459208518689669180) (lf 8121131109) (lf 8121131109))) (node (node (lf 7600842263877932630150) (lf 6442975239) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 1035930175722225722) (lf 3959840787) (lf 3959840787)) (node (lf 12691900407449987383320) (lf 8559955859918876213260) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 141304358756543)) (node (node (lf 12550660243) (lf 1144039658134208519) (lf 12550660243) (lf 12550660243)) (node (lf 69823350956091) (lf 1135020364117311566) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474179749) (lf 8191201123528620867598) (lf 128108474179749) (lf 128108474179749)) (lf 3244337)) (node (node (lf 88255274378863047984037892) (lf 136347495432220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 8560081973902582349860) (lf 7315693645) (lf 7315693645)) (lf 3457383))) (node (node (node (lf 1646727) (lf 963857190736281630) (lf 1646727) (lf 1646727)) (node (lf 130304812884109) (lf 963864884029161516) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 140752723607612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 8117459209618201296958) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940559) (lf 927853682350473292) (lf 14026940559) (lf 14026940559)) (node (lf 16577454247) (lf 9371972912422530613306) (lf 16577454247) (lf 16577454247)) (node (lf 1810637) (lf 1153018271025725452) (lf 1810637) (lf 1810637)) (lf 3178761)) (node (node (lf 1302559) (lf 918821190502694940) (lf 1302559) (lf 1302559)) (node (lf 1144019321196232862) (lf 1117018059967332448) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394310) (lf 8117540248023215046670) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522881)) (node (node (lf 11745435815) (lf 1035945568885194780) (lf 11745435815) (lf 11745435815)) (node (lf 15638077641) (lf 1022413882503069718) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 7674674293757002055728) (lf 7449927759) (lf 7449927759)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 9060220933) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 774706003769131038) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1022438072698765348) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906709713) (lf 1153040263674527792) (lf 15906709713) (lf 15906709713))) (node (node (lf 13624270987) (lf 1035922481221517356) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 837765192497971246) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960776175764) (lf 1022438075651555408) (lf 120960776175764) (lf 120960776175764)) (node (lf 1153058410315186392) (lf 1153043564356943952) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10256524826167014998022) (lf 1117005966346223694) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124558541550665770) (lf 136347495694400) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587343) (lf 1153040261258608652) (lf 17114587343) (lf 17114587343)) (lf 3293461)) (node (node (lf 2080612377) (lf 1144008871808172060) (lf 2080612377) (lf 2080612377)) (node (lf 11953940559313576148996) (lf 1022418279878557708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 8117459186528457113620) (lf 15638241449) (lf 15638241449)) (lf 3211601))) (node (node (node (lf 565253) (lf 112155286536199) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 1144001175226941470) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 1022421580829409328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 1153040264211398712) (lf 958563) (lf 958563))) (node (node (lf 81604190059559036492267526) (lf 1026922978682372154) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91880723694654925561987088) (lf 1035923578652721198) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441649815) (lf 7674485122781442850828) (lf 119311441649815) (lf 119311441649815)) (lf 140754468831420)) (node (node (lf 3825410069) (lf 126452897726560) (lf 3825410069) (lf 3825410069)) (node (lf 35738221912093) (lf 9371972922318135263308) (lf 35738221912093) (lf 35738221912093)) (node (lf 827491) (lf 7674593210272011567118) (lf 827491) (lf 827491)) (lf 3260709)) (node (node (lf 1335331) (lf 102261024309276) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 1022418280012775438) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941731) (lf 8191210135125922136086) (lf 1941731) (lf 1941731)) (lf 3375457))) (node (node (node (lf 204807) (lf 139646903238684) (lf 204807) (lf 204807)) (node (lf 97318390292621) (lf 9371972897029367824414) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 1022435875017654328) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121147495) (lf 8191291220809935880252) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973581) (lf 126450682822661) (lf 1140973581) (lf 1140973581)) (node (lf 12684927125) (lf 918836585008037946) (lf 12684927125) (lf 12684927125)) (node (lf 16711884953) (lf 8191029985643268849676) (lf 16711884953) (lf 16711884953)) (lf 1153061708849987774)) (node (node (lf 1532063) (lf 1144040758115811430) (lf 1532063) (lf 1532063)) (node (lf 34638576082975) (lf 1026938369496318038) (lf 34638576082975) (lf 34638576082975)) (node (lf 1062975421309026468) (lf 8560145012202737745934) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211577)) (node (node (lf 11611185315) (lf 963882476215304220) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 1022420479438716948) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 1153024869706203172) (lf 7315497005) (lf 7315497005)) (lf 3342697))) (node (node (node (lf 1646725) (lf 1026907585519583262) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 1135001672419377196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 1044959920871243838) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 66527500640313) (lf 1153040264614051902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 936845489248256140) (lf 1026932874152804428) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135252682408102) (lf 927853678659469376) (lf 135252682408102) (lf 135252682408102)) (node (lf 1826911) (lf 7969822179145682452492) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 4228112399) (lf 1026907583170199580) (lf 4228112399) (lf 4228112399)) (node (lf 4362592313) (lf 1144040757645852768) (lf 4362592313) (lf 4362592313)) (node (lf 1908841) (lf 8560289127390813863950) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 8486285992611741450374) (lf 125351037239324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1022425977131155478) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 7969840213335401267248) (lf 7449731119) (lf 7449731119)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 1035953265466703900) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 1044959918186889238) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 7969849220534656024624) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646745) (lf 1134993976442454046) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 963864884700430380) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 1022438074846249028) (lf 14027448525) (lf 14027448525)) (node (lf 13872496542763149099064) (lf 1153042464039993412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10134659219) (lf 1117004866834595916) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 1135019264605519936) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332689936415) (lf 1153024868095590412) (lf 53332689936415) (lf 53332689936415)) (lf 3260685)) (node (node (lf 10671546511) (lf 783720896249823260) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 9372063007504822370404) (lf 4362543153) (lf 4362543153)) (node (lf 66527500754985) (lf 6789194534027151147028) (lf 66527500754985) (lf 66527500754985)) (lf 3227975))) (node (node (node (lf 1204363) (lf 86870478536732) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 7896044219945569435678) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1022420480646676518) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248886993) (lf 1153049059767681072) (lf 17248886993) (lf 17248886993))) (node (node (lf 80999653353768227677749252) (lf 963865986695086126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 1135002771931004974) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232775721031) (lf 1022439175700070488) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040507) (lf 8560289170271767347292) (lf 1040507) (lf 1040507))) (node (node (lf 14429659287) (lf 117656804655190) (lf 14429659287) (lf 14429659287)) (node (lf 12819341499) (lf 1135043453861691456) (lf 12819341499) (lf 12819341499)) (node (lf 140202699514015) (lf 5534689832924518449166) (lf 140202699514015) (lf 140202699514015)) (lf 3293463)) (node (node (lf 4362313753) (lf 963865983540641820) (lf 4362313753) (lf 4362313753)) (node (lf 13758963909) (lf 1022431474018287628) (lf 13758963909) (lf 13758963909)) (node (lf 9150634525732254580904) (lf 8560280123490093989908) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424599))) (node (node (node (lf 1105927) (lf 6442680327) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 8412643126002923978782) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1022438073504071728) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7674701321951836094524) (lf 811091) (lf 811091))) (node (node (lf 96216999387275) (lf 112159246352448) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 9371981913024715604014) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621101206) (lf 6051198665889813790732) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 14093884496544902529118)) (node (node (lf 10268893333) (lf 139646433230855) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 9372081008709192351820) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 7969786151448175050766) (lf 1859747) (lf 1859747)) (lf 3260711)) (node (node (lf 11476967587) (lf 1144016568389681180) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1022431474152505358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 8117504223624242528278) (lf 1958059) (lf 1958059)) (lf 3375461))) (node (node (node (lf 335897) (lf 86865713807367) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 783720899605282860) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 1022424880169648188) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114800375) (lf 8191345264005464424508) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 138546787123205) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 9298122885732774887482) (lf 12819308711) (lf 12819308711)) (node (lf 14899970250) (lf 6789194529629104635916) (lf 14899970250) (lf 14899970250)) (lf 17249050873)) (node (node (lf 4093878293) (lf 1144050653854679160) (lf 4093878293) (lf 4093878293)) (node (lf 12819325087) (lf 9150611998930776129622) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798886) (lf 7969885230639977381902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 1144026463994478620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 1022435872601735188) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 8117360117232259432486) (lf 16980484325) (lf 16980484325)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 1117019159478976540) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 1022418281489170468) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 8117450194722365145136) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 783720902088310828) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 1116987273641721900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432081) (lf 1022431477910601798) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456473) (lf 8117540284307098763344) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182728842672787832836) (lf 963883578881130574) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308769138242289688) (lf 1144027563506122816) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 69825364418591) (lf 1153025967607234572) (lf 69825364418591) (lf 69825364418591)) (lf 3244303)) (node (node (lf 14966579343) (lf 927836086473162780) (lf 14966579343) (lf 14966579343)) (node (lf 13356277955) (lf 9372081032898448162936) (lf 13356277955) (lf 13356277955)) (node (lf 13282196222757367775272) (lf 7010591491709087449108) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457357))) (node (node (node (lf 1597587) (lf 95666571690012) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 927828389891932190) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 1022431475763118118) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153052362330144976) (lf 7674701319752812838968) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 95117487743115) (lf 1116988374025961518) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 7896134300734210031662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 1044959922884509788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020088513050675347516)) (node (node (lf 7895918115861830975622) (lf 1144031962022789206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 963882476886474828) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 6051207674188580175886) (lf 6510338137) (lf 6510338137)) (lf 3211553)) (node (node (lf 6510092317) (lf 1116988373152940060) (lf 6510092317) (lf 6510092317)) (node (lf 1630279) (lf 1044959917515800588) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 7010555464011580047382) (lf 892971) (lf 892971)) (lf 3277145))) (node (node (node (lf 581639) (lf 126450682527749) (lf 581639) (lf 581639)) (node (lf 90671650296583557193433100) (lf 9150548917749667250206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232104501263) (lf 140752723509296) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 1153025970828460092) (lf 2023651) (lf 2023651))) (node (node (lf 113811198828687) (lf 117656804573248) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686289) (lf 927843783054721082) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 7305577262904345001996) (lf 66526963769431) (lf 66526963769431)) (lf 115457101795695841518534718)) (node (node (lf 14563877013) (lf 1117018059967332359) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 9371909873022863589454) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 8117396132835138928654) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457327)) (node (node (lf 55528357404707) (lf 6442975260) (lf 55528357404707) (lf 55528357404707)) (node (lf 1646665) (lf 1044959917650018318) (lf 1646665) (lf 1646665)) (node (lf 1071986468854513834) (lf 8560289131788860375062) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3359079))) (node (node (node (lf 1187975) (lf 927828393583034398) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 9371783753541599313964) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 1022438074309378108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783975) (lf 1153043563014766652) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 139646903238720) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 1116994970223116346) (lf 16577405095) (lf 16577405095)) (node (lf 68725987057693) (lf 7969786150348663422988) (lf 68725987057693) (lf 68725987057693)) (lf 3514795)) (node (node (lf 6241624093) (lf 783713199668314140) (lf 6241624093) (lf 6241624093)) (node (lf 17114325167) (lf 9372062999808240975958) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288167) (lf 8117504219226196017166) (lf 135805324288167) (lf 135805324288167)) (lf 3522875)) (node (node (lf 10847144904496058220550) (lf 1144027563506122780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 140752723279892) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 1153024869840420902) (lf 16980484269) (lf 16980484269)) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 1144050653250650140) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1022425978070679588) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936145) (lf 8117504237917893689392) (lf 17248936145) (lf 17248936145))) (node (node (lf 13624254603) (lf 963864887183458348) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9371981911925203976236) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564237461) (lf 1044959921408114758) (lf 14564237461) (lf 14564237461)) (node (lf 141303956185273) (lf 8191345275000580702288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220755) (lf 1035941172919189582) (lf 1220755) (lf 1220755)) (node (lf 16711622825) (lf 1144031961552699456) (lf 16711622825) (lf 16711622825)) (node (lf 14967038159) (lf 8117504218126684389388) (lf 14967038159) (lf 14967038159)) (lf 3195157)) (node (node (lf 122608365592727) (lf 1035922479140667420) (lf 122608365592727) (lf 122608365592727)) (node (lf 55530505183301) (lf 1022407284762116108) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712016103) (lf 1153024868632461332) (lf 16712016103) (lf 16712016103)) (lf 3457359))) (node (node (node (lf 106501) (lf 4295196679) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 1035914782559436830) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 140752723427366) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362061512880) (lf 8117504242315940200504) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 918828891648401540) (lf 927843786880041018) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 9298122879135705120814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 140753059471464) (lf 135804653084887) (lf 135804653084887)) (lf 141304224653501)) (node (node (lf 3825410071) (lf 125353386082400) (lf 3825410071) (lf 3825410071)) (node (lf 33539064438813) (lf 1117004865827766348) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288977) (lf 8559964868217642598414) (lf 6510288977) (lf 6510288977)) (lf 3178789)) (node (node (lf 10625756948515482959888) (lf 918836583665713180) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 98531217785703672605851654) (lf 1022407284896333838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 8117414151631694954518) (lf 614443) (lf 614443)) (lf 3162463))) (node (node (node (lf 1630343) (lf 136348502523932) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 1116979577060327454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 1022424879901212728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566565) (lf 1153030368875036732) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600842271574581174406) (lf 9060483136) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685090981) (lf 1116994970222854202) (lf 12685090981) (lf 12685090981)) (node (lf 14564384969) (lf 1153002877862707212) (lf 14564384969) (lf 14564384969)) (lf 140204310257855)) (node (node (lf 1302675) (lf 1144039658738401380) (lf 1302675) (lf 1302675)) (node (lf 35738356146207) (lf 1144027563506270286) (lf 35738356146207) (lf 35738356146207)) (node (lf 1062977070778040516) (lf 1153024868229808142) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260721)) (node (node (lf 10773348921001831055364) (lf 138546787123228) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 1153018272636338212) (lf 7315693613) (lf 7315693613)) (lf 3211625))) (node (node (node (lf 1187973) (lf 86870344859678) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 94564442964012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1022424880303865918) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 7969930293024530235454) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 112159112298572) (lf 11879456909) (lf 11879456909)) (node (lf 16577454231) (lf 9298276008120105762874) (lf 16577454231) (lf 16577454231)) (node (lf 2072797) (lf 7010591487311040937996) (lf 2072797) (lf 2072797)) (lf 3211529)) (node (node (lf 2080563215) (lf 927828389891653660) (lf 2080563215) (lf 2080563215)) (node (lf 35738356260913) (lf 1144039658134208608) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266394278) (lf 1153040261392826382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 11745419427) (lf 1117010363385823260) (lf 11745419427) (lf 11745419427)) (node (lf 15638143177) (lf 1022418280549646358) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 7969822198936891752496) (lf 7449927727) (lf 7449927727)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 125353386082309) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 9371720695450234617886) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 1044959919126413348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906709681) (lf 8191345257408394657840) (lf 15906709681) (lf 15906709681))) (node (node (lf 1400971) (lf 1144008872278605868) (lf 1400971) (lf 1400971)) (node (lf 105015240155279) (lf 837765194645454894) (lf 105015240155279) (lf 105015240155279)) (node (lf 14765719700) (lf 1022439175163199568) (lf 14765719700) (lf 14765719700)) (node (lf 1153058410315186360) (lf 8191345279398627213400) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84023517438318590189256710) (lf 1135020364721520718) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751533025091634) (lf 138546787385408) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14966972575) (lf 8191345237617185357836) (lf 14966972575) (lf 14966972575)) (lf 3162391)) (node (node (lf 4362330141) (lf 837765192095219740) (lf 4362330141) (lf 4362330141)) (node (lf 11953940561512800755716) (lf 1022420478901846028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835899593) (lf 8117504222524730900500) (lf 136904835899593) (lf 136904835899593)) (lf 3244369))) (node (node (node (lf 1155205) (lf 112159246352412) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 918821191845249054) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1022424879364341808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 8560280143281303289912) (lf 958547) (lf 958547))) (node (node (lf 81605370651179753903570950) (lf 1116994971095728186) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11215841098488869093392) (lf 1116988373153349678) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 8117206980551277395980) (lf 135804250415255) (lf 135804250415255)) (lf 140754468700348)) (node (node (lf 5972893717) (lf 136348368306272) (lf 5972893717) (lf 5972893717)) (node (lf 68723839311917) (lf 9150621000632472748108) (lf 68723839311917) (lf 68723839311917)) (node (lf 843875) (lf 7969741115451901263886) (lf 843875) (lf 843875)) (lf 3309861)) (node (node (lf 2617548835) (lf 1026922976333217820) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1022420479036063758) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 1153025968278323222) (lf 1941707) (lf 1941707)) (lf 3408225))) (node (node (node (lf 139269) (lf 139646432673799) (lf 139269) (lf 139269)) (node (lf 103915460059301) (lf 9150620975343705309214) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967751) (lf 1022438074040942648) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147479) (lf 1153035866433257532) (lf 8121147479) (lf 8121147479))) (node (node (lf 139279) (lf 126452763508800) (lf 139279) (lf 139279)) (node (lf 12617973924) (lf 9298077849736501100602) (lf 12617973924) (lf 12617973924)) (node (lf 1117012018962432152) (lf 1153003977374351372) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148553160883421374)) (node (node (lf 1532051) (lf 1144040757645852679) (lf 1532051) (lf 1532051)) (node (lf 69823216705583) (lf 1035945568885276758) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 1153025967741452302) (lf 1892455) (lf 1892455)) (lf 3227961)) (node (node (lf 125905692565667) (lf 112156629106716) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 1022421578950361108) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 7969849213937586257956) (lf 1941733) (lf 1941733)) (lf 3359083))) (node (node (node (lf 1253521) (lf 1035914784640122910) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 1144008871808335916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 140752723623998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164312) (lf 8560280146579838173246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 1026932874287022156) (lf 1204243) (lf 1204243)) (node (lf 135252682408086) (lf 963882476215304256) (lf 135252682408086) (lf 135252682408086)) (node (lf 53332690001999) (lf 8117396131735627300876) (lf 53332690001999) (lf 53332690001999)) (lf 3326217)) (node (node (lf 6375596047) (lf 1035914782559158300) (lf 6375596047) (lf 6375596047)) (node (lf 4362592305) (lf 1135043453861691488) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755045) (lf 1153043559927758862) (lf 66527500755045) (lf 66527500755045)) (lf 3260741)) (node (node (lf 1384489) (lf 126450683084828) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 1022431474689376278) (lf 13893214411) (lf 13893214411)) (node (lf 1958119) (lf 8117414165925346115632) (lf 1958119) (lf 1958119)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p32193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1312807c3fd08f21152721c3871c853b5618c900e969b3b54282850116993b565aa850b16c5155e76a85569f5f19ac26c86a0881700ac2058fae9b3334340b28d98a027052c0a486a0a023180c1ff8470a01f0c5c0454da59b4a05a40b68cd29b4b36940b28d1ea01b19b42d283170d3d402e8058a3b163e06844eb500ba016067c0d28a02a01729640d78982a013180c2438634a00f19b418c812505fd401632b823106be17ec3b2c6a50ec9400e32b85d30d5f1a9435750018a863fe27ffc6671fb91d363f4874c9ffb010402284e909453fee1d98c948d631a943584ff98b2e19a47ed4ff78b2e3c462ff86308ecb1abc78887648f2f1fa43cb4ff586b20d544504ff3904a06944224ff1901a1bc41c44f318d4a3cc43574fef8cda19427f6c52b12f53fae1a682e49fd300fc02182c7046609ea146c2bb05193f9e2e386349fcb1d3c3b54fe38082010c18a82e29fc3080461a4fbd9f7a01b27efc06d1f7a02b27eec6010db53f6e2ff85769fb3010402284a1094613342748538851b08b41464fd79fae23a27eac5411fa93f5e42c89409fab166c2ab4859835e21627e9c4d909851f363f487cc9fa317cc2b24fcf8f421f9c39946f98fe21be40364fcd8f4a06dc3b887349f97120c7c8cf9100d93f26510835f14493e660368f9903a53f1e32b85d30a7a0b8c17081cd065e153c3578fc58f961fe44034fc38292022a14cc29903f93f063d4871f8ffa1c7a7d3cfa70e451c5e3ff87169f7f3ea40dd4fbd8e061bda7ddc73103753ee60a08f0c8e271d643dd87129f6f040408f4fb587662df27d9c75f0ea93ec61d88f0c9f5f0f2423a4fad80a6015418147ad8fe21eb27d5c72d0e171ff43854fa98f5a3e9e3f887309f4b1f543b547038ffe1c0a7d1c19706013e8609683009f3f0d3c17e4f9d80a601541804f9b89ba1a827ccc7390ded3e5e26a86fb80da1bec3d74f919f221be27cac3df028614dc26a84851f271eb47c8c7f10f3d3e3e167808a8e771fc439d4f8d92a6255c0454f8b81ea022a7c4c15101153e1e26c84c69f0b09ac1a64f83845e0ce41904f81858e18141594f7f86060bf40858149025d3df610481d29ef7176c19f86b29ef313dc35d47a78ff21e9a3ccc7c50f311dde0a8822301f6022a3b7c7770edd1f563f487d4901f0f0c2ba4765901e1d94364c6a70d92191418e4f779dc620027bac3711d613dce79085ce9ee320043c9c8110f2515a629f85689edf19842f986c69edb03cc0694f6b876615927b4c5e10d813d9e27685dd014a10927b2c48708dd3d8e1f8808a9ec31ccc7afc6fb00d93d76398875f8fe21d7a7adc0bb1afd1f863f088050f293d663d887638f761d8a2b8c5710b4d3d5e2f1862e8fc71f8c2dc4f558c021b627a9c5e51ea3102479b4f4f8ce21b627a6c6a50cc61b2a7a5c5cd09cd200e20184e68ddb1bb44014f49847a173a7a3c0cf08e13d162f786c08d9b1a9c3664f4387863aca7a0c5f90d993bee3018efa8f87180475846ef8dde1f0a79fc5371d2d3cf633c84ca9e77032c1684f3986d23ac279bc6030b9d3cd6205840700653cce35386ad1e633c64797c6a70cc217cc3644f2d8a8618241e186750af53c761ff8f1c9e570dbc36d4f298a86151c0fe4f278d6a1f7e2dc880110221f7a77fc5e51dfe09e416381fc880b02840af840d00651006202840100653c961a485ef04f13c8e3e988149e4315142a380329e3f198c28586c68f1f1fa43c74f1d8be23bea78dc6a70d91366e2a085e70ab1343e6cd81651a1d3c66788880e8fa71fe43e94f1784620a3275cceb90b7115a61d985689e2b19e428d8f13825a132a363c6a70d8d3c4640888008e9f1fa43a74f0f81b2035c013807f025d0dee1bd83089e1b0c3403687610df71f9c37d456b871e0f1a14ec0550ad60a740fe40b1807e09ac0584f0b8e2e1ffc3974f0981ca06d2783c679025d3ace33b8eb2896f12dc3284f05808205340454f03838a079a780c055046608d40fe4eff842e085413c446788ce3bf41e583c908ba0e3c21d4efd87ca0f9c21d446788ce0e4277dc2370b9d3be630483ff0b9d3bde02a821901153bd60b1832b1de713942e74ef1846617c4777c4030b9d3bb602b83eb01153bae2a1866f0ca13ba613787848fdb1e1405985f104f11fae19381628f0b00fc05847398ffe1ce23b4c7fd0f091bce1fa808a8b5716ac35a88010de61d943f5831d0b6a19322d5c5ab0b5e193418e87ed0ff21da23f2c6a706c21dd476386ce8f231e442dc86ef0fc93b9e30884749dcb055c0ad80329dc720443b24ee19da614e2212c47907fa109212ac5dd04a93b7e353835f0bf608c43668ec706413b7609684c69db715042ab4ed98e461fc43874ed78cf219423bac6a706c20cdc11783208de31bc43ba4ed587de1a72769ceb50f793b4635985af06393b3e0f1808a9d9b145c765c40909cd3b260f28ec38a820eac2ae47678d4e3b0c37988011d761d9c37688130d961b3431d85a90d5d3aee18f86411d753b1e4098ec5900a1d9a761c6a70eca203c18f86450d95095605282549d8308f41964ebf89ee1b0275ec4790a713aee19085af0d5d1e6e38587fd0f353ae640287e09d6f194c2ec86ae8ee70aec2fd835907121b243b98eb59022203a759c5430c1607ec2bd439187220f32758c6730dbd3abe27b84e69d5b13fc1fe83b308a1) (ReplayFast.packedGroup 6 0xffc30186d301e603dc23884410daa436627d86e88da7157c2f184870c061b4c86c428f84620a3a369c3ff0daa1b4c238829f077a3c3c21f809106e20342787c3e51e1d0ef6111805707fe433c1de808b0292131a86cc3150dd2088c02b84870bc60ffc86783130116435e27d8efca1ab06fc0e950d384ce079a814c0572051434614f80f305a1433e022803f087d064e2a283c90a4611c40c984c6a19b0d0c865c5db0d65432630481f90af5431e08790c58e2e1c82861c0f1016d1e4e2fd86ce8f1b1e4c3c650c1841a3d7a85fc6530d6142f6383871aa177196c36550b983f60c0a85bc5d90d6542d6085812ea1670c5417050b18ce60da436d50af866a1ff2850c66d214142b60e683950ab942ae3048675078615d2854c3632149429e32286cea14b17ec3664f2b8ce6183c79550a38c8216bc19150a1862a1a8284fc31505bd4276119827ca13708cc15950998466173a84bc60f06d61b7a84acf350b9d424e33a8650a0d71824835509183ca15627b5c5fd1ed5423e0f2855ca11b03b47b0cf610369422e05d85fd201d422632990329ee705840af832b1ee5421e04183aca10b1b4c32850838746126a840c34504f909c613885cea0ff07942f5855ca0fb0d1c360507b866241e61178320a0ef18442e750759f2211fa839c5d30cae1ab2838c237065941be04a8784a0db077413c506b878611aa834c595205d419e2ed833f0d5d1efe76386ca8f7b1efc3de86ed1d6a16a635685a90d8d4196266867ea0c73c64357506181ea0aca82fc38f0789417627a9041205e0eac1fb84df029e128a7e3c4eb206611e47e3880aa0b71abc7bb831ea0b308fc06382b2a0af0e643b8806c8f9f1f3c3f95055874e13d424d45578b3e155a829c30505bd414604c80d0a09f136c350504d8dda1fd2793c3fd1e4d412e32a857f0d01412637b874903d5036604c80d8a08f1bdc3ac82c2a08b079416f50438e820e62820c4f50756126a81fc1210e3e1baa81ec09901a540ee0858162a073199c36c5035880640d281bc4091d5d40d627a84e69e9f183c7a7503389d640c62ec86aca05f17a41d58eda8fe311e43f8502d9eee0c82810c0f501ad3f7e2678ea49fa317b427d86ba9f9712d426f4fc78dde14e2793c6a504620cec7934fb782f234e27cac6f70eb20b127c1c5d909d63cca7bfc5d30d693df6267867e9ef703cc06b4f6b845a1f2a236c5c508d93c3e1c783c89dff15fc33f4ef583223bd2768c04f1f953aee01b8fde9d5b1a947e345ab8d4a16aa408c6a51da10276028809c8817007c20548059f5a3dfa3ffc0551dfd1fb601f87ec8ffb1a9475d47738d4e1dca2abc5410aad1fe60768f948fef19947b5437b841e0dea233c05708cd1fc62fa8eac8fdf14fc81047eb80963eda3f4c53f1fa10a6602a82988fcf1aa47c147e380763df23eec6a51ef51f6e0298f0e8fb3024c3f543218d520c822a6c53d0a99159629f856483ab00ec0ea41d78076075a0e9c03b03a50e6e01e839a873300f41cc439d807a0e72055c0370155029e01b80a6815300dc05440ad806e02b2090c04b0241047e025811e8247012c091411d80960472088c039022102f602480bc8183012406040bf809202fa061c049018507b602681ec83df01340f741eb809a07aa0f9c04d03e5044e01c8112873f00f41cf41d9807607620f8c04d03e1043e01c810e876f013c1db43b9809e0ee21dac04f07690eee02783ba8d971a9c36545678a7e159a3e4c8050f911f3e40887ce8eff1f9c3bf47478fce1d1a39ec7e70e791c1e3f387068eaf1f9c3ab47118fce1c423d0c7e70f411e263f3878880331fc400c47c58fe21f623bec7f10ef91d163f887448e471fc439147198fe21c623c3c7f10f0d1cae3e2872a8f971fa43f147bb8ff21fda3c1c7f90f951dc63b887828f6f1dc43ee47b38ee21eca3d2c7710f491e2e3b8878a8ef71eec3ed47598f761d623a4c7bb0e911cfe3dd873e8e831ffc3bd46ff8ffa1eda37ec7fd0e8119363f7864c80db1bfc03646f78dfa01b237ac6f700d91bae37a806c80331bac00c4f418d4e3d0218ec6a906390c963548324863f1aa418f43238d520c8a356c6a50d591ad635286b48d671a943594eb78d4a3ada367c6a70d9d153e29e854e8aa314f42a845538a7a154a80ec05120393db60288f6c9fb7150c7ed5011890e4042804c5e320113e061198f80a05714747654f0780a63c1a14ec217053902c607b80b08ad7015c2b54f25846e3c9278fc5f91e3d3c0e10a8f02a03f024c77441fd80aa07f21e4c05707910f3602b83cc878f015c1e343c580ae0f121e5c05707950e4602b839083cf010c0f340b5807e02d2059c03f0165072e2a381ca872715141c940d580a2035206cc05101b115ee2a1857a825f014c09740d780a2035a068c05101a1034e02880d2816f00fc05b45598a8215622adc5410ab515e62a185788aef150c2bb45758a8615d21d6c045075915762a0855c9fd3014480f4fd58bbe3f52794c5e51fd11f8602a8f288b731f842dc4ce58496091c6724fcb87a63f2a04ec0d1013602742e750298792151432850278b961942812ce5f0a6e39927d1cfa305f9408e71683871c0540862f98566a03f03d422d901d813a034a80dc23d06ca0aca80cc05100aa0ac27fcc54303f63fe280bc59b0d39203e33586030a86165c407501580ae)) (q (ReplayFast.packedGroup 6 0x189430d85cea2cf180479c516589b21a728b1c5e11d7d45862ff85970c5d423e2e9857f211d424e2a19092a2bf128421c849ea2bb17841a386bca2a7418c3634639a2a605744b746378c7216ec31b47f78a7e1fda8adc5e11ef142c630090b0a2b31ab48abd04d0cfd455628c86dea2a726a40d289a09f771be47dd514f8bda13ec3604ef98a863be28a2c8150f7619fa89fc21d05a1441e38280a6a0d31c0c3a947cf8cfe1f3c2b2480f901e26a24d7c3f1075911461d98f1f0a16205c3cb8450901f26bc4d8880f1366195c83449af8bc2203c4d99107135e1b847bc5107901e26cc32a906993561504761c6730ca1203e76189b1101e26bc32a89ab0bce3afc40789af1d8626c41a3834b133e44fc4c3480f9d8626c437385e10d7a203c1a59069130d203e76189b10c761b9c35e83471342267c1aa86cb1e5e140428289ad134e203c4d2506990263b1476189b10dce190435e832f068e26844cf8355045e0c72761cec30ca6195c27589af135641a440986ed0bbe166c2ac81e5130e1f744d050698cae26ac2a08653135e41a47b79107135941a628089a70cd61942761c9a3229e204c76189b10ca6195c4d789ab20d226b47b78501134e13648a24ec3934617b48a986e71d85454e7e889a2a29f268c7629153136217b427d86c1229e0d1c1a5899f045e261a8a7c6410d820cbc1a389a1133e0d5418e4ec3935e19548a78ec31355454e3298657135e26ac1d58fd4a2a315f4817514f8ca619544d889ab0bce07944c3913f133e0d1c75f513f845e44fc32989b10caa26ac2f386410c7613dc360832f063a1dbc40d8f1b217617e427e8ecb13493b262f88ec8a29b10341d6508f902e20543e690538f76153c34081cd20a52aee55d8245211e2aaa8a5c3ab0bd2157416e84a2a11f17a41d5908f14cd16863e487f48b3f17a421d84431db603e42d0859f01154526140827d03ba08e4019514789de0cec3595145a08226aa8a1c5410ca14506336831505fd44fe1aa89a0a12317ac848513d8b4a3f8c045513b8b2e0f2a89cc68f0ca144de14581eaa13302440788785016643c406883ff0c22426289ac1471e0f3c1c3285133829612f409744458202044221ec4450b7e10f27e6c0ed1f9a11f2898c10f061244be3b1871c83db15840f6512d81ca00dc09d81130e361c1c7af912b800e02a23a5c78b0e9544a638f86fd023a07ac0ba828301a1449e01b80e90dd5449607280370096040437a87172241448e2e085cd088102b60b280aca24305940874fbf80d6019c0318fbf09a1447e34d83f70b4e157434d85df0b4d11ce3c5872888db11b423942bf8dee1d6415f511d8a6e3a9288dc08509bd1b7633983710db9446603f84dea22f047400a81eaa22b0fac1e551138b76171422050998be24262888c42f093d443e1eb86f89e2719e4789510d8cee182c0fd8576a21710b421b85cea213137c883c6690ca1441623080d48c9b1f543265103892a139a384c101021d01a6034806500d6074c39f871d0e12440608790ff801e029a87ec06900ca004400a90fc85e30bc432850fd814e42f408747b98e221ee287dc45d09820f1287cc093016543de39f871c8e1b023c05f80a90e061c3287ac10f218a047a879c07f0921030604780c0a1e3024407880d28d933ad477186c8a1df193c18050eb8d5243943e5876b102e1b22872c6430c92438e78d90d99d8e0c7286bc09501f202ca867c21f03cd41d633682fc9ec701147b1405f80be4372369ca6b067e2bc2240c645063911ee391811c83e3080c0f8419988f6019424041938cee15ea02fc3ff0bc6121c30185430a82017c34b82270b4e0fac875846a80bf066424385e30c0618cc02f818d03250ef62fd82310ec9064e30184870bc60664319805f0a860b9c111864f0a82151c1ff846f08e2064c36a83e51dfa10fc86983bd0cf643621dec48707fe180c23785430c9e064c1f283cf08e21044872405f8a860b9c1ff8411088e1b4c1de84710daa43c483a843f21de3c3c37484a5098219ec871804b0272017c1f184d387be328202fc4d30f621ebc3bd87a100be018c23f8c2f040e328202fc58f00be328283ac44707fe0b9c36983bd08e21b5487882230a82151c20890d3219e19ec86b804d21e62f3c6508c1f01c6050c1ef803b20e943ce02683e3040e163c3e2877b0f3e017c60c8bc7028600ec06f86f680bf11fc030805f21e5435e6058c2f186a2ee410683df01c6163c23f877b0f45433e1de90cea0eb080483a50cf87fe433c111805701ee11c436a86e921ae0c4c04550d787fe435a879c0ed20e943c611185410a8e104464d8c311952081c1f08bc901c611fc3cf87450f8a163c33d86e921de434c60d81bf03dd43be27d8440877b193c2a183ff08d203cc14f83bd01a23c3c048843e8da70ffc877846e8333121c2f183ff0c06157c369846f08d6066486e854121d618cc877c0f3053e4142876cc911862158465450eb8daa1a5c11385a707e2436421d50e98e7e1bda872c447032e43943fc8c2f190630646508bc702860134103803d0a96037c873c6f70ef61642872cbc9193632146188ca918020124071803d040e04d483a50e38ff22ffa870c1af1419437e5c0857f16ed1b4e24386030bc61b4c319855f062a0fac11385a70a8243761758650a1b719847978f230fd11b4e18a84870bc6) (ReplayFast.packedGroup 6 0x84c977c1450df14bb62f28632a5d700f43be86f9001a0e62974c0f7257943fe07990508f370374047844d0a6249643cd847ca1fb043c12290fe80d343f403452e781f210d487c513b88ba12d489d84dea5cb16ec2e38278a5c7011407c8431011600941d652e18cd6132a06ac0f501a91bce11286f28143028404f85cea54b03e495252df8e5e06da96ec03103cd4b6e07d8490a5b3118c07a8490a5af180c1ff92d58bc6173a969c15f00651dfe3bf83989eab1b947aa52d181e6027220fc3fd083d4b3e2a285430c9e130c966c3e7078d4b2e06f87310e1e06e41ac80c2a2331c2c38f80bf001e047215ac08322310ab615a85c7055916562ca910c8bcf179c36052c990361b3295cd2b908754b1e33c84c8a58b0ce44de52c39e421942960c8090f9a154a95fc51909cd00be015802f02c54af60498784a577194c8a952b98be21e1421e52b78a36139a863c101218d1c260998708a56b177c2ac52b3811e0374054426184c2173a958d10b01654abe01e83d91ebd4ab61c683d107314aae1f9808aa5530fa404552a787ce11841e252a5886202ca951cf5f0e6606da904c0f924114a8634586508503123c1d6427784ee1704140529f894a0482239c47307714a762aa85a68eff1dfc268529ba3a63e9c0dc529987d60f2294bc3f709bd4a5621c80b2a52710c42485291827605ec91b528f87a60ed2946c22701150c3608e830d240f1d8c39350c78266431c903528b811e4a2606e80bea50f166c942c5df0c614a0e0da8f5d06194a060a88ef685ef0bdc3284fff8dca3ffa93fc44708f949f61f483c4a4f71cbc0dd5279831e426291bc101246d49de04880f1016549d60c390b4a4e72234445808aa4e30fcc26f526f809e443a936c01b003e022a935c3d3089211f292fc18b24bd44063819100a25f44bc0895269883a02a2933c3f308ba12d41e252658f3e1e7438c8703021e003c0545263809e0e3482b5261844e169a04bc17b23a5025604a80970b9d497e25c90b4a4bb00e40dd872f0e621c5c37c8009021d3d6626a8f59061d496e2aa83aca4b311340bf80bea4af0a2c05e52178072485a92ac039027e0f7c90b5253871a15841db5251831a41428e0c5e5238142d60a590b4a49f03c43c2445b88b611942e7524d8ca61aba925c34b1e890a8e28f84e6852f0a5c15185ce84af062c85a40ab849202aa127c24f0b5e095a7d4c1b71f521342924c14b097204ba923c04d07ae158437b874903dd491601d813900960f8c860524384160df418441d7840206fc0eb524188d240f291fc4d9094148f63c48f5f000a0ed291dc4912473178c221523782d248d60db8f0b021d48ce1f2846920bd1bce07d86f2a46300f41ed8f5e92df26144b8835f12dd48be13c827f01ee02ca916c4ab180d48ae9158c3b070e314a056c0e5015948ae1c18385187148a6654852f1965489e04c8f20a30347cc8c050db937a27fc50289f1139e27ac1aa83b321b5489606f8bc6a4473ad43655221872a128290fc13d021d4876099920782020472901d20319160f646504fe1a40e3f8460f521b802a074a90cc14302762f9a90bcf5f0e36043a909c16b07062ebc5d18ba917220f8c1099212a42b314c0b58b9ca42700f433e804901be3c32908c5cb04fa460c170520f9ebe19f43b0830ea41b13ec1d6520b98d614dc6365209886a02ca903c20d040e302a902c03d00763052901c3e107ba320a7ccc1bf1f3148068fc86f4a3ff03940768ba6a3fb475c50051fb8df21bd438291018e2e44028fcc717022547de4f1857f13c147d62f7834b1d7d47ae8f58b9f02ca2f728f5c16723d547ce00f806f016547c66508537195147be0268049177147b604880d4a3d705ac5c951e9a3d2312c1018c34a3d308441038c22a3770fa48dd51e7a3ce326c2978c9ea3cf14dc2988ca6a3cb2f9c29b8be4a3c71c9408f51e197c612ac5e951df8b92139a8eec11f1f8213428edc70b017947665ce816517b5475e2a0854313fe15fc4fe51d5a3062f6a8e9c135023d47460758f94a39f013c0258bfca39b05248e5c64f0a86151426484c708ba0f1a8e4ccb7238f32ac33e8c64a38b032c23851c3a38614dc29a8ca4a38732742998c9aa3830b3c31a51bf87ee46e28dec77b0ded46ee2a18545096a0f228dcccab0a6e328a8dbc42f236b0fb41d651b3859a089c31851b18862128a7cec64f1f39460e0209182a35f193c2a1854705fe0c041b681fca35b011402084a2a35707d4114439f80da1dc41cf51a98862126a8d3d1a7175605945f451a782d205b45c951a598c60e1c62551a3981e152c62b51a198be0e1c623519f8f5e13528cec16517d9466e0a8808b0446087c13d519981f212428cbc1fd060146562858a44a323056c8c851938a222d227fdc64f0b8617242a1805300a2015c49e84cb08ea249c7fd8914a323055c790518f8276081c892518d98ca0e1c627518b992a329c2558c04a3130b1c31851878dce1aea8c2ccaf02d205b45f68baf230704248c0c0931e4145fe2f78f78a2fb067c52d4ffb8a163fea8bdc6e31ea945e658e8a0122ef067c52b51758c1a149c758457187d615c28b9c04b22e634e237dc6fb09a145ce0268d4317a245ca2b8c21b0ae1253e33e854b129d1dfe3bf87aea2e70be4328517181ee1e128b7c241065945b607b80fb087d45ae3468650a2d3))) (q (q (ReplayFast.packedGroup 6 0x506e1f984908aeb19bc2ba5419819e3b9a3c8c3fd0f21107e23c841ea1eb040487a541784620c72a0ac333066a28629f7c67527dd504e75785bf0d814c960529324a8230e3c1d64e399c8214d471c51898bca18148c4540f8c0611baa06c3f3056a1242a05c5f9268541a683482bc8b2717fc2c954098bb2174c4f05407a05e0eac2be9065093542563019094a3bb04e48ee53fb8936127c1d393faa80b49dc238540384f209f40ee9401812600ca9ffc3ad094542b68568254a7fb0fbc25153fb8232022a9fcc2332661175632a85d50a9d4fde2b584c8a7eb08cc30282c7055d4fce33a856aa7e30fd47c080c909213af62828ebca7df0f0c26546cf8bf2142c36753ed84660ac2134c25904d2173a9f5c5ff0af14f562fc93d4a7d308dc16853e78676273a9f2c4e51ee53d6e06c8f5aa7c7088c78253e1808a00fc22153df805a058a9eed27704f54f6e87892f908814f661fa8490a7af102498753d58d5208bc9a1c3fd26854f4e7818300a1c70d7c2fd823121c54f4628f93268f7f0d843ba850f0f7d4f3e0508162a79b02e415b47c79dc61f1a9e5c5c704f93b6e2ef8edaa793179413d5315a6264c5427353c78bf2144436347ef8afe1fba9e2c5e504f945be99a916f03f940b681686b0a78714649a7517da2fa28129dfd38d277e26f29e0c3550ecd4efe19a8a02a77b4c1499c8634a77719c495f93b98b9219429dbc5e10dc61aea9dac5dd21d54ece30086dea763010c02082e4a75f3b1c83d50eb8bf20ff487553ad8a424d3a9d5c60f22ab19c48aa531d828e4c729d4c359273d4e969d28a910682264a9d3c36d15814e361a0833315e11b4e9c686d2a74b0cfc19e8a02a747180c9d0c4870c65488e91187f2a023033c808539f8bf63c6a86fd0df16f94dee33b8fdaa32b121c9bd934ca327464c2879194a327464c52653978bf64e5a9ceca0320e627f2778c341137916d63028ef08b6316d42d8539ba0f6264a9ccc359153d4e5e2fc8ab0a72b05fc6ab4f498c0a3d229c9c5db067e4bc2987c605261d4e461aa835115854e3e10b82d0a71b0cd41988a90a71705840af8f20a713183c77853879b5205946914fdd8ce60dc47ee4f758a423dd2993c487264d164e2c98632a70b0d4c190534d8bc6121c9a64e15890e0ffc21f452586e2149475846078a6a38522bac6070ae91e463c8841e86e719c4307852506e54e0e307837386e61b7a202cf6d03ee10129c0c40308814d4e2ed9067057608b49a98808a6ff164c8864b418afe2d029bec64f06ce05647d681551e41409e33c9026a6f7493c2375379845a0aec9a440b5812a02d29bbc66d26eb0c543515373a6c637e250fca1f033e26729b8cfbd25654dbe1f086f8a6db19a42ba4f278bb217f4793536b839a09429b4c57d22194d9e02a80570af54d962e6827a8e8f07ac3a38724a6c70df47045361838a07f29afcfab036d4cae1b4932a88a702e4229535d88123d1a9adc40f081a00cc0ee82dea1730db485c535986a208c41905357866608bc9a4837f20f54d560528d028c23184420485ce85670b9c15953538e9a094a9a8c47708754c4611a9310a69f183c1b78eb093370ccc198899aa69b0ffc2204eef8bc63bba9a5c34526694d2605285dd04a54d1e042807f05a14d161fe8426a68717743e5534184460b42838c34520e14cfe3068f38a67b28340cf8a5ca67748bc049827ea67303dc05b53378b76171421d533586ca3b026ccc06d0f4a11f2666cd9902d205b4666533381f24af285cc67721714cc613e927721354cbe029805103353db61578f6d056d4cb60a882faa6570cb42e38eb0a6530d6c2878f4c9e8f18447a3532787fe178c808924f08814c969858d06a647179431a506d846a41b2990c149025d4c7e0fd8677221a0bf42be83050d014c76083812ea63708ec0fb81caa0b7400c4008ee31d6a195c2e9905b064219142d98f1aa633174c32b854ea62f10247b95315881e00ca989c40d09cd4c460ee81caa61f08cc2f285ce9df717942048efaa61b00a411a922ea617024c05a52f1a0c63c6a92ec13b24b93d660a28f58a27b168c89e51098a8644223bfc3db0efd4b2e0be92caa46b04ec91a5237826a48da931c3d124c5491e1039246a42316f4908523d809e48f2896c165225944c609e9130a5770f8c9785243826a490a948c65b257544d62959290a24b04d4892511f820e44d2228c5f908a14396113911e8b6316c487252e3827a044a073c3ed25c502ae07380aaa4b3038c92c525387ba494a8c0c03f230146ce2f291b2a24304ec890470d81ba1c320f6c20703d9412e32e904aa117141c845529d84424a72984c1170941496e1f8925a8547102415150d584024352920c18f248141d618a90748fef17d43fb50fb87ce43ea864c6772191030606e80c0a1a7087486947ef8cc21fba3f5c1330fd51fa633087e88533085c14c51db81c20b0c8ed8750933f18e44cf524f8122493a8b9c04922e547b607891eca2eb0dc48ba505f87ca417a2b5c3e50ad53c0e0218f02a60f184406782b6a13b0b1c84e4f558cce3d527c4c2231f114c1607c80b68faf1d043eb530387ce11741e5529d87e24a72980c18725fa4bfe3089050a5fb061c81e52fb9db6079a0eac2070a9606fc0ea456f843615bc34485a6a5f303d423192f7831e40f297ac6030c664bce2df8470a5e3) (ReplayFast.packedGroup 6 0xdfc7274a5780ae4aa2500c5cd0b824f823efc6d10ca11e6623c84eb1d351dd619b90788edb07a49e646cd8292095a323c339045e0d7c322c5fb0ec9190e2ed83430d6918f60f482fa8aef0c9c17f456985fa0624180431f8aee0c7c5bf917915de15a45c0863d09f2453c197903509fa1b344098ec5064208bc9258a8e8c7b18f418f94928c7b2cdc2b48b81140245e45778a8f045e0cdc2ee90eb16a6525452b831f28922dfa307c3e7079115a618f8b7f08a71b8c8ad43c58ce645ea18fca0122f22bbc19d8453063e2a3c2ed83c5157e15a452b948106ba1dbc7bb880d16ea1acc27484f127761db22b4cfdd08a50f16229860f1eea114c795917915de280418f8a8f045e176c31e87d50ad20f1231ec33b0ed62024191857b8c821aba2b4c31f151e176c8bc8aef045e114c500833b069e1b542b48320878b114c30783c51d6115a63b7880d206a527435943c588a64eac5b0917915de0c7c547822f0d521b4428e8b530ad20f145bc853f0bea1fdc9a1857d166e40bc5ba8f770aef18f458e43c588a64eac30791790aee15ec1f5802f078915a60f4842903f62de2214c665292d0c7e2298a0122f22bbc19d87990c862cdc27886b3101220043ea8ee308522afc9d68a57291e0c8418f93c3269e0dbc2d9864527ea2d8428e81e903f62d4c2b48b788853114c2148fdd14ad190e229860108a6191c3218abe8c8f2c742298a012712193c9c191768c87528c214c799140245e4577833b08521dbc40687748c7b45e4577835306aa0d4452b9491170116b60fc81928a7b14f42e987df200516ae323863d0c8619242d544298462519a210c4290b5a108249fc5430a82169a229c4530f3317642e985db166e2dd47648a8e88a745e45779465170245e4577945f08a51db682e8b3688a72e0422985f916a617cc5bc85fb157e24fc9bf910d1e862dd45b086571e82143ca46445397021aac8bc8aef0eca08ac2db8231045e2afc54785e5058e52944008b811d6a3c6c3318b611e5e2de4302876d0f321ba431a84771d6607ec7a183af0562114c5a954a5a2f22bbc11794a5151d43661aa87658eca529c32090d8a94f3c6c31d8764a94b28048bc8aef06761dd2a51cf7514ad52469d68abe8edb2c743b69491292747d45bf5491940245e45778b1d066a1db4405900316ea1dd476485d9166d1dd680186b316ea13c47648b368edb2a3ca498a8f0eda45e457783310eea4d6455f47758eda45e45778819127e3cac5c083551e5e52445bc8645221a3c6c2fc8b5314021dd4a46d48d14ad524e8bc8aef0662206440594a3157e524c5c086730dc62dfc801914316e9524e8bc8aef06aa524c3668f2f1e362de42fc8eb3221a2d4c31383c316c2143c9ae8a56a94745e4577833110321db44058351282e1904322906727522dfc3718b80a9430d54240549f8442079aa4ec4f1166d526e6dc81771aad418e1d284a29e83418c366cf410d9a1b2c7b78b530bf6198c5bc8abf1e862d82a4cc1611e41525e2fa8568881b10341c9517982ba45e2a4aca01033e2c72a49c66116f2150c32c8650a92308bc18e83311639523e1a98b1ca82b50544e3834115f5523633b860926ce07ec1b680cf26ba42e415681250de50176021804105c5006638c801900ba043a7ccc04d1f31522e51881af12f152262bf87f69eef0ce43f38f772005521e32f83b30bea1f3a7bec65f1ef952161f583c6a90717dc2b2509d8bca4272a40c22d066e519aa3fc33b13b14b6e31792db0c6151f6708854b1bad4e3e079829b271d51ee2bf87e8a8f30cbc8015477866a0d5497847cf8afe1f3a78bc1e91e2d51d60528d22a8e705040dd8f5d9eba0c22a38c37505f942961ac90a4a8df1424854546d8cc627daa35cf190d9951a619a89c2a8cf0d741905465867628026f6cdff1aa60a1c6f6546381ee43e2864c361064141ae1e193ef20d643240958f3489031b3436585b309014e0e2909382a8c3169c31b52e5902e42a2853c5e525ca18d23e5c6a70bf20ff43e5876b102e429c18e545f86aa2c72a2ec35520b53c9e2788f26a8b70cd49ac8f77249951663028eee8c3f187c2e74f1785723c5aa2bd3f50bca0b1c0fa86310c6a0fd42d354558bc63d22a29cf5f0ec20c222abc6010cce155a8ded1bd0b1d40ee04c903aa8a311ac943c3e9079107de0fb823b055d405e04c81628eef0e5424d45578bbe166c94390170aae18bc3bb869ea17b42f4384544f8a223d02946c3f5251951366bf81771ba1512e2049418a893102428f8eaea88f148481a54458cda1a8a7eec5210f870dc43e14aed8dca3f7256ac65b0d8d270657689c1035e2b52a21c36d0335510631986370bc21ba2a1fc6670dbd50f61ad89c69f3308047cc51178e461d1488b543b811e02f2a1cc26b25d150de0268f5ea5a303cc968860301ad50d61f7804500a203cc7c4434986923d12719c37f1c6550ce2f194318dd218c2a17c3ff090e10eaa16d0350a82417425b9040a857029453f4f57890e180c7ab5077847a41da7e2d3191f8a41ca3e0c7c10a7150a627d914b229d508e3028233058e508aa13d1dd00061beaa12c33306622672a11d3dd056150860809216a6f30cf49bc499b866a266a2c9c5df0b251b3e33186ce9c2b178c70a535d8a3e4d72847c657211d484e0a09212a83f178c31845a18b42412aa0ec13b242d)) (q (ReplayFast.packedGroup 6 0x16040e6864f0afa1a8c1f9869f0c5a195c2e9867b0a8630dc170832f200620243e68553007a0f7447887b704de257c2c1885f128e28140d581a71ebe1d8418591d890bf06bc0d981b110be3d7c3b0871b0616044c5ed495fa91a2df23dbc64f0a82150c2a381e71e0607fc18089511d9e257c2c78b7d0f6e06cc0d8806c9d9f3b3c1c38c410ac2308a767cc250ac23162478c2e10a862c9459085831d9e23c412289d9035a06a47dc91d118713b3e02185410a8e079c781864f06023e742a38545279a042c0194c3780860fcc7ce864f0b8617242a08547029e0b7424b8b8b03ce3c0c040830112a2041c7909183092a497c04c847524752e2e02185cb0b7a09f40f180f901151606327857d12ae073c35182cb07e61a7c31690e10cf63e742a1805d213e0b8c0a78b8b186e022c0ff8497240a16048d14c378c9e02043f082fd064e52025c5c2e3029e01741f98f9d0b9616f48d5808b1f1603e480d827b06992d6e8c1827a8b03050454c838701d62c944788580953330342a58c3e8ad310c41d642cba1c2073c327857d12ae1a8c33d8f9d0b8616f431994ad029615a44a883070596125c171495b992614d464743078a82151c021821d1f1e079a165c5c30b7a15f43198f9d0a86151c183821703fa0b2c02e808a860f468c2be9203060d25462a18545097a0f222b4c64f0afa255c0e784db0d450e262a18547053252b4327946505c215a498e4307842648140a082c9009a0c1c60c8c1701da15848de43078a9606fc6418c8101da491a164cc0b0a9630aa128c5d909d61aca0e7c57d152e255c2a081cf170e15f412886e9239109462a081cf170e150c2be8957164652b45c285870b0a529c32784cd02960b241838f8d05960b3c54a833f0fc23e7c12843078b8616f41f986e90c5d09462a18541170a2b142fb8b230572194c4aa8951152a0b442ed9067045a036c1c48809060e1d343a786f704a20a3439f81d685930ae42a18541170a1974329895512a2193c16682c9042e2a5456282fd0bb60cfc8339353045a17dc1a78809100e1d343a787bb01ca0944146868303ae0c1c87441cf92ae529c32785430ba6195c54c82b916b6256c4af8b8b0b12162c61b896705be0cbc92688090e9a3b3c16682c9042e297456382fd26a608b41a782511fe20b8c2a581cf0cfa0c1c07286f70e9207bc615849718613b3e2a18b5b171615f44ab8ecf1532529c7ce94ad186e170c2de86e90c5e0b8c8e380fb028e4aaa61bc5430a8251944b38c370dd231d28e6c26b29552d6e2bf831f12ae2a64a5694a70a861ba44b38b5b034a298a5adc57d0b7a170c317857f0a863b3c2a0854526fa04b457c8b6f066a31d4a328c210a9632341f683ad1e1e121c64c83b316b53b3e4ae857f12c92d065a08b44815f3c842de8545229202bc767511184922e8a54cc57d152f16f42e1943094bb2a642bf8a9685030114140496189d2126a4abc31512ad0a062a0854507da0a0476a49578afa16f42e19431062a529c52e89570a86259c4b0857d0b7a170c3179111239a31d2888c0fb0a821514a3282d91842152c646804507da0eb47c49110a39b15042a18c3786824c524abc57d0b7a170c52e862f062a088ca5385410a86151c4a88955170a2c8c5c385850b0e255c64c8561186e0b9c17681fd053631fc604918917a22a540c1833f18ea0b645f781010266047439280df1ebd255e2a0895712a603ec111864f0a860f9c7c68f89239a40a252ec3150dd120362a0834114191bc62a0895329610e262a0895305720b2c1678ac5152a419c19f880d0de20e241a8835715ea4df452e4967964a15fc594496192c215fc4b354b38d3212827f8cff1200545f69d5917ca9634df499e54af93b24eac50254ad8c9e150c2a382ff053243baa55c5cb0b7a09ec16382cd290152a62e585bd04f60b1c16687e0a94f2e0c59581af1431529660f8249175d159e3328566819b033423854a382ce05bc5f68495195d52765ca8bff082e2feaa4bc4e90eed5256078808aa9270db463e54919842313c1248bb0a91f086c3f054858a861514a424fb19896013c6318543234a05040758b251f622c5a870c54116462ddc2a090e0a91b06bc50953cd8c9e0bf419380990ad24f341ba54818c9e150c2a381fd05fa15a41ba54678c9e0a7c14d82fca8cb15042a3826528bf08740f3519da33a2ebaa0ccc1d0a96321a9f0c3ef093d489e00791208b0316047864c558216489a61ecc55070e30f29e6c5c30b9607d415853ab834a06bc4c253898a823b5a9b6c3f5127d4d0e27a84030bc610ec221848f25794c5650b8a0d0afe284a986c5c10b8e18c2979c0e5027605940da501b8c0a406a954c16902da335a7c5c3f31f1545ee2ed924ca2f33a6c2988ea8a2ef3a8c29b8e9a8197032c0cd50798b764bca7bbc85d068625a27b2c5350a663a527a0c3350d653cee2d185a501153bfe0b1802926293a2e74b8d7908963a2a744cd73089e3a22746ce9d1d1a112c6bf4eb180e201d47aa84df0ce22c726f2c60300ae01441ff8f6497030ff42284b7f8cba3bfa56ac5f915a92de62258d3296eb3d1c79d4b619e8e183ca0c4b53a6263b9259bc59726d9094e19f85db06b24e7c15d822d102e204c3a686ed04a605b435941df8bd6077c9864b1d80a6015c2654aef8512379255fc0b3016e179404a4a8f870a) (q (ReplayFast.packedGroup 6 0x69a063c0c50a8615045918967015e23bc47985c30b7a031c2bb86bd0d7618bca3283f31f12190e24a82e28aef02bc47788f313b2528c165d1850d7231ca063c0c50a8615045918967018e18b40d3d1f11641031e0628b29015e23bc47985c30b7a1af431791c904460b64189808b07da1282062c5410a8608942d3936d0c520fdc8dc8b20815f02bc18a80c51656150459186570ba6150c59280af018e089c1828b290b4e0c5c1fb904b0fea1bb44b086ac818f03140638b2a81cf4b9c31940c7818e03140578305034e15042a18b23164a0c54594904b0ff61fd43e686ed2632400c0e6832f05c9031e05782d9034e31cc06280af0b9616f416d8c1f018e2ebc13f824d14fd031e4799182818b257c37480c5034e32da062c95f018a031c05785410a86089c2d3831707ee12844b59182818b031c05781a7018a0c542a0854301ce089c2d380752305039e16c8c73068221848c140c5818e02bc2e185410a8a031407383170596190c1d68577044650ca321c5c30b7a0fb4319826b074e4ce22bbc0af018a039c18b82cb065e031c01f83050c9e170c2a08545075a457ca198151057203dc7c48f8d1fe20d3c7d643178a82150c113889e81cf031406380af0a82151418b831901ce15dca1c82cb07e21a6c2d0d15f075915de2e185bd0c661a5c31a40c5818e02bc2e185bd018a0b2c2bb9439296618c22bbc0c50596031ca1c8a968597031c05785c30a8216f42a3831505ca434ca1840c5815e031434d84a0818b02bc11380c4818f02bc2a1895f062215dc16d82cb018e02bc321895f0aee0b5c0e68305034e150c6398335101a27042d08af8818b15042a180c50b4d031e2de85cb0a8e1504057864312be0c442bb81e705ae09f484e82db0626069c2a1896b15f62b2c1838351018e0ccc50f929d10bd287e5f68c7d05d20dd460388f182ea431a42fc5470a8202bc188857703ce0b5c2de85cb04fa0c4c4b5830705b60312063c543018e31ca2bbc0af0c86257c18881a70b9215042de85430aee23c416c8a1f0b4e4db41f8843f10be2a6c57d8b47066229865cf8c67082e31aa42fc5c90b7a10fc5308c11173e319c6358417150a092442f8c3a94c30cd419f8a6e943f2ebc60f8c73049a2a6c19a8a6e91e315dc3218fea913f0fc42d34577815e257c18885cb0a8216f42a1827f05b215dc2e585bd04f60b1c321827f015e0b64a548245034e2ebc60f8c351fc22fb486a81bf0e6e1c7c37e81eb113e0ba463e835102ca271a44fc64f0606301c1ba81752439190e05781a70c86227c03b937d062a020c2e585410b7a150c9308baf11e2287c167908091e302043f08c35060a15042a3824503ce307c124824d189631cc07982d9179e2fb40b28a19141a18e41458ff0913f190c0578305034e15042a1889f048a4d044af8a61057623c45624a618a82150c2a38c4b1736089ca47949f0b4e0fac1f883f7006e03946118c0d079e0fd46208c3f188a01341008c43071a050c37a8417208523c62eb8acb158e2b2419f88f092bf0c54057489f913e257642e81af1289227e9be8a1f015e0c140d385cb0a8216f42a18315068a09fc0e682db23d628645068a13142e16862d093188c874cd432186f126fa0d1450f46f19e52227a321d335065e02bc1828543062a1bc42eb864326fa25740cf8a19142623c450b495d94ca298453188f191e24932321c54312d2257442e8ffd12ca195c32188f1a09a412a2bbc95f0b4d0bf60f382d704f902be05782fd05be172c2de88f104f601741a6937d0aee287c2a9837d064e30f2478c0af11e1257e1f880c491e33e748c182e28aef23c405782e305be3e742bb834d230652aa478c8f111de3e7405782e3020e3c8417e82df0b9616f40ac8b5b0699251e10d81fc91e328f44af89d88aef193c2bb42fd815e0b7c057864f11e209aca5482fd128e0d9ca578b8b147a4eac52d4b8b833e257e0d08b2092af0fdc49f494791e202bc8e648f1869a52b40858f9d00ba526242fc62918e91ede0418081127d160e6238c1d04922eaa2c0c5812921154e61c8553181d16062e185bd277a10d48d4455384922e721c4c20b041e3032057c0431f3a193c2a085470aa60b8405794ad043a041c0f38f21058e1f8417e8389025a05841ba40af8aa602bc7ce85410a8e2a5c908949e8aa702bc2e185410b7a151ca328553293e50c22a9c2dd28ca02bc0d38553234a160a2a9c1e305ba150c165c93f018f4a74062c3f7094102be2a980af018a0b740d385830a82054c09287b6818b046417040af8c9e154c35086a30c5215042a3949f0b4a168c16580431f3a150c79d80c505fe43bc0fe82a9018e0b8408b80ae818f09bc07e40c58c9e154c35180431f3a3cec35086290a82151ca4f85a50b460b2c2c082dd068a09bc42f8f2101fa031406387e128e1217e0d385830a8204a43dbd00b1d5a4cf22c1c54116463ab4595458180860b8408380ae8aa70b2c7ce85c30b7a154c31994ad0296136c183455380863e7432785c30a8216f42a385a30b4a527c34a91c10c6a022c80994ac85970b2c185c64f0d46189c35042cb834e0fcc33d8f9d0c9e150c1658c630d3e18b48d28c4b11da083c26c8fb12052325a165c1cd0a82151c3158627293e46345918b2b26321e0c403947907e60b840a78b8a839f1f8487741a7a94e255c0e790e10596) (ReplayFast.packedGroup 6 0xb0200dc72100362abe17682e717f631dc3a1c179243907c6113869b26d906562a0854319060f7c9018c850d36498200dcc2b0e86193c2e185410a8e07c4174801b0dbe32340ca8c8b040e2abc0f581bf182a0c5410f81e723ea1ba2557cc7705060a2c1428bc1187e03cc0c39050876303b40db4195991231dc32785c3191a30ac2e485cb0a82150c34b862724c218a464183eb07ee30fc1578c8108d6130c6428285094e1124557401b82760ba463b8743007215042a383b115ea006c645864316b606540df8c15008607bc5e080e101ba2c8a0f7c05318a9065689b81ef03d62f042b08283032a035c2348c8080370ec41748c770292014c0268743044e2c9460a81bf226e07ac5e08283050a06540688c3f003602449368ba3079e2d0437a4b25844e15042a38043062a022c9b683cf19061bd407480ef16472e8c8698c3e95eb080c1038c3f15ea322a1d8c14900a6020c1d88201040630541838c3e8763036c041804d0a82150c37a864319160c5493041f1985601343a187210072193c2a18bfb060604cc080921d024212945c58c3f04062fd46448b230106036c59290290dea2f046408287076207c2591cb2302ee2f02592c64f0a86020c06d80f520522c9437a4b2381d61bd497c8c8324822c8a5fac4a50a86151425484ad190a4a1c6404b8b82ee2f045c3c0f3170b0a7c9284b5b809a081c37a4b59809a012c61582ed17f52d0607480dd19062f0402886f2967b013460a9205037e4122592cc8316470f4c6404643879e190c1eb8afb92a2320257cd46505c12bd63148c8c95930f3c3fd9202958f09bc9274ac5812245c254dc09101612a66a3281a718ce09140b580a6952f023c2a1854524b24a246418447089e4b346404a95849a4352542c20503d529fe06f80eb177529be10d936c94cb01042a38545013204240194a6382ca2e5a52ec72d0369287e5f98c070ac22ff24b5cc5302ce475490a4967a30601bc95e496197d62eb48928c0492bf20346474955888e15aa269c4d307c60f8464d44d389a632a244fc3d707aa32a242fc5410a8a46da406cca10ac230ba350c5d30cae4b04839464387ba0f8c642454f8a8615141e48517078d14ee640854b182d056665b8c8d0a9630820aac15502b23c82062d41515b651fc59540af8a8e150405791f5018a1b9c80681e70b7a1aec327853b0c861a8229dc3150189031e9368784818b03142a7880d015e03142a780c70a7647d44ce8a0510be189c62582bb06fe4eaca4989b290bf02bc8fa885d140a170c2de863310be470c35c920b284a271c9be93aa90bf193c2a0854307ee498449f808504364eac7d084de8a9f14ec2a7862d0c52328405780c7018a47d44ce8a0510ba4eac29a937d195e271c35c833118e5153e063853b140a32dc31591bf0ff50b2e1fb87fa818f14ec06280af0a9e20340638c4b035e0e144a289490595031e06280c70a9e203405791f50a82151ca4f885f24561ae48d081af02da2a4c95e8b9b070e154a42fc0c5018e153c4068627015e47d42a08547293e150c18b90e5035e47d4549849b09f60cf435c80b714c22cea406c5c30b7a18c431a918d0b03089c9b6454f8a76153c316862b196d153e29d80c5015e47d42e185bd0b021fec31781af128a25242a747fb844a24fa2c0c0c50a7602bc8fa85c30b7a160431783f723722a4c7e89339167602945d8458180fa01d405791f50c5206bc2a7d18515261ae419e8c728a77150c2a09315018a06bc2a0854321bd069e2a0854728bd031e06280af23ea170c29d85410b7a150c2a385450106020403b80db03ce169c06381a70c6603e4247848b075a48142a78955170a2a545c38b77167a2d642c28587034a06c42ee85f507fa4cf47af937d0e4a2bd4354822f1d721e543f88b69024604b45ca8bf504922fc22a7c5410a8a020c1d6854723ea02040f3854314ba2d0454c854f172e029498a454f8a9644420d3c0830a86150404085a70a8e02bc8fa81e70b8617242de80f701f618bc0d38a5d0a9e45b45a0858128321ae43fd854b1746093463347fb98322e5c20b8c148b0315dc2a58415183115de5d184191905153e2e485410b7a151490684410759069e2a0854316ee06bc98a40c78106150c2a080810b4e151c05791f503ce307c03780770b8616f406380f701f62ebc31781a71526093463986b9230a28120d3c0830a86150404085a71942151c8fa81e723e214d465786b9092a0b92063c0830a86150404085a7018a02bc8fa85c30b7a18cc62580c7152606bc4ce40c58aee160405785c30b7a031431a8b2123ea15042a38b290a862c8c4b381a7293e195453f85d7164a23cc8e186b905be0b94182904b0ff61f342a7920b048e09348c18b9a8b0302bc06285411652150c5918967034e193c2e483f724c224fc042821b09be0c0425c8eae8aef02bc8fa85410a8e2ca42a18b2312ce03140d3949f0c4e4db411380af0b7a1aec8fa8a7f05c612542c041a78a862c9432e85411646195405791f514fe175c2e185bd0c66312c31880c7034e133433f87fb0f9a153c12492bd175d069e05791f5164215042a38ca9099e2c5c0d38c1f03ce02248e589d9025a068451e41a7a3ea29fc0638247049231cc5d786b9235202da063c5410a8e020407c81e7294903162a185411646259c2e185bd018a031c07d862f0aee))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c5fd84b9093613dc3744a9b991a006c5f0864f0a82150c08d8177099212546438a5f12fa25fc2bf86271915297e00d8be1035e05b45d188692305183e52380cd0a520ebc00d8be10c9e297c5fd84c902ee25ec43c8495190e05b43074a5f819a12e4270849a833b291c0668529094a037c1e9844b14be29144f5848302ee06743cf8bfb0f5a497c2688c8494bf006c5f081838a6e14d40c18c84948f291c6464a4980362f840bb85131781291e06685190a86006c5f08521263a2fec36a8c7702f2291c4bf8a55035e28da523c0cd0a32148428e86d518ee006c5f0931d17f605e4523948b1499291e2a18545079a3204524801b17c24c745fd854109560ecc6428a47029e137c2bf83f71915292652f8a4f0766292254cc6e919192a5e2a0854323ed1ee629a816d13bd1cf605b8ba2820f47d435c80e918ce006c5f088571332041c307d1831745060e24a8c8681d347d400d8be101d2259c5d14111886a4c12074c16b1536319a066c5c909ce006c5f08495019a32242978c84819b322406680e9190a060c00d8be125ce2e8c28981111781144e0288a648307129425380ef1901044664485430a8a04449678b49079a113c64041119912111c0bf8a970f72144a077c5430a8a183a074c01b092a2f82066c1111906322400d8be10082042424a8c850286033407787a90e161c7c074805318aa3c845e0808d24b103a66428143191203a40918bfa8223320c644801b17c214b424a8c84820f09341258c15034e30fa077cc831912006c5f083df09a22fd4066810717f50336644801b17c201042e185c90a8615142528bf5094e2fec6408053263a0f340668f2081d3006c5f0804102f605fc5fd81ef1781006e00d8c57027a03bc0748183187e1cf45d1838701d605a464392e7190604446448531153231dc0c086439eba06e2088c0ef01d21cf45d18169190e4b9c0c18c3f01d6006c62b813d155e321492f8bfb0202190c0884aaf821a13342504a9981de03a40b38c6702d2321c0c18c3f01d6006c62b83870e7a2e8c09e8a990fb2138407f810b19122fec0bd8bf525352a660c18c3f01d6006c62b8387027a05d40c4819103722fec644872d02022fd438f80968e7b03bc0b280e8830703bc074818302ca2e8a0c1c0ef01d2059ca1c8c6681df006c62b810d041e082c61f8af9182903a60c18c830036315c09e80e917f60404087864301de52b461f46438202012c641801b18ae04f401c85430a8a1c5438d871f1ebe0f3c1e98c81253e0f22074c01b021a03a417141d38a8e151401f940081d3060c64180ed0072190c00d8c57027a074c5e080490dea1c0c074871b00a604342e185410b7a151c2a2804315f2043c07f800f0066024c5d180a7048a527c31941d380a6074c60a804318a9074e074871b0e7a30fc0c18c8301da190c029801b18ae04f401c810f0012005462a86f5007e1ce45d1824903a51cf600d818728ce43fa074c18319061cf454c80ef01c603a461f8bc118560a6e10b829b0fc12a660c18c830c86006c62b813d0072170c2de8f5f009e01340248c8118562f0454c808907d61f8414d8632953300e40c18c830c86006c62b813d1ebe01245e0804f19021e842a18545078e25442238469190a322429684828c870f3c1ef83d315f632120c1c01b18ae04f40c180e501be2e8c5e0803f00a24be462a8c8917f62fd40bd90f48307006c62b8183070e323415fc62d187d060e00d8c570306084c1078c8b0c5630fa0c1c01b18ae04f415f81b5030631dc0ba8a990e0a190c00d810d05c5190e00d810d18ae04f401c85410a8e0b8418491310ec203fc004800f02023d7c3ec8bfb0c862e8c64580a7048a527a54cc01b1532315a15fc01b18ae043415f8c1515f230fc107873115331d7c09e8308857f1cc43af8195827a082c1844183830205f464492f91781006e08684a3032a30fc07582bf0276060c00d92e717462a648804a9b8d7232321bbc21124dd0afe0c1816502d22e8c9738c86832b060c3168c8c83070ddc61f8183185600e4026801b0e7203a4101813b032a2a6c63b82bf050e2f0402882830e2e151c2a29251013201dc0788033174603fc89042bf832a1be43aa85c90b7a0b0c15f8385048a2a646468c6717464c2c193843b0d720d3254dc203009a0a141bf9046953315042a382450492433c60a437786ee2f0454d8ba3011e006c39c8183185603a4026819519061c0c01c813b1532059460a92b304021be4398870f158a05f45578c76958b02fc23c81b6955f2e2c1748bfa9537151c2a090d3182a060c615801b0e721d0e86a824525d10dde00d871700a204ec1bb803f01223c8407f8a9b18ce059c0874377830630ac00d873901d20ddc0ca813b0e2e1c0c5d1816521fa305410080f304460b441418b3c86ef0144111801b0a82151c02181e721a60b5c1228ba318ce05c4880813318aa2fea074cc830a82151c07780e301d230fc5e08ba321a62b1460a824521a9060e0ca8c8304321f840c180ef01c630fc14d8bc0832b0f3c0ca418383060bb45fd813305ce31dc5ac80391ebe1c943a1418384321f8414182e718ee0bb45fd85410a8e2abc39387250eb21c441bb8c3f05362f040c1943b01862e8c223844b21a6320460a9485041a322a1bbc2190fc20a0c1738c770a82151c1048c1503ce0b5c1228c6706ee) (ReplayFast.packedGroup 6 0x5dc63d82f3180108660ff821917f649ba40fc5410a8a006c1f683ad0822150c2b58afb08ba111c5e48ca70f7305fc38641158b86172c2a18547043207f477b82e701f64182066c0b10b9216f422080cd022a32945d484190f71045606680ed003615042a285bd0162172422083ad07ca0fc41e78a5f2386050c08a84d10f5e1eb43d08731103e208442a816d02de2e945cf804f05ba320242acbab192600dc0b5804f18de3d7c16c821318bd20863d080ed0376121441080370832324c0278f5f0426083462f82db183920865d2804f1902073416e857707062e7a40fc0ed003615042a285bd0b9211041d683f1079e32bc6158484822b050c066801b0a8215142de80b10b9211041d683e507e20f3c043807514be470c0228543094a04548c28caf192e2e2c615931d13c605d41d98fcc822b16f42e484410c9e0454109820d0aee207c3518c5f02da106454b89e4903f0b6c7f08c1709560bb45f84577972e0b6c5ce41158b7a172422085772386045401b8bf505b60b745ce8b9f0cfa0e0c7ac4577809e324c5d2857702da4ddc42a4115828603b437a8703022915de6498ba502da106454b41158a2615dc6498ba5022a2f0a2bbc4a50956477c12b8b9518062ed408ac16d1829033600d85410a8a16f405885c908820eb41f283f1079e021c52f91c319362e9c6508c8f028600dc072804f019a1bec25284ab094e2ffc12b8c9e819b084c1068c5b05b63062058c01b008a15a406680db01da03ac5f08c4300a202447908577093e014402280911e42045405845778aee089408a8f62819b033424f4183993a05a45f240cd990a006c2b485c30b92144c0e9918300ae03348f9846f082232240c18bcf17162bd4488418380ae074c62984d32386060c2c587a50f66121464d8c8f17fe12ac268458b808e15042c5857f0b0e207c036458b808e15042a1894d1042162c036418380ae074c62984d32386060c3d287b309aa326c5e48c91089611f20c1c5c300aa011c26991c30b7a18cc0e98c530a82151c86994391fc2060c036816f00763042644c0cd00ae01542a0854310a2213442190ed12be2e2c2bf87f88163009c2b480450b86172c2a085bd0a8e18cc64480b121a645c41d3922e9913009c01085c30b7a18cc8b880f7059a022a0c1cca5183a060c6014c85803615dc64280572305321e1ef847d1f261342642cc850a82151400d83f1075a10442bb85691916323c6448c86991732142a0854500360fc41d684110aee15a48e1864f1912321c0e9918309922ffc2558926991301cc8c14c87927e19ec3fc4c858a82151400d83f1075a15dc2b491c32306326c02880571bca2f24648844b12290a0614083169907189c6554c8197ea2ebc5d48bab172e050c2998c8098ef037c2a1801b07da472c787889f18a6473c2b48bf518ee2ebc5d48bab172a2e945cb85330956320610686fa98ef006c2b48bf501be15042a283ed075a104402285c30a8e023c95987050e021be438581ff1fc21f8402a82830066022c05e80fb20b205dc1c482e717ed30fe2a1801b07da472c787849f0ad20b6c2898c3e98cf03ac0728b9a98af2ea42998baa913f227c64883e3192d314e0a18135180130fe5fa91cf179e2f245e58bb717222ed45e183e3028614cc10680e5187b12ac37d4c3782ee05f460382e918f930b6027804d185930ae6508419175d305620c92b297f7050c0a08c5c97eb00ec01b8b968fc307fc3f08fe097c303b49124bc1807200ec5ea4ba38c9e150c2a381fd05520bfa5c5cca9245a325a5accc0707ae2ff25a0c697062d2cf624c8af8964b014402285c90a8216f42a283ef092605441d6949508812c8e1138f0495f711842b54af59942112c64b4ac5826643d2557c08f23b52a6e09994209533189c5d84a6587aa4bba52fc5410a8a4f841d64a498ba6195c7984a4789564772507c5f322a515a62a0854507da15a215fc2bf193e112c64a473da3161cf425384a917f91cf664884ad180116862a08545012610e4843929483a7014c08581d28aef15042a283f10b410afe226844f191d06761f4895081d313443d4871f02450336327805300ae132200dc0cd09c2067407480cd00362f842a18c870a262f0402480df0aee1cf42998c85191a46ec92f86950d3232045fd8c8b18ae04d452483d704260afc8c1805510a2158461542bf974600dc7b08387057d1cf600d8be10a262f04084819d019a01042a3854510923b944bd817717f6492424d457780362f842e48109190e06742de8c83087614d48c0857713bd06760ce8c8700362f840b7816d18ce2e8c16c854f9f3a460a0cec4e10199060e922919e820f0a248ed40e9833a0c7c00d8be101d2060c64140e9833a0c7c6468a47015e033427e85410a86153c6428533190e03a45078a091ede204c3769073020e2852074cc8d148e03a4374454f833a0c7c066801b17c2183c28d84b9092a2fec6438a4914be26020ceca4700362f840ce80cd0a36153c39e849a8a9f01040a784df00ea46420cec54f19020674028801b14ca2f8239ec4f71531153e52380cd00362f842e185bd0a9e46ec04183eb07ce32146458c830a6e475c33e862f18ae0b643748c67229e47d40b5873c833b2f04066801b17c2170c2e483af033a145c23784e10936183e0a79270833b0ebc52380cd0a520674641860f191a)) (q (ReplayFast.packedGroup 6 0x1f1e05585a100351ee600d885f17c249dc8ff4005803602ac42f83190156006c42f84d30386086406680050502050c18287b90f8e0edc03687a510be12642428be4901b03cc97b47c78036217c24c843917ca2f8c225927717651ee6055801b10be134c0e180cd0502050c01c806d0f4a1bec24286cc8b1705942bbd22701510ede01c803b006e15dc5c94281985a0bb48e740058286006c42f80450a820a043dc86cd08fa1e7c3d287ad09aa162c002849917c600e40368049239e31545e140058f0e49bc00283b70afe24ca366c4a50036217c64784a70956327c3668bfe8f73006c42f831981b62f848ff809125290a060a184d10f521da414080ed01d62f846478c4307760a6c406428189a21ebc643923d191d033600d80ab10be15042a185450ad60f947878447075a129424c8411087203348ff8280819b02ac00d85410a8a0f941d684390932217c8f3853723ca03345d342818286134464387b3174e2f9401b8165108e01b210cc143003602ac42f85410a86151465091f101da08642b583e51e1e111c1d684a50822321a10cc143003602ac42f91f104322ebc1408ca101da134c64b804f006e1be439881b702ea1bd438b81c309321bec5f684a5171644840a480ff025d086664b804f003602ac42f8ca101da47c40a184d309322fb401c87b88387006c055885f09a615042a28bfb0432070c18c8ca919422ebc8f880ed093210e45f683ad00720f9464b804f0f731bec0e98b8a8633006c055821903862fec42f84d30a82151424c831918ba316c5ce8bdb0a6e03b421c8039075a0f9462c804f0df612ac0e98bf68633006c05582190386193c35180ab00360c642a8c5a117510c66055801b10be19f418f85370b422e9a10cc2190422084c1068c39167a303a10ccc63041e082c6258b3d183d070e0e180e5006e2fec00d80ab10be134c2a185470432318c140849917da49741be91a518fa044c14c871b286e30d2140c01b02ca12645f642198156006c10c828102ca12645ed42818386193c35191fc8433070c32786a3003602ac140821909322f9a140c1c30c9e1a8c0b291fc8387006c055885f09c2479a066c01b0a863c3c260912517fd02c600d8499015702c424f81c3019a315c0b6816b18de0b6405581c3019a06a40d681af093e00dc0b68ca5195e317c1f1867d0426144c5e580491e1903360e1849f050200dc072816d02d6329463781430a260b645e58c5f009202ac65783e30cfa084c7cb40ab838605b400d80cd07da127c2898bcb011e05ac63782d918be03942a08545075a1044315855105ba311c8d08c3307123074143824920d202aa140c1c3019a127c0588bab02de2e7c16c8a99173a2ea43278baf0d46086633e831e8387086400d80cd07da127c2a08545075a02c4022864f0a86151c0e1828117ea123c18c8af501ca1ee43e38299042e3c14045814705fd1f1e6258955188d1ee600d8045019a0fb42a08545075a070c5dd8bf50432050c058854306322bd401b87c715f6253441087b91f791f1e05880cd0a82151400d83ed075a08640e1804517ea0c6457a80371776050c44f8c2d0f8e1be4382882097eb070c066849f00a600840388f9d187e0b6c63b4821838608640a185410a8a006c06683ed075a104405880450a860c6457a882101523c3c04691cb02563c825ddc49f03fe3f848f482db295a014c07d93fa904300dc05492b300222f3c5dc924717850c663278ed50d450a063e3801b019a0fb424f81c3103e03ac10c81430a8215141d6841101620114140894d06322bd43dc882095eb2ebc5d589558a6647f218cc64f0d460c6408a494d8a8215141f683ad0a86013c0248bc310ab121c2b547b987c61ee45e74821806e150437c8ebb0e0a091412492b31e062eda40fc2110412083c60f82db18c51ee62a0854500360fb41d684110a86227c1f1856b08ba111c3dc8cb2850303ac15c81c30432050c2a08545003603341f683ad082202c48f491ef050200dc40f8c3517720f8c9b8481f816203342a0854500360fb41d6821903860a0401b91ef057247a407581430822207c5e78bcb07c62d6c2998ebb0dd63eec38182bb0dfa02a400881ea903f00dc2a192b3050e1c1438086f90e16227c4aa80c08503172c2e182b905622eac5c882811731070e10c801b019a02c42e185cb0c56319c2a887c70562070c5cc8b9117562e6c140c2870a6626a20e1d1ef00360fb431581430a8215141d684110a8600dc0e18c4718462eec29992b310921c1438182810e5e30e40db820514ca05fc6208c4908ba15aa3e3c513093d154602a881e8387050c2a0854500360fb41d68411038630cc5dc85332566212438182810e5e3094192c3870375070e2e585c300360fb431582b10afa15042a283ad0822080c41092b3050e1c1438089ab133e203c3a2870b03d650ec0df81c1038605f419287c70aa1208600d8bcb0a6621241408bbd070e51ca10cc2191906033240fca6f05020c2a10cc01b019a0fb424f85410a8a0eb420880b1175203944108703103e00dc6548219113e43b4618885516b52086959882090ab2ea42e585bd0a862fec16c82db04fe31b460d824d132d086606680b11752207c6548c910a82151400d83ed075a104424f82191043144c5e4421981ca00dc2a1854725661c14380870b043207f4141943b02fa) (ReplayFast.packedGroup 6 0x18ac5f680fb00ce104402294351f122ecc029804700ae4acc5e98be30e0a04d488742198036001424b80cd0432039406f8b91286a168657c82e2843304ec03382190aa31c1438c8112876f006c00285bd0926125c52f85c9019a110418cc54310a908662de801b000a124c24b8a5f0b92033422085430aa20edc10c8855174908662a883b7063204ec10c801b000a16f4249849714be172406684410c56019c2088045256602a40468007001e485c2c591350b42014c0858f208b43150c5ac8afb1769162e002801b0b162f0c8dd8bcc8b17150c57d92f91929154610c801b000a16f4249849714be172406684410c56019c2088045175e4acc5e7805125f23154269ccb3226a301a1dbc04f027600e403383d724020c662de801b000a124c24b8a5f0b92033422080fb07de0114109820d040e0c645ce928117310c6600d80050b7a124c24b8a5f0b920334220862b00ce104495980ad048a069c7f0829b176d086600d80050b7a124c24b8a5f0b920334220862b00ce10445f48bab195e0edc09d80e51926013c1eb8219256602a40568bcb001e091414d9217034e3f8210cc01b000a124c2de849714be172406684410c5632bc1db8c9307ae2eac0728be9027600e40e180670e0a1c0c38c926f0e5e2d6c38482130376300c18c8c5e8387006c002849304320edc0e18c92876f006c0028493019a2eac2de849714be1724220806708220fbc2a1856b15f646ec4a88447179632b460181850e19070e00d80050926033410c8bab01ca16f424b8a5f0b9211043158caf038604ec01c806708220f5c1db8bcb25661c14381871924de2d6c38482131866300c1768c5e876f006c00284930b7a125c52f85c9019a11043158219195e2eac0e1804500a20a6c62a8c33231e300a10cc01b000a16f4249849714be172406684410c5601142a1852b0432014457d829b286a2be47f092f918aa32cc64a83d712c1086610c852b0b7a006c0028493092e297c2e480cd088218b465a42198386006c00283ef0b7a124c24b8a5f0b920334220862b01f601148dd925f04322e445e78bc3176a0f5c8928213040e2ef49408bb88433070c00d80050b7a124c24b8a5f0b9203342208067082208641db92b30e0a1c64384862d18110ede8638b948433037c09d8039003600142de8493092e297c2e480cd088218ac03384110a86151c0bb817d172a2d646038bf925660a643818b5b17e5070e2de801b000a124c24b8a5f0b920334220862d17dd0336a1c85470a82434c00d8005092e0b92058c3d31ebd02ae1eb8f5e80cf006c0028493092e469ca1c806717d205bc5ee406780360014249816902ce31ba002c01b015615042a2800507e213d41d640058a82150c2a3800503fe019c65480cd0422081c6228c3121a60edc0fe4067816200140ff81c3003602ac42f84d30b86172c2a085bd0a86151c2a28219041a019c21c83ad07ca11f417381fd05da15440f390d305ae4cc22a8cbd51832304c5f88c170a6e04040bc8a4688fb15042a391e921a63f82033c0050432081c05881c3003602ac42f847d185e14dc033447d8162001410c820d038607fc10882fd00c60bb423e44c1a3d651945318bd485fb172c2a085bd0a8e0bf4606447d8a86151c0fe828305ce0a6c1db8bd5172e304c5f88bb702f250ec76c921c876f15042a381e728ca4272033c3b700ce018c0ff85410a8e2f5c8f48b991fc22fcc0b281e7048a440439781b702ee05e45dc8b8718510ede033806303fe15042a382ed17ae2e647f081e7048a47a40b291010e5e06ec18cc2ed1fc25194613837905d230a210cc0b1000a019c03181ff0386006c055885f0b9615042de854723e22fb410c81e705ae0914639816706322ebc13e91010e5e06dc0dd837918fa0ba46038177170e2f3a18cc0b117da02ac0e180050036217c8f8821905ae31cc0b385410a8e151421c90d3075a312c8f483e5070a3efc1768b8a8433018c00d8fe10fc2307c173828304120bb463e8c4b180e05e414d921d179e1c94388943b0b422eba066cca9041a306a002c01b01561264002801b01561544002801b0156217c269921917ce326c07681c3043200e46548c9124de1cc4066804502ca44940db8c0100a631541748bc902fa31ea10cc0cd003602ac42f8005193603b40e1830509a615042a185450ad60f9422383ad0932104421c921917ce11f45d483b702ca1e7c42386f8819b001400d80ab10be134c2a191e70f8e2ea40668f0f09821264600912523c903360e183050f8e0edc0028ba9003602ac42f8c9b01da134c1408c91019a104400d80ab10be126490c91e50dea059438180a9001e485a066c01b0156217c8f38c9b01da15042a283ad0932021c90c91e50dea01b40b291250e061e2c90b8c01001e005c12b80a9094a11e49474005803602ac42f8319000a14dc0e1801b0156217c26980cd0502050c2a08545043200e437a806d0e061c5c3c5858b075a020c36687b921f22e9a3dccc8f2242449400b8bff07720bb44af458b803602ac42f8537082210e42c58ba68433001400d80ab10be12648f240058386006c055885f09a60334140821902860c142a08545000a10441d68499010e1ee43e383b70df612944108be323c2129c12b8bea90430a040a18305076e3e5c37d8087094a475c0b28ba50956129c5ca82571759))) (q (q (ReplayFast.packedGroup 6 0x11043138cb08307006c002849300ce02b462385bd092e297c2e4821908820bf415881f1195d02b600d8005092e124c10c91a70306033409d80670a560c5c14082fd0aa202b217ec1ff0422084c10682fd18710c5e00d8005092e124c10c91a703461c842de8a5f0b92110406684110a86162c18b81010e1205dc38d91d30e0e12949598f0f17490c5e00d800507de0c5c64a895118090c5e8dd925f17f90a060c1852b0036001424b84930432469c0d185bd14be172422080cd027600e402783af0dea0f5c05687050e321c2414086271966497c5ac4281996a497c60440ad80360014249849714be104406685bd0b9211040c182810a56469c03385410a8e4acc0568245062e189ca4f9490862f2f3c97c8cb285032ec43138bae8433074c00d85690306033409d803900ce001424982810e36086464e8c47180614c40258cad196246ec4ad83d31ebe08441078caf1682317a10cc01b0ad20a0438e87630e36060c066813b00ce001424985350a56310c5ff8c9f1946012c8dd895b0432316c1c3820f06110866066813b0072006c5a08ca1043202aa140c183019a0a040b485350e122ffa140c0cd0276006c002849305010b06066813b0036001424984970e5e1c5c0d191a702d2074c140c4451805068e00d8005019a1c5c0c18493092e297c20882b30e12068c2b481d317fe14d460141a38306006c002849317562e54295925f1759060e066813b0072019c00d80050926125c52f8411030615a463391a703460c64140872f0e620acc5cd837717490a0600d8005092e124c0c18569234e019c63380cd0276297c20881bb05021c5c159870917360b045ca837f05d22e82140c0cd0276006c00281830ad2019c6338319034615f401c83ef008a15042a1831702a204548f482810dea0f5c64c8699063e16242c28b728633060c00d80050926125c18c8a5e862f033409d801b000a125c24981830ad2469c0338c670376006c0c185690582001403381a318ce033409d80390926125c52f8543090e15ac18b8c3918b2084402783d70de90c5e066806700360014249849714be1044109838718820f5c89642c180ce2e6c1c38b9c8347006c00284970926060c2b491a700ce319c066813b03460b0418b872f0376189c8c643178036001424b8493234e033409d91f88583068c00d8005092e124c0c18569234e019c63380cd0276297c2088baf234a0acc93d41a38036001424b8493030615a48d3806718ce033409d8a5f08220fbc327815103e22ebc62581a3075e0acc39781bb036e0dfc61b8cb718fa2f3c34c82e925f2132c26f42b38e061c5c2bb42b183fe006c0028493092e297c1f7820f0406318c612848f127e015426e8f628307170c2de8067030618ca10cc067000a006c2e185cb0a86151c0ff91e9164a0acc0fe41a3819a006c002849307de32bc64b91bb12a2134a0c1c0050036060c34d83168307070c066813b0072019c00d800509260fbc24b85c30a8216f42a186350d2a169c04281ff0436068c2b58c2d04321c6437c82b107a6060c9718c5a8563033400d80050926324c62c816925c508660e180cd0276019c00d80050926125c52f84110e621e7c10c848507a631046498c59070e05a40dd42198386033409d80670036001424984970306310c1928c5a8387019c07680eb1885068e00d800509260fbc0cccecd09bd0336033801b000a124c24b8a5f08220fbc2a18be917b203ac066856b1e1e46ec4a8844709b22fac5e9852b02f604d40d1831717b6121c1c38be503723f3c0cc41a3803600142a180cd0926125c2b5806714be170c2de93a0819b019c00d8005092e2f64075849317d2297c20885c90b7a2f8c066844117ca14d41e984850f3e068c0b781d317ba2f4c09a81c3070e2f6c5f78b4117da084493782d71781070e00d8005092e16f42498a5f0b922f8c066844103a62f4c09a80930822019c5ec80eb17ca0f4c5f48535090a1e9439a87a30eb206e40ba8177176603c4068924f0506091416041a380360014249849714be10440338bd901d62f8c0668be507a62fa429a84850f4a1cd42de85c90882068c0dd813503a62f4a0d1c01b000a125c5f180cd00ce2f642de85c3070e2f6c5f78b410c65033600d8005092e03345f6801b000a125c3138bee819b006c00284970ad22e4c01b8493234e013c0338bd901d6297c20883ef008a170c2e5854304220f5c0e18bdb02a204540668bd701ea15841588bb325660a1c3828701157a1be438581a32875070e1eb80670036001424b8bd9042215a45c980370926469c02780eb17d2297c2088141070e49bc7dd87050a564acc5f592f917650336033801b000a125c5ec85691726124c8d383ef008a172c2de854302a23bdc5eb8561019a2ecc0288f8b2336087c5ea8249132d033600d8005092e0fbc0a880451dee2f5c2b08b930926469c0338bd914be10442e185cb0a8602e4959828705621c144568745011607b410f81bf17a9019e00d80050926125c52f83ef008a17242de80cd088203ec315821917da0edc5f180670426081c5ed928117ad019e10c801b000a125c3668bdb028203345c980e5006e16f42498a5f0b9211043158bed038603ec0338411009e0f5c9378fbb0e0a0df49598bdf170a2eca366c0cd0036001424b82191726039401b83ef0b7a124c52f85c90882) (ReplayFast.packedGroup 6 0x416c4544397865e4ec2164c01d0082011432d8663115e48fc453407d8bfe2cda01ac2c9003a010c022807d0aba00d446288a511fa22541ac86570ba64ec41978345077a22d21bbc2310c890b260b88245003a010402182e5065e017418282c9118a229447e82bb06b23fc218bc3390ec90b26022934283331404363407d8bc6179444a407b8bc2461a00ecfe3003901e60258a9a80ef195c819401d803a0104022807b00fa00d41608549072e196c0cc88f700ee15f42d383b71212127415888f5094201e403e84ca835b1fcc7be4077806a066416083970caa007432d807900ee0104022807b00fa016488689010afe3dbc18b881483330edc1608397059215fc2be81990caa007432d8041008a06b41bb89592112128440384cd0f761a0c182805c86ef01e4020804500fa42ac1bb41d1809640fa0d6c2c1072e0b240cc857f0afa07442bf857d003a42244008eb5056206b218cc2b11e324222164c199003a0e5c32d82c108e60b2415883b70632247a164c199003a0e5c32d82c100f201dc03d807d00b211cc7b783b705920c644ac42c980f20104022807d1e860dda0ccc2c1072e195400e865b008201141db89410a7606642749031100e1eec16482c1072e15f42bf910d127514ee489855112764da400e83b71282196c03c807700f601f429d4551803a0edc4a0865b00f201dc03d807d0afe14ee24e805915a9127632a8041008a205440987bb0dda19fc83984cd09d21272269cebd1da62b52265cf4309bd11ce40a87bb0caa010402282c8884b0cc418e43c7847a3d0c0fd8677260e20121cbc035120a0c7c1cb8479123611dc9ae88830342214a1cbc03505820c7c1db8963120a01e403b807b00fa0164275907310161bbc7ec42c1858205c449a42c182e20b0218cc65b00820114329831921110b0646d81af10950ac62828ad483a344344ac41ada21a245a01ac4f5235900761608605015e007401a890c803b0b040b8801d12a505c602180450bbe157201ac4f514023bba00ec2c1076e25a416089450de200744b2828321122024400880b0f1e1d34771872b035a00d423c892126ba05c20ccc0790082011403e8199093900d64b289452112202c39588011dc620243a6878f09d61aac01a41ad928a13ac3558477006b00d40b8c171111500d6411803502ba21747bb88c1014a4d5c117842102e609549a48397027606b40e89046803b0b04020801d008a48fc15884a3128a13a427b84f512d2217448685d90de23f540528f7712a6195c35a88090f1e109449084090a3e3fe45b042b185820ac444542c18582010402284a100f201f49e184de8583199c160938310ca21dc0d7882485830f1c16081a110690f1e16088d2876f13dc8d6437789be1282160c1a5033e211202dc6550f9d016602c808b00b60ddc1db80cf06da007427e935d28960f2488681fb05810ede02d8377019e0db427e812d03350dde02c808b003a016c1bb8f1521260f1a1bbc37700b2022c1db890f0a02244a1dbc5050a1624921bbc059011613f49a7892106ee24bc27f894486ef13f49a780af1dad0c9633c8edc858318ac156405b80b2022c27e934f00b649cc16084090082011427e90351d5e21ac43b88870a0221cc7a1923f271221fc441887b0cc24224329857f0633201c18bc7bb0593419425042c190de141443b405b80b2022c27e934f00b60ac64a281718342217202dc4fd269e0164045805b08120104022850f0a1224947a18ecd247e40d4757893b09d20c7c47b89410ca617640c08f3280b7016c28885091225016e49085071289016627e934f00a2015c0b8805900b6248a02cc05709fa4d3c0b8805924e63c4c49884ff12910a6e02a80510b9a171415b417180a2014c27e81710536510c15888750a1621c2158c50f0a22244214dc05700a613f479e417180ae014427e805b88123b9a02cc05700a613f42868f3d1261006607a8461092100361f2941080170164006800b0012001c02d81710032441a140c66d060508660f88aa906a62a820f8c36106b62a720f7c971034a26d2056c0ad000903fe00292e7015b0e5425140918eee0012032d2210009006e03280e501be02b400d91ff172218ac14d8baf1732068c5d2856101222e5400281a3174a0e3428992f917262eb40bd84ad08e61faa048c0e5003602b48ff862b175e037c5c8829b1732068c5d2856103de018600285410a86010c4a5854b172d006e05680ed00362f8414d8c2f00c2151c2a090d30e863062030c0ed0036151c056854121a630645f0829b185e06fc028803f01223c8407f873700c2074c5ff406180c2018c06d9128803702b406f801b0c5a2f420d1c4610345006e9738005072a014400d41c3800a0e5429d85610591068e2a185452599060e1c683b4819b1d1c08e40ad81d603b453f8c67188602440569209188d02b66338a7f00a213a4033c005072a006e8c184a2800b006c033800518ce15a40e14005819a04ec01c806700360014249849714be0fbc02285c90b7a0b0410c8441234e068c39080ad03e232bc0c181b5234232c40a881150d32137c61984a516b61fac1eb8c0312a2324a0c1c0ad0036001424980450306300c029925f18aa32b40bf8bca8307006c0028493015a07c4657818304322eac066912502f60f5c18b41f1815a006c0028493092e297c10c85bd0b92)) (q (ReplayFast.packedGroup 6 0xf49a241158212063c0b1401d803a0452446c01d1f15055600e8154911700749614889803a295a443c01d1dfd221600e8b52910700748354557803a155a440c01d27f521fe00e940290fb007484a487b803a4f9243bc01d1dc921d600e935a90e7007498b486f803a3e22436c01d230921ae00e919090cb00748a4459f803a167a42fc01d1ee5217600e8ed490b3007479a4401803a100242ac01d1ded214e00e8eec80670074019408b803a022a425c1391879010e42580431c2e105c7074043883a010a425ccf119da1054675484784963e52422cd0704923772356c6571efd16ce2148f230d9d16be2d785b328d61ab241ac17d1f6d20b609b811c8163013c058413f87be04fa159c0e505651a960278a648a7b1a9429e482580763e62411c655290d20862f294228f4b180c3d24241813e090224ec04f093907c61b181f0900b151c76b474783021d1a380c0f50e01060e1e881828fe70cfc8bd43c786ca0f1a005c24d00151f9628f944a8f9f0374a1d47c781423bd23dfc18f27b51e961ff91948d4f1a9ca0547998cc61efa3cac38726c50fd61fa913a8f1700f49314777a4b214c47d5870c80bb105c97587050152001c009805c8a5b099c97440b181da02c20c2c18502660404256871123c504fe296813e8e971d2c741817d1afd1d2e0c0817f1abd1d0e1be8e2c8bcf179c51e8507161d179e2848505145d106e19d902c880b0d1c99a41f3803a05842e284090809070600e938a804b014402b80250812503a012c025129222340d08860804b179c3bb802500ea1e2c28281c103e621b41d6841b0e8614a424d87b9099a134c442441b90da13b441341f38bce070443e87c71112174c32b84030eee1e2c282805700aa178c21d8395206a14a43dc888515aa205c3e6854d0afa15fc9f5888083831ddc3c581c103e61414028853502ee14dc3a18bcb1aea12dc29441f38a6a015c028805316f2370a0e0c1c10eee1e64201878b03e602ec3bb806f0042007c95c8163072a0014a2a81a1105d07ce02887770f1614146b8852900a22f1c76b41c18eee1e2c28285f90bce1a9c02b8055004a014403a841108f20ff41d687a50f9e403c6b88d651a7a2f146b087950f2e14a420d838d07a23ae440b84a5038251bc7b783b90e9607ca3e7c4790f4a104402981771b8210748f98cd88f171e2c3bb47a580a2014c3d247c780de008400f85ed2702453ca1c901f02c63c943c247a59b8e05dc6b7479f803e058a2f3c7770f3e179c4368799834220fa2f3c7770f16179c3bb84eb0d56150428287990e8614a425b87a50dd11e7e037801f0bd24e0476487848bcf1ddc2f3879f1111179e010801f0bce058a3d2c05700a61e923cfc1a511d51e2e43881a511951dde43c89150a2217e43bb85290f1623ec3cf89370f720c7c32d87c71286179c925884911721f9444c47c78cb64f1c40986ed0ca640c427888488bcf0d1c2f347b980ae014c26c87a58cd613223d1c14302821a0a3cfc02500ea15241d6849b099a136418f86550f3e196c8a293c68f3f015c02a857d0afe4fac49e478b922a015c02992c708061ddc2f1843b072a001425b477790f214443a1851100a21ddc6b8903511f610648f98cc08f13015c02992e08eef015c02981770eb337142258dc88e8f0144029817d02f234d23a1c05700a23a2a39bc3f10756169a120c01d04824b4a2ccc29725a108967ab9009044a121c2f1860307fe4d3421d80f7072a001478e8f4905a1035e2cc8f1081373fa406b80d30922026c30292d48e6b0074946449d87ae1272388c7110f1202fc00983b48e3b0e341e8839c8b5b17fc2d6470d82fe06da383c03701ba1baa380c46101a51bce0cf81128de311a487846cd821606243ec46458cd63f4a2c5ce751ab2112c73c45678afe17dc2b3458985120a1c6f845859a9235041428d588aef15dc5c184ed143115de27584f1140915ce33591648ad7365c0b28d068ad30e1c719455d87e612ec2b9845f0795154607a91048a770f6c1cc44cb82ce487a24ec03b21810ef678581ba876f04e408f42af86ca181411e82ae872f00740458f89044a1a7a1bbc01d01f61bcc7c4869e8593177c2cd8558827f04fc254818509a23f043f542c185fe0a641804171803a014c7e1406181c6112c061405d807a105c1ec9056803b01749d8832f00c20b0432b85d31ffa1ad440387bb1fc60c140b888e5003a23bc160904b1dd6237a0b8c2c90c023dd40b842c9803a25720ccc74d10121aca0b8cff3035e067c43b4061876e3f5a022ce0319ea09346eb404388323832020c5e10081007600e83b7128223a400e885880831b9c35e403f86be0dda01ac663033100761cb817100ba0c14020804305ca0cbc022801d11b6195c80188070f763f8c25088e5099a196c341401d80ba0c14020804305ca0cbc01a801d007e0ef444788a9105a0b2432b9003014a201c3dd8fe3115e412c34088ab00c211ce33b8650877b0174182804100860b941978035077a226c4258773014a18ec9a943bd86b217ec02e83050082010c172832f006a176432b8a491fe24bc415d8663113a424c44b43978082010c1cb834505c90e5e022907f006a176400e8397077a228445d88b30bf60d6432b92f10cb63f8c45f43bd808a41fc01a85d9003a0ef446d900511450ef6022907f006a176400e8ff506ee) (q (ReplayFast.packedGroup 6 0x2a8632885c3064e50fa4a5ccdb02ca36020d5c1ab129516262c48584953746ec469494b833e252a54cccd102da367a545c16502d234524a5c1af129529fe0cf81af10f109fe2de85cb04fd29e6989903527fd299612e826d0b9d298e2de85cb04f9297e95c80b28b7716ec9e5468793aa51a450a427184be09c2342c38706fe38ba31dc6850c761a1a52ec16902da33524b1c16502d232fa4a5c37f12952416482871492974dcc4a5923712c5295e831803284e70da417f426184e60982523c5bf26c9280634a929692cb280471783791c51258e4b28962948705049414a0186fa0e0c7234933809e24ca4afc41d12bd254e0758952932b00e401d8037198d25a60028277173630ec625824d18190fa61f48fca880f32742958c9e879311b420383c8877b03ac1de4965870e0dfc6c749639b120df46c3495fa5d6257c4b0c03d0df21c1420e92690026415a4afc7052255257610582131ba91c1e024839f8076152c1ee839e81831c1c38580c09177352c0bb8db0906b20d46af81771b7d22be45788ba92b700e490049598426244a4a0c0ed12812556627865092a703940768cec92a3039407680df197925366fa837d1c09223e336888e929736b41be8dae928b0144078808a9283037c6b943bd81be03b46a2411382760ef408946079282181c70d49418a6e14cc70b449d9a5e34dc24e8d309277039406f8cba8c1714d470c42b98572182a09ec20f0279182e1c2902283d7182c9b3413d827a44bc18741bd837a07aa49cc13b036924d649a85350a6e3a8249ace990a663a4a499c0491a6122ce12488b292630404090492fa0be128a425c04b109524961c28f60924705fc0bb8dce924305fc0bb8d82923f05dc66e491b817e1c2c52e49178a8e16f497d82e28157013c055491387c6483a003c703000e029a487c5e3285d24361f484bd1213052c26f49058e3e4872480c6d50dd123f647e8df90412376247ec20b041e374a3c2cdeb040637ea2f4d3390f0a17a404a48f784264dba3aec20b24861d6c3ae871f0e72486c08e48f582664874477d2070611033614380cc91db287450d81af12d906161e98449030923a685e80a691cf239c4748d23082a3442474c41708323a1a473ce851a32107474d48e59a96112c70948e39d1a11342248d6a908b082c1078dd680bb0f6402e4045808a339442248df81f22afa46ec3a300651036206803291b70e4c019457b867208bc2ed857b0639155e372855688e7150c23945eb8cd217aa18bc22f062d236627b902a8c8f176c323488d80a22232469c5c90b8611ba468c03923f515562aa92dd24b523360259119017e000437548c981f20fb494948c582863ea2134c1c5053a01541f885551e0609a4200914c9187042c99040978202025a460c05300aa0bea45fc0550436022a45dd11d1d3922d668281651b29093612688b38a9620ca458c66b1f0d22be298852f1d2922b601e803b006e338a3e5c5050f9522ae2838503169d22a64538a4b14b613fc52848a7a326142428285011485229626e808a9137152c1ee90e6854f0a9c7f485ce91273c0c84f4833906629e2447c3150d3d220e118835f0641213e28d8805110920ce54581af132920761a38f689007024432847d38cce4e0a3c1c6550f06414a1e3c60b047a0d940fd83c71eda026415b4751867e08bc86c473b8442089c171412983f604a205ed3fd093d004607087550ea21cec38587e3002202f23c9c09525611e361be81b91f4e20b2269c53302861dfa14dc50509a504ae28b812a83e708f41b2829b03e51a8633086a102ba28da350c15d0cc225fc0d78a54819b080c88b870f017a003c00880cc8c1305e409140dd81ba4d7c3e743c1a85a40bc3479040847f1024766851725ce5012094c60903260f04067836d056e08fc11d8033025242e234ec35f0f25087610e82de80330f9c00c45eb8b2e3fdc8b093670d3e1a741f9815106ed167e26684ae82a704640a943c3842a4d8212ac5ff0bc2173a0fcc48b238904ae8558f2d043607e41e186770c124d9c44184c327de04ac0a58859111a11d20ccc5d9068613c40cc8254884302943c7874d215a1082213c3a5022e00ca211c05101e22c8a20fc59b0c5d0eae42788d111c61f4c20f88e709ee0eaa20fc3ab083e2334468842309ea230a211c89b0bb22364164859b0bbe167c01e8005006e1084447842708ee23241fd86030a2e18cc238821d04d20a5c5ba90fe8757107c46688d10f1a3b344648037007a0eac461889b07fa176423c88d90846167e3c788090bd50eae01d803d1006100c27e851911da3dbc350881311b21bb41d5441f91a2107c2cf87d389d201ec47384ef1065167e46c889b0b3d1e3603d88e6883f107c2cfc89911cd107e468841f11da14047b788130dda167c4648409075720742f583ab118517ae2ec84eb0bd5167e40b8797102a1fc43c688c2883f207420f88c308060eae27a83ab208213742cf478d8fa645443fb441f807a176427586b31192107c3c687f08d6714747aa45eb8d6620cc197833b068622c444981e51d9208dc2f5933a9147166c84848a18126058a44fc55505c5204619a83551e36204c76286ed0d621904408489d8fee3c8c78f489b807600f435048998bc21b9c7bc484f909e24e40d788dc912f17ac11b834503ca3b2499d4895a1123dc4845488f806e) (ReplayFast.packedGroup 6 0x179413b85c70c2648bc16d944484ef01f424d849f0bca173c11a8877074209dc16682cf1e023c1417d42778bca173c13b8abf21ae02049768f010d2e0bea13bc49f04ee0b6ca2286890ca134f61bc8e7b1c1214dc3168e789a6f10242f387b09a673d4c59b85e70ef534c6751852f1d5134a61bc8e8094a31024525c8ab114e294427f8a4a99e7127c2f281090f3e4f3c30185288ef73cfc74f42818ef614ac6828d290a3e33cc676849b20be062c0c8815702b634c443f8281080134c62958d0519da0644697c5330a6a392472c837f0c5a37f2694c77b0a56341424f85e51a4d342629983831c7925962998535070638d23bdc77b1a12179443f89651a5214a430193cf0212127a694c1911a51259668485e5093e2594693c5290c062c1e08493ce92cb1dec43f86e91a12126c24f85e509ca064469389650b9e4cec30c8b0692cb171c11a8d2f10ee0b3416783a11e0a14d44b24d2fa5da1a5c68c4d2789ca18b459b90d704ee127c583c2db1a3121fe43f84ef09da2c1a43fc9c909d6275a3bdcd090ef6349c43f85289a4f121c96b8d27269934a629983791cf9349e2e3825d264521fe0ab877b1a4208d47778f65046a00c42f2861b10fd1dee2018d090bca1ba469385290c06121c96b934d24f209743bd846e9a4f3424374818b03223484140c5e5046a3bbc30c8279038a0a02690d08310ed34662998385070637da684cc570dd2139c24f810910eb21d434693b898af14ac68448df8a6614d474848378dd239aa3fcd3a5163e29dc1a189ce8f633a7c7548591028614dc74b862d0c4e185c70f8ea704220f8c3d888df1a3d1ec601b824b02d620dc8e8477b88ce165c62b45919d3e14dc1c28e970c5a387a26ace6302861fe472e862d0c4e3804736837f04220f8c7a684d510261ec4376877b2006164268ac65722a534460c890709a1314cc7524d058a66398a67cc117023200cc633906c99e71ba4676c5331cc9339656993e7163d338e19a83331405337e1a08335137933764b98971130225b41aa93af2175336e4be89810afe25fa59bc617166d33662f28f3699af16fc2e2863499ab00141cf878b182d33468858634999f2cec0528a92835706ac6664cc98bfe331e6449460997f110430b85ce997b001420e8415174d026e07a809a966f18842e747958f2a2cdc9b94cbb8be617e49cb8eb316a132961fb83f30c653246648817902ee3562648cdbb02fa34ca646c60308e9322e1f992d899130fdc1f98636990b00141ee83d1192d320e2bf8fc4990321a40d0883898fb1624446863498f71dbc9644c77869a319e16682cf0115317652a8ff914451f9e3f3888314ee16d45524c598c0a032484d440f8b8a103c52392090c69315e2f193a298ab0d44a0b4aaf85122aba629cec70d39313e01493de9893174c5064c45841e3ee2621d01d052d16260288588987f05741a64c3d8a6230ee6d581651a490a868bc85350a563a7214ac2950542173a1aec35d1b9605dc6bc48f59bf636c447a8d8c978f2f1c6c64c378a6206da618c769077130b688f8bf297fb2ff4a264c2b8e121c543bbc71f12611c3606f870c8cbb03b43bb405b8cba016a455c509115507e630181f88bd717842f54609826a182208ac099022930a619a945c888b04cc2224bdf831a2f7a54dca9b184524c6099893084e719cc139495d841e25722aac2210aa909562a18254827304e4a13437787e60dda5ddc60528ad2b6e32e908e86bb05ec0bf8d328433390c71241f1843207c41ae835715b51c4e1a9943c857b013c0248d68845307240e3822881c303840618713057915a62b48bbb1c15309e0c89140984717242e1847082ab05543284c0193b2272c28289ce948703ac1c3820f14850ec629a83b095172a2c600405d81ca017260dc26f1dd202040f34c198a8a150c2e485c328a1304e09d810e981b050409a8db28023004415e4c09882a106467c837d1a113006667816d1b392a6654c816502d2345a443c0f520a11e7e3cf888697ff05b46794bfd82fe05ec69c48e391c63a247464bf9869a09bc1714be182d22f825fac0e501512fce954938697e3337c0b28d8497d3063406c493b81d624ea5f3c16b02ce335a5f2cda517ca05ec4a54be582fe05ec0b48d26851f3f941474a7d866e0cec4cd8a7c97c736c40bc8e0a97c305bc6cb4bdf855203625eec0df01ca330a5ebcdb1218e36325e3c16519e92f1668c81651b412f064cd8989067e27125dccbb91c4d2eee1be8dfa887b183c24b843c977337a42b08e12819b03840664bb5853e3dea15cc2b920460e0c6fd439781ee0e5a5d0c07500e2137a5adc2d90d3d2cf613593388fb73cac3ed4aa1a8fa389a2c4c0f3072d16162c4858516b63822060c2890181248e4918b3d1a6d033609b80cc929b1b84550834c8d0b1a144a64b939e720d3252eca5d1b4e05946904b8b86660d0419e8a6c970b39fc1be8e3e96f304d44b04b7596ea05b40b48cc885670acc96f496392c634a25baccf102ca362a46ec5bd0b9210ea221c5bd0b92110a0f7c1ef1379100620088dd11b52d86193834c96b70a2c6f34b59846a22125a9ce690a96376a5a7d31324f924ce025893296834d3c8cb4b3d82f635f259bc37f1c612c965928333068228aa592ca25067628ea57dcafb035e067c5144afb944a06845694af5833e28fa554c0892235)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399c15183551c9606242f38db71faa12a482f8a87197609da1d0c3551c9639845b183a10a3e399c0c484a91b6d0e865b183a116a900b61bf81df032e03042c7802d15c62bcc57889bd15c20d0478f88130dda42dc3568add20822baa016c37f0b1e077c0cb80c119c620dc0168b650d1b2d5c346905f09351a3672a807d1f6900b61aa8e4b005a39aa2f3c3551c9606246148db709522d72016c191110a139c01688748b1f102428f8b5919b109de2ed875083bf065c060837f03be09dc5358ae315e62bc433189bd09e2094c56e8a9f2686188c1d1887684ef077c1bf8277032e03042c785e716ca15dc59d82a3206a4d0c0c8815702b6062c82f83a30066188c56183511c9236d42558e448c4708eca2c45e786aa164476590350bce176c18b85f9165a13c44f545e7950213c44c9458f96c62e0c1d082a316a90e865488355275e1b3a0efc37f04ee065c060858f110a08d47a981df15c62bcc5788ae10a1639bc4de86e909e219ec26a41df86fe163c0cb80c10742077c2bb90351675077e442903503be30a44fe84f116650e861bf858f110a08d47a98277032e03045b18b8316aa0d545a68e4d0d9e204c76283a08b1f0dfc13b80c10a3e163c5718af315e22b8478f88130dda400c57589bd09e2410456e458f832e03042c785e70aee2cec2da904115862ddc2e9945b1fde0c7a2f3c58f09fa09dc9e081968b47228c4fe458f86fe147c13b819701822d8c5c18b5506aa1b3c4098ec50322063c9ac8f8115810e869ac93a686ff0304244837f04ee065c805917d1d960e821bfc277032e0304294860306fe2b8c5798af114524ca440986ed20062bac24f85df160d15ee4098ec50dda15ea1bfc0c1032e09dc1bf858f22fa164627e93c08b1f2d8c5c18a9114b21e64501437f84ee065c060837f20163b2c8be84890743229c9e0437f84ee065c06084fd0a52102466c930f04560dfc1d0848995f626f21d0d3c122f90dfe5b18af117062964560866318a64e1213bc0c1277e065e0608b1116422c7c13b8ce5106e0dfc0cb8e670a160a8c58641979cc22c845698b110a3e2c340cb835f154a0e847fc8b1b0766395482f83cd079639447ea80310112168c58c81e716a50e865908ad31cc2147c0cb835f154a18141a785e50b6a0b1c9fc4197961a2c4472586cf032e204c6db86ed09561ab472a8b1920be3f521bfc837163e2c845698b1114660d842878e4b1cce0dd46798ff914ee2c6c2ed822f0be61d9213bc0c1163e09dc4e782bd89e240d45804277818209dc5698a77163e176c27e8ce516422c4433182bd0a3e2c342fc89cf09e22c048208d1516310af627e8b1f164228cc1b0876684ef03045698b21163e2c443318ce509fa273c2788b010b6a2a941af869d1d8e1f9a0edc5d92521030613b81db06fe05740608489057a34c42478f4b0b22294459b42bd84ee076c1bf80c1091205742948603074245dc4cd862305790e8630183a11a5221cc1c286251c450e8631082bd90f60e82060c15d1cc2179c29b814309ca14a47358e5b166e111c243845d08c618b4313832b2616395415e8d531bfe39a47258d0307aa0844060448986fe05740ed84891a62123c7a58617166e3bbc69b448983b6122444d917689130dfc0ae852903b609dc243930b1fde1ba47518d2302d6273426789d486ff076c13b837f0bce0eae2c7868c86ff076c13b83ab0b1e398441b85371cb639ac3168dff06fe0e1c7258e2b032212222c7cb8b17810eae3468e61106e050c29b867b1cb639ac31686271bfe39a4075821107c6163c1d5852902ea06440c5818f1c9636dc6a982890096476c0009046875737fc108867b090e1174231930500fa0af468183ab208e439c1248ded0a923c0c6ed468d8d1a29f4534834315b11a364da898b0672275a2f3ce610a5e399a244c5290912122c42e448f8ef614bc2988e8e850308ec59b41db83b6315c247888110fe0a020edc1db02ba09dc27285290c061ec434685e719da188442f8d2e8d1b09dc0ed815d0a52180c3d888df1eca1ba47b286510d1a259246fc27703b6057429486030f621224245887f1a12127c1888f0490ff1ba4316916b1a311ec643f93430746090477741db84ee076c24787b10501220629588de891f14ac682448d891e123404541db84ee226c67687b11eca21fc24f9343090e123c08b905f0a5222040ad840103b60c4416f4a4b810e43ca4cdc3850c0d1ec64cd8bc1067a13bc53645e78a6614d472c427784ee08dc77d815d0a5233e469885e71496164473345e79a62179c73387b1080634ca67cc2771df60574294889b18ad0a0681a887e84ef091414082771cc220dc0a185370a5e19ec72d8e671cd618b43138dff1cd203ac1f1858f070e0dfc71590dd1c9533ce29493d706e9163e10882c50eaa1f142c7855f26060eac9378e5484ef0a046798277113634a40c88d3091373fbc37443a1870a34f213bc28104ee34c427283a08d2f083444d43a184ee33cc14083a1110a08d47a980c5059a3aa21d0d30f04ee33cc06283a1050206447f78ea31d020d7c56884cf15ad0e8654e8aa70676268213bc28104ee100c20483a1018a0b343d843a189ca09de679828104ee221411a8f53166e03143bd82cd8a0a1404585427799e6147c374849b031606440ad905f04ee127c2f2908320aa33e213bc15b093e) (ReplayFast.packedGroup 6 0x3ad440387bb10121f5458d8b111632129c7b745aba0061abc2ed8832824b15340ee914120ea42849bb8053024a166c89e862918b20d34449454d867611cc5e0854d063e194c2ae8abd0be6162c41b92f0894f15fc253947a8b17176c2ec85d31576299a2aecbc1067617ec1af8231273e1b2440988011d8a1ff22a6c1dd0cda41d49bb948f0ca1129e253867e83bf195c3e486ed0a9a525c35a41dd9fba07745028693063e077c4e785e102ba3afca2489bd0f6227ac1aa8ad510260d2c55241df83ba28144e781df0be61d92238c5ab1e4d10063299157217d095632d86d283c308f49f441dd82ba07848b181dc83c3057412a877b0bc21a4c15a8ba1155213dc0ab815b1ef218a4238840103220782238c497029e0b74925888905a24c6c206440184aa1a4c3bd85e11ef218a430c8ba110d613dc57a82b5199a02f441b84df10de052c0f084e50b9e0a4c17d41e1817a221453c81e1256909563bd8693056a09540c885e1289213dc0fc8eaf283617145008471194a05440a78a79113e128a12ac77b0bc21a4c15a8ba11552512427b8f7912424af412a855d150e4e0482f848d02a2100212ac9210d260ad495e815b02ae1dec27b94490bc20cbc5d08aa92836256424b814f05b20b7426f929711122804652887f081a3abc12a8605039613f40c7883703d2162c48f8a93199e2c8456182bb19d1247e48f868518122cbc59685b31669247e48f8ad28b171e542c58b0c92b302f42518ccd09be20dc0a8860528821554171492186961dea41bca5112411dee0ae81dd8d260ad40ee86e917161dec95e834d1a0e05b441b477b8dd217944ac85e70c1e125c0a7877b252e2ce64cd843a92b317943748aa90ef6314c76494390aba128c21888cd999218d23bdc6e9056a43e45f9860f092e239c83f8b3b16022b7459c8c291665100646685e302ae056c2018cbf0802071c171455d8c1e125c0a78a010875077634982b5092a315c0ee877b257a0d342b541dd89ea315c3498495056a077487c8b8b0ad507763498ba110d6138c987831f03ba2e0c5798b3b15861764a2d8b2083bb1a4c5d0886b09c64c3c15a90f909c2315c24a84931552294483f8d0f21ba11cc32881dd05c6256413282710aba331a62bc6930dd10fa60a783e898a710f45f94a5194a24e449cc4be18c0a0b1c9914bc18cc619845af4aa59d8a4e6a48fcb11154a198c48f4b8ba71a2c7c19d8ad28d271a4c92f8c2696bb0cbc19b83331e8a29da5accd0702da39aa5a9c69b111d247e48f869c8d273d543494b4d97d605945d64af5a87203dc8a790f8952337948f941dd869a07741714a7d96222c842858b0c916b29f445a4a8fa73e247e763888283bf280c50289f10cc605744de81df278220443d884e905451a4e5488a8f22722a3c48f86930ca12a463458a8f0ca1179e5f085e71cd52a3e0578ffb10d52a1e201923894fb05ac0b38cd292cb2b8c4b28af294db40d487c4a0199ae280423840ef8b8603bc23a4a5195a62c841af8aa4933716fc2e2862e92df13dca0949658a162b824acc15b02ae2214249840c92432b0c590835115e5216642c88da923f19b434f491ba09e22fc34f48ed840a083c6f448df94c619420d3c1a705c92336002839508851a8e32786a2908f083c42347e7838e517a1e4c3c90fce4bd2238c5bf0b8a18ca1e4c60308e24bd42cb83c888db11ac97f846c9137121c3019285236922061f888be852b0a541ba46918d22194243fc5c10b8e18ca1bcca8f1c060de470542cd859a2c5c27f8b0e90f73a0c0bc8dd090eb24846954873923e330242fcd5b02ee36f23d8c7b114091f9e1f5846c8f6327c428589ea8f3304243cf450d914e2d9452d850d16ad1d463a8877b8ef60d0c19d8a6a8ef72a4419b8af08ecb11cc4ff475194064b144c946d38cbe2d922bbc57716751b3e5148a5b14b228743238a2288f7446446686eb0e1e000c23d46ad81f21ab4982428585120a1469f468d8d1a35d2356d06f22151a3629b8d6e8b27347c2978d1a801b00342c98f0e8d0305ac0b78d228bcf2f840b38da8891f03e487c4427891e14cc213459181be246a2c7c14512b113564b7836106c6267a247c4270a6a39da213ce7b0a6e39e21d0c6550d0100b6048802c86ff0c5484f8f031f450bbe440848e805b3da401642c9862a427c33693d2857b0e0c1bc92230d050a060cf84f1147d07e60c8903483bf338c77841979eca45da060cc571a6100b6060802d02ba05840cb87f903be07e415e852922fa229c7338e6f0dd219ec14084f1033e135452642bd818200b40cb81df03f21fe40b0815d08120af48be8281033e2934476866304a6288ca2a930b26aa28fa15ec0c1005a065c0ef81f90ff205840ae828109e23fbc374822515e90a064c98a0513e225ec99488130dda1fcc801831f13fa127c24d842703c20b220fcc15d2015077e3fc815d163e273c0ef852903f23fbc41b41f989e22c0448792d7074609020cbc02d02be05840ae8efb0a524c4c0cb803283bf2c445908b1f139e28cc28782bd1ccd065e44581dd26220bbc16f402d8182065c0ef837f005a1b4c0fc8a6b15c62bcc57886631cd61f744de880104a63ad454f8f1f15c2102428f8f47050222120fcc1df0182065c01686d3106e0dfc1d08b650d1a2814204851f03f24f4495e8ccf1a050e8673083a10b22)) (q (ReplayFast.packedGroup 6 0x1d720edcbf3021213f41ba87f7185a13949e78835096e076a43ec4e10bca21f40c781911f02062c5f982d905ba09ec3b2823505f611cc4a3487d868a13845f982dd021209ec2e393ce8f0b23b43c246ad8bc6334431a82370d5920de31a93230bc64c2a3fed333091e08dc88547f79ea214a23facca512111fa637486818d022d620edd169032e444c0ed47e58f16335464b45ed8fca13b42778a4083b70c7c2f68a3f14b2076c52d47e5947e13c452c41db8bf6076a3e8c02902fa33322f6caab1582288c2788c90805317b44b140278052007c013823910f91f263c58c688b6713842f3439f886a4662021c9530b66010c1cf47b18bc64e023cac6350c6e17fc2d3479382d233122b6c87f0ada503a3bdc10911411db670a849926991d9698693c88e5703b4957470783220cb2369d2e70d6b2f9c2b546a782ca368a349cd8d02d2388a124cde11c12092468646858b823f9a33fc60320f218d2324cd0b1c0e09246ef463d82da33f22fbc3df07c238ea2f7c80309364fcc26245ed82da05a465c439f97fe05b4670839f19d517ae0b68ce88ba32abc6a745b39a92383c7108dd300861c1a2d8c0f90f2516b630b86ac8b57105c643458b80920a248234139809604e22bbc5ef0bda4c2a2b3cd9302ca34022b2c905088915763ca85350d09153637385ff0bd50a6e276829a8a7b0d7c63d94168a1711e45c044a78f7644342be8f7c80b717dc02d44718a3e40d220fc5df083d038614380e088b3014402b8c8c8843339c0b68df8879705b467b43c9879236440b28cfe879305a40b68cca875317d41d987970faa11643b68428874b166c44743a191020bea0f5c6530cfd04a633b81eb02510dfe32d939e862f0cec278847083bb3bf41e540c99fba057418b85e1019207741bf831f1d7e512427b847321b6127c4ff857d05ba15fc6cd89fc86ff1b9c850431782ba0324501837f1326176c4de8849140a273c1aa83170c8e17cc2fc89a913fe04a44f5437f819226f41bf8ce3139d0dfe064884910d626f45018a05139e30a49e089fd0f6241fc2048cd9074a08d443b432386be2a3a190c86b0b6909561a3914e819f39946dc84a91cdd03260ae80cf15e62b8c45c80c903ba512427b849b15c2417c12a904121062bac43b8f1f102e1f5403d831f291216b44e04255819e0324579944912ca077427b8ad3093e2b8457188b915ba178403d8ebf063e2b5440b874d0faa47d416c82dd14d64de454f847306da4c6c4e088850852062c31e40cf864202bc5b2894901921784067831f04aa0774a2484f709363afc24f8b2116ae2d7482f8323206a07e41d4865105b2062c17d8ac30cee07a49ac8b7d1f4a10a2191d44916ae178427b849f1d7e1aa459d83fd23ea2a4c667930b045e177423982d916fa14fc2fa83b31d72344c67d87d10cfa1592190c0c90bc20774a2484f709363afc24f8b5d072a0b640028321206a13f476f9035031607e423988c105f60ea40f4883715662ac42d98abc864303240ee84f709360e5400285e1093e3afc16e82d92892417c5ae91f5019e0c7c12a8cbb06fe18141b6931b1182221427e84e50d8e173c40b881304563b1419183210c920d5453b8b010d4e2c321bfccbb106e16c478d881710263b144418a6715564f54558410d8a163b7a067c89901932e2c1e4810d15e62b8c3318af106da032418f86e90ca616ac4e085f3074213f44b29011019e2b747c08a6b069a4c92064c36d11722b8c0ee866d1ff242849bb9007138218a42be859b227a189c44e80c918b20dfc57043c9821a2e2c54f8af315c6198c5788ad32752094c4098a6b0dda400c57588a31d920c7c75b8adc87270e941c98edb075e15f43f443a195c60c7c0ef8aeb0cc6454c2ec905d15b9077e33190030ba6202440391530faa1eec253410d971604345b181df06da2e0c1d08473163e1ba41aa8c7f1c9e0d347c08bbb058e3b2498781e524ee291a1d0c36d12862d8c0ee866d21424ddc7fc90070c4e15f42cd913d0c522dec44e80c918b22d541bfc3c9069a0dfa0efcb8317162b041af8663151d04360ef834f021a0db4561823108420c7c32981f907410ea627a86231a41077e086847316fa2d9419d854d063e077c302853d16ee177c2ae88090faa1ba41d480cf1f020d3482e8ccf277a341a1d4c5df16ae1fdc2be902f1db60ea496d453d8cca174c801857f1012201c3c187d529122d5c0678f810699077e086854d063e194c2398b7d06762b0c11886e9106e393c1a681df16ee3b241d0c5770835077e5b2866503ba174c2bf853d03be0c143fa83a08a7b17dc5b28665200615fc29e880907f61f54a41856729120ebc0f48b5705f6147c0c38c8c8abb0c7c75b905d167515360868421815e3fba0b9c34d213d0436239810d069e0cec1b68173063e194c2ae8abd0b163cc20b9c3151fde04967ce886a821b1534092833b063e09542d5810d0ba2176c2ec85d30dd205cc82e8a811f020b1c11981e527b905ce5dd8832821b0cec18f82550b56194c0ee86af1012200475a810d0be63dbca3b81730bbe150427e833b206a29f458080cf26ba18442788f8108ee08ac2108a7682e70c7c12a8692821b202c39588011d6a2d7c78f8b51019e3e04546935d0fca0a8c2438f0f09d22cd425080a5021a05ca2d5c65326fe07ec98f93f50fea1bb42d546939002) (ReplayFast.packedGroup 6 0x46405e87071a224c2c2e3933325d220dc000914f0dd102f60d581191dae02f427284e124f20004294860315221ff4098802c817b000417084e1017904660d581cb09c2024c0ed84e50a36032408c92e915ea2994374861b03fa084208cc1db0a36032408c809300023da437482111912137a108c49b254a065a0fec497056a297a0edc0011ed21ba42f341cb83560004270877b05c202f624f80bd02a208420d5c4e100023b0c7b487e882b30c7c49b857f127904c625b83e9281e14a2021c159292220ca000c00100861384061410789c2024207ec5c30b7a09ba061c64f24be200a021c04305b20004030c4e1015900c62e185bd006218c2021c0430002193c03086e312020bfa050c07500e624fa030c0010c9e150c2a382c10002170c2de86310c6a29bc8774043800200141ca85c90b7a010c03082d901421ba431686b908762cf48d340a197de0594a1c8bb080c30004a5680438002010c37486b900c2027e16c80ac80c3000402186e9068e170c0309441013e193c8d7821b0601027e327854105fe0c041ba82a90ae2086c469893f0a520fdc26440618002010c37491f5068e1ae431380610002189c041864f0a8246bc7ce830110da3c0c04881ff0102006c8dd8aa9239e148ca0d841119a9020e09a814117ed018632782ff015e193c2a0834f06ea3e7418081f503d23c0c048800510da0f741ca8917003600f427e91bb07e6053c8e7808b01f20bf457d8061034206a40d78a1b28a6154a030c5410a860c7c85d881710261f547628775151a1fbc41940438b8616f4318863514de160487740318b0218d2014c2ff0fea0bea000ced7039600040c7927925f20ca41a386b7022a00bc3ef84e50fee1ae424f80bd09464e0426f83ad0b3221fc0a8889e801b503c2b6929910fd00061bd834703961ae40ed800d28724c2c95e9333077a452c041807f056a095c24f849b05b20b743bd865102ea064406493d1084e181c82f82fb0ade157449a8001020e14d42998e34801b0dec1a381cb0d6e1f7c35c81db0052126c24f82d905ba046412b8d2702ea0644064803100c23bcc30991130c3200342ae8607126a254421381a90086000408382890a6a3532030c19104ae07f42e380fd074218ca018c19102ea185c316862701423bcc2ac803104860a0c0d781a9008500c61f68031004608a424683ac808724ec021893b00c2108422085330c7901864ae821706121d6c38585eb0a6605b467740438ba20c841e5402986f60d1c0e586b70fbe1ae40ed8aa9056a2e8404f817503220324014810902320fa424b8793252e010c05080610819010e16e82d9065e186430281af087a497c27e804309da2b345848edf15450186a208ef304760b42014c19102ea2e8415a8aa924be00a405e84df026205441e481ab0c5218b430c82d114ba254454c80a1050601240ba81570a3e3bcc497823b1516295c03081e70e1e265447b409f8fbe1fdc13a80bd0946137c0a883c9026200a4272802f189e497c29487f7088e180c9a6809f075a090c2a482e30506155452e821304c61f440d5862d08de254454c928701860f842af870f0f8a16320d5c1ab07910a5652d8a2906aa28ca131cc4f013e090c141829512762dd41c38216835706ac131437b83960ca63ef86e8850319cc17f4249947228c42678a3283973b5c0e584e10aed072e0e581db187d072e24e81db039650e43bd930b257a4ccc27083ce8397072c12484e1276d09260e5849d0232095c16c81db04e60d320e5c4e10aee1274270858b05ba0b640ed834d0652058427085290212139408c82570eda1fdc124856922d20dec01281cb032e0c7c8058281170a390433e8ea28397125c1f4940f10b24e3c0e542498eda042427285f70c2a065c24b83e90492503c9c780250396216230ad2f90f26189430e9173106a24ec2f687548bef2c7c5808a7709e251d22c5c1db16c215de2f086ba888b4314222449d89c2127435d857717e512760ed834d17e650e498592bd26660f3e04086ad0c6e17fc39b933686f7185430f4249829e3224108c4b709bd041e1088933064205041bd82890eb61d8424e871f023a000c48980ab1acd000649a82110d1a30341448107042e000471b85f70b15010e24b814f09be0fa494b83cf126622b449d88fd181a010c7ca9453088209223aacd231c823a8c3aa8eaa8feb19dc9b082e28f2712dc3074755806e163a2f5ccf10f9e35222e8c5eb1c11110647e85d119fd0f2e1e58e308643050410b4263805233345ba828904c6083c007810684eb171c2e08b06842f083c1618fb3061107f617d82170526072423981fc84df12e43fa426396ea083c666893b0fa200a416181070eaa023c391882d0f26252a0edc34b03b63b0c37441db9d86076a008c0df051200420edc4e104c60b641a581db04de09ac1a28245065e13f43bd81750322062c28d8569019209d422084ef15b22cac76f88eb06422a9a131c1db04c6146c064834b04ea09ac1a28bf9062646c431b9297032d09d687c848f056a065a131c1db04c609d476b87f683b73b0c0ed487d86ea0bd49f64441910239020edc4e110fa096c13282c70bca0d2c1a28245065e13f45f982d9022a076c0ba819103163bcc2e2861b0882220c28d80c891072fcc0cb8e39092e239c44084ef15be2d1c76f8aac9103378c6e68e81026a))) (q (q (ReplayFast.packedGroup 6 0x8442a18545250e1a54642869904c6004400282290036020c6318baf18960504107895e810700741318211013e08a417e801b020e13642a18545250e1a546428699002219ec002803d0b92139c289925f01de0b7404189610d2e2e5a04fc01d0c9e027c08384d90d36084407f84110a86151494382dd024a3264002803d0036498c0a08c6481ff084416e8107029e1a6c8c685bd027a0fcc2a1854509b24a1c002864f0b86169463e80ef19320f4400e822900360494083867b0b92139c92f808301fd098e00e85430a8a041c26c92870cf6001401e8c93188e006c02783d104c61a648d08c4518bd04f62e185bd027a18ca140c005072a23742e484e70a262a6c41f886b0a51098e00e8cb0845347cc8c14211803a02b204fc09f0d3d04f608385c30b7a1a5431a401d820e1254327801d042204f4315862d0d3d04f609e8107042208a437284e908ee136435c826309fa0fcc2e480af09ba40d4140848b08b2070404581e306990a06a0d88a700de21aa131c4cd0022095c37280ae84af150412b85431ede281c4ff89f5142214e433186570f79095e40988190dda1bbc29c939c84530074171413d803a04f2108c01d0b42084210bc13b042d08462de85c3042218ca10bc14117b5084608383f70d2a085ca1c81070c9e138426e85890421085e083801d0d2a04f2108c005194632d45e88bb107b2105c3cd413da31a004433d864f12aa2fbc09e8c64803b041c008864f0a82150c2a2869902a21a6c16b821107e6007426c8fe1250e321410b92e70d360b5c34c80438b9616f413d8005072a1504021421786ee014c428884d0036287c0e1807917d90846083869b0d3209ba0e9c0050a822e7c60888b318e5073e03a806f092104c600283950b7a151c10f92fa824b08441c48209181d03be02780491785030e00283d907b6326a030c35906c625ca008c107000a0e5432785c30b9215042de85430a8e151403083f301de004406181090a26125426c81250d321a5431682df11be4bec0398081006648ec205925f0591049608380ef0022030c24a8680818703bc8c187b9020e03bc03085430a8a4a1c07c90f90822006c8c18055008e0014061852d0c5611f409280c903521f92092ca7f1902235a061c0ef002201848c180730126074c07c85c30b961fb480c82db039d004608380ef0b92125400880c309cd004600285430a8a041c26c928701de018424a8011024a0f4416e82d9007a006c8e7808302621a54316822905fa085c37a87410e3908a65d7816d195d085e00283952832152c0b68b96826303bc083801105b2020c2a1854509b24a1c8e7801b000a018424a812507a20b7433d864f16b618ac8c680ff11fa0e240b68b9c824b2e940b68c9281ff001401e86f70ec60c3c61c85531f29004608380ef00c213642a18545250e001407c85132306259c0e982d9287243e480f8055048a0d1400d8083082204c43bd878b02ea03240fc8bc3182e310463c81af002103be03080ef01fe47aa077c0ad01de1ae42de8f7881df138408384d900c21724092886b00a201bc07784f52835049608382170d3204942708b4d0a861364030864f0a8e42d4171822905a22532114c5430a8a041c26c92870b86172405788a708ea014407a81c1020e0fcc1a681e31149085e09284e1169a01842e19039015e041c26c85c9042e032443585010a0a01440778910842f170c81c80af0a86151408384d9250e0fcc32785c9216a229c23a805101ea217434f873b042d04969738061820e136408380610b9204948814157995a14c464e4125824a041c03084950186309a092c10700c24c7418586990a262a6c114852880c3041c26c8061020e055c34c812482af095c0ab8b4d020e306403080c90b8640e40d782cc84af041c2a085470126095c185415784c6055c03042578d320b8460d82e282af00141ca84e102ae0a02030c10709b20184083864f0b86150c2a38c1904ae47ac8d38b4d216a229c05790390dbe1a6435c8b6105c60b460f18b4084af041c0308c190a861514943825721e20b4434c81d3064202bc194808114d90ca632785430a8e2d02190d1cf0106006c00283952406229c64f8c61192a32cc5e68c050896084c0bb847a85a3018408385c320720b44057430b84ae09be2e185bd0c5d095e08385c904ae440c08386950d36170c2de826e85a33064160c8a71969095e0838695000a0e542e485bd04ae0b0418580c905a2125421f86bb10d632c465e84ef12150c2e08386950d363eba168c107057e095a160c1070d2a1a6c7d7810704ae0b042de814f0d2a0fdc32785c3092a045c35d8513153614a436d86350d020c9c0b1801f18ed0b0608382bf800a0e5424a8117050323748c0426f85c62be431a425784ae098e27091a684af041c05684dd09ea041c34a83f70c9e170c2de91f3072e18d2083c065020e095c28983150d460c2c00283950c9e17242de91e7087e308ca4284c301924c7439e8a4d16922cbc15f949d02f62f3212bc10700ca193c2e185c90a26460c0e9807500ae2c7439e84750122249c1cf91e68477088416f413182620842114c6d50501086e28085051221085e5d190ee84230e2461c41fd994e326c92c8bc883b72ea40b58c6c83972f640b28b9a8357170c2de8634826308241018c0a817b3b0c05e411984ce44fa05ec1ab0002) (ReplayFast.packedGroup 6 0x243c8f640af800e00141e883d9192632748dd81a3033a0d745e580cd1805027e0038c33009a311c002803d1f2a411c122858321860072046c01112ad01a654b801113c9019600885410a86241c481857f11fd017e20a84848087001c002839511ba170c98590f901ee010a02ec10102ee48d2021c28125d900c60488007800e1384005c0110142015c029864f0a82150c58e8ba10e7a24b44938929125615fc914400789ee0194005862d00ca1384005805d0062479c003805f17f6004400283951592010c2a085470a8a01a486981170a2600cc123808d0496085c114406980ba0b7a02fd1e7002200141ca8ac90c9e170c11186e90dbe0dbc174805f0ff24d0486880f7048d017e16d805f04fd019602e80430062001c270801104de4b9c126806480bb002c00382d9008600c4270805d0c5a0044032d1c9013e0c7a02ec011000e0b64021803109c2170c8f3831f23921ae43748b930022002c00382d90086151c2a1864f0b86138401891e7063e472435c86e90dbe0a6409294650a8a09ac0848513295a00cc4a8813d011a129408340438062002c27080110b861724314862b0ff60fac23591e70c9e130c2e186d9015e03241604031892a001a005c4f70016172c2de804304fa00c4108800709c213a400885410dd2125402e81cd05b63c0c91581fd0a2647bc0ed405d8b9616f413e854112d2074c99583aa8063002c00384e10b9616f4021827d0062189c24a80c323ce144c0e08751048d00c62de80430022170c018863504764db2021c00b000e172c2de82dd04f6039a005d183000f001c02e800b23ea069a005c05d05c21384003806900ba010c8f5800b09d2004400283950c9e18b456486e9276621ac0e082e9170e091c1728155039a248c16881fc8087002c137806504ae2be4021405d800e5194171800700ba002c2e185bd01ce1ae4131862e81cf07041a6405d800e5194171800700165194131805c813f32d42978caa80bb47d41228069000e13840088005007a0e5432785c30a8216f42a18ac90c5e0b1ca5486e910d61f8487f91ef27660ba44a8809f0dee1cfc073805d12b6336c5f5817f1765039e002919d0982152c0ec4069800e15042a390d305ca001c07b85410a8e434c27080110c9e170c2de826b0222002c31786b90dd20d3417190972681002e00882cb00c9001e002803d0b9615042de82870356039c13e91eb003604c44b481d303860e14419800b07ba0bf42a58b9717aa0b1409d8753000e4742005c1c3183e2fb45d78209001604ec03488d081cf0a1c2e185bd01cd06ae0d586b909c2004432786e927662d8400884e103561ae4374828705920b5c2de85c30c664b9c27482450f86073400885410a86072c0fe827923490b460d28217802247f20e5c01b05a2001401e8217039646741ee830305fa3e52181c8d50342219a168d1a5002215042a181af033e0c7c52a857f14a50b260d586b90b7a170c14384e10c664b9c2e5827b0022193c374834d064e4eca143c0110a82150c03283f7127e498411082e2850300443db41ab842206ac008873b26d9095e07d825684f3336c0d291fc84c703ec032825787e621ba0edd22b0036001401e839503b6144c4b5858f242631ca126c2db008504c609882e0849700141ca921312d5091e002839518d62e7c5308bbf0f3631c202ec005194201745d74229994232cc32e8bce82ab2c940aa405f81ee15042a390d30a8618a432784c7000a0e542e5854527c60fe41e687ff18460c0c02f927683fb00442a0854313a6275c4e88c8313a905564c18971066a25ca09ec5430c52144c6118147000a0e543278545263a0f340aa83f918ed041e5fd80c3020e04f400880050a8201245e48bbd129e2eda09ec0c3000a00f437586fb0e1607f2083c005007a32a45e780490df5020e2e585410b7a09ec2c18832803b311c61982871795004618a8f9d00220c5400e810709b6020a092c1250426081c612412598c6081461a408385c20b7c0a78306808709fc002854118ea32dc5d8824d184100460088005072a010c221801d0106153c1704083820e170c2de86990d3618c2021c01d020e010c24a82e0808700742e585bd002204f421a827d020e1a6434d80828023007408384cd002216f402186992456091c36084d9024a11dc37280af1392275c4e784eb0451091e00e8041020e010c0028395092a48fc34c801d024a11dc274922b099a004437280af045327344e7850104ad049608380430d2a16f42e1863280870074092864f04521a7c16d85bd0b9609e44b380428453007408385410a8e1a6c16f949f242247cc5314125824a08462de85c30c61070e123824b172d049600e81070d360b82041c1310085007600283950c9e00740418211024a2374315862d16b5049610881070106519400e8011167a049434a862d038632f426c80110dca0a020e1c0050a82327460e8caf1756152c20b89e0824b020c108864f024a18ac5ad41258422193c5ad8107003a16f435d808304222cf40a7801107ee32c465e883f038231da07fc00507a20f64647409f827604d45e94083803a150c2a2810709b24a1c1978011000a0e542a0809f0d321a5410886e50dce02bc0418443121e0b7407f89d113a6273460089d70ba6195c3328a0e81ff46948c185410a86015442881c31099020e04f810709b2)) (q (ReplayFast.packedGroup 6 0x1a4c7dd40d39c3a14dc0768149263a363401c807f0792034c2238469037a0be409841bd9c261e14768403382ea042c097807f00a606f4705817d1a960264980905103ee00ca0dec3cb1c3a0f7c0768175021604bc0a4931d1b1a00e403f805307920bcc6f48785009a1bdc37c87490e6206f46a583e90d9a138415c869307790fa60768d8d00721be43828cf5178e30541e7c4e11c4506f604c80d100660a0c0de43cd81b603b406984631c310f2e1e5809f1c150f2e0c0925f1c490f260a081351bf6081c6d843bd82ea0ef40ce8d4a878305d40ce43bd817205fc0be88bb1c4a382c174925f09c237ec70e81411c4614cc0dd411181f210c41084005a41204441cf85e500090eb61138852874314ac38643978eb234d21cacd250a5e34721c8c5e103f909e64f2827901222cc213ccb0506aa198c28086cb10263b142398b3f0be609e45a191f50eea2a0a13cc4ef102102562f183ff0c06402404a827922e1046607b811886a30d7c1a889d887132f74a29437b86aa196c9d78f1a86eb11143f5436f831208a21b0c1af06c2032453f436180a64052147c351051e31521acd36b05bd0ca622a879725c90c8676489de861f277457f81af165d0c2e3358130860717fc7ed8f170c610bf64d089a9133e203c17e89b1066a0c0c40090332006268c4d583078782450a181c99f05fa26c419a810713660d544d48eb51dc63cbca5089ad0a0214144d3812b13490bf68fa8107136626a404889a70cc6267c1aa85010d96204c762907b130d0bde3cc849e85e3176c35742d1816a27ec32f8a16859711444e942c989ce16fc084907d0f3d038e071844b0e2102be3299158815b02bc05642c59d0605ec6df42c197c207647f48f80857f0cd401f42ab865e1af2153c1e1034d0a6681082ab04950a5e04f874a804f50ac5844005800a009a143c0050b610a0600287f684eb001413a40bd800a02f213fc0050b5909f6002862284f70014a2c4279800a2992138c005166d09be0028f5284d3001465f4261800a0982131c00504e1096600292a0849b00142f4424b800a0a9a123c00504d108a6002911e8443001483b4217800a515204dc005013508460028abe840f001417841fd800a3d220f3c0050b690776002861083b7001477741d9800a4c3a0e9c0051df5072e00292d6812b001404a41c3800a116a0e0c005052d06ae00292788353001486e41a7800a45a20d1c0051e0d06760029098813b001404e4159800a12da0abc0050f8d04f600285ce826300143284125878e18e2083c0051d8503fe7b7866313e903f62e085c70c5d03ce002908481df177c31940e7864e3552057c6cb215242ec05740ad815a1b2a066c0050d21030e00280f3188502d632d946c815f198c55a40ad8cb6198c52740a381421c4c1b089b4814325cc1aa8970813f001417b4091800a3b5a046c0051fdd020e0028261016901a62808fde80cf17ec29e40659f36246a02fc39103b9011e44d8636803704d400d4011826a0042021c0a317b900c619a93c0803b09643f3401b82f21d72008c1790f19002e09d86f2800f0f544254005803a00442a085430086001442688570afe2142002c01d00aa00440508005072a001c0488ba1094a00c402185430a820564023844308fa104400d800b00ae05bc0d480010f91011e037805700aa007c002854300ca02cc276841d17322e942b0885080870074029801b0022028402b8055000e00141ca8c07192e04d40218411088611f43c54043803a0044003809117421294018800b09fa0284037801f000a02cc5d7808d083a20fa018c0110142015c6428053003601540238007000a00f46018c33192632bc09a8207071a158461886ea803b001c0028395003a017c221401d802200c4003801d008602b40339183000a0f7401e801b010614ac0468069083a2ec45d6862d2376322c07e82fd173603bc5c88b95026a05dc4928f61173e0e1c16c8b9c811b00440b7816d173e00045d64083800e004400285c9013e085c20e816f173e000427340678086007402f8cbd013e01a429a816d174d017e0038066808700740188007015a010c02f801b000e21b4008860f000a460c5d7841d107a277c2958cb7196618b48dd84b918963214603881f16f1017e0088031000e02b4021860f05023b349ec4043806200740038005008621b465084150a6a277a021c08d044207fc2a080110a860fdc9308007015a053c14088bf0596006c002804300be14d42038c2f18b62e9c8dd804d028205b407f896080bf172c2de827b197a006c002803d11f2277c540816d0aa62e9c0a083d91f22017a00ec007000a0e54056801d2306110a00ec0af0106123c00e4083800e18b4658401d800e2eac0028031015a053c00e8caf07ba006c01e8c4701060b6c62f91a10282030c10a8c33009a211c16e8c6e8187001c05685410b7a151c2a281e7022e0b744324083800e00141ca9419010502be0038031015a001c64e814f003a001406181572376324c0578005071a001c64e8caf07ba006c2e185bd073218cc3a0879d08fe111c225880d1795030e0038c9d195e001404f80af882e0afc5d5409f80220c7c2a08543166615fc59a401d800e006c0088005007a0e542a0854305960a041fb808d188e498445f81ff0442317c8d08c33028201340578f95208e027c2c18283003a) (q (ReplayFast.packedGroup 6 0x2a841c6839b0f021de43a4876903da494c141844723da2392026cbb91c3203b46eb803b1bd2013471180330c164a8c0a1813b1c3a363424b8aa1266e156c2bc8b728223020487c40d7842a387205bc045010243e40ba8dfb00be386405b821f1bae00ec0ff8227008a011c0408089010a21546f4804d01da3d7c39981111c4e035c21c947c8223388c01983b081af37ec1138045008e087c6eb803b0102022404288551bd2013402f8e1901da07fc05b86f50e72075a05bc08100e6022409a81431b62387442e890c80bf37ec1138045008e087c6eb803b0102022404288551bd201340ff80791c222a8405b9199073e104421b941f1c46035c30291ed1a96037c08892cd00be0e2c252839b09a61d0470e86f5097a04d46d841119c4e384c5dc838d0b1a1f5c1cd40b79bf6011404090090c0646cc05b40799192180c08840479c4e0f841ee83d71c32384470988c9071e011a022cdfb008a0ab403c81911c490ab667a8bc702d60b6470140799bf633d4072821f1bae00ec0408089010a21546f4804d044e389c0ff817505d6387403c83dd1c22124c0bf407982ea07fc6fd82271c4e0204044808510aa37a4026821f1bae00ec67a80e505d6387402282ad254614ac7118189092a36c403c8d8c855b04d41748db0808b33d410f8dd70102022404288551bd206fc0ff81751c160ab46a58045030e36c2175c14307c614bc951404582ea07fc0408089010a2154113821f1bae37a40df8cf51c160ab46a580e51c4e04d40228e1d248a1c940eac1230952046e0c78e24808b04d408d8cf501ca089c71380810112021442a8de9043e07fc0228bc717ad01166eb803b009a125c70883dd0dea1ce40ea82d900890ab60728de9011e495c3878745226d085624a8d8c8157084c05541f79112384a0dec4991c2106ee0c2926b1a96104493b41b588ba417a0bfce2302fe182c2958e2502da497c06d8151036a06440ac914124e106d60b68e2302fe182c1f980db02a200cc0028827036a33d4049933301f24a9483f808b0e6a25f410f8aa0836b00cc00289731c4605fc305852b1c4a4be46a5816d24be36c406d81b50e0a1c643848d8d05b204c41758378836b4acc275915b130505fe06d816d006605fc0d4800503760b646c681b50292431c6d841bb86f225ca0bfc16d01b600cc002817e836b12940da417f819212940bf8d8d036b2b146d881a3897e04c20bfc2db2126125c872855b154227f20b6ce231c3a14cc0b6817f0346032415185ee834705fc0b68db11c463874299814301b600cc0028191031e352c06f81b70e5e1c5c3848d8d05b20de44e7417f9c463874299803302fb00144bd416d840e036a0a4c2e905da49d47058de91a960ab414582fc81b7006c1a780331c46001406d82b9064e05244b88107130a02444bc866302da204c7f686ca82db3b14376907b215e25b48bf89828293006c6fd81410066388c002818d031206446a58db11c4a037c1d0872d0e3e389488c8123088e113c25284a91c262d3c70e40db803600cc711800512e6064406d401b8066388c002856912e6006c0c580db9c4a14ac4e7401b806615a47058dfb028200146d890c71b1a0bfc17d91410cee052416e8dd72486006c3af82450e6206d478480db257a33d20a4ce0305be1afc10a83c322de0eac069c1e5177500ce711869302de05b47018cf505b237ec0198d4b01be052416c81090fb208a46d88dfb05ba375c42280d28293388c0b78e0302da33d434982d91bf600cc6a580df0282001416e8845029236c40c5836f1c4a15a4295864282931a4c711816f1c060b646fd82dd108a375c0b68cf50066352c06f80d303223894295811581220322069cdfb028200142b48e0b0612006c3af82450e624ccc30581b880670674563924f030e06346eb82451b62006c705400582ea00146d888bb02f63894019819d19ea05b41e7403382ea001445d8db102f6389497c8e19006602641e683c901a60524711860b022a06ec67a8733083205f20a4c0051b6205ec097c4e11c49034e0028db102f638942708e23000a2f8c45d80d31b6205d41e4804b02f6389404c83cd034a04540978d8d020233d497c8e19083200cc0be871b182504be67a92f91c321064097803305b20b6c7018dd702921be475d87b5067e13ca0a4c201029105f63d0848482930b9c6f441278f3a121208ac005078222ea069c175000a22ec09380051b6205ec71288bb02ea04bc0a480d305722f8c19381151b1a04042708e2325f238640198099079a012c1e48419283a1e145ef926524fd052600288bb1b6205ec71292f90c160f3a097c037024f067467a40d382ea00146d8817b1c4a22ec04c83cd07924be470c803300962f8c7dd878505ea04c2019c3df07a60f6470e8e131c2211a425a905e800b05d40028e2502fe06046a58e0b0452042c174809902c60c9c170402b845206745e3400582ea00140858127034500160858175025e021c0158e19000a118c04d4005879638740158e1901a605d498e810b025e021c00281491b1a45cc6a580df02fa382c1798785006614cc1e740d387b60f547088e13071e43ea019c03907923d7c005cfbb0e36002a002c693000a2f1a015c175263a363401c810b025e05241e58e1d079203b429b83df006600ac06991731a9605f470582f30f0a0fa436684e10572) (ReplayFast.packedGroup 6 0x1260bf804519ea006c70e8011000a01246d8925f216a042c8998e25094a384c227928b0e1e1e1c0c1804e8093011467a808f003638740bf84951b1a13a423b80e5005600146288c4d092601743848ac511d2384438a85dd08261c2c05f87cf09fe3dac3e0404582fe00ac002801125ce38644bd80338a6204ba015c01b1c3a00440028033092a2f1c01592e7033a389470c8d4b089a14c433f8a448037006c26684e102d900ae2708032803700140088e250a5e006c25284a91b624c746c6802b178e059c4618e030d9a15a4519402b80223894297817c8037389429784cd00220f240028a4d0056384c26283d50036231426880ed01ca037c3d48e1919ea352c3b4807921e23844223818280573894297800500220ebc4bd80051c4a14bc0088a4d099a0f246288c4d0066006c6d8802b11620c7c24c84c71c221964338867507b6296c52a84d123ba1eac00b8103020a1d041ce947b0caa1932015c033002236345e3819d25ce352c09f8e18803700cc0028011005608a46a58d8d178e059c08592e71142380c70c832701ae382a008c1750092352c02f8db1009604d40088e1d003633d401b80e5008a386404c818f02fe389429784a9009a00642a88433085610bc3028e11027a0f6c15288c509a20ab43d787851ebd01360088e1d00be01246a5818f1c4a14bc26280c8808b004470e805f00ca36c200dc0111c3a006c70c85370099006e0248d4b003612940088e1d00be36c42548e250956384c9198e1100c61d0400c92a708220112026c097003701246a5927700361ca43d987250022387402f8db1026a012c0248d4b031e05fc712804d0a5e01ac26840638e42006e0088e1d00be36c409a80491a9605d40ea40118092352c008801b1c3214c408d401b80be36c40248d4b003605d4446814f02a236346fd810100c615a490e87270e421c7c3b187170e5a065426592f31bae380c5638cf480c701240c68d4a802301246a5801b014e3864446814f02a236346fd801100c6017c0248d4b02ea06342b488f48023017c6d881010092352c008818d1c15029e02f8db1026a01246a5801b02ea03b40538d8d020202a4712818d1c1600446fd8151012e1fac392871f0f421cb40db8bc701e206ec0fb40a98092063c6a540a7892a05fa02fc049030e352a024c0a7094a017c0bf84951b1a01240ba80a9158a36c2054c12d014f017c02480c9014e36c40c4818b029238942b486dd139a14044ec40a782fe017c24a8d8d009223c202fc17f025e38740a180490a5e1c3439887ad014e0f7c02f40a7809238740a1852f0e1a1cc43d6872f0e061cb4385817f09d2037c0ba8c51189a38649738cf5011e02a405380dd2516177411685fd0f220f6c02fc09709a1012606f804902ea00cc02f8db10312062c7058e25016e38740a1852f0192129406b8e1925ce33d45e382ad02d637ec2b48e03093206e416e8e110e66211491840d78a5e050c22683df09a21ea43d686ff2596145205bc05f1b62062c7128033092a2f1c9738e190a62021609680c880bf00cc06f805f1bf60ab49738e19010a387424a8d8d02ce380c05b8e25030a14c40988e130976032205bcb5300010216019805f1bf60ab497380651c31017e09a803301be01240ba805f092a38740328e1925ce33d40b58e0305ba211404287610e4a0c2409181af012f12940644085a46206f2032c13502ea14dc1ef80c9094a03a202fc1750aca3632022c38b0a75006e0428065008a0c140ff81750ad2006c712818b11e9006e02f817f010a0114182856900ca363401c8e1d028a006c0ff81750a5e235404b81871a96037c0dc87310e661be495d923107be389c7088e19071e10bc2ce89ae812f017c70e852f09fa021402283050ad236c42548325162102160328d8d008a017c70e814502ea06240c8818d1b6238940bf8d4b095214bc06f813f012e386438f92e70e5a2f1c0db406580be38740ff817500ca06240c8818d1b6238940bf8d4b095214bc24c80df1c220f6c09c4065808a017c70e8145060a07fc2b4817f0932384401e83db022a14bc29b8e251c32063c97391730711017e0228305010a02240ba80db092a36340328db100be137c252837480bf011418280db092a36340328db1020207fc0ba867b016e13640c88e2500ca36c4022830501b612546c68175019214c470c92e700bd02de1828569016d019600d8045060a02040c4890d0cda019483a40b79b6204dc186404d886a10e470c872b1c21011e8cc845f0421006e0bf801b008e384c04090f90099013e2498e10809b33d46d88175009e38940c8804d0956387424a8d8d00bf2f1c863404f81ca00dc6d8804503fe05d4256804d031a352c227928b0e1e1c8c352809701ad01360228db1026e0c140ff8e0b0ad223bc304401b808e384c022830503fe02040ba81870312062c6a585691c4a050406f844f003643e467a8037011e4a2c2c8870f178e1a9424a8e1c8037011418281890035011e0bf804719ea1044709804503fe0504072804d1c3210bc3c58e10809b039401b8e13009e05d41e991270e1601346cc928b0a62046c6a5404d9c262394224811a808f10447098045086a10e470c8e11028203b40ff878a808b07fc0428081011205d46fd8855043e089c6f48dd71c4e06fc022804700be386405b8e130222104402684391c22))))) (q (q (q (ReplayFast.packedGroup 6 0x20c41b3809680c720e40318331105600448fa885a80c70c6c0128021003e018c430837102c5018e42b831b004a008400f8063105e0db40b1405d804a0cbc04b805d10620dc41b6886105fa023442b80638cb60c8a02ec3670049015602a80530cda0c54180402580ba0094418807100ae008400f80751072023c03188571092058c290851b0a3e218442184df10820d5426784731ce60ecc428408f89c20172031c01100f6216a02ec0250042007c9978162804b00940ae8826804b20e40d28848802320e4424808f0132218400880a9265e21441a786610be63c6c409815d1d8a1bb485788308023004441384fd013221840ae8831006220e2008c05700aa004405388508023212427e809910c23dbc40986ed102e1e5c3a785f302ea008400f805102c61394270802508ee02cc420805d042e0bf405d836300c6004422b85b70c4e09c4148832b0ac23572059c1d31bca20ac41f84eb0fba20e2054c05700aa029e2ff8192813302643e180968133148404bc8491072023e0d2882680f317e413b40738bb600fc17e406ba72a39ba032c68700ca0cec1a08ad680cb2c9c1998af680c714442fc80bb0651017e3b58817090101760e7802480b313dc2bb80590192017428d896e80bb016435c80c91092213a02cc6e7009b47d427b93b7003613dc02c84e7081201344f58a050a220c7c56a88131d8a25bc1a3805c809b016427b84e7081240d4985804d059204c46d286790a19013600d805909ee139c2e2903526163ce427b84e7081201349dd90b5056a0b2480e8be480b3016427e801b09ee0c7c9db89cf140a0d6c85d88131d8a207402eca050036273c1ad899320f626f202cc00122c5013627b82f6808700cc05e401b8036041c52d40338cce04c200dc01b008622642f286c301222934026823703a60a045228a3314b225ec1a08f1f10261bb40199035216e28fa026c89914b21b0c4bd8a29067628cc14a88a314a6174c52482bf18b9010e00d91f5008628a4361897b14b20cec02688011d6a0a54797847314a9013618f8a591d6e400c51f8ec914a5010e44b804280930a1c976404394a60c7c32d897b14664d2c51193a910261bb40218a5909ee0d22021c5d30682493200dca1d003628a4046831f008629640248a53009a288c4bd83430ca60f1c52a85f303be0244526404d943a25ec32d82531465012650e897b008629641a1831f0ca61b0c17888090faa176c00d8a2910f2177c0248a230bf64a449c4850d0c06102409e8131048219dc1c98a548093006c51485df03e607f2021c31f003628a450e8a330086012451181f30721012632d897b2752205ca14874d26f228fa021c01b145228cc50e897b067a196c52985d70086288c11682bb27521dcc40b8305068e01163a683588087006c2028a28806740d42f6401b8066006c18d8045008605ca022c0330036296418d8a1d0d8628cc13b86cf0be6165452a40438066287400d8a590bb625ec19b8a531e06195c83a9001069e3cc452a4033943a006c52c85db12f60c6c18f80330bda194c361847314aa0a54799403392f600ae05e9034803725ec44c801b229e000481a401b913217844bd8a1d066e08bc18d86c3147e177427b8ebf052a000427390eb0812291200bc55720b90056064897a802301c403a807300de00540638245003e02cc02b8d6b00aa350c0298d39002e355c8bf80111072216c19a8831026a0e1400282671a760b940158825128210b41534011802e355c038807500e601bc00a80c7048a007c05980111aa2015c6b580551a86014c69c801b1a5a0b6c0158d3b026a05bc4128d7b086a250200dc01702ce355a00bc07100ea01cc0378015018e09140088d5100aa350c0298d3905b20b5c1358d2d1a7600140df80170e1243dc3f1401780aa350c00a80111aa20b5c69d820100a634e416c8d2d026601c403a807300de031c1358005003e02cc20880571ad603ac0b48d7b252a1e2c6b14015998600dc0088d5100ae35ac02a8d4300a634e48b980151a5a0b6c16c802b1a76355c1008a950e7e010c09a86f6802b05940298d390022354486381a9106900460298d390036004469689310e421c5c384801502ca330a00ac0111a5a014c69c801b00aa24c409b8d43040a1c9c3b183090e7e01c4037801f00e601d4063824521aa34ec774826700290046008801b00aa014c6a182051a7204dc02b8d6b00de007c8b980b30056104401987270f02048400180170dee0e646b192a5128100ce037801f002202cc038807500e6031c764824500aa014c6a182051a7204dc01187630e7e0c2486a8d3b21a60b7400ac0050702355a008c0571ad6330c0158037003601540298d43040a34e409b80571ad645cc02180111ebe1baca298015002e040c39287690dfa0e1c1c1837d0772048c5428d571abe158c193819f051e20c2015c3d107aa358c24b8d768037014c69c80571ad612ac6bb84a500e201d426f8053060a01543368300802308140e84005800a13a40bf40059c46006c70e84951b1a004470c804519ea039401583c9000a124c708841700660aca008c04902fe00ac002801109ea25d2024c01b1c3a05fc24a8d8d0056004400280491a96026497c87011c4a384c0268db1009f12b4562404d802201246a5809925f2389400d8e1d01ea03441f9810b029601640fa82af02c5) (ReplayFast.packedGroup 6 0x27e44e680cd00e60bf415f85d3018d01ce06685e313f226ec4c885db067201cc30289cd069a09dc03c85f313d227d424380d70b2e4004319829303b5035e4fb80b5249a4dfc886880701ba27ca066c9f9061e03344f986571376036c4c8833905e220047718eb5100e035c17e85d9139a0d341aa82771e6252844fa86c51ff244344fb80dd8afa1e0a06dc30f01ae0bf406689f30cae17644dd89cd06aa0cd4798900313ea20247fc910d03f61f344fb857d104207342ea40d78bb2035c4dd40cd8bb226ec06682fd01af0afc4e640cd937603344e685d906aa09dc19a899126fe27d47988653114627da066c5f326fe27d2020c9e9008202d406640d186aa08bc19893b4819b27341aa85f91e36204c76291f520f62642020c9cd06aa178402086e70a9a264415589f50a7e03347e8830e819b08bc4f485dd0f9627c2021c1610085031e76489f2817f400c4008ee326b101061a5804081770b1c11993c8816714cc29a8d6c8153166c07740a1a69e3cac05086d1015202ec9c180b281771b8c79540b39456069456c40a99e56028457880a901921b8402640a98dc20dcc02640a1a69e02a4050851915c502a69e180a101524eb451340a98142069456840a1814202a40d780a9014202cc4dc9175016f069401840b381523cac04e86e5138502a64de80a9017a4d3a054c7d3091102860508ad70fa62bec4da40a195a602745679175144a06844da409d8ca6133c27f8fc680f713dc012407788e62702030ca9f153a06bc17e404983e23f2451e40458b8e170407a809c806301144c1803110023ad4083898500ee0bf42fd804912fe19840308f1a809301dc17e8045130600c44008eb5020e26140248597130201841bf4049820e261403b82fd0bf601244b68045130600c4404874f26f607a44b98061051901de03d897f221a01dc03d897f008a260c01888011d6a201c3dd8107130a165c4c086530cb642ec1a7931e80ef041c03b898480f701144c1803110023ad408389851ede01de04889790a02006a024c045130600c44008eb5020e261403b897f0cc217cc0248f1a80ef01dc17e8045130600c440487cd03f644349bf857d12fa4c640f381cd1041012608389850092028203bc04912e201144c1803110023ad4083898506be4e7c3318076809301ec0248237068a4f12047d34b05f901ee4b98045130600c44008eb5020e261403d897f0cc24ea416382fc80f704944b98045130600c44008eb5020e261403093a906fe198c047404992e608dc03d8045130600c44008eb5020e261405482fd27521a84024826d04d6099c99d8ef912ee141400d4049820e2614022898301520bf401888011d6a01841bf898112e64ea435082370bca17fc2cb8048815306741b28f8080f701144c1803110023b8c75a8107130a01ec4b8897302aa528203dc0451306041c4c2803110023ad403d82fd214a25ca03dc0451306041c4c2803110023ad47b783c712fd011602291f512d901de0488978808b02cc4b9801b020e2614022832f008202444c0897905a2140426782bc808b091403d89750bba25cc083898500ee25c41a384050082024417e82d127520aec1168773102e0c140224077820e261403b85f3015101de083898512e60dec03b407b820e261412a801b09f601ec04889790a023372059c973016625f405b86e7074902de2f08107130a260405b85fb0be60bf49bf897e816f041c4c284f706f641f44b840b38caa22644c0403192e600c44b687f300ef02344c0403192e600c44ba85d900ee25c47a084eb003501de0188975112e25f403b801a815311cc4bf408f93020c2c4bc403192e6041c4c2903509fa00c44b8808f060e25f2047c10712e6195c833896d03a6022e0488528802f15cc0668fae8023004400b40758022095a016c011005901be008848c80c70044633405d8022236a02bc01104810156008837680a7004439a405180222c8a021c0111115009600888848047004443b40218022022a00fc6d30bcd004602a8021003e13a4273801100460154010801f09e213bc20188fa8043015c0288603081211d200fc01f00aa017402b8053004a3cf4010402580ea01bc02a801f206a124402e804300461aac02b8051004a018c37488e280c70044438891d02ba4cbc32988b7069e16bc20d402580aa007c81a805d00221e240388025099a023c0d780630cc6233a047c05d00ae01f400f8871123205747b7808f1025018e2fc806308f2231a012c05d00ae01f400883611196231c467850b11c1008610d8070803f015402e806f00a2014c1ae84e308b202a453680110042007c0ba816300de015c028805300ea21cc27a849101660e5c012817702d6039a059c01103422452054c5090a222452053c87302ca21d2047c02300221bb48669073011e22f44518890811f1bb4762833b228e428c35840558022015405e405d808600444a481af11e5010e00880431d62004402e87c306c221a2038c0c900350176010801f02ea01740b140238046004447581af1285008e0108097003e058c27b8091002201ec2f086c100024cbc00f924b0d76025c038802300ea137c06482ef011e09c41b682428133180409e4097868e458a047c06f00ea1024201849080c73b84363405d8ce60da47d6402580a2014c3a3885e8023017401280110082216a012c02500c6)) (q (ReplayFast.packedGroup 6 0xfd472b403d804a39940a7800b092a39ac02985351cbe03e41f9802103fe125c729803d000601ac0048db9026a012c0368771010a104495683991cae0e2c9334085804a399424a8e6b00a614d472f848f0015014e02a8070804b0154001806b001613340038e53093239ac0168533004a006c029852707be232472f40558016000c00481ab2935014e0048db9003604e429384ab20be395a012c0071ca602e40128e71000e394c05c84991cd614cc005800907e2108c023d49b00e1001e266800300d6002c0048db9026a011c70180f7000e0154716814d010a0eb40298e57204a12ac1c6877f082243e2042ce71004b0834012406b81da037c72f8d5708c6044a02ac00b01ee084c10582051ce237746f78267038a0a741268f02808f03ac003820f008e38b2003c4cd0016000c07880091b7204d402592310f5e0f6c01e80070152395c0ba86f12935011e104802585b63772005c00b09c2000a005ce6b0d02002c001814f092e394c03c8e6b0a6a397c683841d0d020fcc97c8d5725661c143be92ad1cae12d48849302802706d4729400f87b20e643a08126801739942998014800739bc08580091b7239bc0bd80030036125400a80c90d024adc5369035261600942df80f720d9000e00480cf1cca36e4737817b026a006c06484c50006126472983db01d1000e7328015001236e40bd813500961a04049849b254a0f9472f80ed07be13443d487af0e161c7c1db8003001e3d7c92c81ff0172355c0a689448013002c00480e70026030c035807080270054005c00901ce39bc298852b0a5e397c7358e6507e6052c4848495003e02dc10380551c5900260d18e65028612940738e6f0a5e002472983db09a21ebc3d080850016046c72f400b8016004c72b83e701f2011c00581a3001210d424d400b81ce39bc0d18e650a5e050c25280091ca60f6c26887a90e16004c72b80851a0e03942d58e5f0016118407a92fc801702140738d5700d64a2a004c0e71cde068c732852f094a021400484110016397c218842f00f31a0400a400b828603b46434009834639940a180e71cde14bc2528085018e397c07683df190e13443d587ad011e1c5c398927707be03b40a180e71cde14bc68384191cd612646cb86b5224201e4004818101de002a063c0131cae0064047c0e71cde068c732852f0221004e0d18e650286039c737852f094a02141d783d509a21ea43d587690e06060c1da8e530026048472f80c7011e191418f40c7882210c42178d070d022fd2047c1211cbe12940d18e6507aa02140a180e71cde14bc26887a90ed20ed41c581831ca60eec3d7808f247a03ac07280df1c06341c0638d56811f07fc2c380b9011e39c4002925b04123772090c4a5010a068c73283d50286039c737852f09a21ebc3d0811b81da120a088c06b025a006a061c1870452067435a409f9cd614ac00a409b81ca030c68340558cf6052c0738e6f00aa027c0028e4f0302290a042c09b02220324088809b010a039c737853109fe141472f801f0dba27ea088c09b010a111c0738e6f022214c42838e5f003e00c2088c0e71cde006c28687db2729026e22380e71cde04b404d8e650a5e006c9ca81810a22393c5da8be905d23d3c15c8b20813704b422380e71cde12f472b8449089e397c6ab83f30135021611481110109044e07580e501be380c6838d5724ee47b42168437038104460738e6f021714ac2978e6b092a3992081c2031bdd039e073925f1cca14cc2708e6a817338b410580b8801700e40a181031ebe002c95141039c5a08146f782f31c9e1d0c08940b981723772078d0250a664b9c73540ef85d2393a073c0150b66062c11440c7a186097413681c3058e47b2061c0ed01d6037c72f8e031aae49dc92785f1085a09740e181c123d902e67168205041e084c6f78e031ce2091c08b82e0815313442528070811f0fb407d817080f303b461b40598ce24ee42734015939e00540638059137a0d4c0838a05011e264c03c827713d617cc4ff812b13e215ec994408f802a041c50289cf00b226f41a980c719be03bc17e823303ce09bc4ef89eb0bb2513c2fc851110264a44376831f2006168a02cc08f00b2147499f405981de0bf404784090442177c4fe89cf00b2074c9d28015018e28141ad8a49200627fc400812b1d6a4ca44f8408f818e03bc17e823d04f6277c2ec8605139e00540ba805913d60ff407380b9020e28141ad944f0bf21444047881710264e943cb86ed2522400c22a831f13fa11dc2ef80c30151039e07782fd047a18144e7801502ea031c073836b22aa3ffc7c082b713e20c7c4c981e90fe620243ea8429078e27fa073c015139e031c502835b289e204c376808f1326039c833408f811e03be04880ef137a0a0c00a8175139e041c02c808d0dd228144f8850f06ae17ec063831f0ca6196c9c989930bca08dc14081d31eb627aa077c9cf018e041c50285fb057e09dc2e985d913260c844fe401581220052073c653011a0c7a06ec01b035e00c206dc42703220bba06bd3f7093503364ed842913c5031e02c8a02816f12fc336927080e7180403940b5939a01044fd860113e201ce7ba80b68083023405a80c7132201cc4dd8041139a0d5419889f1019a0bf483d876f10363cbc36589f50a1204a401840cd816a0c8a063d1f500e701cc06681e71376) (q (ReplayFast.packedGroup 6 0x872036c14f005901ae18883130041016604880b480ab0d3400140498616199c0164033805200cc01480550a3228c400d8453147601248158a2f1472092404e8a2d002228d4411808280ab00a42298a3b009240ac5178f55206a28e451680551462027400d405580520164024c02900921acc28e8054809300a430084f7147613d4516801b006228bc0248a39017a194c844809d101228c43c7867122aa3d9c1a78a1b22ce28940358317144101ae9dc81d8809300cc014c08d005228ec27b85e10d820124204806d1d5d01260488049145a006c51e8a2f011a28e4124829b006101260148a3b0bc213dc360808d00da40d2014c08d0d5600a45168049147228f481a84fd145e2b5440986ed0ca6196c27a88150f76501c51a9073003613bc018404989ea4d3437480948053023451c86530d5628f432d84110bb20214301840900361ba4275908900d6201c51887bb0256145c766823f146e3e0c018808b0052029450d81d303b20122045c4cd092602bc009857d1db628d2042c08d147228f45178319003501b6000803080ab0f1451c8a3b206a40ac516801b09d242244038055012228c202ac06d1472197c27e84a50036092427f8501145e28f481584090c1a236481a84e9147628b432990890bb2201c05787bb0afa1a0c1828055146a004c041ceeb146d01565168a3b0062177c76d80990ab2020c24984990456073402a81990ace098c50d406d9472194c00d87bb1efa15f40358a3d094a09240368a2d206a13d481784030bc6147451a90730026202c51b86ef0aea14e482f935080db01ac51e86011472194c00d87bb1efa197c25282490d06084c3d3886710c642247e3880b145e1bbc28e84090a721e8c23b80ed07c21bac235871f075e12bc2598105023901ae2528249003628e432986ab0cbe219c43186c30a021ba43de853908ee01ac3dd8f7d0d061e8c2be83e1042618dc4cd908d017a40d403484e7092a518c61d406b900e20542d44055865e0b82027c8af0029012e2f183ef07ee2ce2014c3950035008e0188029002900360118031002a0034014c1a51315008e006903509fa100c27a944705464adc0ae899d131e26444c493430746008c13e82fd1dbe012c1d5400d880613d4083800d1fa200a402792b702ba0d34016404f89ea041c81a800d00aa14a401880290bc6100c3df806b021208a441a81570bfe013a035c4f5093e00a681a84f5001a0154083802902b214a202ac095269900a69a18497206a497c1d383a309ea100c95b81f9004609f404684df15520544014400d802a4d0c1d18403206a13d40068031256e07e40c7818b004609f417e806b00da1ec402a92bc80db0e9c2018271039204c4345932d09bd01ae2f1840300d61ec4134862d0392071c2c2808500da14cc1458aee810b14cc324406d8a660a146a3406b84fe4ba406d8607051202cc34640558262056434582b4801b13d40ba80550f624ba49279343074601ac76681cb001a04c2035c175020e022c81a4055a6860e8c0838403206a13d424382710a52015c13a8159093d014e78a83bf0045013e33c80d68097453c197810c808f19a4098404583520b8201cc19109cd009636180a2802719545bf400f830e40ea006c5cd0019002e2df840e8013119412580450385001e00085928007026c0058007204a003c0048db90006365ca4d801f218d003e0058e65000e003c2978e6e801f001c00592f92049001e00580030012001c00780cf002606ac2b54013801e12940048046801f001c007800b1cca00246dc80031b2e04cc26887770f51003e0058e6500060f7c00f8e5e800f001c0048db9000630ac6cb4007801639940048db90006365c08081330096129406784ab1cae043c38d800724aa48c40098e5e800f00246dc80031b2e040491a800b1cca00246dc84ab1cae033c0ba949b02f211a4727800701b1002e0018d97001236e400581750ac9002e0078e6f0016397c0048db902f614c400d400f804a002c72f80091b72000c6cb8101026600e40078175293605e487f80d900a6393c0028469021e395c38d80b10406083c6f782e71c59003e00185b3001d0096012800b1cbe00246dc80031b2e040409980ed00aa526c2d9804e80ab00246dc80031b2e03b414181010266063c029810f009e1c6c0bc87571c9e0a7c15480051bde080c1614053800606742b5404f821e3c2c49c4025809e002c72f80031b2e00246dc8d572936009486381af00e1013e0018d97001236e40278053035e431a029c18f0035013e0cf803d834a0052012c0091b72000c6cb81010266129425a811f1cae1c941e980e28017000c00f800b25f20024a4d800f8006365c00490c71b71002e005801525ce341c73780091b72000c6cb81010266003c012817b1cae13fc08787150e164a2c6ab84f5003100960048db902f6000c5628d96801f00246dc817b0006013c6cb400b813e39ba003cbb50552040c002400380060154012800b000e394c24b90250a36006a003c00b1cbe0094001806b000e399424a84b51cd6395c29a8415071a003a005c025000601ac00580091b7204d407c803d1ca6001c732814f096a135c0108e5703fe1e2c208848e807b009402a800b0006125c24c88c91cca39ac29185330035009600180251cca053c24b84951ca639ac02985351cbe00f41ee83d11ce2) (ReplayFast.packedGroup 6 0x2344e180890ca642242538806806b02c4009c0130019005e4dc85f90a0a1b1c40986ed01120c1c4df9003065e003400989c3080640d427a86c3006a005c2948039015626d426d84dd00c60de2009c65b0112194c024881510261eec3768013200642fc4df84e9280d004e024832f0026022476489bf15b6424c4e04049856226e433d86c303ce13d481a84711d9a13f426a80ac806b1b0c197809f009204c2009c0890ca602d420184cf0cb61b0c197867b001a417427a81e7137e0bf42fd8035102a1eec3418013060a27042ff81db05be0b8413081e300da01bc891409393ee024c0ae80c68127031c0498ae501920cec0668ab5018620040678b6f22ea03145a540cf84620d7c2fd86c8818b031c0648fdd16de141406240cd818e03240668107018903360638ae50126032427784fd269e2dbc2828b4b02522dac2f9866110222c4a063c31f0342293a062cb6f019a2b9406288011d6a031a066c09309de033440986ed20e643345b38897151103365b780c79ede11cc5b540c593ee030e04984ef0676433483990b715122d9c764830e817718142f2823317c20a1c05d40b9813e006a05bca1700ee194c76488972122279c051857d1d6e201c3dd8f7d002902ce8c48028801318142f282c717c20b04004813081632b7456681af136d02be04f800280931a2c02440ab8a42146c0164027804e0d04199808a800f001c7c24065800e0192054c00717f102960038b608147001c06240a1800e402a04fc0070dd1026e0038b888133001c1a64097800e2ada04ac0071429024e0038b6c8117001c5734089800e2712043c00713ad01ee0038a1080ef001c50c405f800e2e3a02ac007159501360038b708083001c5c6403b800e282a01bc4e103350026004887c8067001c1d54029800e0152013c00715a20cec58a40258a5e1a9a004c0090531001e0138077035e00cc44c804d000e01dc013831b005202440208025099e27b406891f51331009601985e11d7e2264026800700ee009c012802923ea198c1aa85010d9620543dd87a7065e017c3a68175007600dc4f680d1133100ee2398086806f06c40d9864b0c8212c4257868300f60e1c01d8037049e20a2043c6630d96204c762805f00ce0c7417e822b0b6e08bc302836d131e0ea44cb407b8c820b547be8683023a02ac39240338bc23afc1978899009a001c03b8355004e0c6c36180290122010416885010d96017c40a88130faa1e9c3dd8ec50066133c8fa8087131a04c40d981b1107608bc21286770c96190416980cd095e491c7be4033800e013444c8027006609e203bc899004a01ec2f08ebf009a01dc045808900662722045c0291395022602685e11d7e01dc013800708f20ff44e68473059501de01480070d86009c166832f09ee00048fa90351d5e4c2c1fd85cd0b8a4ee432c832300ee17e43638817102620643c78ec50dde02241878a7115461dd41a7847307522c0a044c4ed1ece3af453d84cf14e901de5398afd014a13b468f404d804e00a40268097159e001c44c8ad70562205c3c785e1136a47d475f808714d23d9c566404d812e01340138007005202244dc89b707fa11e403b8091008101de2288076811313e4026924b001901360d78026800f001c013c1150049001e0038453004e279c019d1f50019009e0038453005227bc27b802507fa178475f907d0696271c4ce86a9045e177403d847313f6284c3f8853f0bea16e2003c1af000e13e48a7924b011a021a003c453004a00a45878b0908f213b427b91f5004e4c2c68b8f691132001c03d940c804b226400e8033009a068422984f701120074019809100490226026801d006600a4281850701222c2a043d03500020032041c27916890206455850c805313dc46c90370a3e3b34040802909fa020c012c81d249602d44ec89b51316009433186cb045e204c76290c9065e3da2041c08d00023da2040d449003901fe079907080f7146c402807a80f319bc4e0403d878e274a00ec01d007a0372030c0dd006501561d5805480a3060443d404b81420182022c22905c500760cf80dc8037022c022801d00fe021c00d8685013201ac0a9401d8116006c31b804b008a00748ae90b100f2024404f88af00a101e6045863719ae225c2f29323214e16ec83685ff253a024c2d3930907d60172028c7f90005012e044808100961cea022c08b0036011424a801d19ae139c045814f0c6e056494b404b8042014411d40458116006c342804506590076045801b0c6e428434781308037023400e801b092a007400d814f22ba022c025815900060a8426b80630ff1012e00e801b029e020c04582b5252e137c0f088891336012c098832d21f22e1ca078095054201e204ac7070dae14a200dc01b21620244016401b8116007404a8be120e20b3c928836f09c20574457801a812b000c045915d0ff2013e27088ae803b42c4172808b008a41c41968ec1268e171c07e801d0232107c8139297005a1ad4270804e80372ff400d408b81160244083809b01f6020c04a82a68137026c0518003070a0012051c15d0136024401980a3266a221c3a58bfd05d24c7417040a38122041c045809f89c200b204dc621020e023475f86e881330cb4174814705c10256271802c8117022c85983f301160b84047c1510122137a045c08d010b024430740838446)))) (q (q (ReplayFast.packedGroup 5 0x279202bc07d0b2e19a41d7859f26e9011e0238092803b002403180910cc600744e640238012018c03080150a1202440088023007f03fc01e40238812005400182450122205c40987d50dda0944865900309d2008c2f1932708ce1e92011c0630122004400486c313c6278427383930bbe015c140400381220044011803f068a000a011c02300c702440ae80108013041c4ec800902ba007201ec06121521b2c7b782fd06b600f202cc091216900fe0258259009600fc9bb4053a0e62742025c04b00fe027a028c5e50f29012e1a2801a809330ec0bd8bf0801b00344e440438406038201fc689026100961ca8025187500ee01d840908d900ee04088a8807301441624035835e0022014c029065e057c02186730063023405c402986820022008c0110169005e083809e8023041c0048011010e276400b82fd0052191c4c54029820e00244ec80290a020052014c01705fa00440048087020e2764331869d10261bb440a87bb005241cc4e890910afa00540188f7d11462752018c1e50012021c00886410ca6019c4ea832f213d00a62748009002e0bf40088087020e2764331869d102a1eec1a884a5002a13ac4e48ec913a21d9c197802d011a11cc26689d513a615fc0f540178012041c00a8017005202344ea40178066026400b4029810e079c11989c904de02744e54013810e002600480130c023dd40504013802a02440468009012a01dc32d8013275220543dd88170e9e17ec04f802900220d5405a85e5006215f4848803b0afe01ec33b83028063133c32d8f7d0c76190432a830521c600ec197904480270bf4004808d013e00a4008807706aa025405982c70afa001402c8501099e42ec40a87bb070e18ea004c015011a00e4004803505f900260468013013e00c4004836d0bca08cc13d80b317c207749f8403980e600e417e809f006200fc23980d3017500fe039803905fa0db400e403980220cd43298031012202d401c803f016e4244067857d035900fe19a9409007e02fc5064039866a40d4a1684fd1dbe3124a2d403580220cd40098a17007e17642e98083285a2822018c0310027180400940318132004419a8017811a02ba009cf750039004600a8013138e00448ba81ee802307bc00889c300262bb44e340119372004c4e38089002226dc04e804b016a22543008525006100464dc8017016a133c00989c7002226fc098882300f1005e2018013138e13d495f4013811202344e1865b002626e400b8319136d004e04689c30112004c4db908910023ad401a85090a0200c405a880500a5004e0468013138500d604689c30cb61b1c7b785fb13820bf47a180b5006a) (ReplayFast.packedGroup 4 0x7c0278196803b005417082e5043e42cc083809f015e1ad400d801f006614b42f281e5119900560838031020e023405e809f001202bc008808500ca028c004809f00d20244013400f80120684030400980120244038400982ea005c00780010011003e00b8015001e0a5a00ac107013e00ac0ba80bd17fa405c93b8109009100262708008802322bc24a82a0801b00440068107013e005424a8c3d0005005627a90f90027024415a4011801a041c23b84950006004408a8091056a2aa453688b5007622240a882e08023041c006811500c20044193809f00b200e2008c06109c611dc083800d00061254017809108e642d415a928714da00ec236903d014d003605e800280131a043bd85e68007000c009815d0142000e00a80630122004400480610a12000c01489cd0cc600f440986ed065e1b0c00d809f062a0964170802d093213a47ea80528007018c03080910022002400a8509003a000c4008eb5007d000e0318061002a000c1228251034a003200ec0910022018c00486c3004614a403080150a12000c2ed85ff003a00f440a88130f4e1bb43578251219618fc32984e9008e3d2c02b81db13c9008e004806300c2005428480030bb6024400886c30046007401e881510261e9c37686af04a2432c31f865309d2011c02b809f044a)) (q (ReplayFast.packedGroup 3 0x4f243b28239046a15f402e8947075e445400c8447002600346bf8219008637ca009c013009a017c04d80550082133c02d40138026007401a8b28803b133c2004013962e2da457480bf157100362808093001a14bc200400d812e0c8c0454007820e027c00d8099003a001c644800d01520b8c5f9825f03c607940288013004213d41378a4a801b027c644808e800f0074083809f00360264132800705c62fcc03a800d1789007e12d84e3034d007600d80010012041c04f88af0182026400e80a900490076083809f0036000416b80bb09420fb40d4820702b601ac06580d5006d006e00a90b3003a041c04f801b0012) (q (ReplayFast.packedGroup 2 0x400b80a50e96493c61d81811a1d00260468007002a0b6404c800505ba011413980610002027c0528038800f0234025800f000b0574046801b000e041c004809f0002004404280c101320b7424c81310cb211cc08b809120fe02ec16c817509ea007c24784f509d2002404f80010132091419780050016) (ReplayFast.packedGroup 0 0xc04680170002002400386b50bce13d49854001801200140038061011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32193 : (runProg 6 (evenMask 217) (s32193,get4 s32193 0) p32193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h64 h77 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s32193 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R (R Z4886 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z6214,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7649,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z169 68),Z4104,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,(R Z5131 u112 112),Z1128,Z1128⟩,⟨(R Z2054 u56 56),Z6602,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3074 u64 64),(R Z7793 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5591 u96 96) u112 112),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2407,Z6843,Z2407,Z2407⟩,Z3372⟩,⟨⟨(R u16 Z715 16),(R Z4748 u78 78),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1617,(R Z5851 u112 112),Z1617,Z1617⟩,⟨Z2669,Z7049,Z2669,Z2669⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4924 u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1946,(R Z6398 u64 64),Z1946,Z1946⟩,⟨(R u120 Z2899 120),Z7683,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4198,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1164,Z5234,Z1164,Z1164⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6666,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R Z3101 u122 122),Z7844,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z517 u27 27),Z4550,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1471 u13 13),(R (R Z5637 u96 96) u112 112),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u109 Z2443 109),Z6879,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3424⟩,⟨⟨(R u16 Z762 16),(R (R Z4771 u78 78) u96 96),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u106 Z1740 106),Z5994,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2707,(R Z7162 u64 64),Z2707,Z2707⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5000,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6466,Z1974,Z1974⟩,⟨(R u57 Z2918 57),(R Z7729 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,Z4418,Z304,Z304⟩,⟨(R Z1206 u56 56),(R Z5296 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2233,Z6728,Z2233,Z2233⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4666 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1516,Z5701,Z1516,Z1516⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6967,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3498⟩,⟨⟨(R u1 Z823 1),(R Z4821 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,Z6070,Z1803,Z1803⟩,⟨(R u117 Z2741 117),Z7266,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4048 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1108,Z5050,Z1108,Z1108⟩,⟨Z2010,Z6522,Z2010,Z2010⟩,⟨(R u57 Z3010 57),Z7759,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4452 u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z5535 u112 112),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨(R u109 (R u77 Z2325 77) 109),Z6794,(R u109 (R u77 Z2325 77) 109),(R u109 (R u77 Z2325 77) 109)⟩,Z3291⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4708,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1569,(R Z5799 u112 112),Z1569,Z1569⟩,⟨Z2623,Z7010,Z2623,Z2623⟩,Z3585⟩,⟨⟨(R u90 Z899 90),(R Z4843 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1837 4),Z6138,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7535,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z4891 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6230 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2844 117),Z7656,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4116,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,Z5162,Z1137,Z1137⟩,⟨(R u120 Z2062 120),Z6618,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3083,(R Z7822 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4506,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z5597 u96 96),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2411,Z6848,Z2411,Z2411⟩,Z3378⟩,⟨⟨(R u77 Z743 77),(R Z4754 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1628 u64 64),Z5862,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2680,Z7109,Z2680,Z2680⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3977 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,(R Z4972 u112 112),Z1018,Z1018⟩,⟨Z1950,Z6414,Z1950,Z1950⟩,⟨(R u120 Z2903 120),Z7691,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z250,Z4230,Z250,Z250⟩,⟨Z1172,(R Z5246 u96 96),Z1172,Z1172⟩,⟨Z2196,Z6682,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7850 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4600,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u77 Z1481 77),(R Z5651 u96 96),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R Z2452 u112 112),Z6897,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3430⟩,⟨⟨(R u16 Z771 16),(R (R Z4777 u78 78) u112 112),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u106 Z1752 106),Z6010,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2721 53),(R Z7169 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4024 u78 78) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,Z5009,Z1088,Z1088⟩,⟨Z1982,Z6482,Z1982,Z1982⟩,⟨(R u57 Z2927 57),Z7736,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z315,(R Z4425 u96 96),Z315,Z315⟩,⟨(R u120 Z1215 120),Z5311,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2239 u105 105),Z6736,(R Z2239 u105 105),(R Z2239 u105 105)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z4672 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1535,(R Z5718 u112 112),Z1535,Z1535⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R (R Z4826 u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z7280,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4072 u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,(R Z5102 u96 96),Z1115,Z1115⟩,⟨Z2021,Z6542,Z2021,Z2021⟩,⟨(R u121 Z3027 121),Z7764,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4462 u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1373 91),Z5558,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2348,Z6820,Z2348,Z2348⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u16 Z665 16),Z4730,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u91 Z1592 91),Z5806,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z7018,Z2639,Z2639⟩,Z3593⟩,⟨⟨Z917,(R Z4850 u78 78),Z917,Z917⟩,⟨(R u68 Z1853 68),Z6154,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),(R Z7577 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4896 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z6362,Z1924,Z1924⟩,⟨(R u117 Z2848 117),(R Z7666 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4136,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R Z5176 u112 112),Z1155,Z1155⟩,⟨(R Z2078 u112 112),Z6634,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3087,Z7834,Z3087,Z3087⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4520,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R Z5618 u96 96) u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2421,(R Z6862 u64 64),Z2421,Z2421⟩,Z3386⟩,⟨⟨(R u77 Z747 77),(R Z4759 u78 78),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u56 56),Z7124,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3996 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z4982 u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨(R u120 Z2907 120),Z7701,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4369 u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,(R Z5261 u112 112),Z1178,Z1178⟩,⟨Z2212,(R Z6698 u64 64),Z2212,Z2212⟩,(R Z3181 u64 64)⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨Z1502,Z5677,Z1502,Z1502⟩,⟨(R u16 Z2463 16),Z6910,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3471⟩,⟨⟨(R u16 Z777 16),(R Z4782 u78 78),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1773,(R Z6026 u64 64),Z1773,Z1773⟩,⟨(R u53 Z2726 53),(R Z7237 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨Z1998,(R Z6491 u64 64),Z1998,Z1998⟩,⟨(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z7744,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z328,(R (R Z4441 u96 96) u112 112),Z328,Z328⟩,⟨(R Z1229 u96 96),(R Z5512 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2264 u42 42),Z6742,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3243⟩,⟨⟨(R u68 Z592 68),Z4689,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1555,(R Z5733 u112 112),Z1555,Z1555⟩,⟨Z2584,(R Z6991 u64 64),Z2584,Z2584⟩,Z3545⟩,⟨⟨Z877,(R (R Z4832 u78 78) u96 96),Z877,Z877⟩,⟨(R u4 Z1822 4),(R Z6098 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z7291 u64 64),Z2753,Z2753⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4080,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1120,(R Z5115 u96 96),Z1120,Z1120⟩,⟨Z2027,Z6558,Z2027,Z2027⟩,⟨(R u121 Z3037 121),(R Z7768 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4467 u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1377 91),(R Z5570 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2368,Z6825,Z2368,Z2368⟩,Z3339⟩,⟨⟨Z669,(R Z4737 u78 78),Z669,Z669⟩,⟨(R u91 Z1598 91),Z5816,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z7024,Z2649,Z2649⟩,Z3613⟩,⟨⟨(R Z942 u27 27),(R (R Z4869 u78 78) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1860 68),Z6178,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z7601,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z4903 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,Z6378,Z1939,Z1939⟩,⟨(R u120 Z2894 120),(R Z7677 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4164 u112 112),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1160,Z5191,Z1160,Z1160⟩,⟨(R u106 Z2180 106),(R Z6650 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3097,Z7838,Z3097,Z3097⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4536,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u91 Z1430 91),(R (R Z5632 u96 96) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u109 Z2439 109),(R Z6873 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3415⟩,⟨⟨Z751,(R Z4765 u78 78),Z751,Z751⟩,⟨(R Z1734 u42 42),Z5978,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2699 120),Z7141,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4000 u78 78) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4988 u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨(R u120 Z2911 120),(R Z7722 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z281,(R Z4396 u112 112),Z281,Z281⟩,⟨Z1182,Z5284,Z1182,Z1182⟩,⟨Z2222,Z6713,Z2222,Z2222⟩,Z3200⟩,⟨⟨(R u4 Z555 4),(R Z4653 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R Z5691 u112 112),Z1509,Z1509⟩,⟨(R Z2475 u64 64),(R Z6916 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3489⟩,⟨⟨(R u16 Z783 16),(R Z4815 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1789,Z6050,Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R Z7256 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4042 u78 78),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1103,(R Z5040 u112 112),Z1103,Z1103⟩,⟨Z2003,Z6506,Z2003,Z2003⟩,⟨Z2999,Z7754,Z2999,Z2999⟩⟩,⟨⟨Z333,(R Z4445 u96 96),Z333,Z333⟩,⟨(R u90 Z1326 90),(R Z5519 u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u106 Z2271 106),Z6758,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u77 Z639 77),Z4702,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1562,Z5742,Z1562,Z1562⟩,⟨(R Z2608 u122 122),Z7005,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3550⟩,⟨⟨(R Z890 u26 26),(R (R Z4837 u78 78) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z7518,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4096 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R Z5121 u96 96),Z1124,Z1124⟩,⟨Z2032,Z6574,Z2032,Z2032⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7783,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4487 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1387 91),Z5585,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 Z2382 109),Z6831,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3353⟩,⟨⟨(R u16 Z711 16),(R Z4742 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u16 Z1609 16),(R Z5844 u112 112),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2662,Z7031,Z2662,Z2662⟩,Z3632⟩,⟨⟨(R u91 Z958 91),(R Z4874 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1865,Z6198,Z1865,Z1865⟩,⟨(R u53 Z2820 53),Z7639,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R (R Z4887 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6218,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7651 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z170 68),Z4110,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,Z5135,Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z6606,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3075 u64 64),(R Z7795 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4496,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5593 u96 96),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2408,Z6844,Z2408,Z2408⟩,Z3373⟩,⟨⟨Z722,(R Z4749 u78 78),Z722,Z722⟩,⟨(R u16 Z1618 16),(R Z5852 u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2670,Z7050,Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z4930 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,Z6402,Z1947,Z1947⟩,⟨(R u120 Z2900 120),(R Z7684 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z228,(R Z4202 u96 96),Z228,Z228⟩,⟨Z1165,(R Z5235 u96 96),Z1165,Z1165⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z6670 u64 64),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R Z3102 u122 122),(R Z7845 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R Z518 u27 27),Z4552,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1472 u13 13),(R Z5642 u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2445,(R Z6880 u64 64),Z2445,Z2445⟩,Z3425⟩,⟨⟨(R u16 Z765 16),(R Z4772 u78 78),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u106 Z1743 106),Z5998,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2709 120),(R Z7166 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z5003,Z1070,Z1070⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,⟨(R u57 Z2920 57),(R Z7731 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z306,(R Z4421 u96 96),Z306,Z306⟩,⟨(R Z1207 u56 56),(R Z5297 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2236 u105 105),(R Z6730 u64 64),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3211⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4668 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1520,Z5705,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3500⟩,⟨⟨(R u1 Z825 1),(R Z4823 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,Z6074,Z1808,Z1808⟩,⟨(R u117 Z2742 117),Z7274,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4069 u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1110,Z5055,Z1110,Z1110⟩,⟨Z2012,Z6526,Z2012,Z2012⟩,⟨(R u57 Z3011 57),Z7760,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4457 u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5552 u112 112),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u109 (R u77 Z2330 77) 109),Z6798,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4722,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1573,(R Z5800 u112 112),Z1573,Z1573⟩,⟨Z2632,(R Z7015 u64 64),Z2632,Z2632⟩,Z3586⟩,⟨⟨(R u90 Z901 90),(R Z4844 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1838 4),Z6142,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7563 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3878,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R Z4892 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6350,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2845 117),(R Z7659 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4118,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,(R Z5172 u112 112),Z1146,Z1146⟩,⟨(R u120 Z2066 120),Z6622,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3084,Z7827,Z3084,Z3084⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4508,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5599 u96 96),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2418,Z6851,Z2418,Z2418⟩,Z3382⟩,⟨⟨(R u77 Z744 77),(R (R Z4755 u78 78) u96 96),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1659,Z5867,Z1659,Z1659⟩,⟨Z2681,Z7114,Z2681,Z2681⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3980 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4977,Z1023,Z1023⟩,⟨Z1952,Z6418,Z1952,Z1952⟩,⟨(R u120 Z2904 120),Z7693,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z251,Z4234,Z251,Z251⟩,⟨Z1175,(R Z5251 u112 112),Z1175,Z1175⟩,⟨Z2198,(R Z6686 u64 64),Z2198,Z2198⟩,⟨Z3158,(R Z7851 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z535 91),Z4604,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u77 Z1487 77),(R Z5652 u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u16 Z2458 16),Z6898,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3456⟩,⟨⟨(R u16 Z772 16),(R Z4778 u78 78),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u106 Z1755 106),Z6014,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2722 53),(R Z7171 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,Z5011,Z1090,Z1090⟩,⟨Z1984,Z6486,Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z7737,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z316,(R Z4428 u96 96),Z316,Z316⟩,⟨(R u120 Z1218 120),Z5312,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2241 u105 105),Z6737,(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z581 68),Z4674,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u90 Z1544 90),Z5722,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2576,(R Z6981 u64 64),Z2576,Z2576⟩,Z3506⟩,⟨⟨(R Z859 u89 89),(R (R Z4827 u78 78) u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1816,Z6086,Z1816,Z1816⟩,⟨(R u117 Z2748 117),Z7287,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4074,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1116,(R Z5108 u112 112),Z1116,Z1116⟩,⟨Z2024,Z6546,Z2024,Z2024⟩,⟨(R u121 Z3028 121),(R Z7765 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4464 u96 96),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1374 91),(R Z5566 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2362,Z6821,Z2362,Z2362⟩,Z3321⟩,⟨⟨(R u16 Z666 16),Z4732,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1594,Z5808,Z1594,Z1594⟩,⟨Z2646,(R Z7021 u64 64),Z2646,Z2646⟩,Z3594⟩,⟨⟨(R Z938 u27 27),(R (R Z4852 u78 78) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),Z6158,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),(R Z7587 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R Z4897 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z6366,Z1931,Z1931⟩,⟨(R u120 Z2890 120),(R Z7672 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4137 u96 96),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1156,(R Z5177 u112 112),Z1156,Z1156⟩,⟨(R u106 Z2173 106),Z6638,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3088,Z7835,Z3088,Z3088⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4526 u112 112),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5622 u96 96),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R Z2423 u45 45),Z6864,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3388⟩,⟨⟨Z748,(R (R Z4761 u78 78) u112 112),Z748,Z748⟩,⟨(R Z1706 u105 105),Z5958,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u120 Z2693 120),Z7132,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3997 u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R (R Z4984 u96 96) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1964,Z6434,Z1964,Z1964⟩,⟨(R u120 Z2908 120),(R Z7704 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4370 u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,(R Z5278 u112 112),Z1179,Z1179⟩,⟨Z2214,Z6702,Z2214,Z2214⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z4649 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1503,(R Z5687 u112 112),Z1503,Z1503⟩,⟨(R u16 Z2467 16),Z6913,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3472⟩,⟨⟨(R u16 Z778 16),(R Z4783 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z7244,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R Z5036 u112 112),Z1100,Z1100⟩,⟨Z2000,Z6494,Z2000,Z2000⟩,⟨(R u57 Z2947 57),(R Z7747 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z329,(R (R Z4442 u96 96) u112 112),Z329,Z329⟩,⟨(R u57 Z1253 57),(R (R Z5514 u96 96) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2266 u42 42),Z6745,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3244⟩,⟨⟨(R Z595 u80 80),Z4690,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1556,(R Z5735 u112 112),Z1556,Z1556⟩,⟨Z2585,Z6997,Z2585,Z2585⟩,Z3546⟩,⟨⟨(R Z885 u26 26),(R (R Z4833 u78 78) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1825 4),Z6102,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z7508,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4086,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,(R Z5116 u96 96),Z1121,Z1121⟩,⟨Z2028,Z6562,Z2028,Z2028⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7777,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4468 u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1384 91),(R Z5571 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2374 u42 42),Z6827,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3341⟩,⟨⟨(R Z677 u13 13),(R (R Z4738 u78 78) u96 96),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1599,(R Z5838 u112 112),Z1599,Z1599⟩,⟨Z2656,(R Z7026 u64 64),Z2656,Z2656⟩,Z3614⟩,⟨⟨(R Z943 u27 27),(R Z4870 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1862 68),Z6182,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z7631 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z4908 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1941,Z6382,Z1941,Z1941⟩,⟨(R u120 Z2895 120),Z7678,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4166,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,Z5192,Z1161,Z1161⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6654,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨Z3098,(R Z7839 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z493,Z4542,Z493,Z493⟩,⟨Z1447,(R (R Z5633 u96 96) u112 112),Z1447,Z1447⟩,⟨(R u109 Z2440 109),Z6874,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3417⟩,⟨⟨(R Z756 u80 80),(R Z4766 u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1735,Z5982,Z1735,Z1735⟩,⟨(R u120 Z2703 120),(R Z7144 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4001 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4989 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,Z6454,Z1971,Z1971⟩,⟨(R u57 Z2914 57),Z7725,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z301,Z4398,Z301,Z301⟩,⟨Z1184,(R Z5292 u112 112),Z1184,Z1184⟩,⟨Z2223,Z6719,Z2223,Z2223⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4654 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1510,(R Z5692 u112 112),Z1510,Z1510⟩,⟨Z2507,(R Z6958 u64 64),Z2507,Z2507⟩,Z3491⟩,⟨⟨(R u16 Z784 16),(R Z4817 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1790,Z6054,Z1790,Z1790⟩,⟨(R u117 Z2737 117),Z7261,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4044 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1104,(R Z5041 u112 112),Z1104,Z1104⟩,⟨Z2007,Z6510,Z2007,Z2007⟩,⟨(R u57 Z3000 57),Z7755,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z334,(R Z4446 u96 96),Z334,Z334⟩,⟨(R u90 Z1328 90),(R Z5520 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2282 106),Z6760,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4705,(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1563,Z5751,Z1563,Z1563⟩,⟨(R Z2610 u122 122),Z7006,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3581⟩,⟨⟨(R u90 Z892 90),(R Z4838 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),Z7527,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4098,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R Z5124 u96 96),Z1125,Z1125⟩,⟨(R Z2051 u56 56),Z6582,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z3052,Z7787,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z379 68),(R Z4488 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5586,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u106 Z2391 106),Z6832,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3355⟩,⟨⟨(R u16 Z712 16),(R (R Z4744 u78 78) u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1611,(R Z5845 u112 112),Z1611,Z1611⟩,⟨Z2665,(R Z7033 u64 64),Z2665,Z2665⟩,Z3633⟩,⟨⟨(R u91 Z961 91),(R Z4875 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7642 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R (R Z4888 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z6222,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7654,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z171 68),Z4112,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,Z5137,Z1134,Z1134⟩,⟨(R Z2056 u56 56),Z6610,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3077 u64 64),(R Z7807 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4502,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1394,(R Z5595 u96 96),Z1394,Z1394⟩,⟨Z2409,Z6845,Z2409,Z2409⟩,Z3375⟩,⟨⟨Z723,(R Z4750 u78 78),Z723,Z723⟩,⟨(R u16 Z1620 16),Z5856,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2674,(R Z7052 u64 64),Z2674,Z2674⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z4966 u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z6406,Z1948,Z1948⟩,⟨(R u120 Z2901 120),(R Z7686 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z248,Z4206,Z248,Z248⟩,⟨Z1167,(R (R Z5240 u96 96) u112 112),Z1167,Z1167⟩,⟨Z2189,Z6674,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7847 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4594 u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1473 u13 13),(R Z5646 u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2446,(R Z6882 u64 64),Z2446,Z2446⟩,Z3427⟩,⟨⟨(R u16 Z768 16),(R Z4773 u78 78),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u106 Z1746 106),Z6002,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2710 120),Z7167,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4022 u78 78) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z5005 u112 112),Z1076,Z1076⟩,⟨Z1976,Z6474,Z1976,Z1976⟩,⟨(R u57 Z2922 57),Z7734,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z309,(R Z4422 u96 96),Z309,Z309⟩,⟨(R Z1208 u56 56),Z5302,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2237 u105 105),Z6731,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3228⟩,⟨⟨(R u4 Z566 4),(R Z4670 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1531 90),Z5706,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3501⟩,⟨⟨(R u65 Z840 65),(R Z4824 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6077,Z1813,Z1813⟩,⟨(R u117 Z2744 117),Z7275,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4070 u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1113,Z5056,Z1113,Z1113⟩,⟨Z2013,(R Z6530 u64 64),Z2013,Z2013⟩,⟨(R u57 Z3013 57),(R Z7762 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4458 u96 96),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z5556,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u109 (R u77 Z2336 77) 109),(R Z6805 u64 64),(R u109 (R u77 Z2336 77) 109),(R u109 (R u77 Z2336 77) 109)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u16 Z663 16),Z4726,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u91 Z1590 91),(R Z5801 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2634,Z7016,Z2634,Z2634⟩,Z3589⟩,⟨⟨(R u90 Z908 90),(R Z4846 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1848 68),Z6146,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7573,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z4893 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6354,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2846 117),Z7661,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z175,Z4120,Z175,Z175⟩,⟨Z1151,(R Z5173 u112 112),Z1151,Z1151⟩,⟨(R u120 Z2068 120),(R Z6626 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3085,(R Z7831 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z440,Z4510,Z440,Z440⟩,⟨(R Z1419 u27 27),(R (R Z5601 u96 96) u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2419,Z6852,Z2419,Z2419⟩,Z3384⟩,⟨⟨(R u77 Z745 77),(R Z4756 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u1 Z1663 1),Z5868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2689 u56 56),(R Z7117 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z4979 u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,Z6422,Z1954,Z1954⟩,⟨(R u120 Z2905 120),(R Z7696 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z254,Z4236,Z254,Z254⟩,⟨Z1176,Z5256,Z1176,Z1176⟩,⟨Z2207,Z6690,Z2207,Z2207⟩,(R Z3179 u64 64)⟩,⟨⟨(R u91 Z538 91),Z4612,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5656 u112 112),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2459,(R Z6900 u64 64),Z2459,Z2459⟩,Z3469⟩,⟨⟨(R u16 Z773 16),(R Z4779 u78 78),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1761,Z6018,Z1761,Z1761⟩,⟨(R u53 Z2724 53),Z7227,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R Z5022 u112 112),Z1093,Z1093⟩,⟨Z1986,(R Z6489 u64 64),Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z7738,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z322,(R Z4433 u96 96),Z322,Z322⟩,⟨(R u120 Z1221 120),(R Z5509 u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2242,Z6739,Z2242,Z2242⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z586 68),Z4676,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5723,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2581,Z6986,Z2581,Z2581⟩,Z3531⟩,⟨⟨Z864,(R (R Z4829 u78 78) u96 96),Z864,Z864⟩,⟨Z1817,Z6090,Z1817,Z1817⟩,⟨(R u117 Z2751 117),(R Z7289 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4076,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,Z5113,Z1118,Z1118⟩,⟨Z2025,Z6550,Z2025,Z2025⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7766,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4465 u96 96),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u91 Z1375 91),(R Z5567 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2363,Z6823,Z2363,Z2363⟩,Z3331⟩,⟨⟨(R u16 Z667 16),(R Z4733 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u91 Z1596 91),Z5814,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,Z7022,Z2647,Z2647⟩,Z3595⟩,⟨⟨Z940,(R Z4856 u78 78),Z940,Z940⟩,⟨(R u68 Z1857 68),Z6162,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),Z7593,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z4901 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z6370,Z1935,Z1935⟩,⟨(R u120 Z2892 120),Z7673,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4142,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,Z5182,Z1157,Z1157⟩,⟨(R u106 Z2175 106),Z6642,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3095,(R Z7836 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u106 Z470 106),(R Z4528 u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5623 u96 96),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2426,Z6865,Z2426,Z2426⟩,Z3412⟩,⟨⟨Z749,(R Z4762 u78 78),Z749,Z749⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨Z2694,Z7134,Z2694,Z2694⟩,Z3682⟩⟩,⟨⟨⟨Z35,(R (R Z3998 u78 78) u96 96),Z35,Z35⟩,⟨(R u117 Z1056 117),(R Z4985 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,Z6442,Z1965,Z1965⟩,⟨(R u120 Z2909 120),Z7718,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4374,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,Z5282,Z1180,Z1180⟩,⟨Z2220,(R Z6706 u64 64),Z2220,Z2220⟩,Z3183⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4650 u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1504,(R Z5688 u112 112),Z1504,Z1504⟩,⟨(R u16 Z2469 16),Z6914,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3475⟩,⟨⟨(R u16 Z779 16),(R (R Z4813 u78 78) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1787,Z6034,Z1787,Z1787⟩,⟨(R u53 Z2732 53),Z7248,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z5037 u112 112),Z1101,Z1101⟩,⟨Z2001,Z6498,Z2001,Z2001⟩,⟨(R u57 Z2948 57),Z7750,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z330,(R (R Z4443 u96 96) u112 112),Z330,Z330⟩,⟨(R u57 Z1254 57),(R Z5516 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2268 u42 42),Z6746,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3247⟩,⟨⟨(R u77 Z637 77),Z4691,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1557,(R Z5736 u112 112),Z1557,Z1557⟩,⟨Z2602,Z6998,Z2602,Z2602⟩,Z3547⟩,⟨⟨Z887,(R (R Z4835 u78 78) u96 96),Z887,Z887⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),Z7510,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4088,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1122,(R Z5118 u96 96),Z1122,Z1122⟩,⟨Z2029,(R Z6566 u64 64),Z2029,Z2029⟩,⟨(R u121 Z3039 121),Z7778,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4470,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1385 91),Z5576,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6828 u64 64),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3351⟩,⟨⟨Z705,(R Z4739 u78 78),Z705,Z705⟩,⟨(R Z1603 u96 96),(R Z5840 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2660,Z7027,Z2660,Z2660⟩,Z3619⟩,⟨⟨(R u91 Z948 91),(R Z4871 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1863 68),Z6186,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),Z7637,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3922 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z4914 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z6386,Z1942,Z1942⟩,⟨(R u120 Z2897 120),(R Z7681 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4170,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,(R Z5222 u96 96),Z1162,Z1162⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6658,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3099 u122 122),(R Z7841 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z514 u27 27),Z4544,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1469,(R (R Z5635 u96 96) u112 112),Z1469,Z1469⟩,⟨(R u109 Z2441 109),(R Z6877 u64 64),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3418⟩,⟨⟨(R u16 Z759 16),(R Z4767 u78 78),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R Z1736 u42 42),Z5986,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2705 120),Z7154,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4003 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4990 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z6458,Z1972,Z1972⟩,⟨(R u57 Z2916 57),(R Z7726 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z302,Z4400,Z302,Z302⟩,⟨Z1203,(R Z5293 u112 112),Z1203,Z1203⟩,⟨Z2224,Z6725,Z2224,Z2224⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u4 Z560 4),(R Z4656 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1514,Z5697,Z1514,Z1514⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6965,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩,⟨⟨Z811,(R (R Z4819 u78 78) u112 112),Z811,Z811⟩,⟨Z1796,Z6058,Z1796,Z1796⟩,⟨(R u117 Z2738 117),Z7262,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4046 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1105,Z5046,Z1105,Z1105⟩,⟨Z2008,Z6514,Z2008,Z2008⟩,⟨(R u57 Z3001 57),Z7756,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4449 u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1331 90),(R Z5525 u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u106 Z2284 106),Z6761,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4706,(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1567,(R Z5796 u112 112),Z1567,Z1567⟩,⟨(R Z2611 u122 122),Z7007,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3582⟩,⟨⟨(R u90 Z895 90),(R Z4840 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1834 4),Z6130,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),(R Z7530 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4100,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R Z5125 u96 96),Z1126,Z1126⟩,⟨Z2052,Z6594,Z2052,Z2052⟩,⟨Z3072,(R Z7790 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z384 u80 80),Z4490,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5587 u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2401,Z6834,Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u16 Z713 16),(R Z4745 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u16 Z1612 16),(R Z5846 u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2666,Z7034,Z2666,Z2666⟩,Z3635⟩,⟨⟨Z966,(R (R Z4883 u78 78) u112 112),Z966,Z966⟩,⟨(R u53 Z1874 53),Z6206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z7647,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4889 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z6226,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),Z7655,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4114,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R Z5158 u112 112),Z1135,Z1135⟩,⟨(R u120 Z2059 120),Z6614,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3078 u64 64),(R Z7814 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4504,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1413,(R Z5596 u96 96),Z1413,Z1413⟩,⟨Z2410,(R Z6847 u64 64),Z2410,Z2410⟩,Z3376⟩,⟨⟨(R u77 Z742 77),(R Z4751 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u16 Z1623 16),Z5861,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2675,Z7107,Z2675,Z2675⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z4970,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6410,Z1949,Z1949⟩,⟨(R u120 Z2902 120),(R Z7687 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z249,Z4218,Z249,Z249⟩,⟨Z1169,(R Z5245 u96 96),Z1169,Z1169⟩,⟨Z2194,Z6678,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7849,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4596 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u77 Z1476 77),(R Z5650 u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2447,Z6884,Z2447,Z2447⟩,Z3428⟩,⟨⟨(R u16 Z770 16),(R Z4775 u78 78),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u106 Z1749 106),Z6006,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2716,Z7168,Z2716,Z2716⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R (R Z4023 u78 78) u112 112),Z88,Z88⟩,⟨Z1087,Z5006,Z1087,Z1087⟩,⟨Z1977,Z6478,Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z7735,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z310,(R Z4424 u96 96),Z310,Z310⟩,⟨(R u120 Z1212 120),Z5306,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2238 u105 105),Z6734,(R Z2238 u105 105),(R Z2238 u105 105)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4671 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u90 Z1533 90),Z5707,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6977,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3503⟩,⟨⟨(R u65 Z843 65),(R Z4825 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6078,Z1814,Z1814⟩,⟨(R u117 Z2745 117),Z7279,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4071 u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R Z5066 u112 112),Z1114,Z1114⟩,⟨Z2014,Z6538,Z2014,Z2014⟩,⟨(R u121 Z3026 121),Z7763,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4461 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1372 91),Z5557,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6818,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u16 Z664 16),Z4728,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u91 Z1591 91),Z5804,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2635,Z7017,Z2635,Z2635⟩,Z3591⟩,⟨⟨Z913,(R Z4848 u78 78),Z913,Z913⟩,⟨(R u68 Z1851 68),Z6150,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),Z7574,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4895 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6358,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2847 117),Z7663,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4122,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1153,(R Z5175 u112 112),Z1153,Z1153⟩,⟨(R u120 Z2072 120),Z6630,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3086,Z7833,Z3086,Z3086⟩⟩,⟨⟨(R Z462 u42 42),Z4518,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1420 u26 26),(R Z5607 u96 96),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2420,(R Z6855 u64 64),Z2420,Z2420⟩,Z3385⟩,⟨⟨(R u77 Z746 77),(R Z4757 u78 78),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u65 Z1689 65),Z5872,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2691 u56 56),Z7119,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3984 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z4980 u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z6426,Z1961,Z1961⟩,⟨(R u120 Z2906 120),Z7699,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z257,Z4242,Z257,Z257⟩,⟨Z1177,Z5259,Z1177,Z1177⟩,⟨Z2210,Z6694,Z2210,Z2210⟩,(R Z3180 u64 64)⟩,⟨⟨Z541,Z4618,Z541,Z541⟩,⟨Z1500,(R Z5673 u112 112),Z1500,Z1500⟩,⟨(R u16 Z2461 16),Z6903,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3470⟩,⟨⟨(R u16 Z774 16),(R Z4781 u78 78),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z7229,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4029 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1097,Z5026,Z1097,Z1097⟩,⟨Z1995,(R Z6490 u64 64),Z1995,Z1995⟩,⟨(R u121 Z2936 121),(R Z7740 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z327,(R Z4436 u96 96),Z327,Z327⟩,⟨(R u120 Z1224 120),(R Z5510 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,Z6741,Z2248,Z2248⟩,Z3237⟩,⟨⟨(R u68 Z587 68),Z4683,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,Z5724,Z1553,Z1553⟩,⟨Z2582,Z6988,Z2582,Z2582⟩,Z3540⟩,⟨⟨Z871,(R (R (R Z4831 u78 78) u96 96) u112 112),Z871,Z871⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R (R u117 Z2752 117) u125 125),Z7290,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4078,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1119,Z5114,Z1119,Z1119⟩,⟨Z2026,Z6554,Z2026,Z2026⟩,⟨(R u121 Z3036 121),(R Z7767 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4466 u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1376 91),(R Z5569 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2364,Z6824,Z2364,Z2364⟩,Z3337⟩,⟨⟨(R u16 Z668 16),(R Z4734 u78 78),(R u16 Z668 16),(R u16 Z668 16)⟩,⟨(R u91 Z1597 91),Z5815,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2648,Z7023,Z2648,Z2648⟩,Z3596⟩,⟨⟨(R Z941 u27 27),(R Z4858 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),(R Z6166 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),(R Z7596 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R Z4902 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6374,Z1937,Z1937⟩,⟨(R u120 Z2893 120),Z7674,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4154,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5186,Z1158,Z1158⟩,⟨(R u106 Z2177 106),Z6646,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3096,Z7837,Z3096,Z3096⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4534,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u91 Z1429 91),(R Z5624 u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u109 Z2438 109),Z6870,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3413⟩,⟨⟨Z750,(R Z4763 u78 78),Z750,Z750⟩,⟨Z1724,Z5974,Z1724,Z1724⟩,⟨(R u120 Z2697 120),(R Z7136 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3999 u78 78) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4986 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,(R Z6446 u64 64),Z1966,Z1966⟩,⟨(R u120 Z2910 120),Z7719,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4380,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,Z5283,Z1181,Z1181⟩,⟨Z2221,(R Z6710 u64 64),Z2221,Z2221⟩,Z3199⟩,⟨⟨(R u4 Z554 4),(R Z4652 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1508,(R Z5690 u112 112),Z1508,Z1508⟩,⟨(R u16 Z2472 16),Z6915,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3488⟩,⟨⟨(R u16 Z780 16),(R Z4814 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1788,Z6046,Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z7253,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4040 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R Z5039 u112 112),Z1102,Z1102⟩,⟨Z2002,Z6502,Z2002,Z2002⟩,⟨(R u57 Z2951 57),(R Z7753 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z332,(R (R Z4444 u96 96) u112 112),Z332,Z332⟩,⟨(R u90 Z1325 90),(R Z5518 u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u106 Z2270 106),(R Z6747 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3256⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4692,(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1561,(R Z5737 u112 112),Z1561,Z1561⟩,⟨(R Z2607 u122 122),(R Z7000 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3548⟩,⟨⟨(R Z888 u26 26),(R (R Z4836 u78 78) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),(R Z7511 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4094 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R (R Z5120 u96 96) u112 112),Z1123,Z1123⟩,⟨Z2030,Z6570,Z2030,Z2030⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7782,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4486 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1386 91),Z5584,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6830,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3352⟩,⟨⟨(R u16 Z710 16),(R Z4740 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1608,(R Z5842 u112 112),Z1608,Z1608⟩,⟨Z2661,(R Z7030 u64 64),Z2661,Z2661⟩,Z3620⟩,⟨⟨(R u91 Z954 91),(R Z4873 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),Z6190,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),Z7638,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z4920,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z6394,Z1945,Z1945⟩,⟨(R u120 Z2898 120),Z7682,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4186,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1163,(R Z5228 u112 112),Z1163,Z1163⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z6662,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R Z3100 u122 122),Z7843,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z515,Z4546,Z515,Z515⟩,⟨(R Z1470 u13 13),(R (R Z5636 u96 96) u112 112),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u109 Z2442 109),Z6878,(R u109 Z2442 109),(R u109 Z2442 109)⟩,Z3422⟩,⟨⟨(R u16 Z761 16),(R Z4770 u78 78),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R Z1738 u42 42),Z5990,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2706,Z7159,Z2706,Z2706⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4995 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,⟨(R u57 Z2917 57),Z7728,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z303,Z4410,Z303,Z303⟩,⟨(R Z1205 u56 56),(R Z5295 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2225,Z6727,Z2225,Z2225⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u4 Z561 4),(R Z4662 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1515,Z5699,Z1515,Z1515⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6966,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3495⟩,⟨⟨(R u1 Z814 1),(R Z4820 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z6062,Z1802,Z1802⟩,⟨(R u117 Z2740 117),(R Z7264 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4047 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1107,Z5048,Z1107,Z1107⟩,⟨Z2009,Z6518,Z2009,Z2009⟩,⟨(R u57 Z3002 57),(R Z7758 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4450 u96 96),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z5530,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨(R Z2293 u112 112),(R Z6763 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4707,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1568,(R Z5797 u112 112),Z1568,Z1568⟩,⟨Z2613,(R Z7008 u64 64),Z2613,Z2613⟩,Z3583⟩,⟨⟨Z897,(R (R Z4842 u78 78) u112 112),Z897,Z897⟩,⟨(R u4 Z1836 4),Z6134,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7534,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4102,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,(R Z5126 u96 96),Z1127,Z1127⟩,⟨(R Z2053 u56 56),(R Z6598 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3073 u64 64),Z7792,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z387,Z4492,Z387,Z387⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5589 u96 96),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2406,Z6835,Z2406,Z2406⟩,Z3359⟩,⟨⟨(R u16 Z714 16),(R Z4746 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u16 Z1614 16),(R Z5850 u112 112),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2668,(R Z7035 u64 64),Z2668,Z2668⟩,Z3637⟩,⟨⟨Z970,(R (R Z4884 u78 78) u112 112),Z970,Z970⟩,⟨(R u117 Z1900 117),Z6210,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7648,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32193 ok32193)

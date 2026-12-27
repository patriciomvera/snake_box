import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473761) (lf 999887088541499418) (lf 155653)) (node (lf 8486322024707295297670) (lf 1008923973201428566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364581849158054887438) (lf 139653412798566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 7674521151578461880332) (lf 7315693645) (lf 7315693645))) (node (node (lf 1646725) (lf 112155286667271) (lf 7674701306558673305632) (lf 1646725)) (node (lf 8781505959783715651750) (lf 136348502556792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788998) (lf 1022399588180606988) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056403) (lf 6051207674188580175886) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 117656670355508) (lf 6789194543922755797030) (lf 1543675923)) (node (lf 66524279119913) (lf 8265060175009817395246) (lf 66524279119913) (lf 66524279119913)) (node (lf 1567305453124927564) (lf 1022407285701640218) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2056411) (lf 107761669537806) (lf 2056411) (lf 2056411))) (node (node (lf 1220749) (lf 15301927012) (lf 118760007204926) (lf 1220749)) (node (lf 1035945575462789254) (lf 125356540198966) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266394278) (lf 1022421581366280248) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 7231817313704694988822) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3342697) (lf 101165404979226) (lf 1597575)) (node (lf 11879653541) (lf 1026940568519524357) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192777) (lf 9371954907919625748556) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 7231862344203410636812) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 136347495268359) (lf 108862389141536) (lf 11476770955)) (node (lf 132503030849681) (lf 14630469676) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804653068439) (lf 1022398488803180558) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 7674539167076483022862) (lf 2023543) (lf 2023543))) (node (node (lf 1243022086067363844) (lf 8321925127) (lf 828759094633889840) (lf 1243022086067363844)) (node (lf 4228309039) (lf 1008901982364893230) (lf 4228309039) (lf 4228309039)) (node (lf 53332287299617) (lf 1022425977802244128) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443678910) (lf 7305586274501646270484) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6509830169) (lf 17046683655) (lf 127556503011396) (lf 6509830169)) (node (lf 15638012103) (lf 13690847308) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522871) (lf 8560009908611962896406) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1613957) (lf 3424627) (lf 14899429402) (lf 1613957)) (node (lf 26941055082509) (lf 123154228805728) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823225868432) (lf 1035951066443415630) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192074417) (lf 999903580276637708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 918813498284261508) (lf 95666571952174) (lf 6789194542823244169252) (lf 918813498284261508)) (node (lf 11363716797751741415444) (lf 123151745400876) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564384969) (lf 1044959917650018318) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 6789140487533087719438) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 981884780365135877) (lf 8560262124484747264048) (lf 3825410071)) (node (lf 1515681) (lf 14362001460) (lf 1515681) (lf 1515681)) (node (lf 843875) (lf 124805576359972) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 8560009907512451268628) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 1080976068271767559) (lf 14496268376) (lf 11476983971)) (node (lf 981896882577490058) (lf 16643981390) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8855486620552901755048) (lf 16846028880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457357) (lf 8560117995003019984918) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598021) (lf 3473789) (lf 7010555469509138186272) (lf 598021)) (node (lf 91277957943850287122169894) (lf 1144039658134208517) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352197) (lf 9371972930014716657754) (lf 14564352197) (lf 14564352197)) (node (lf 974947) (lf 118756651761676) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 95666572329006) (lf 882795693092667428) (lf 3288473613)) (node (lf 135802102669463) (lf 1144009971319865390) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191374922) (lf 1022405086409916438) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905775325369) (lf 8560081961807954444302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942553) (lf 13691314252) (lf 114361557975096) (lf 14563942553)) (node (lf 15369543875) (lf 139646433083444) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229124) (lf 16845684774) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522847) (lf 104463537258516) (lf 3522847) (lf 3522847))) (node (node (lf 56628540203047) (lf 125353251864654) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 14630748250) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 7010402336126691033100) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 7969930271034297679894) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 738675007458410522) (lf 548871)) (node (lf 3825541159) (lf 1035945570965700694) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 16644014200) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 7010456379322219577356) (lf 7315497005) (lf 7315497005))) (node (node (lf 1384601) (lf 117653515894789) (lf 104464342564896) (lf 1384601)) (node (lf 8781505959233624260750) (lf 11677319212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110882003) (lf 1022408384273760268) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 7010438366023221690382) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 119852807651335) (lf 8560118003799113007142) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 1116988373153202222) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 140202833862871) (lf 1022425977399590938) (lf 140202833862871) (lf 140202833862871)) (node (lf 1711436586065756252) (lf 936826793993306126) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 4228128795) (lf 15436144742) (lf 14899724350) (lf 4228128795)) (node (lf 5436416071) (lf 12214829110) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1022435875017654328) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 8559982887014198624278) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3457387) (lf 8560145018799807512602) (lf 1335443)) (node (lf 15637815465) (lf 1080983764853276677) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461298487312) (lf 8855473095452583051340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194343) (lf 7674593209172499939340) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 139646903238700) (lf 972865486616985632) (lf 13624270987)) (node (lf 1466419) (lf 16107044908) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1022405085873045518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 6051252710184853962766) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 139646432870407) (lf 999903582692556848) (lf 5838921751)) (node (lf 12819292335) (lf 9371972905825460846638) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401054597152) (lf 138003608764448) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 6789095454835348815892) (lf 3416479) (lf 3416479))) (node (node (lf 15100813465) (lf 963882479369502796) (lf 118760544075846) (lf 15100813465)) (node (lf 14564335817) (lf 125358016593996) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404841) (lf 124807858061382) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309881) (lf 999889287296352278) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3375481) (lf 7010501426313609642016) (lf 319495)) (node (lf 11068532859376786292748) (lf 1035953267547095140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 1144040757645852750) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 999906878811570188) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723237347941498886) (lf 981880385338818606) (lf 792723700545093668) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 119855089664044) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 1022401787740766228) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 738668410388643854) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972893717) (lf 1008906381149601846) (lf 1044957171152650288) (lf 5972893717)) (node (lf 4765294659) (lf 15435874356) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 16845668388) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 738671708923527188) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 112159112527948) (lf 15570108508) (lf 1351717)) (node (lf 42336231399437) (lf 123159664394326) (lf 42336231399437) (lf 42336231399437)) (node (lf 909421) (lf 15235481688) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 855766398747000854) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335897) (lf 3383707) (lf 999895885037305888) (lf 335897)) (node (lf 97318524510351) (lf 1117019160351539302) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564237461) (lf 8486529217773582450784) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 127552744914956) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1144009971924451374) (lf 8560181053094384680996) (lf 5436219409)) (node (lf 105015642742935) (lf 11677581358) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 1022418280549646358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136904835801273) (lf 8560117990604973473806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111123) (lf 1105998) (lf 1044957171689521208) (lf 14698111123)) (node (lf 15369609413) (lf 1080983764853276724) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 936845486160740400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 999907978860085268) (lf 3277089) (lf 3277089))) (node (node (lf 96218610196643) (lf 131948912164869) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724033677) (lf 131956428636256) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 999877191997177868) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 118757322850326) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 7010555466210603302938) (lf 286739)) (node (lf 7046766629) (lf 1117010364258517078) (lf 7046766629) (lf 7046766629)) (node (lf 44535523155985) (lf 112158508171340) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957302001868) (lf 6789122472035066576908) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1138699) (lf 123154228576300) (lf 882793494069411872) (lf 1138699)) (node (lf 62125695672337) (lf 426028) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 1022425976460066828) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 675618015605342222) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 125351036878855) (lf 114360350015526) (lf 12013723795)) (node (lf 12416639129) (lf 9150548926545760272430) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465621479638) (lf 1044959918455324698) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1720444884832141422) (lf 118756785979406) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812127759) (lf 16644087928) (lf 999913479639531588) (lf 1812127759)) (node (lf 5973286981) (lf 1080963973643878454) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 1044959920468590648) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375413) (lf 6789122477532624715798) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3375473) (lf 8560181047596826542106) (lf 1089541)) (node (lf 3154485291) (lf 119855693922394) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911023) (lf 999895883695128588) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 11677319173) (lf 1044923081460252704) (lf 1155085)) (node (lf 100067571941522) (lf 112155421147180) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 1022418280012775438) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7231844330904412749838) (lf 7986798679) (lf 7986798679))) (node (node (lf 819738705199775878) (lf 918834388467810358) (lf 8560172052492199690288) (lf 819738705199775878)) (node (lf 139650796011694) (lf 9371981913024715604014) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709622460577) (lf 1022408385884373028) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 6493974571253223391252) (lf 3178761) (lf 3178761))) (node (node (lf 15100813465) (lf 1008918475643289676) (lf 972891874896052304) (lf 15100813465)) (node (lf 5302231115) (lf 13691224140) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 15235334214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 6789194535126662774806) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3473785) (lf 7969732118148251156512) (lf 1368199)) (node (lf 26941189349415) (lf 1080989262411497479) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794259) (lf 8855419057754612645974) (lf 1794259) (lf 1794259)) (node (lf 8892402629997261095088) (lf 999907978323214348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 95667176464518) (lf 1035923580867362862) (lf 7305739405685070168100) (lf 95667176464518)) (node (lf 93696104703966975552176150) (lf 1117019159478976556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711950553) (lf 1022418280415428628) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 747675609643401230) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893333) (lf 1080963975053443126) (lf 104465953177656) (lf 10268893333)) (node (lf 14161600707) (lf 17046683700) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 936839988602601510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 6789194534027151147028) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414891845003001860) (lf 117656670355534) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140365) (lf 136353804124246) (lf 51132727140365) (lf 51132727140365)) (node (lf 909355) (lf 2056284) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 7305793441184017317910) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1106053) (lf 3506559) (lf 7305739403486046912544) (lf 1106053)) (node (lf 131403519221903) (lf 131950321827952) (lf 131403519221903) (lf 131403519221903)) (node (lf 118761350267028) (lf 1080987064193646688) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007267) (lf 6493920524759159963662) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 1089588) (lf 999917875538624548) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 125356003328046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868826) (lf 1022435872735952918) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9187586568371679461560) (lf 7969849201842958352398) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805797005) (lf 14362402902) (lf 999907981678657598) (lf 10805797005)) (node (lf 56630687948871) (lf 1144039658134208564) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 124806381666352) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 999917874464882708) (lf 3309861) (lf 3309861))) (node (node (lf 100617059360931) (lf 136348502523982) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062963875027697804) (lf 126459138850916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1663147) (lf 7231790286609372577804) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 14899396630) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 96767358402586) (lf 1597573)) (node (lf 11342766245) (lf 1144031961552699397) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395977) (lf 9371927886321861476428) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211023) (lf 720652912367501324) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 126452763508780) (lf 7969885240535582031904) (lf 5033271307)) (node (lf 11879702697) (lf 100063880069164) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631447) (lf 124809469067276) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 6493947546356924235790) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 136348368306228) (lf 127554489745446) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 9371927869829187059758) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1022413883174158368) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 127552879132686) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580436119574) (lf 1015815) (lf 999917877686108228) (lf 1288063580436119574)) (node (lf 7047159881) (lf 963870384137617462) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 1022431477373730878) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522869) (lf 7674566193072293806102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3482023) (lf 118757591285786) (lf 565253)) (node (lf 95668988559498) (lf 1026943869269082208) (lf 95668988559498) (lf 95668988559498)) (node (lf 132506252353737) (lf 1035947767908483150) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 828739303424589836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797121270128132100) (lf 918829990421299246) (lf 127554087092256) (lf 9887797121270128132100)) (node (lf 11363716797751741530148) (lf 1035940071326973996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691792317210438467608) (lf 1022435872199081998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130791) (lf 999887087736193038) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 100064618463286) (lf 108863462883376) (lf 963870385950048390)) (node (lf 12819308721) (lf 1008906378532012084) (lf 12819308721) (lf 12819308721)) (node (lf 123709957996704) (lf 1022425978070679588) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293449) (lf 7674566191972782178324) (lf 3293449) (lf 3293449))) (node (node (lf 3422871587) (lf 1026932871938015239) (lf 13959397456) (lf 3422871587)) (node (lf 14698520779) (lf 15033172046) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803273) (lf 124809469624400) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 96767089967126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335879) (lf 3375485) (lf 90170691190816) (lf 335879)) (node (lf 34637904994319) (lf 1117018060974129252) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 8855446081551400173658) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 8560226075896518934540) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 1116988374025961518) (lf 101166076067876) (lf 2214731791)) (node (lf 105015777091751) (lf 11677368366) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 1022431474555158548) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543862660726840) (lf 7010555459613533536270) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805780629) (lf 1144014369366392837) (lf 999907981276004408) (lf 10805780629)) (node (lf 11953940559313576148996) (lf 117653516173364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705812644037) (lf 124809469280294) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293461) (lf 7969822183543728963604) (lf 3293461) (lf 3293461))) (node (node (lf 1026913085091496068) (lf 123154228576334) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 125358956118106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 15571116136) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 7969885235038023893014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 100064484048940) (lf 999900283083882528) (lf 1646727)) (node (lf 105015105872015) (lf 1144046255204073479) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154915709076) (lf 1117019159747559526) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023651) (lf 8559955861018387841038) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 5234917381) (lf 1044925280483508260) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 11677958190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 1044959918186889238) (lf 53332555817037) (lf 53332555817037)) (node (lf 1024123) (lf 104463134605326) (lf 1024123) (lf 1024123))) (node (node (lf 1269901) (lf 15033171975) (lf 999913479236878398) (lf 1269901)) (node (lf 127008023044291) (lf 12214452278) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 11811971120) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 5903651740395191353366) (lf 3309863) (lf 3309863))) (node (node (lf 6715398561535624495238) (lf 139646433083397) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 139653278580836) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 6493929530858903093260) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 7010483408616565243930) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 8560009910810986151962) (lf 90119)) (node (lf 1384489) (lf 1026938369496236037) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551566) (lf 136355548954736) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693613) (lf 999881590043754508) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253521) (lf 112159246352428) (lf 7969849211738563002400) (lf 1253521)) (node (lf 8781442908838841073806) (lf 1144050653720461432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788950) (lf 1022401787203895308) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056371) (lf 6124994650483552600078) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 117656804573236) (lf 8560081975002093977638) (lf 1812111379)) (node (lf 66524279119897) (lf 918829989817319470) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846489067610) (lf 1022408385213284378) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 891790797719519246) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971266199692) (lf 15435874309) (lf 122058542121022) (lf 87971266199692)) (node (lf 1035945575395639430) (lf 126456051843126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 1022425979412856888) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440943) (lf 7674539171474529533974) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1204363) (lf 3359083) (lf 7231979445490303877146) (lf 1204363)) (node (lf 12416524453) (lf 1026940570734198874) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298487368) (lf 8486529206778466173004) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8523735119) (lf 7674584201973245181964) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 8926494764) (lf 936836689597956128) (lf 13624254603)) (node (lf 16174686377) (lf 15033172012) (lf 16174686377) (lf 16174686377)) (node (lf 135804116066455) (lf 675618016075104270) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 693632414114856974) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220755) (lf 9060712500) (lf 8560118009296671146032) (lf 1220755)) (node (lf 69823216672815) (lf 8486529190285791756334) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401323098192) (lf 1022431475360464928) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1148555360443547838) (lf 7674521155976508391444) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6509830161) (lf 17046757502) (lf 936857580318883910) (lf 6509830161)) (node (lf 14027399365) (lf 117661435084876) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 15235317828) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211577) (lf 87970996813846) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3506547) (lf 127553684439066) (lf 1105927)) (node (lf 11068262641749675245580) (lf 123153624596487) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1080987069898653840) (lf 123153624596558) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507191877809) (lf 104463000387596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1171471) (lf 963865983540641797) (lf 7231916400593078714404) (lf 1171471)) (node (lf 1499191) (lf 139646433083436) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 15234875406) (lf 16711885015) (lf 16711885015)) (node (lf 17114783927) (lf 7010501416418004992014) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972893719) (lf 981884783251111990) (lf 118759067680816) (lf 5972893719)) (node (lf 1450145) (lf 14630469684) (lf 1450145) (lf 1450145)) (node (lf 1876195) (lf 124809469263908) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 6493992585651732906004) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 1080976069815566412) (lf 14899937368) (lf 12013854883)) (node (lf 1679437) (lf 1015886) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 124809066020952) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359055) (lf 101165136543766) (lf 3359055) (lf 3359055)))) (node (node (node (lf 204817) (lf 3506557) (lf 7674638256163890004000) (lf 204817)) (node (lf 91277957943850287122169870) (lf 1144039658604183652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352149) (lf 9150621008329054142554) (lf 14564352149) (lf 14564352149)) (node (lf 974931) (lf 122055186677772) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1144009971319816197) (lf 999906880422182948) (lf 5435957261)) (node (lf 105015642841255) (lf 100067235512366) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388745191374874) (lf 1022407285433204758) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905641238745) (lf 96766553096206) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139161) (lf 638981) (lf 999917876880801848) (lf 14564139161)) (node (lf 13758963909) (lf 1008923970718318644) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041039229092) (lf 1022418282294476848) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 107762072190996) (lf 3178785) (lf 3178785))) (node (node (lf 88858040197222780681601030) (lf 125353386082382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 139652607492186) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056431) (lf 7231763265011608305676) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 936831192039817238) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 90170288537626) (lf 155659)) (node (lf 7046766631) (lf 1035945571099918422) (lf 7046766631) (lf 7046766631)) (node (lf 44535523156041) (lf 139654620758136) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177957) (lf 7674539165976971395084) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646745) (lf 117656670355500) (lf 7305793446681575456800) (lf 1646745)) (node (lf 1450033) (lf 1008901980485435436) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 1022413881831981068) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 7231799294908138962958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 123154228576308) (lf 101166210285606) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 95665833754670) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202699612375) (lf 1022431474957811738) (lf 140202699612375) (lf 140202699612375)) (node (lf 1711436586065690716) (lf 999913476015652878) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 2214780943) (lf 16107217008) (lf 127556100358206) (lf 2214780943)) (node (lf 5973286983) (lf 139650191573046) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 124806918537272) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244337) (lf 84672461881366) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3506539) (lf 104463939911706) (lf 1597587)) (node (lf 15637881001) (lf 1080983766262743130) (lf 15637881001) (lf 15637881001)) (node (lf 101553901350691461298454544) (lf 9150621000632472748108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 7231916387398939181068) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476885643) (lf 95666437521454) (lf 999917875270189088) (lf 11476885643)) (node (lf 3691421747) (lf 16643981356) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1022407284896333838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 6493974567954688507918) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 12214902838) (lf 104465416306736) (lf 84023517546404981246148614)) (node (lf 17114325175) (lf 8855473078959908634670) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179345) (lf 1044959918857977888) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 7674539170375017906196) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 963882479503720524) (lf 13288308806) (lf 1319057)) (node (lf 15638077641) (lf 126457528238156) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 124809469542470) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326265) (lf 90170020102166) (lf 3326265) (lf 3326265)))) (node (node (node (lf 581639) (lf 3408249) (lf 7231862355198526914592) (lf 581639)) (node (lf 11068532857727317475340) (lf 1035953267681312868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107619411) (lf 1144046255204073550) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 8560172032700990390284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96216999387275) (lf 1008901983103090734) (lf 8560081973902582349860) (lf 96216999387275)) (node (lf 34638307581975) (lf 1144034160575987756) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 1022405086275698708) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 8560027918612425900046) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 1026920779524898870) (lf 14899609648) (lf 3825475609)) (node (lf 13356277955) (lf 16107044916) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1022413883576811558) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 6494001592850987663380) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 112159246745676) (lf 15571075176) (lf 29140078370853)) (node (lf 51132458688525) (lf 125358687682646) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 16846094424) (lf 893003) (lf 893003)) (node (lf 3490127) (lf 999903580947726358) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598041) (lf 3408255) (lf 8560081971703559094304) (lf 598041)) (node (lf 105015240155303) (lf 126452763689062) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443449493) (lf 8855464099248444571744) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 5534689832924518449166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 100064484048948) (lf 108862657576996) (lf 9731956877)) (node (lf 135802505322647) (lf 117659421818926) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1022421579084578838) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521933528) (lf 101164599672846) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698111115) (lf 14362001413) (lf 14899675192) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 1144034160575987764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1022431476434206768) (lf 1892455) (lf 1892455)) (node (lf 3293473) (lf 108861583835156) (lf 3293473) (lf 3293473))) (node (node (lf 100617059377319) (lf 131950321729614) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323533) (lf 136354475212896) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 78074720927756) (lf 1859755) (lf 1859755)) (node (lf 3440987) (lf 122055857766422) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 7674638252865355120666) (lf 1138821)) (node (lf 3825606697) (lf 117656066375685) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412361) (lf 8855401037858544992332) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7010483400919983849484) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 123154362794028) (lf 999906880153747488) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 123151745187884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 999881590177972238) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 126452763508788) (lf 118758396592166) (lf 14161207443)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 139653010940122) (lf 15234973722) (lf 139653010940122) (lf 139653010940122)) (node (lf 14093884496544902529086) (lf 9530212366) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079639) (lf 16644104312) (lf 8560226106682844512324) (lf 4228079639)) (node (lf 7047028805) (lf 1116992771199713334) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 16845832248) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391797) (lf 7010483406417541988374) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106501) (lf 3408241) (lf 999913476820959258) (lf 106501)) (node (lf 3020251147) (lf 119855828140122) (lf 3020251147) (lf 3020251147)) (node (lf 132506252353741) (lf 1144026463994871884) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718383) (lf 96766418878476) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217707533) (lf 11678031918) (lf 10738171936) (lf 42334217707533)) (node (lf 31339638579237) (lf 963882476215304236) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769431) (lf 1022425976594284558) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 7674566188674247294990) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 918834388602028086) (lf 107763951239216) (lf 963853893275631750)) (node (lf 1564857) (lf 12214255668) (lf 1564857) (lf 1564857)) (node (lf 123709958062288) (lf 1022413883442593828) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211529) (lf 6789122476433113088020) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 1008918473160097799) (lf 999917878491414608) (lf 15100813457)) (node (lf 6107537483) (lf 139651667968076) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388457) (lf 16845946950) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 7010555464011580047382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 3506553) (lf 738678305993293856) (lf 1630343)) (node (lf 26941189349391) (lf 1080989263955099748) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 8855473100950141190230) (lf 1728707) (lf 1728707)) (node (lf 1085498367919390896) (lf 8560181039900245147660) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95667109314694) (lf 1080959575597105157) (lf 7674674287159932289060) (lf 95667109314694)) (node (lf 93696104730988573316399126) (lf 126452159529004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272217) (lf 1022421578950361108) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 8560036925811680657422) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780631) (lf 100063880069125) (lf 7674728341350577111096) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 981896874993221684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1022431475763118118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 7674638249566820237332) (lf 3195157) (lf 3195157))) (node (node (lf 125905424130211) (lf 117656804573262) (lf 125905424130211) (lf 125905424130211)) (node (lf 51132458639373) (lf 14362312790) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 127558584352872) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 7674728322658879438870) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 139647037456389) (lf 7674674284960909033504) (lf 1187975)) (node (lf 105015105904807) (lf 131950456045680) (lf 105015105904807) (lf 105015105904807)) (node (lf 134154915823764) (lf 1144037459111149664) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007251) (lf 6789068429939049660430) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 112155286732805) (lf 8560262117887677497380) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 126455514972206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331803290) (lf 124804636835862) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1121531562716496056) (lf 855762000700489742) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1319067) (lf 14630838362) (lf 108864402407486) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 1144050653250650164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 124809469362224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 9932865556) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427555) (lf 8322138117) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062962225558880396) (lf 131956697071716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023323630321834) (lf 7674512144379207122956) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3195229) (lf 127553416003606) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 7674674281662374150170) (lf 1138823)) (node (lf 11879653543) (lf 1008926172224684122) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 8412724216084984234060) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 999887087601975308) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812062219) (lf 131950321729580) (lf 891800693324169248) (lf 1812062219)) (node (lf 132503030849705) (lf 13690830892) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 6789095451536813932558) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 136347495333895) (lf 7231952435987167510576) (lf 1220629)) (node (lf 16711622809) (lf 8412724199592309817390) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 1022418281220735008) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310257855) (lf 5903633724897170210836) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288063580436119566) (lf 1106044) (lf 122058944774212) (lf 1288063580436119566)) (node (lf 13490512069) (lf 8486511180285328752694) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 138003609010238) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 7969714098252183502870) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3506545) (lf 122056126201882) (lf 1155205)) (node (lf 26941055131685) (lf 1026943869403299936) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 119855089664078) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 8560117989505461846028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797121270329483268) (lf 918829990555516974) (lf 6789149506826970382372) (lf 9887797121270329483268)) (node (lf 11363716797751741530132) (lf 1080976068271767596) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601495359512) (lf 124804099964942) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 8560009904213916385294) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 963870381587218437) (lf 936845485690978352) (lf 1253401)) (node (lf 12819308705) (lf 1144014369366392884) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976446263456) (lf 936838889090973732) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 7969714097152671875092) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 1026932874287022156) (lf 14899871824) (lf 11208532131)) (node (lf 13758980235) (lf 15301640270) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 1044959922079203408) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 7674674279463350894614) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598023) (lf 3391869) (lf 6789149504627947126816) (lf 598023)) (node (lf 34637770743847) (lf 125352647884805) (lf 34637770743847) (lf 34637770743847)) (node (lf 14430134419) (lf 9371954915616207143002) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 114358605185036) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 1116988374160179246) (lf 999903581887250468) (lf 3288473615)) (node (lf 105015777091735) (lf 963865983540690990) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930329) (lf 1044959918052671508) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496542763149099064) (lf 7674638246268285353998) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393365) (lf 1144014369836744758) (lf 8560181064089500958776) (lf 12416393365)) (node (lf 11953940561512800755716) (lf 123151745400884) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 134705812644005) (lf 138003608813606) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 828743701471100948) (lf 3326229) (lf 3326229))) (node (node (lf 125355399856260) (lf 123151745400839) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344237589254090412032012) (lf 126458467762266) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056429) (lf 5534662810227242549260) (lf 2056429) (lf 2056429)) (node (lf 3473751) (lf 891795195766030358) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1187973) (lf 1089580) (lf 8560118000500578123808) (lf 1187973)) (node (lf 131403384938639) (lf 136347764326405) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1144050653250683000) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 81373390077966) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 8926117940) (lf 11006607396) (lf 14027202705)) (node (lf 1515577) (lf 139649654702126) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 15234940950) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040507) (lf 7305793436785970806798) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 15033491552) (lf 114361960628286) (lf 10805747853)) (node (lf 963880284776317062) (lf 117659958689846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407143297191) (lf 15235153968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375405) (lf 6493947550754970746902) (lf 3375405) (lf 3375405))) (node (node (lf 8486285992611741450374) (lf 139646903238734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197523471) (lf 131956831289446) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194637) (lf 7010438364923710062604) (lf 7584194637) (lf 7584194637)) (node (lf 3375457) (lf 7231844337501482516506) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 87971265249306) (lf 155655)) (node (lf 2751782949) (lf 1026938371710943318) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758518798) (lf 16107143280) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389501005) (lf 82472767504396) (lf 8389501005) (lf 8389501005))) (node (node (lf 1384593) (lf 8926117932) (lf 855771896305139744) (lf 1384593)) (node (lf 8781505959783715651726) (lf 139646433460229) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713690646) (lf 1022405085738827788) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1859795) (lf 6493929531958414721038) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 119852807651333) (lf 96768163708966) (lf 5570207763)) (node (lf 11511025036863824265240) (lf 1008901980485697582) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025195735) (lf 1022413882771505178) (lf 123710025195735) (lf 123710025195735)) (node (lf 14020088513050675347548) (lf 999907978457432078) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214813719) (lf 15436128358) (lf 12751437886) (lf 2214813719)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 936849884207251512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 693636812161368086) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3391851) (lf 7674701303260138422298) (lf 1335435)) (node (lf 15637749925) (lf 1026940570868416602) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 8855464088253328293964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 738667310877016076) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 9060712492) (lf 999913477223612448) (lf 10403045515)) (node (lf 16174686353) (lf 15301640236) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 999883789201260558) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253525) (lf 139646432870405) (lf 101166881374256) (lf 1253525)) (node (lf 8523341879) (lf 8855464071760653877294) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098144) (lf 1022435873407041568) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1148555359906676926) (lf 999881590580625428) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1297089471455625232) (lf 112159112151116) (lf 999913479773749318) (lf 1297089471455625232)) (node (lf 14564270277) (lf 119860458373196) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803303) (lf 1022431477910601798) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227961) (lf 7010501420816051503126) (lf 3227961) (lf 3227961)))) (node (node (node (lf 122887) (lf 3539315) (lf 6493992592248802672672) (lf 122887)) (node (lf 11068532859376786292772) (lf 123154363023456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1080987069898621072) (lf 1144039658134208590) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057856721) (lf 7305793435686459179020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301739535) (lf 963865986829303854) (lf 7305703376888051138596) (lf 5301739535)) (node (lf 34638441930791) (lf 1008923970718318636) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 16845488142) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 7305649321597894688782) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 981884783385329718) (lf 1044931877553274928) (lf 2214797333)) (node (lf 12416589985) (lf 15033172020) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 1044959919126413348) (lf 1892579) (lf 1892579)) (node (lf 3293453) (lf 7231862348601457147924) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 1117004866700378188) (lf 127557845188696) (lf 12013887651)) (node (lf 44535388921869) (lf 17046683726) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579047833768) (lf 138003609223256) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408207) (lf 7231979443291280621590) (lf 3408207) (lf 3408207)))) (node (node (node (lf 335889) (lf 3539325) (lf 7969786161343779700768) (lf 335889)) (node (lf 91277957943849737030778894) (lf 1144039658738401380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14161584277) (lf 9372026973210245202010) (lf 14161584277) (lf 14161584277)) (node (lf 974899) (lf 9395994636) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 1144009971790233646) (lf 891802892347424804) (lf 3288604689)) (node (lf 105015642841239) (lf 9371765740242601426990) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388745191309338) (lf 1022408384944848918) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905641238713) (lf 7674674275065304383502) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969822190145161576596) (lf 1089614) (lf 1044936275599786040) (lf 7969822190145161576596)) (node (lf 125907840344261) (lf 117656066375732) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 1022421580829409328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211553) (lf 7969885233938512265236) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120682653817520134) (lf 126452763508814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 125359358771296) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 7305550241306580729868) (lf 1958091) (lf 1958091)) (node (lf 3293529) (lf 999913476552523798) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 7674593216869081333786) (lf 286731)) (node (lf 3288670245) (lf 1080981565829988357) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412365) (lf 17046683772) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 6051252709085342334988) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646761) (lf 119855693643820) (lf 7674728328156437577760) (lf 1646761)) (node (lf 26941189365801) (lf 95665833492524) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110881991) (lf 1022418279878557708) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 7305586271203111387150) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 123154362794036) (lf 104464745218086) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 1144009971320078382) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1144037465621479638) (lf 124804905271322) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675347548) (lf 114358739402766) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228128791) (lf 16107233392) (lf 891820484533469252) (lf 4228128791)) (node (lf 7047028807) (lf 8265060179407863906358) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 122058139525176) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260721) (lf 6051252714582900473878) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3539307) (lf 7674737332057157451802) (lf 1597603)) (node (lf 8560118009301034123428) (lf 1117012563281772634) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553901350691461164236816) (lf 9371981929517390020684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 7674638245168773726220) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 819750798618968110) (lf 118757993938976) (lf 13624369291)) (node (lf 12282388643) (lf 1015852) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 1022408384407977998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 6789122473134578204686) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782161559) (lf 12214919222) (lf 7674728336952530599984) (lf 118209782161559)) (node (lf 17114325167) (lf 9150620984139798331438) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 15235022880) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 84672327663636) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 981896877879017548) (lf 14899789894) (lf 15100813457)) (node (lf 15638143177) (lf 131955086458956) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 138003609075782) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 999890386807996438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3424633) (lf 7305649331493499338784) (lf 1171591)) (node (lf 11068532859376786243596) (lf 1080989262411497477) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107586627) (lf 136347764326478) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919587536) (lf 107761535320076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783705509597364358) (lf 1026916381478387758) (lf 96768029491236) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 1035951066443415596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 1022408384810631188) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528305946681) (lf 90169483231246) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5972959257) (lf 1035927978913873974) (lf 127555160834096) (lf 5972959257)) (node (lf 13624713411) (lf 16643981364) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1022418281623388198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 747678908178284564) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 1144026463994478597) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 126458199326806) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 127558583386204) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 8560145016600784257046) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598057) (lf 3441023) (lf 96767761055776) (lf 598057)) (node (lf 97318524477583) (lf 126452897906790) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443285653) (lf 9371972933313251541088) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 100064618266676) (lf 936838888621211684) (lf 10805715087)) (node (lf 135801968320663) (lf 119858445107246) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1022425977131155478) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933496) (lf 7231979438893234110478) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 119857170497674) (lf 14362386518) (lf 127555697705016) (lf 119857170497674)) (node (lf 1630279) (lf 1035951066443415604) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 936845487771353136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 936830092528189460) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 131950455947342) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062963875027697860) (lf 15033401440) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056395) (lf 5903624713299868942348) (lf 2056395) (lf 2056395)) (node (lf 3473755) (lf 10067083286) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 7969786158045244817434) (lf 1204357)) (node (lf 7046832169) (lf 117656670666838) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192783) (lf 8412697194487219961932) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 7231844329804901122060) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 125353251864620) (lf 107762877497376) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 12214255660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 1022435872064864268) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 82472901722126) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 131948911951877) (lf 11140825126) (lf 12013756563)) (node (lf 136901614297257) (lf 8265123225404600696878) (lf 136901614297257) (lf 136901614297257)) (node (lf 139653010940118) (lf 1022407286104293408) (lf 139653010940118) (lf 139653010940118)) (node (lf 1720444884832141374) (lf 1044957168870948878) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4228079631) (lf 1015813) (lf 114362363281476) (lf 4228079631)) (node (lf 5973352521) (lf 100063880265782) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 1022425979815510078) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 7231844335302459260950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3441009) (lf 114359544709146) (lf 172037)) (node (lf 11745452195) (lf 1144034160575987717) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556881) (lf 1080981565829988430) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 7231952416195958210572) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 11677319175) (lf 1044957170078908448) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 981896874993221676) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 936826794463068174) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986667575) (lf 7969714093854136991758) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 100060793061381) (lf 999907980739133488) (lf 7896026202252887867526)) (node (lf 1564849) (lf 100060793061428) (lf 1564849) (lf 1564849)) (node (lf 1013431976446263456) (lf 1022418281489170468) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227913) (lf 7231844334202947633172) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 1008918475777507404) (lf 118761215164496) (lf 1335331)) (node (lf 6107553867) (lf 14362001486) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 1022435876628267088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 999895884366217238) (lf 3260741) (lf 3260741)))) (node (node (node (lf 139271) (lf 3187075) (lf 999889287967440928) (lf 139271)) (node (lf 34637904994343) (lf 1117018060839911524) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 1144031961553010774) (lf 1728659) (lf 1728659)) (node (lf 1085498367650955440) (lf 108861046964236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 828752497564123172) (lf 1187857)) (node (lf 105015777091763) (lf 131949717749804) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885001) (lf 1022425976996937748) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 91268994875406) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393367) (lf 100064484622390) (lf 882806688208945208) (lf 12416393367)) (node (lf 1613893) (lf 1008918473160097844) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 1022435873809694758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 792714904452071444) (lf 3227925) (lf 3227925))) (node (node (lf 92370051022980) (lf 119855693643854) (lf 92370051022980) (lf 92370051022980)) (node (lf 59928551661581) (lf 139652339056726) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133264657432618) (lf 1859806) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342673) (lf 999906879482658838) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253511) (lf 95666437472300) (lf 7969822190140798730272) (lf 1253511)) (node (lf 96218744414351) (lf 1144046255204073477) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070428668052) (lf 1035953266943115364) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007219) (lf 7674512145478718750734) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 112159112134708) (lf 118758262374436) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 131953073193006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020317460381850) (lf 124809469149206) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1121530463204868280) (lf 999903580410855438) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403094669) (lf 15033171973) (lf 7969930293024530235454) (lf 10403094669)) (node (lf 98531217821735768226848774) (lf 139646433460276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 138003608895536) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 14899380244) (lf 3227943) (lf 3227943))) (node (node (lf 127005875298467) (lf 8926494798) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027648652) (lf 136354743648356) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 5682272791614206427148) (lf 1941613) (lf 1941613)) (node (lf 3244381) (lf 6493974574551758274586) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 999900282681229338) (lf 1204359)) (node (lf 12416524455) (lf 1008926169741606919) (lf 12416524455) (lf 12416524455)) (node (lf 53331750395921) (lf 8855446073854818779212) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735143) (lf 8560009903114404757516) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 131948911886343) (lf 999907979665391648) (lf 9597722763)) (node (lf 11879702673) (lf 639020) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 15234859020) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 7010456380421731205134) (lf 2040053) (lf 2040053))) (node (node (lf 1243006692703223812) (lf 8321925125) (lf 7305739412282139934768) (lf 1243006692703223812)) (node (lf 1116994424628641944) (lf 8486511175887282241582) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555800609) (lf 1022421579755667488) (lf 53332555800609) (lf 53332555800609)) (node (lf 140203773386943) (lf 6493929535256949604372) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1288063580033433614) (lf 17046683653) (lf 13154091076) (lf 1288063580033433614)) (node (lf 14027399367) (lf 1035927978175676470) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 16845881406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 720658409925640214) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3359091) (lf 1044919782925369370) (lf 1220741)) (node (lf 26941055131661) (lf 1035951068658057312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653896) (lf 1144034160575987790) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510795824) (lf 101164465455116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758472331) (lf 95662746484741) (lf 747687704271306788) (lf 13758472331)) (node (lf 93091568007182266614972436) (lf 1117004865827602476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900407449987383320) (lf 124809469083662) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130743) (lf 87970459942926) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910037) (lf 963870384741597238) (lf 114361021104176) (lf 1677910037)) (node (lf 12819243169) (lf 13690830900) (lf 12819243169) (lf 12819243169)) (node (lf 123709555343520) (lf 1022431475628900388) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178765) (lf 720657310414012436) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 1035940073541779532) (lf 127557308317776) (lf 11476967587)) (node (lf 14698504387) (lf 15435874382) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579048063176) (lf 13959454800) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227975) (lf 7969822184643240591382) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204805) (lf 3416479) (lf 91270202834976) (lf 204805)) (node (lf 25841409253391) (lf 125353252061284) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 999917873928011788) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 95665833492485) (lf 104464611000356) (lf 5435957263)) (node (lf 135802505339063) (lf 1008901980485484590) (lf 135802505339063) (lf 135802505339063)) (node (lf 9150593986187843141784) (lf 15234924564) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 792711605917188110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877013) (lf 1144014369970962486) (lf 108863999754296) (lf 14563877013)) (node (lf 13758931139) (lf 126450682937396) (lf 13758931139) (lf 13758931139)) (node (lf 128108474179749) (lf 1044959919260631078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 101165002326036) (lf 3211543) (lf 3211543))) (node (node (lf 125355601207428) (lf 123154362794062) (lf 125355601207428) (lf 125355601207428)) (node (lf 100344827885064449117683724) (lf 131956025983066) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941707) (lf 5903597691702104670220) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 999907978994302998) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253509) (lf 1105964) (lf 101165807632416) (lf 1253509)) (node (lf 131404458745999) (lf 136348368339064) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106587207) (lf 1022395190134030348) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 5682272792713718054926) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252850316) (lf 9060335668) (lf 14899511332) (lf 7674638256168252850316)) (node (lf 66524279136309) (lf 918829986730311726) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 16845553686) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 7674728318260832927758) (lf 1007707) (lf 1007707))) (node (node (lf 1319061) (lf 15301640197) (lf 972881979291402302) (lf 1319061)) (node (lf 1035937878814244998) (lf 119858981978166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 11812167728) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440941) (lf 6789095455934860443670) (lf 3440941) (lf 3440941))) (node (node (lf 8486322021408760414342) (lf 139647037456462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920481182758551622) (lf 136354877866086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194605) (lf 7231799293808627335180) (lf 7584194605) (lf 7584194605)) (node (lf 3408225) (lf 7674566195271317061658) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286727) (lf 3375461) (lf 7305649328194964455450) (lf 286727)) (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 12322920480632667160590) (lf 139654083887216) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389500973) (lf 5903651734897633214476) (lf 8389500973) (lf 8389500973))) (node (node (lf 1646737) (lf 9060335660) (lf 999903581618815008) (lf 1646737)) (node (lf 8781505959783715618958) (lf 139646903238780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419007622332438) (lf 1022407284762116108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 6789077437138304417806) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 119855693643828) (lf 7674674288259443916838) (lf 10134659219)) (node (lf 11511308765289750364184) (lf 1035923578652573742) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 140202833862875) (lf 1022418280818081818) (lf 140202833862875) (lf 140202833862875)) (node (lf 1711436586065756268) (lf 108861181181966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214813711) (lf 15435874311) (lf 1044957172092174398) (lf 2214813711)) (node (lf 4899528773) (lf 136351656640566) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1022431476971077688) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522863) (lf 999883789738131478) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3441003) (lf 999903581216161818) (lf 1597579)) (node (lf 12416589993) (lf 1035947770123173978) (lf 12416589993) (lf 12416589993)) (node (lf 101553901283135817486237712) (lf 9150611993433217990732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449731119) (lf 999889286625263628) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 139646432804869) (lf 114359947362336) (lf 11476787339)) (node (lf 1080961229026295952) (lf 15435874348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 84671925010446) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 139646903238708) (lf 7969849220534656024624) (lf 1237015)) (node (lf 8523341871) (lf 9150611976940543574062) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323032608) (lf 124809469231136) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 9408965512754617893054) (lf 82473304375316) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319065) (lf 112159246368844) (lf 114362497499206) (lf 1319065)) (node (lf 15638012101) (lf 123158993305676) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1022435875957178438) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277113) (lf 7674584207470803320854) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3252619) (lf 6789140497428692369440) (lf 188423)) (node (lf 90673421184014633310388236) (lf 1144037459580928096) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8855446076609772716176) (lf 126452159529038) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 7969876222341210996748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5301985295) (lf 981880382318559237) (lf 7674638258362913259556) (lf 5301985295)) (node (lf 34638441930775) (lf 1080983764853276716) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930391) (lf 1022399588717477908) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 7674584203072756809742) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410069) (lf 1008906381015384118) (lf 11811913776) (lf 3825410069)) (node (lf 104465954111648) (lf 15301640244) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859779) (lf 15235055652) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 7305649324896429572116) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 1117004866834595916) (lf 1818716) (lf 8338730055520019054755)) (node (lf 51132458688581) (lf 119861129461846) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052578913616040) (lf 1044959922616074328) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440975) (lf 7674701301061115166742) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598033) (lf 3359103) (lf 792721501521838112) (lf 598033)) (node (lf 97318524510375) (lf 1080990363332509798) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443449541) (lf 1144034160576266330) (lf 16443449541) (lf 16443449541)) (node (lf 811091) (lf 14899314700) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 1144009971319816199) (lf 999907979933827108) (lf 5436088337)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 1022413882503069718) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641107641) (lf 999900281875922958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269787) (lf 638983) (lf 12348784696) (lf 1269787)) (node (lf 15369576645) (lf 1144031961552699444) (lf 15369576645) (lf 15369576645)) (node (lf 9003056068993060733092) (lf 1022425978875985968) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 891794096254402580) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120685952419553286) (lf 126452897726542) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 126458870415456) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 7674485122781442850828) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 114359276273686) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 91269800181786) (lf 548875)) (node (lf 3825541157) (lf 1080981567239487574) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434573) (lf 963882476215320652) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676941) (lf 6493974566855176880140) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767374980) (lf 119855827861548) (lf 7969876233336327274528) (lf 7379454317793767374980)) (node (lf 62125695688749) (lf 1144009971319816236) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653084887) (lf 1022421578413490188) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 7674521152677973508110) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 125353251864628) (lf 108862791794726) (lf 10403111059)) (node (lf 12416639145) (lf 8855401021365870575662) (lf 12416639145) (lf 12416639145)) (node (lf 123160269373654) (lf 138003608715290) (lf 123160269373654) (lf 123160269373654)) (node (lf 2089087) (lf 972855591012335630) (lf 2089087) (lf 2089087))) (node (node (lf 4228128783) (lf 16643981317) (lf 108864805060676) (lf 4228128783)) (node (lf 5436416069) (lf 1035927976699084854) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 138003608961080) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 6493974572352735019030) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 891797394789285914) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1117012563415990362) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 1080976069077368908) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 792710506405560332) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 819750798753185838) (lf 122056528855072) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 17046683692) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1022413881966198798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 7010483402019495477262) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 918834384642424837) (lf 882802290162434096) (lf 118209782145171)) (node (lf 140200551833775) (lf 1035923580129165358) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025113761) (lf 16845635616) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 6051252713483388846100) (lf 3383707) (lf 3383707))) (node (node (lf 1843361) (lf 981896878013235276) (lf 127556637229126) (lf 1843361)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1044959921408114758) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 91269531746326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3449251) (lf 7674584212968361459744) (lf 1237127)) (node (lf 1433647) (lf 1080989263820882020) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 139646433460302) (lf 1761491) (lf 1761491)) (node (lf 1085498367919587504) (lf 891789698207891468) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 79174434898054) (lf 1035923580733145134) (lf 7231952429390097743908) (lf 79174434898054)) (node (lf 93696104730989123407855638) (lf 1080987063388209196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272265) (lf 1022413882368851988) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 7674593210272011567118) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5973155865) (lf 1080963973643681797) (lf 999903583229427768) (lf 5973155865)) (node (lf 13624729795) (lf 1015860) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 1022421580158320678) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 91269397528596) (lf 3293455) (lf 3293455))) (node (node (lf 88253503491431971867082756) (lf 1144026464464650316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 131955757547606) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 1859676) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 104463671476246) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 7231952427191074488352) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 1144040758115811430) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154915823812) (lf 8855473106447699329120) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056437) (lf 6051198666989325418510) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 425989) (lf 114360215797796) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 123156980039726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 1022431474689376278) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1121531563521802424) (lf 7674701296663068655630) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805797013) (lf 14362001415) (lf 107764890763326) (lf 10805797013)) (node (lf 56630151028807) (lf 125352647884852) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 1022435874480783408) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227941) (lf 114359142055956) (lf 3227941) (lf 3227941))) (node (node (lf 127005875314855) (lf 136348368306254) (lf 127005875314855) (lf 127005875314855)) (node (lf 936861435992506508) (lf 139653010145376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056363) (lf 6051198665889813790732) (lf 2056363) (lf 2056363)) (node (lf 3490139) (lf 1044957169407819798) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 999895884634652698) (lf 1335429)) (node (lf 7046897705) (lf 117656804884566) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412305) (lf 8855419052257054507084) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523751535) (lf 7674566187574735667212) (lf 8523751535) (lf 8523751535))) (node (node (lf 2885787659) (lf 125351036813319) (lf 7674737335355692335136) (lf 2885787659)) (node (lf 11216124826914660876304) (lf 1008906378532012076) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976631495) (lf 124803965747212) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 5903651735997144842254) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 131950321729588) (lf 14899527718) (lf 14161240211)) (node (lf 136901614297241) (lf 981880384600621102) (lf 136901614297241) (lf 136901614297241)) (node (lf 139652943790294) (lf 1022408385615937568) (lf 139652943790294) (lf 139652943790294)) (node (lf 1720444884832075838) (lf 14899331086) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228046863) (lf 1089660) (lf 972885277826285636) (lf 4228046863)) (node (lf 7047094345) (lf 8855401025763917086774) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227497) (lf 936853182742134846) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473717) (lf 7305631311597431685142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3457393) (lf 8560262112390119358490) (lf 303109)) (node (lf 11745452171) (lf 1144034161046044762) (lf 11745452171) (lf 11745452171)) (node (lf 132505178579089) (lf 1008926169741606990) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 7674674273965792755724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797105876965343236) (lf 11678048302) (lf 14899478560) (lf 9887797105876965343236)) (node (lf 64324987297813) (lf 1008918473160097836) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769369) (lf 1022431474152505358) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114800375) (lf 720654011879129102) (lf 17114800375) (lf 17114800375))) (node (node (lf 963870386017198214) (lf 100064484245558) (lf 8560181059691454447664) (lf 963870386017198214)) (node (lf 1564833) (lf 981884780365135924) (lf 1564833) (lf 1564833)) (node (lf 123709958062240) (lf 1022421580024102948) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260681) (lf 7305631310497920057364) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 1026932874152804428) (lf 122059750080592) (lf 2617548835)) (node (lf 13758980291) (lf 14630469710) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 124808529150032) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 8560081966206000955414) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204807) (lf 3219847) (lf 8560027928508030550048) (lf 204807)) (node (lf 26941189316623) (lf 1117018059967332359) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 8412724223781565628506) (lf 14698602707) (lf 14698602707)) (node (lf 1085497268139327664) (lf 999913475881435148) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1140973581) (lf 1080959577141149742) (lf 8560118002699601379364) (lf 1140973581)) (node (lf 101717107957911) (lf 136347764326444) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711884953) (lf 936830092997951508) (lf 16711884953) (lf 16711884953)) (node (lf 113643491687329514818043960) (lf 6789194530728616263694) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563877015) (lf 100064618840118) (lf 891813887463702584) (lf 14563877015)) (node (lf 11953832472922519257092) (lf 112158508154932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132901) (lf 124805710577702) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 96766955749396) (lf 3277077) (lf 3277077))) (node (node (lf 1026913085091496068) (lf 119855827861582) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59929625468941) (lf 123159932829786) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958125) (lf 2056414) (lf 1958125) (lf 1958125)) (node (lf 3408215) (lf 107762206408726) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384583) (lf 95666571690028) (lf 828750298540867616) (lf 1384583)) (node (lf 105015105904783) (lf 1144046255673950320) (lf 105015105904783) (lf 105015105904783)) (node (lf 134154513055892) (lf 1117018060235931748) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056439) (lf 666610816350584846) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 112155286732807) (lf 122056797290532) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 136351119769646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 138003608682518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 8560145012202737745934) (lf 2056315) (lf 2056315))) (node (node (lf 1269909) (lf 15033475168) (lf 936853182272372798) (lf 1269909)) (node (lf 127008023060679) (lf 112162400469046) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 1044959919931719728) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260711) (lf 127553281785876) (lf 3260711) (lf 3260711))) (node (node (lf 127005875364007) (lf 9060712526) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523106831) (lf 15301836900) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 5903633720499123699724) (lf 7584194661) (lf 7584194661)) (node (lf 3277149) (lf 6789122479731647971354) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 8560117997202043240474) (lf 1335431)) (node (lf 15637749927) (lf 1008926172358901850) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418129) (lf 1008918475039309900) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 87970325725196) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 136348368306220) (lf 8560181050895361425440) (lf 10403029131)) (node (lf 16174686383) (lf 14362001452) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 16845471756) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 7231817309306648477710) (lf 2007269) (lf 2007269))) (node (node (lf 10182836929063844724740) (lf 8926494772) (lf 7674674293757002055728) (lf 10182836929063844724740)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 1022424878290599968) (lf 53332555735073) (lf 53332555735073)) (node (lf 1148555360443678942) (lf 6789077440436839301140) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1318945) (lf 17046741118) (lf 14899773508) (lf 1318945)) (node (lf 14564270279) (lf 1116992771468492854) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205353373736) (lf 1022431477776384068) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 999887088273063958) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1351813) (lf 3391859) (lf 10335518746) (lf 1351813)) (node (lf 24741897609229) (lf 1080987064797626464) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 1026943867054456910) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507192074449) (lf 7674701295563557027852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13758505101) (lf 95666437734446) (lf 91270471270436) (lf 13758505101)) (node (lf 11363716796102272647188) (lf 112158508154924) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272279) (lf 138003608616974) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 6493992582353198022670) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 963870384875814966) (lf 999917876343930928) (lf 2214797335)) (node (lf 1515697) (lf 639028) (lf 1515697) (lf 1515697)) (node (lf 827491) (lf 1022435873675477028) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 999887088138846228) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 1080976069681348684) (lf 122060286951512) (lf 12013838499)) (node (lf 14698504331) (lf 16107044942) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063144) (lf 15235416144) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375437) (lf 999900282412793878) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335877) (lf 3441021) (lf 6789194540624220913696) (lf 335877)) (node (lf 34637770711055) (lf 125353386279012) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 8855464095949909688410) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 8560262104693537964044) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 95666438111278) (lf 7674728330355460833316) (lf 2214731789)) (node (lf 101717107859607) (lf 1026916379263402030) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1022401787874983958) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 999895883829346318) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458905) (lf 13691297868) (lf 936849883737489464) (lf 12416458905)) (node (lf 125907840311491) (lf 8322138164) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 15235072038) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490079) (lf 999903580813508628) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 125351037091845) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 136354072559706) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 6493893502061884063756) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 108861718052886) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384581) (lf 112159112134700) (lf 7231979448788838760480) (lf 1384581)) (node (lf 7010555477762724118670) (lf 136347764326407) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1022398488668962828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 5903633721598635327502) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 117653515960325) (lf 127554355527716) (lf 1204243)) (node (lf 66524279136281) (lf 8043699246124900122670) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 1022405086678351898) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089211) (lf 999906878945787918) (lf 2089211) (lf 2089211))) (node (node (lf 1319053) (lf 15301910628) (lf 999917877283455038) (lf 1319053)) (node (lf 8486466154191170060422) (lf 123157516910646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 16845766704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457325) (lf 7010456384819777716246) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707362447494) (lf 981902375437156438) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12322785372643846045710) (lf 15436054630) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8389501029) (lf 7305586270103599759372) (lf 8389501029) (lf 8389501029)) (node (lf 3440993) (lf 720660608948895770) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p35892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x375c38086ff0a25356e374864b0b764ba429592f5009e33dc0268cbf1ab6013c33b868300a20bd42f185ef009a0a0c6c792f91ae922be16488ae9ab701446ad52e9a5d2178c02685ef00a20a0c02786770d060bd46c98d7f19fa33146b092f98592095c45752e98e021bfc974808ea5ef1e943c5522fa45e1cfa97ac4db25e710ec04752f181f20d1a6a4cc3f0b7613342a581dd155a2d3c0e68d48a5df0b3c436879d909e1e72976c6991083213c420866a8f2721743c952e7908e1f823a4c8550e914b6e355861d09560db438c92630ae149363588481249a15c262bc8570e7d30fe2f1864f0cde19dc96c4c158cee178c33785b90c9a0ea437548cd81f2023a266c66f0cee233437686ef25b62fdc2f184cd182a194c61f8c56a41b0dc44f14c578cee19bc37786ed0b72483261fc66f0cee1bbc38086ff0a32375c261850c982b16e42dd8dd10e02134460a84fb187e4b7a60aca2518ae10dc27f8c14899b19bc33b88cd0dde136c26687010dfe4b9a975c4db25d31334973c50d1bad28965128a23011d483690684db17c94b7e51c8a3b011d48364c0897f259d31b63c781a50ff21daa466d2df0dd2372c2d285b925b62fdc2f785e306660d0419f831b0626367469786531afe374428e8c3f241a31b46b0828104aa2332636c981240530fe38086ff086e10ec61f8c6d183649bc62b47378e6e04744178756a46f01bc91b87e2a5c34b8439a52e5872a053429084bd085a4b8e3f092e1908e1f4296fc5e325bb0cfc327476f908e1dba532ca6314ca023a96dc6770bc619bc2d7864f25b30cfc37652d781e2023a96ac3350ca54b4e0b1808ea5a30a7c1a352cf854a0a8c047447985f20bc40878155026511c6238867308f14b361a8834b08dd4b2e37f86bf0c5e1c82958c6b525611f6642787d8a59320143e552c7a33e153487e52c582c6089c961c0fb011d4b063cf88179072205a95fc85910cf21a44338710a57b18ec1458280a577112c27052b990ba1ff295bc8590f8721a43e1524f8a82493a95ac6ab0c3a1c42959c5e90d0a13d2958c12905a549861b885708e5f1cbc93052af81de033a956c49f05f14aae1d3808ea5530ee422884f4a54f48dc03752a58ece1e9642387a4a54708942e252a189a614da412c82510ba1f123f2c7e50f531fe43d4529f8896120a944c4bf25114a760d78536a537183432652998c2e1c4294bc62d0ca520a641485d4a52b18ac38f52938c5a0a02948c6c10e3d4a3e1b891ac8e531ca442d528d881e18f292ac6fd0766181492a528b86d20fb2944c44f09514a1e33a868908e51f9e43487e6a4c31bf427284e30b9e498238bc6fb0e2d4a163118716a40f18ac3924803818e3bd23f4c6af0e291cbe37c886710d61cbc39488590fd2481a395c72b100548e6037923906194a0e0878138a503185c900527b8c0e49ec38844ad88a6115401744a7895a19ec253527f8df61c143c387138df61aac30e87128aeb15042ba527d897e14d293dc7870e1549e61978720a4ef087c10c8562a4eb15142a481fa90471cbc41185d4a4e7175442c886910451fbe39587eea4e3134c047526f8c0a13f4936c6fb24d21c14935c8590e5e1f9c43391f0a4d30ed431186fb0cb21974388844309c1499e42e87e8a4cb0eec1db802e8887110c3f45263a4a221b2930c6630e21497e2a38549005d497635687108f8320e43e0525b90b621744195259a3aa20c292bc3b30df6495643587290fd2219c397885909fa1c1432e84e0a4a7185c921c6fb0e251e1e92188668e5b1cb43c347838f064946427881484c308c41478260a3b347642ea524f86e215d2926c81710721f6a925c5d50fda20e441452498b9a174c31e82530805491e0ab81308e231bec38852458fce490e43488588f0b20e43c252418f0a20e4437523f81a603440118083026548f60fc863103f948ee185806f24731e9c91bc82f0e6d48d6157868b02260bca919c34b06f9075e01f821903ad48c63a9922f90ae1d92086c45709e1042e086810b0d1548b609886c90265474636391d0a4570e7422052298912123c34552278af20e8490c52258a8a15ec2f941d78376075a84bc0532449422e8458389070e4232845d097071e422a912c34f06f509ce13981c10471488e8e7838107360e741f6521980a24862910c051043a023a90fc4ed0be548761dc85f2a437215c3c4521983fa00b41bf5217873a111290ac0530742023a909d0b90c6e429a908c5450dfe1afc345476d90ae1db2907c21900a206ec0fe520d80a208740fe8017011d482e028821b03fd1ee642a87b8a4131bfc35b9204885f10bc047520789c6139432e85cb0e194816319832d0e41480e18c831b011d480637d86af064a1c628ffc3ab011d47f60f58299050d47ee8f6852288871ca4435443d887a021c22151f9881a0ec41ef51e58a7e1a6430191e4a3ef150c2b051f58d921a2a8f9c701077213d28f8c6fb0c460ed4388866309c147be1d286eaa3db47543fd51eb8a860da42b451e98d2e181c38351e78a7e47960e68552a3c7103429151e1874e17128efc6fb0fce1fa4397872910b221ac38285c90e21477637d862504621c4c8edc5d510d6476642e8824a3af1a3c3028706a3ab21a443351d38e5621c28e8c5450c6207dc2c351cf869e0e0a8e6c6c30e4d16fe1d8837107f916f62de808d0b7d) (ReplayFast.packedGroup 6 0x1f4a3d9c8470f651dd642387748eab211c3aa47af908e1ef23d0c7af0f411e663d787988f031ebc3c047618f5e1d823eec8050fb91d7e402875e905320e44144821907220da405c84f10991e5642787948f6f213c40547ad8f5a1eda3fcc7ad10411f563d687d48f1f1fe43c747798ff21de23b8c7f90ee11fce42b87f28f63215c3d8477390aa1dca335c8450cd520b6421866a905720f433545d5905a1752413c82b0ba91cee41385d480df1cec03747398e7201ba399c73300dd1cc6398806ea50b1bec942470d8df21c32385c6f90e15475e37c91d6a3fb0ca48fe44e58dfa1392274c6fd09d1138637e84e089c71bf427144e78dfa139a2a8c53f0aa1154e29f8552a68b014c9a25341809a4d02996c5472659491e0279246a62b1bfc98a52f98dfe4be2957c04d255d4bae2a292eaa61b183498652078dfe481a94ac6ff25294a4637f9290a45b013c916523d80a248f293bc54324ed48ce0299232a507013c94153658c464972086c701021909ce0558272a44f087c91352058dfe48120fcc05103f107ee02881fa83fb01440fe420180a208021bfc05306fd0e0e029838286fb014c1be437b80a60dea1c0c0530701473e02991ce8e471bfc39147218dfe1c82392c6ff0e491c7e37f871e8e4f1bfc39351cd8dfe47320ffc05103fd13ce38084f289e31c0427844f78e0213da277c70109dd13d638084f4838f15240e343538a8e0d4a069c04d01a5161e2a285868267013c0994135809e04d209cc04f027104de027813681a3013406840cd809a0332067c04d019d030601d80c08263013c09845638a86158a2b3c5430acd16162a285848b0715142c145818a8a16022bfc5450afd075601f81d483bb00fc0ee41d9807e07620edc03f03b50dae020836aa3d31be48f445658a8615922b4c5430ad14d1e0269346a67f1be499f52a98e024aa2990c03f2641363e3058d8ea5671c04959527580a249d29b1c24121d5209641285d4a6c30dc48d75339864e4ce29afc0c706e23c1a4aec0e9071225729aec1871dc54d6e06680a726b302a42f953579e32061c821535583c2163c88c5353a29a450c3679124a6a30dfc2a383510d154d3e345811926954d3622c845b005d4d2e2f585e9015e497a9a4c43f0a0e0f028e9c61d0ae51c6637d862308061c643e5d1d30f954d1e0789340a68b0d3c1be53438ce219e437553418152033a985c54503ee4c2a99fc6fd17c1490631280c724024904132533d8d3616bc375533b8c06073412246f58dea014c25353398c421aac38c53378762103420151ef8d3a135c37743179df2095c8864315862e0c522b0c69b23de158299ac6bb0d3a4cce26186ee965f189430e8b2ea663130c25346f58d76129c254835106f91bce379866d0de94cbe6ad853ca65b0e7c1d283529ab713646ad532b82ae055437753298d3a11443454315862a023a993c6bd0b760c543765325a0aa3cfc15a9078a6473ce473683f71e6d4c8603b801f03b14c7e027805105f13ac67588f9503223fea7ffcfff1f3a064475b531d8d3a1354375407190f601c46d985a50b1248244cb80411b1e25fc34a853f0c0e23c44c2899f039a154495a931ba3aa201a95cc5410c421acc98d407191e201046c7897f00e221ec45984cd262a4ae4193899ea57300fc0e690dc90b74ae442d531b83c215ca038c87b11e201046c7897f00e222ca987c03d00824c3a038c1cd002601ec03880cd002e01fc98d81fb066a4c2298dc03f1d9a0cd485f825721994c6634a85ff0e0f1be438353178a8a4c2a98ac6b725f14c4e15c82450f2e1dfe41c877ea623073486c530f89a211c2986c03b008210cc1fa47098df21c22985c5a50d724baa984c5a5260f18a43275305842e48ea3e4c8390f914c0e158868aa6030ae4406c80d10721e5a3bec80b109e1df297fc5e70ca541be15a906ea5fb15346ec52fb840a3572974c06f25d202ea97cc62b0e414bd611c85f2a5d718a42c052e19462486e22884769b971aec26386ea9b6718b414f864e9b270c4c35e86ec9b1f150c6c74815902a213c3e34d8f8d3616bc2b04d61898612926a4c839101930fe27d927a899b133401e80410d0219bc23b4c158c3a15c239ac8470e6a01ba4aec42b0def4b8403746779016213c42f44cd899a30fc6a486f712ba178c3298c150e021bfc33b866f054a4b3c90192eb0ddd09ae13581fa9ab7136c047495d8bfe16942c4853f009a014c4ae86e91ab6363c6b0483f90ba20fc3354d8f9b8236cc1fb8cc49ac31a0402780530cee12ac4e98dcb08fe36ca6adc04f19f92576028804f0e021bfc34186770cde1bbc17a895d19fa356c1648d929ab701446b0495d896225744a2894d127218746ad84c7127e112c1b8924c9ab725744a48c9f89f649b237bcc3f182a1bdc33b866f1ab61bbc3258c9f24051cde39b806e993f372c6bf86810cee17bc2f1804f009a01440298cfd198a35841418db30956095c23f88c498431f7c3a9c8570ea51bde60a84cd187e35246ad864b0b4a1624365807301aa03d407c80f10ded1cfe27e8c208e0b1cfc90d82968def1a542ff853f0dee35fc6e58d2f193e33140a68033012601146c7870510c220e440685510a9e0834120839100de02d4974cc570e65363e6e5814d0d0219bc28e846f246636cc1c584bd0fc31f844238d758ece06926adcd5b0876)) (q (ReplayFast.packedGroup 6 0x4aae02092aaa9b3027406054d788ae12a2a6ac80b0da5534e33b854ea9a3036c06c9062a99f039c06e8eaa9e8b00d401c80371e8910a610381e68847108c0338428a99b081437b54cb9b4e35542b68dc6a9930b6c09b54c7a69a12a2920c39b24815316405886ca98706dc0e754c18e2e47b4293485583c22152a5fc7870e1552f60a98136a97703b4068475d823e1d4c3ae54b98c4a490aa5bc1911d5d52d63ca82baa9670aac9de4c13881a304aa58c2b51c2152be3478708a95b1d0c3ab54a9a54e52a2a55c6a30e2952a63f184baa94f07dc17c54a58c0a1c2aa51c10f0265528615582cea8cb08c4a32549f8e2e1c542e486590e19527609482cea9372efc2068baca9331a8ca3c5497875a171aa4ac1cd0d321542a49c3250fd1524626f8512a91f0c9c38a548d864e189438b48378d8618cc41b48418d4a2102a45c2ad03f552261899334a90f037c05d5485839a0ae2a33c60528cd520e34e83130ddd520635b947f89a21baaa3ec3b50c4e101aa3dc0c70762099439685d4a8f31c343c38714a8ef04a409b8ff0a8eb1b1434546f58d2e4eca265d3350986132c37a54738d6e1c8aa38c09d005d51063199440a8df1ae42c354118d365042a36c623240151ae302937ea8d3054409854678c0e2aea960c6b303c24ae496082cca77b1504359884089970204265524d8c4e4932241c6a90252112c2599399277a120aa32c0c70c4e098aa31c0c70c4e4cdaa30c1ab011d517e347938ca8bb12c4a2dc129253d516609486b5253d515e1da80c70c4e100aa2ac157026d514e10e81fea8a31a7c1cd836aa89f11cc238944d8d3e0daaa25c4bf2893113c239544786ba11ba97bd2f7052d51160418446a887054c0985441865a1c9aa1dc623250a1034a1d9336a87f11dc0b083a509b950f62618514a877063c293543983860ac2a11c68d0c46508a37bc6f7084d50de351868f0b9d50d62ff86950e1950ce05380d2a863057c047542f877213baa16c5a3270d50ae35f862f0e3d4afe2c4857e8b9f477c27085cb0b9e4afc38654298ffa1fec39491d5284f1c342e48710a84b16241b6857ea84717fca10d4170e21507e3948706a83b0ee43078369276214ac1f6541b89621b42a0cc45108dd505e3c38706a82b18c42bf5413837e0752a08c6b90b461bac37684b1063212041b6857f0b0a175c91e81bb0ac5503e1a5837aa81b11449d8938706d20eb426e815d08ed502e27f938d081a50269ba8862a80f0614241540589fe10348dc5403818e3baa416c7dd1059500631786bf0b0e15fc10f85c6a7ff06b429e53fd889e11ba9fdc1851f9d032e11b80cb05094fe6098802301a54fde19692caa7eb429c85083f71d794fce7758f190d9e3c429f8c21f03f14fbe0e181f8a7db043c91653eba4ce13829f4c3570f5a01ba9f3c6910a9d4f9642686d127c7201442453e18b121b429e9d0ad214211fc7d147d78e521f5a2b0c5b50ac1132e35d84cb011a022c043869d089e4c7490a83a727a54f7e0d7853ca7bb183c1b291f6a7b720fc43553d98fde20b29ebc0a501994f5634e84d50ddd4f4e23a84ab27a3041c09853cf8e52212a9e6c10f2797055409846f58d761bd40aa813125d200ac1be53c98366480a9e3c22b0b814f16348858d0da54f0e11585c4a7830ed422588131032499c96487dd09d2101c0c88486a77f0a14143823503f94ef63ec87eaa777029406953878c1e4e1a9dcd0b9215a1b3c83e53b78e721e3c14a53b59f9e11fc8c053b38c0e1c329d8c451275f0da423753ad8d3e47da9d5c369089e12fc34f846ea517183c94553a9814a4aba9d3c0a5019d4e9631993a38d6e1c7a9d0c7290e194e7e26886f2a73b0a7414c808ea737218c386539989f20ecc415539788a213ba9cac63325214e4e27c9370a7230cb49c7c6330e494e3627f938b8c0a1c329c4c60f0d3e4e1e1b491f6a70b1b0490245bf881a16fa9c1c68f2703181427e937326ff4914386537d81e203429bdc7c90fd94de60c38526a6ef123426e53758e56148a9b9c44b09fa4dc61d984e0a6df41040c28ff0a6db3af40c68e94a6d708840ee5369845217029b3c3b509c14d6e0878130a6731a3c38353298e721e3c14b531f8c0a13fc93f52e9894e129422d8130a5cb141422b84eea5b708a434d85c0a57712cc368527b8442075293cc18b2141498611485c4a4af03bc068524d846220a2924d1130ada46a2920c34b06fd48fe2c686d0a4471bec96d495d809625728e9c03325d130fe3139248982b1be493d4869809a4d6a42ec5412499215e37c8c3e88f34c7c23c4855864249022b0c5430ac1213e07392e4909b1ac493048478bf2495a422c053244516fe30f85be90871bec99c483d8a82474a41cc701265120de37f9278905f150460a426b80a209aa415c6fd2575098630d8260903f013c91f47e98df61fa22a7c53f0a9d15c62a0857083a300dc0e841cf806e073a1abc03906ad0d6601c8358817300cc05c40b5806602d205bc033016d02ee01980ba8257011c095411f806a047a064c0450191079602481e483c701240f14121806a04821adc03906b5079e02481e6823b00d408e437380960dca1bac04b06e91c5637d87148ae715042b9480990ba2022408c8691055201643488108f6b20bc3da4777905e1dda3a1c82f0e851f4e417881e8f1b20bc3c647bd905e) (q (ReplayFast.packedGroup 6 0x48660fe8280a41f16e432650978d32153415c495d87ee257252bc08b0112170248dc0fb088922860b58169005d1fe630b86a3248507be02381ef1d291eae91b84b88afb0c2c3f284ba8947175c2ef828483df3314661804b00923c1c76a920f0af215ec2be921903de1bac37684932a8507be6618cc500923b540258f07241e15f490c953f0af2128c3d58f112bb20b9c0f7950b2b9a159a3d5c4a30a96012476a95351dd6330c662804b1e0e483c2be92192a7e15e478c856b00ae016c02c86cf0b3a1fe43e987ab0fc6575c84b813505860c2a251c0491daa54d4775804b1e0e483c2bc8f1903ae3b342518f110d9e246c52b81cd1141128e0248ed503ae3b346618cc500963c1c907857d243254fc2bc8f192bb20b9c345950b08c6128a90cc04b1e0e012476a920f0af23c642be8cc5198619d434e869f2a6a075c7758ecd2bba3c44a85846b09473c042518e7aa41f012476a804b1e0e013c6628cc3241e0bb417382df1dd64864249849b266a3c4434f81d726a23b34aee8f18a4333bac0248ed500963c1c9208f0124321a7434f81d71d9a4d4478c95dd0a9a3c44488846b2bb54d4610f95dea433012c78392411dd6012476a8cc526a202341cf83a127aa3c44ae68f191e023b342b395d4a41f012476a804b1e0e331466193d103fa00a40e1920f0936486409a520f80963c1c0248ed527a207f401495d91e22483c766869d0d3e54d477595dd1e32577e1d085c2abbb1a7c34e95d50d9e3c0448d846d2bb70ad473d55d982ae124c09a53d180923b549078ecd00963c1c046808927a23c44249837f005604d29e8c0491daa0874775821f1e32022425886cf0de6246c15a93d11cf5425e02b805b02a6055c75e8f11212e12f2aebc04b1e0e015c02d847b092612ec78855d58d9e153452b55d38f6a1f8a251c2b50a9a244224dc49b09461a2aa79d53f02714866045808906fe48641a882ed29e5574610e81fca12f012476a804b1e0e331466185190a423c3478b839d29d2127c84b8381005600b41a885790af615f434582e7026a022404181f9242e10fc306864f04ce571aae7d22d29e604c2ae6c1bb03a92b7e34b869515bd572e2c393f10afd57262b4822523ed2bf620d841515f955863489560ab8f192432185f2ab8b112c27455c382523faaae0c655068a1bcaadfd203011e16ec37955bd8d5e490a433c867109156ee11181dcab7300a40ec55b78d7a0bca2e7c4fb0b9d195e96786558cae175c32a484d8a822132adac15302654916386924526cd56ce35384fb096656c638693cf0da1204615586b510214de620a83b50c3217e427d870d10c2216443187c90fce1cac201937909c94e6e3f785f9273556be2b886d106da12c425255ad8a161c9a9f2c6190a82163c9f255ab82aa04daad4c80510b1569e43088210c71569622b84a49aeb1cd46ba55a387620ff2ad0c5950da1567e1b88fdeab3b0d542a7559b8b4a364aaccc86d10161b42acbd1d5256947ae34f91eaab2b1414086559383f60bc2ac8c505285d1e260708293016a315c3c4558faabe1b42ac6c6d127c615c2ac5c80b10695626362857eab0f1684314864cab0b18ac94855838a0e1c7aac0c22503b955fe1558810aafb0e9c1b5557b8b461bc2abcc7c907f955de27d93670fde218c38555758c2e17ec20d8638aae71624145863aaae30da46c7556f8b124e22ab6c1bb03f155ae1dc83bd06d5556eaad886eaad314142525567901220caab2d55f0da54e1e1b4938708e211dc1d69563889e1372ab0c5950a9d557e404884a908f185c4238710aabb183c1f683f323ee03d42db85b5011d556e410863aaab31a5c3835557883613fc291555586d211daaa9c45723e5554692c8638aa9f4ae40f0881b0f420b4a9f7c5ad27de161aaa6d54902ae04cc923848b05ca551aaa5c5bb00e2023aaa4c1110226551e37186dd0d15551615a81ceaa87055437486e70dc2160416f9541826a54fe08981110d1553de3188280a8df055ca7b43f58b8251bc2e343ef87ea17741f7553d823e54ee18295398f521d623adc387069204743ad8356aa6f000c05b553582aa087416f831caa67037c019804702021cdaa82c22b02c61ba4a8247e18c8a18fc2f9406580da01a403287e10971541e1d3860d2a0d54c630585c2aa5f0d241ab552d8096011c7ee552b8c5e1c9a3a3c3570f5a1d1aa94c5c52a4f022426e5249810613728e2d2492389549607a8444aa471a7435b86ecaa431a74376551f87420e02a8ec3b9272d546e336867b08e554662eb85e507e11d6e3d6875aaa2f058426e55158c6e472aa89c08d010a1112a88c6e90b89543e1c68734aa1b0b0c09494bd1fd11dc6363863103ee160217bc05102a2041c04781eb02610bbe17b867d05dd0c2611583ad0dd2171a031c1b700c601943bc87a90ee20794184858d03a1542e23084670d15542601380c0aa0f15541b55505855a0c72a81c0eb29b1540608a868aa9ff040408e54fd8ab60762a7dc55d0b8d019e035806700da073c3b887590e8a53e608f800b016953be0358067001a0044a7754f7892604caa7ac2e105ae1a2aa79c2e70d1553c63b88744a9df02d4a76d4ad023953ae081811ca9d3127c1bd54e78ea60472a72c7710eb1538e04980c8a9c3027407580cea9bf1a1c33c82f4844308840ec54dd84460762a6dc6bd05e1) (ReplayFast.packedGroup 6 0xac0aa8132aae718c414095730b014e562849394adeb08d40f881c6ade70a2c32a56f18bfe1a542a856efadd6228427884f308be5bb61df802eadd711741de84ee885f10d421756e98d1213baaadc6170bee1fe42ca955aadcf1adc39056e58b1a4ae295ec6310ee207dc2c492bcadc74744b1d8770adc31c1c3c39492adbf47a43c3948cab23115cac856dd8bae19b439056db84620a3c8f4933b2db31e0443256d78de614c432a5417a82e490a979c43925e55b5617e86a90da551ee313947aac0b0514b02457d829e15f2aa5c5b92a95557634d955ca447150491156cb8bf25b2aa28c44f28a1574e1c895d2a9cf0524a73560f870e583a05cc205017154f60a3953ca7df19f49f753e58d624f929c3c69f270d5ad60a796b4ad4f0e64b5341e78416079ab34c6a32cd154ce09f9532aa530eb4a94554f8d66553a17bc03d05ed503634f940cad9f18bcb67435787320d5ab4fc1472d3d233602788cc8b9b051c2e65645843e5912b69c145023955161079544aa2308aca8853c58d4a4f12a41c6bd29055aee0ab96baac870894b2154fd844a53f2b0dc1612c350fae07583ea85bb054416e54fb844a53eab20c22b2c8155862fb9560909b187c42655878c16561aa74c39d29d1538e06b94e2a9a30374a6854cf81d2533aa64c1552991519e2fc9466a85b1a6ca1653b18d3e4ec241ec6ab107920be355882e84d7086c135556d843255b20f7c04503dd54ae35f952aada30e749a244cd8bb61332919c39b24655b3e35f95caad9b062c77356cba82e56f2b64c6b725294f762d893dcad8f16bc34d8d92ad8b1b1c2c356c3818e189c193924310de1e143e496c184ca174c20352ada3a207dc95656bf8cf613d2969c22725a55af63188582aa1354241b556bb892a04d2b5cc69f0acd5ade1ce8380ac870e9cb21446588ca11b434556b58d9e0c2ab59c6c50b095ac602381430e695abe34d8562ad5b08dc13d9358ad57014401781f502615aa607893a6ad4f085cb52c14f0e690d5e0a786cf0979002601c87b30e6a00241ab56a381de4f5aa77d4ef00cd5a8631a8296ad3f0ad4090522fa45e06923fbc7430fed5006a0085bcad3b1574ac0569b80420daab4cc78d0ed15a5e3aa94eaad2b03c406651ff845247fab49c0ad015617cab48c69f2a015a3e07d82290c960a9ab46c0f9088d5a2e078843ead1318342f95451aa3611cc238945109555a1e30283b309fa0f62466c1531199574eae98356ad0b1b0497c568384d203bc434568187620f62b3fc6730cf61bba924c39d06f90a1e043924884ff0a1c2f3827eacfb186c131567b8b461dc2b3cc4f309ea115c28a51eda53247b4294567781da4e9ab3ac113294613d2b39c4570a1613bab38c4152cd959be33a82f29de3031c1938ef0acdb031c786566b8bf25562b34c68f2841599e314857eaccb1fec8ea9364acc70dc42c6885ca9ff04f4a7f566182aa0b6c098565f81ce35d2b2ecc572c6954063058562822f045ca80565b87a2595e0499656acb316f48f5c60f23d5079e12f81e6acaf035c05b565580720e3c9535653873e023ab28c63508795926015964883cf15b40f3564f886e0daab26c023019d592e07880ceac93124c1bd56478a56194ab22c57703f618b42e254e78976539c3ef56438aba170aae9d5d3097159060b186e9063948f60fe923d0afd58fe2bc83a106f958f61ce837aac770e841bd5639906e18cc96595d1050158de07183cf016d58d604a80b6ac6708ac047563188a213d2b17c0d1065a1452b16c0ed019d58ae2d7860b0c9d58a6a9f8132ac4f058c910562585ca0bac3455623873e0deab10c76503490b76083813285ab0b7416a868aac3f1b0c391561d88a213c2b0dc3a90a621372a87c04b2a1d005600a801d011d58660df82b0ac2f004c00d808eaa7354e4090561587a602dab09d53f2bf5584635d86b906fd583e025834927d1583611585c2ac170514a7556098142028c2f956078922530ab02c035034a1d943b387532c071cd4002811cac030864ae654f181120234099813709ba1af4a9f4737806a1cdaa6cc03502920e5439b54c382ae528a3ddc44f095d0fae1f594d884e30d5c3d887ba84d309a413885f2817302e4a7894c28b9b040c15a811e849b022404585790b89090e12185cd049957fe1d08579268953ee1d394faabfb156c0eb55fb82ae124409955f9820630860a4811d184212e2089c499022604caafbc10f248d57d611582230ac557ce22784c30d3a11d2af8c445087e57be30683f2a81f0e6ca0751ff81f647faaf4c0a524bd537e027805129bd368606c8cb696bb15b45ae4c2b8b1630aa6cfcd9f1b420e3c6dd52fbabd24bec6a255e381d6578aaf6c0df012a02d2af5c5430a920882af4c211041634c26cfc3970726367aaf3c0df01ce324aa7cc7350e661d043a994f8abcb01240228cacabc7027406655e1abbe35dc1038d5cabbf08541058d4aaa6b0e7ca9a55dd84ae3302683c5430a925372635cc6b18d216546374c6b8b1a163c6354d019a0e340415a8cc89a3f153468f55db8096011c6764d8b9a3614746c555d78cf21a142a2854706fa12aa6dbcdb70a42147c6e14db79b6e14746da55d58a861524aa1c22503b1138e22584e2aa6b15142a3848d06fd4f461d1836aa6a30ea492484448f5b01bc3d6835aa46f0e8c07a83e9088d)))) (q (q (ReplayFast.packedGroup 6 0x1bd40e697df10bd615e2259366b0ab5bc433b9434b0a70d5408d8476b0771834c1d585182021cdac27c3b310515e6e301979aaf6b150cbda574b8c1e5d2a90ec70124395ad610b96b4a81b5074a06577f8c165dfaa0ec69f2839613635697f48aeb1aac2ba54958c065252a88c3ad2a21520634e9480b09702142e353018c0652540e69300b093183432758478b424e22aafc6030b1a5254aaf93c4a75f113c25f93aeb0834e442839840b08b141c2eb85dd3087560c33d84eeb08318ac902832d053e36cc94b86bf2f8a0eacb45583f8bca13ba1bbc60b0b421b14314864f0c9a15fc1528377087d60f61d4843eaef31afcbbc583b8866194ac13c08b304d60e60638f12b06f10cc9ef5835a4ce20aa627c619189d60ce2d08564b063020c21f582f881a5a02c16c821304560ae1989184b05317dcac5c5952b42562cc11582781061102c12c7fd0a45608e30c84150c715b9630a86388f0707843c196e4b0430ec441255858a125612946c5fb25195cf630c84152e79607e33b870cb03b0d2c1b5581ba2ce458428f907cb033105431e5817883617ec31e58158c2e18e2c09c6232e3d568e20695a298770ec461d577f8c525dfac08c4fb09fe2ad2acec5892b3949c634f938906d21624a0d846e86cf1a7c23b847306ce49c2c07c47308ee133c1b5580d8c1a10c41b18651075a11c2afad5f506395076a0e951cb0170dac23b58098bca0fcab6ac6932da9601e1aa84b108dd568634895a0b00b0e9423b444388865fd2c01c35508ed60062598522afff12a43629232affb18b414157fba46611d2bfcc4bf0a6d5fde2c7884cafeb188c9214b0b8c4a2c2abf9c5dd0bca193abf8c6c50c621602585c62316155fbe21986548b0718a42c157ed886614e2bb7c6d10c7212c4bb75465851e5192bf5c0bd07760fc2bf4c15102695f9e17e94a0af235e4494855898c625622bf2c6290d8a16842bf540385fa500abf1c3b92cf15ece31497b2afc3179414157398b2a5ce2b65c6172d955cae31786bf2e55117e09c928308bd5f7e3ca82b8afbb5c3c2c357d98bae5f62bedc5f90e195f66a8c83f307461112bdfc3210a825efabebc083054d5f56020803b07e552d6a5a885eafa721b492157d1881e2ee2be7c3b10c7250941fe57cd84fe08dcb2557cba8da2ee2b7fd6ff0fb55f261928b7eaae708d4ab957c78c5a36ccbe2c27f043e4efa42ac23110a95f0ea7096a907e15ece30597b2af830eac21f57bf83c251eabacc50b2eb15c7e1d8971e8f071e0c13257bd843e07fabddc58f0ae15ee63519298af6f185c92e57b58a8a16f46ec477d8bee0a3ca4a877d267520360e69495101a0afab79c4092de54a5e14f9296856716349e282b30aa15ece2d0864eaf63189c1d88822af5f0c440d38346aec70ed4bb157ad8d865eae2878722af530a7c13f57a78c4a59a28fbc60b23ed5e960f882f089ef1a24ba483bd09ed0d7e1af8352addb5bacb7684eeaf4705ac1df84f6af4307c4957579f97725e763118710ae9b1504ba6579b8b1a52522bac61d0ae95e662ca8c68ab5317dc4144c71ab5247a2621c6c306564be260fcc1f1886103c6385749855a5d22bcbd6730bca4a42bc8c5e52f215e562859584af271b04345579188ae142c27b55ad8c66418636095ac9db341847d9818b1db15e3e36392eaaf1b185c2fc94168887110c9b3578b886e4882bc4c6172cd1116625484a708b20df2bc3c3b92ce55e16360850b0e455e0e8568f1103163fa2948c50b25215e063618720aeff1684328577d9de63f240c59084ae33105430c9718aef7067c0c1557f8d5255fabbcc62f0afd5dde36084a488bf117c8f9577587720fc2bb9c12f08b60462bb8c5a10ee121062a08840a69b1e64432449b80a64d3424d8118aedf102429a576d8b125db2ab9c1f32ae55db617d86f0aed71a6cb80549d8d6a5272bb4c6b90afd5d9e33a867d0de15d9630796ae83cb1dd40f257638c4e20a2bb0c5890ee15d7e02880530b0d5c6e30a971aaebb02340fd426183c20982badc6150b1e1a942b957598d825692babc58f0d4a1b4ab81c6190c75209e3588541076a0dc4b818826adeb0ab4b7a5303805600b498157558c06153a39dc80b0e755d4e2a0861f10515d4622b868aae9f1414ad2574d8c3e208aba5c02d06be5c02ba4c2af005d5d1e30c973aae8b07dc17856fb8ee25bec8e8574385b20a12ba0ce37079a38d2b9fc08b0112171ab9ec5f70b2a18e2b9dc40f0c715ce6ab09567aace18e2b9bc21d04fd5cd60ef82fb05e15cce31786bf0b015cc61b893c110995cbea9585bcae5b18cc19791ccae57077c2c043c5878a18f2b94c02b02d95c9e08b816c9c73457c1e78e38a43b183490e57258d8a4baab91c3b107c15c8607980c0ae3f1824414571d821e5982b66d0792d9a3efa946c61925195c6e2c7863a98f3165463c479b8f360b3ab8cc8210c795c5e2eb85e507d95c5630d863aae27168cb88c6b90b01158e2c481c90ac55c3e0298379005d5c364028830ae17055c09954f783ee53daa53c6c7294d4abe14092af05115c260f8827eae0f57242e291f6ae0b0fbc1f8804124c949de30f8371278215d28f0d2770ac647842b457038fba121ab80c5692b920752b7fc8170ae94fae92e844b27d621aab7ec82310615bee11583a10b8d5be63c2879eadef07dcb7182f905e2) (ReplayFast.packedGroup 6 0x188ca1042c188322f6c1ec872f175654745ff82c117ce1a745fe869f17e217fc5a4868d0a162f3425986a7108e507c42548478daa568417e8bfb18862e0a397cbff05822f9c34e8bfd0cda517c43087c90e5e3004423944115e6518c5de484797fe0b045f3869d17fa1a3420c8bdb0a16260a1eccaa707b22ffa241c6172aa24a621ecc48317f60b045f388471756106c2fe841917b62d2427f91e9130a05dc431872b10c21f0422884f5075e148cc0383d8930b218c395845108e612c4291484789062fec2fe841917b611449548bff02ee2d2423b869723d219dc8f3448397fe211c600848315e62a9cb6f8b48908f26144c4841917b62ffc241884717564aa40b5816924be547457984510e0218ac6219291243a2e0c9418bcd177a4eec11c83210252031c0e28e890e361a2a423caf305822f9c4238c010c56310c5c1832105822f9c27f841917b64a445e68129230a471cc508fec908f13fc579870f064e5234435872928be50d45fe8bf12d8e60aa241c41917b62ffc1608be7130a2624316829f108e2eac27f860509060c7c196832918022e0c35794790e5e1a545fe962b17e1211e316845125520ee4306816902d6497c90e823511420d741f9817508ed1cbe35182c117ce517c42c91d52f3a2ef2241c2c117ce10645ed8bff0c5a26144c48483175613fc3978bfd0d1e517c430885910c61f248ea872b108e30048308983979a61645de484785822f9ca1d8bbc8e5f0b045f3841917b62ffc4c4898509062eac27f9185053e4824600832517061af4189937e89070a7c31692a907721834be186531b665f148fe843708625ebc047441985822f9c4c3898331262eac27c848318024b145fe86a317fe4954a2f868f270650dc4239493291a1c4438a885f2852477c5e6844917f62e0c5798613063e202c39786c9053e06240c985270a4a102420e8419096e516ca3097af1f724a5c6bf8d7b2a7e177cae78280a8c3260c4c392c517fa0b045f3848318021a8c5ff868f31262eac4239255291a517c42f880b09f250a438a91df0e5e0624293841d0832149425b945b10c21dfc38885d10d3e2fc45a4933b154d516e9db8213042a1b4a962c69d09063004c498bab05822f9c4c2898917fe4954a49948d17062bcc1898329258a1af44238bfb053e4dfe99393d523de51841a352c58c0a13e4331865926fe4e4a241d2c517fa624c5d582c117ce120c3609205177a2bcc20694570f8a1ca4a2f8bfe8907137c5f38bcd09062e0c19597aca58b2ffca2d8bfb05822f9c5de8b490d2e4de22b0c60b0b5e58ac99e85610c9a4b1437654a190b6149aa2dd315063e1a74c498bab18862ffc5c1945b179a0ccc99a545b8d6e4dcc35a81290fd61e743ec945b09621bbc5a482fb29416276261850eae4f5a4cb935897a95a53fac49c2c117ce137c5ff84fb238e624c8599897313a2f34c4f8fed31424614bd68189250640fac50cbcd05822f9c38d832b299204dc8f7815717fa12cc8e0589f831a04a48c2832b170562768598dd11b9e1b045de920515e6031c78994e127764df406983ef207e060ca8c80250046061423287211fda0b94158589785822f9c5ff949189f652448e3589385822f9c5ff84fb238e137cc498f130a2606ac0d382c1312e0cb457980c71779626e0948fecb12f46140ca8197207e3fb40b8816f2c0e043ca51951b02da5a1439083bb2fb1624e0d582c117ce2ffc27d8337230a624c9d3903eb1270b045f38bff09f6471c0d581a703263fb4c4b989301a162660118132b12f0b04a485893a40a20dc3608136b11f043cc46c0a502d962260928470a80f0d8c23842c1a80e0b045ed8507180214145e68bbd26ca21ac394988cb10f062c20253af87ee3f9a160d4070582059cc4442c1835e501cc46885923aa621c3f3988f17fe0b045d584fd26e642cc2708bcd0312198c284871518010b06c46885f0f2a21843bf8d4909be2ffcc498b490d2e2a9c8f39407130a26241608bf10d3e183c9d785172b92625c0c181253129625e8f581c917fe624c4c28989016202fc0c0824b06ce08c433d920515e50b065ff98930d2e479ca03898513120734a4a85890582060423884cf0a561344269865717fa16545fd42c18b12060c1f7811b0a5610cc1608bfb05f616543798bfca3cf0d541b491e717e1625634f836907de572421758938c0e2a9ac48c4fd0e15623ea039889b1122164c46cbff169247a4553588b88660fbac44c7e723aa621c274866308962f342848bbd2f3a3002c43c3b51779501ea039477897e4a72a03d407180262145c18bcd28ee04a42698ff1297a14dac42c32b2c3d51de5e69477170558ce1d59632a80f501c5ed97f9ac3a114427781af2ff214e429b90b7268e530cc41cf1703163fc2a03d88317f6185c0d797f90a6e42dc5e684b108961ab492e8bbd10da21ac1da87d924ce501c274588397fe471c27e8bab310306bcbf6587f882a17e4291885b0e1961f618986bd0ddd61ee268853cb0f31a8c38858778b125252c3ac4fb286961ce0e282b0b0e312c4294586f889e130c254586d8c1a2ec2133c21b0382099c0fc586ba98a4972c34c623256a21bcc33c7c9080d619609b81310d7654fac31c3a50082013407792d2b0c30d54238585f86d20fbac2ed51d0a86503491493b0b0b71bf49cc844b27b16166259940aafbf)) (q (ReplayFast.packedGroup 6 0x1e484d9279058226344b48445082a38a44b88371234938a6360845731bd20ae4b48e2912c213ec28c825d00a6013c25883b51056148c20a898d24f2268c31193eb24da49a44b885ff13025f9416092b50d5621b4405933127124f844c9527980ea01e4b6484dd0d82113cc6f482b876a014c02787fd0ff6499c8ea9367105647c4224897113461b042574e29896225a442ec40d090313ec240982484bb09744b44853a56a0b02240d2670e524e4c32e98ce84bb097442e897b0962214c4cd92790cba196426195d912e250f429187ff0ff61f648ea848126ca0dc4714543d92f613fca1e8960abb31054206898d2ae2258293cc85304ba21744bd84b12816258493c943d8c1e25ec039807909f625cc1dc957106d211141f65279896221744bd940b12c2214c12e927910c61cac29184152ae2263293cd3b310f9214e12e885d12f601d402680790962264c26e899b0d1e502c4b093890b1249e4368884b1092214c93391d50e563c3c4d1850b12e60ed427d84e51e26061c29252798d461a94714c9a321360b02404c6a32b323c3a12ec99b13021a540298051096209744d188091c52264c3518f0f10da202c36885890b1a48feb5982c09013217428a425d930201cc42e807904ba11142048053009a426c16088090d6e130c4b883711e0e031c60088b69013426c160869510ba25ec03a80790962264c26e86a50b1a142c368897310a613ec9ba425d930212c44cd869504ba264c404885f10b2202c8ea8f0f1346426c16086a5247d3c3e311987890134c644c0425d9302266c12e8051262e0b04714869510ba25ec258940b12c24a6c30685891012204c42684c312e120262ff869510121ca42a7943506aa13ec1f683b912e538a642e943c84bb26044cd85ff0df214fc42e897b00a60144026898d0c32105471489a31e1e0b0435c85850b0e162431898231e1a469c88888b710660fe412e91d89e1f17fc95a858b305a21ba714c85d12f6263420a898100ee01e484d82c10b82162c8de485d896214ac296896910ba25cc2838505134625c426889931336188c356805300a21a3c388886d10161b442c48e2913025314ac6898d0b060b02714c053009e50744b083b11c520b041b8986924f23f7a714c05300a20134ac396bd131a22dc207966c90bb25a471484bf09a2264c25889711336112c27e89611e1e268c84d82c106e2187cb31885d2ade260284dc62f0d7e5d7a787c68f0d4e112c02980510c46497443687d91016120436883710b120b042c19389131a53144c04e3fa6ae42e2714c9690a5638fc296805300a2007400d804d0962426c7818f0f030a3a8c0b6850512e204a41b8892d058238a4b62509b8316426c1fb90a29c7f014c026804f1fb63f8c71bc3f71d2138a60268631307222da3fbc5a52ed11e8e30396e48a031fdc280476d873e5924aec41d19c5238fc71b82d9043a07e2008c147061a1e8c3a9876d023e00440e858df809e014c25758dda5720b02c6dc6c9055a1a2ac6cc6bd1071635e23f8ff0a8d3041ca34565380a6594abeac5f10bbe5f52b7cc519081a10f48d94265a5625be413258d582aa528aabbc6fd2aee199cbb14d598a9208046ac58d38fce199c9b358d18c0e505ac67c4fd271563363569420b197141cb774407876a615c9bd8406b193061c77a58c7a97a0d1ac62c32d25a1630e3569242a49f1ac492758c1a5661c0427884f5077a0efc28a97490d861a2ac5fc1f52d8956a6147928ca4e714fcad440bd817a0fca1f1c53f0bfe49cc98c43db87c6172c1ed58bd8a8a150c2e158bb90c262e66a49494b16f4b2c0fd58b58bf21c1ac59c6010d2a13f438658b18b0e16041a7963ab15f08ac18e58ad86c211da927c61f249d62ae3559420b1530ed427258a7843e0bbac52c3612e01628e04f802eaea31c04ba858a186520a049ce812d06220bba5ffc58717fe1602b31c61f2cc55b0628387228edf189c06396c0839f3bac7e1818b20f9001e10682930f161dbc39a8007039d4a6e315929ab13f0cb483047618ec213a2c10c53f0c02608499b558d8d4e0dc430f958c8ec31fc43b0819ca5771a9c95d573b8c325ceaad7c6a52b5d624e1dc83ecb057193432780fb087d601e899854d21993c3e75b852d1e1d4f3e9e79338af8b0cac965482f8b1a20baac6c58d2b195d161919416ae771654b9d56f1841e5bc2b9ad7350a4e039406f8248ae6b03a40718248ae6346ec29890b6ad870ce432a55a183be5b0aab4c6230c4a2ba2952c6730cda55a2182c14b034a4a9418254c58d465ee4a6295a0ad870db4b614b098c4a2c22b7fc7870e2d5b9611891d8acfb0e2421655ad886614f2aa8c86f29191d76080813d0eb951e6b7f8486a8c306bc29c54238c2e1c5a9bfc231051e59f2962c6b12e6147f607d8440a3cf162cb7251df90be202c43088170d4a1a3433a866d0ae65cd43694c778c5a4872600c32d25f12ffe1d082250b8d2ff633a866d2e892fc632385f297cf0784190910c97b718acac14bcd8756170a5dec62d053e19425d5c6a50bf2163cad84b83864a2e1a5a4c6190c362c32579c58f0b1631da553c4d113131a7437745618d3615824c3c5af0ca9158631586b70ac126160c78f12930717e4a104847873e0dfa397c32d2b590f6635d86f085832ef41ec869d17fa0b0460086a317fe1a7ca118bf08833) (q (ReplayFast.packedGroup 6 0x114020854918fe233493a81d925f61ccc3d7814119e131fe02280c300ee080c39987af028233c408398f88eeb1d342a1854707460dac1e196570e7a1d24a71824f0e821d5462b80d70066011406185450a92096412b87751aba07ec10e8219040636446a287af2d3e371c2348cda8eeb0e3410a87330eea051c19b83411b011dd6c7f80410a8a15243ba8c7f009e4d2c0838ccd19a60ba41004c7fb1fe010463f846902464d2c0288d55028633923bac13b0eea05bc63fc5450a92333466381fb043a05046684775821e04c40b78ccd05d2334a3a7c13d30a11d36c7f8c9c8e970e9c3a580d701b63474c7f837519151d2e2a18547074e0dac1e1874b0e821d34b2b8d1d31fe0dd464587750192026c3a74775849e095cc748c888e971d2c049809b1a3a63fc3a7c17319051d2e0618ccf0eea150c2a383a706d60f0c02280c90e9e1d2c3c78c57016e3474c7f8c8b18fe18d414a954b040e322263fc7550a860e9c2a285c1278e080c1128c8d190e00dcb4f87af18fe11a464a4d1d82fe324a667c3a706ea656a3bac24f31d21dd46a9825704be35ac19e8d988eeb093cc7483a731fe0dd43ba80331912095c64543758a8615141ba47758eea093cc748755008a352c12c8d4f0676353410987af1aaa11a4666969f2baa34c23bac755008a095c12f87750c963594667833b1ac5333e3aa85430a9208243d78d6f08d2333cb4f95431a651ebe1c596a48eeb150c1d386790a8a19c42e085bd278e4da41128d631a665a7c66784690ddd079e2a185450a8e348c1d198ff06d632141e180330126035c05b87410e7a1d24064824f03ce63a468b82571a320dd6325936883cf1d543d780451a560e340f38d2508d2332ca7f8ce106ea346c0a382170e690dd61ba82df323d0dd6695838d06da648468b837504be11eca648d1c83cf0e343ba80450d0a19c425896a708e6346c6838d1504225ac4670810728d2598416182df1a3a079c68b595d9a5a65746d14dc39b8611fc679595d81861024cad582d818660b2cadc17f30595b4e34285430a8e19c4b69836ab05b17a42a185d90a8e0fc41b58079305a656609198f8b2af124428759558a8a48caca9cdd931c236faca8c6790bc21c8428658ff8a86151c1d198feb03f1a542ff981eb147013c08798a2b29f19e43429811809e014c2554abf957e604455b594d98d62faaa38c04d28e1652e1d484dcb2930b045e88371178131ae2a1854518d5651e083925e8eef0504164990506161ddc3d35929809a64a2c51c5490a8e00ecc515945843609b493a59438eca1d4cb4f5941842a543ac9fc26f27ad64f61e880baaccb08ac3749664b27703340118130b27301241058732b20b082416481e2995f03640728caeb1f300f4c7c554b8bc21764c82954b31d2193ac9bc03d31c5552eaa585d91b664a5c10f9664aa970a7c33c8671326e1bb4c9283292a960d1ac9bc313323d64d62c6858b180564ce0c58ca6995332a4c98c185030e3292c97c5e10bd601340288288b25b09043c4592b8c76496cc5a4ca999c206446545929807a15242a380a5021200bac93c241012b02543c459258a8a152410f81fcb24364846905923871a0e2c6e359219a2e15b46954d5f9abe3762c8fc5450a9257426afcd5f0ada36c2c8ec7810495646e1d69919845262f2c8bc72926314b762f085d925b9644e2a185450456644ac8ac5e10bb2194ac89c3a70b8531ce39f8c72b223321468c82411a294f3e9e786d2b21f337c653818b19fd6436a4a87b710be47a2c85c3ad317963d604380853179552ea6f86790d0e0bcc17881530bc2150c2ec85450ca6193c1d580f9043e552c2e15869b1ea2abc5a8854330d22fe2c84cd631a6a09046465907841e084c69959058a8a1524151829f03f54b4619492d0b207084c0728296b20307ac11658ff87d20daa1bfc5450a8e124c1bf58fd8c0a13fc38558fb94de1634541564f8082150c2a383a32c9e0c5268fcd1f1a2963e60bd816f269563de27c8c66b1eb150c2a481dab1e71a5cad3870cb1e30ad4a9e58efa45e02da60cc037041e35d239fcc1909f61cfa60ccc5b09fe306205ec5e90bb202f21fac3ad07e9607ec0f854e860b039418258ed81d6023ac75cd471af6090464e58e9843e49d2c73c5430a8a639604380850b81638e0bb812303024d2ac70c6371af561e633c868704de09b417848278896209ac34c1cd1a8d60b634286712da70e94239400b80165b4aaf4c10f2bd1609610d8346abbb0eb42e04d5dabba3572bf2c3010e655b961d484448efb08c43be5665875662f2b31c5df0bce193ab24c5090e454b5e1d492d6abb343f48a582411ccd5356a6a885e8aeb4ad49318574a87b416470f824120d950de85991c10a4246e29f0d13d21de090472d41f5805a07d41be51b58a3e14748da538b89861baa8fad74923e94cc62df881510994c7e35b9582a4db112ca1b51e38c0a1a3c2c795a7271520ae2dc85bb011d0976415825d009a014c4b48baba37646b41fb8f169057013412e882b12f6013c20498832e6120ae415899a92e7115ca17482b84ba014c028804d009e12c4415897324da268c8f18457095e1b1435d86c90582264c496868f2a3a258427f931f17560c7c191898d2f5222da8f1c82b12e649b44d1825d096225c4a8e896109fe25a4b3291e2a4db146412e807300a6) (ReplayFast.packedGroup 6 0x144365863519e233340658db51a7e369c65c8d55071200dc1fb94cc8197213c685818519dd02ee03486850a8e368c2a195d50ce211cc0918125074e0dac0f385e90bb20fc466883751a86032c05d8d6f1ae234cc0a6851d0526649411382051a950a4eaea8da3074e17642a1854706d617a41f883751a66151414993c70e8610cc51d890d039a224a113c3a706ea35bc2a299250262352caeb8ce7009249041138d668527368c1d385d90a86151c1b585e907e20dd40f38d4302460f0c020854929be00bc04898ee8177032c0f380691b460e9c2ec85430a8e0dac2f483f106ea350c34295d50ce211cc09183c3024a01042a482930176013c098802f012202dc3a0874518ae1e943c787650e86334caea8dc905ee09046a34743874e150c2a293c72c9e644a17bd6a10586150c2a285bd0d96067c0d2830b1b1502ee6d1804100d20e9c2a1854706d61a143388473024a57542ec85e907e20a4c06581e706ea350c66883c30a8a575c678924101763722149c3750a8615141019907041a081c2e08d352f1634c205dd5db017609046a08ce31a72147411340bbabb6474c05d838b18ae36a43b2851d0349032e0f380691b460e9c2ec85430a8e0dac2f483f1192a325c28e80ca844f0e2c67040cb9b460e9c1ba8c8b2baa321c1068cd1019507960d296990525032e0f3814d1b460e9c1ba8d430a8a48cc648804b071635d2034c1e71b460104342867118d60e8cc7f8473024a048c065804f199e04c403480d501ca037c0478c7d1916089cc3c937c80d3368c0208c6b31fe1a1433883a308e6049409180cb02620b0c2a38549009e00bc048854306d60f0c0f3854505ee01a40a68cd3192a341c16f9233016e34fc6aa94cb0e8206dc0f242f79b46010463598ff0d0a19c41d18473024a048c0658131199e151c2a4804f005e02442a1836b0786079c67482f73252330465c8cbb18fa0b741cc851d016e11ec3a184b885ef368c020804f07461a14338847331fe19e42f085eb0d0e4d2c078808f26fa0bdc1788227050133a609181250262013c6d183a3024663fc02085e10bd60b0c16d82e919d24d2c16e98a126f933a6c948cc1197231f465895e5073200cc3679304999f1a1433884730196013c0619936819731ac342867108e6048c09285430a9234740ed81e701b215146d183a32bae490469b8cf12bb663fc66880cb1936325464b8c811922321c28e847f04221eaa065cda331fe33440f380d90a86151c1d1836b078601042f085450a92595c3a0873504064bec667805103fa00bc04780fb0196062cc8382d919d1347663586850ce211cc091812502ee079c6d198ff07461a1433884730a8a575c9208d371a8a01042a18d251a3a4c849a54d2583ce037c01985451b460e8caeb92412bb6150c2a3836b078663fc0208549009a03c4017808f0122080c6924d4598fa3204c948d209a87039406f8c8a9a4b33c46924d37b246369c1cc8dae99e3053409f8cf09a4b1ccc62b80b7190234860c28c829a3b3344aed8cc1197232ec6558c7d194a32cc1cc814d0a3a084406f8ce188fe1eaa66dcdc31b5131ae0f38db7033e17842ec853d26862fac3268c6b1bb1335604680771995334e0a6814b1b11334601b8033190d333e101927525f533360738da09943061c6504ccb80821a142a185d90a8e19c41b584732fd6048c92f4cc799f20e346764c7f840208b2466c6850d0e05e408c42f9809a01042f485430bb2151c1d2816306d663b41f841e783ce0be469647438e861f8a43bd8e11bb11dd604e80ce8e7b17842a185d90a8a16f4c8c865285f306bc66180ed0cf24e9c06892052566144c6ea41e79b46079c17c873c8cff17dcb9c42f99b46030ccad8da302fa0be40b992b285f31a1433884730eea0e8c2a1854706d663fc33f805100ee03e4342867108e614c422286790bc21a1c19b82f9325e0d0cc2498bd2baa130cca88c991ae6350c63f824110ed19fe34286710186010433c86870cfe05cc9a74775874603e4298844531fe0104466820302e6013c31a81610a86151c1b583c3018601042f486850d0e13d49a599571932035cb2b87450f1e1dd4bb992cf066e35cc63f82948eeb013c0b0867109ba20ac3ba4c7f818617842f58545050a35cc12b8d588eeb364c09b473d8a8a48cc69083f71a46349c2a1854707460dac1e198ff190a595c3a087550d0a19c439e8ccb08e6060ca7f960719c11cf697398ff190a035c01983a30082150c2a484691a4a0e2c39e8ce108fe5ac40a18203097607643658d15317a0844695473d8186013cc7141e79b4615140f3873d2466348239ecda30a86151c3ba83a331fe0dac1e199551922035c04996570e7a1d2406480c30d0a19c463f8ced009e65642398cc7066e365263fd6570e821d540c894ff1a1205bc66a47759b4605fcc16474d8e8602d23a5d2331b49079e6d1995d03ce1d2c6df86850a86151c33883a306d60f0c3a696570e821cf43aa874929c61dd463f8473198e3334667833d1af5333e6b28cd31b0257acb4f8d36998f03e42988679063e0c9cc3492f9088931fe3a685430a8e0e8c1b583c32cae1cf43a494e30cf2178463f831f064e1c84c344c7f8eea31fc6638ccd868a0cec6b24cc79ac60cf46c04c7f88d2648c3a685430a8e0e8c1b583c32cae1cf43a494e3049e315c3a080d70066))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4912975d06f932060228e9300923eb467b8cf52d5a033a63ec63500923eb40228e9318df09b45aec21b119b03bc15345cdaa8a53942e6477588c611ac345430584260c123a2c6730cda141cc1f95828afb185c2ff966886ff0cacb2443758d9e15f217cc2f903020be41ba817902fe01a46548cfe86eb0be4466803b0a92151ca3842f980c60d54342867108de32740718dbf05f2035403183550bd20ea4af842f9993a01a411082f90a6214ac69342f981c636fa135c5e90bb20fca110c06306aa1a14338846e83cf0e7c1be406981be036411095e718fa01a464096a91a4101a606f822100d2579c08c8c9b01b231f4ca28c8903ce32442b682f9009a57a413542f980c6150c2a2803f14921534643426b81be0884641822101be01a406c8c7d2bce09ac0c48c8e84d709bc9be422181b2538466141e78a8a151c924411987560dd2034cd4329c232ba031cda303ce018c0348d4331fe3282034c1e71b4601a423482212da6046403183c306fe0be464e877504d6085410b82110e8a358a1bfc2210232368c03484692da60f0c0f3837f0eea3264a9a8c9086ff079c6d1806908d208842ec96d30bd20fc45ae818b1b4601a41d28c6f1b560dfc67a4c6faa6a33b4b038d0885f3079c6d1806908d2088417c96d30232051401a83c300961ccc1c68c9d0eea09ae13587410eaa53fc6ea8cfb2c0e344a135c1e71b4601a423496d3078604642ec85e907e232743ba80630a861524b2b948704d6550cc7542219b9e368cc7f822103ce21de28f8dbe85f3368c034811903ce1d4cb05822108d25b4c1e1800b29fe0be4c7f8877314633bc28f8cf290ef08840f38d0b0a3e343217cc06919063204b038c988443079c08c8145006a018c6d1806908d25b4c1e182f931fe350c43b822118de1d943b3800b191665046484c6f83ce368c17c98ff00c6350c652487783ce368c17c98ff00c6350c08c814518de21dcb1081e71b4601a423480631a8604640a296d307861d4c0058121191a0ad4aea8c8690ef079c6d1806908d20be4c7f80631a8604640a296d3078621da637c1e71b4601a423482f931fe018c6a18119028a5b4c1e1966510ef326c3a5d6210017315c3a9800b016d0be60318da300d211a4b6985e90bb20fc46508ca705f21d2c6dd8d771956084c6c8474b85f2018c3a58877042e08546b1474b9b4615141cb838d0e9521de65081192c0a079a17cc5d9194e32846d1806908d25b4c2f483f118de0be443b8cab995a012c1c48caa85f3018c0348da30bc217ac2a285490406578417c81fd2e8607ea655c1e702320514149874f1a22628c67c487798de21dc1c4804b00d2058c2ec8063194e32846d184692da617a41f881e7023205141e183a5008202fc910880d05261d3c6558d053146339a43bcc6f10ee01a40b185e10bb2018c65386511942368c23496d30bd20fc40f38119028a0f0c1d280410a8a32b405f9221329a577c65584bf2482359a656c0691b5e54d46e94cab806a0e5c31b842d0fa21d54b014c6f90ee01a40b185e10bb2018c65386511b4611a4b6985e907e20e9402085451ad636ec10a80bf2442354c0248c6f071a369492084bf329931be0f38da300d211a465085d92da617a41f88119028a0a4c3a78d0b314633ba43bcdbf0a8a368c03484c32482176426881630bc2018c653865108d25b4c2f483f1074a010443b8c6f017e48846af4ca780d2368c65386e93225329e6508da300d20e942a18545195a16f42e084c3040608949208ca703ce04640a281a52c0a1d941c487531955329e08c8d871a7a650c6534cad80c66452655c1191a725a7c6c14ca79942079c652c119028a0692650c06303ce039c0728d6a992f03940d24b5d80d2368c2a28b5d24665aa46844b5d996654d465e426b9a225aa46604221b2aa368a031cda300d2176423496d30bd2018c1f882212d5209aa110cdd5044209aa3bac0df2c161a1ea56963484d7368c034846900c65dec0f342218232368c03483a50bb211a4b6985e900c60fc41ba80fb03ce0104a9a9607044231f46608cb3194a0e34a998217041632c4b138cac844304640f380d9028a00d46d18069074a176423496d30bd2018c1f88375078615142a4818b031e32046638cf919d6595c1358c573272339208ccda300d211a466e406382f203cc2a485430442368cc7f806908d20e940f380410d0a1a1c3ba80e7199a336469e8d0b009a0274ca298632c16497c6a98d870eb2046415a8157011e08a46dc8dbb0922018c16181368eeb05e46d1806908d2079c3ba8cc929c232823bac0f30eea05e407985490a8608846d198ff00d20e940f38041192e4b4c65c8ca7030e337c2a485430442368c034846901e601041d292d302f23404c7f8d0b0a8a055c1bf808f0452086c6818d091a220fdc5ae4ca783ce05146d18069074a32c46538cb719563294107837f1966012c1c482929973079c0938cb8992f079c0278c97197364c4c994c9783ce32940c38cde992b213ca7f4c6b87124a9a486c38d254d224e090884f8ea65882406c5430a92578411092fa8e8b341c699474381de64fa17bd65d0e650a4e0818736844f08ac95540cb809e651a05dc699101901a60f38da300821a142a185450a8e19c403483a706d611cc09283c32baa02ecc7f8175017e335466598bd0b824854027804d0086) (ReplayFast.packedGroup 6 0xecc27e93ea8b3708fc01e803b007e010403f80810b3627148f5897714a9166e11f8881007e010447a859b136e5ae465d89c90b1226fc347861713731a8c01e804108e20fac25889a930d61b422cdc03d007600c400c803f008201fc04091eb08e20fbc98683eb081214ac2e38a4f06f6399cb9891cb1eea467c8d6814501be166cb0748f5847e00f401d803f008201fc040854b11ea25de23883ef261a14ac2e392c7239523d64bb84bf1372216443f89c923d223d24dcc9a9110247549b289a492ef00f40208470919b3c3c4d2423f93b208fc4af42b985fa0aac15c423f847e28e4531897713b201ec040843f0b1a1624440807d007e01fc64589b9114629ac4fa81cd0ee2103418e88cd21a526e62c685891102517c430885f10b235243ca91d51e1e22144f291e50ee224dc4dc82ab212d322e47d891f19133c3c3c3945e94c725dc4408a390d4608fc53c8f0f110a27d427f8a6330a9321e01d80411cd246841e791bc95070734c2a4a798d2200f4020886d14ef202c53c4a3993b22fac4e28a39081a27ba51cc9d9047e2fac53e89c509fe50d4431872b195d227e3319298847f2a0c4ec88810df601ec01d803f0082020451c8beb14aa271434f8569197617d46018447047e227a51cca77190e28e253bca77190f1a7c4fd423f8c2e106c72d90ef232a36f431c83c9047e5bf2541c589008200fcb5c8a3914aa29de4ec89b714ba517c42c91d511023c3c4f049d993b2162451b860d1b6529262c78a48948f29f401f91eb14aa17fc5f5807b0076010404089ef193e322451649d9910200fc8f5807f010228dc31689d917d6295453e89ef0bfe327c5168cb9317a37624ecc03f23d6291c5288a7713b2188cb344a77807e47ac0208a4714a21a3c351803d14ee29e665686d094ef1a3c42588490e52475438684fb198e5f54338921d1e1e2752531c1cd11f5291e52e88a313ea3c3c4378d49292a247a51bc08100f600ec0208a7892b71a3c15a93ce910300f401f807f010232846458a83148e29dc6588881139e47ac53185c70d22256c54389271eee43fc15a94d5263127ee03e803d00820204661495b9942322c54186a50d52321c53748819942249c6508a4714ee322c5418a870d1e32c403f808113f628dc1d984fd319e217c42c880b0fce5b54440895b0d3e171c3b88a6f0c2a0ca48ef4cb180fa01ec01f804100fe02042c485952d722992440cca119162a0c347803d008213842248663110127ee6508a47191600f4020845113f61a7c23b49fb95062a1c3478a7719625f6c43088210bf6298cb9d89fa996311441e18a77150601ec01e803b008201fc04084770d3e298c2e389fb08821654207919307a63962523cca10c5a32ec5318927150e32f45238cb1139d291ec348cb9261a28dc27d8a46998f01f401e8041010211c423b930d2ac5330e238956308ed32f66508c8b150632ec531869111521bd44308d49292a1624c7d877112b60aac17e97de997700fc020869f0c1615a265cd7d5243932c66508a87115200f401f8041196211c449381cd196632de65b90e121ee0f3c29590ec996f00fc02083d307a2438c29590de996700ec01f80411c4a388471383cd0a56388a658cca1148e322c658840d13f532c65418a4728be218c3958a4709fe32be01e80410a4632b62588470995714fc976482d889620b4a2c4ca7807a010490d4ca58bf21c2a650cc912409120620d8480993b06447cf4c998d1211da648c03d0082323e336867b08ed32367fc94b71f25322e904899e99130ee4af883ee990f1dc44ad4c8182963d6263ec6c129ad2d76283939094f311141f74a518bfe181c44a49c18d1e56ca4dcc93713de0bf447d48cd92aa247c17e8a7c913b128c94b489786262a9a440d41b08e915ee189834687d700f402084bf08e10e6e34791d7316a26b49868a2a84eb0124022952d1f5a3a4c13a8a7907d6380c1cd860d0c1e075c6408fa91fde2d747da8241113a225c63e854d1fca0f9c7ea439b84ea54b41cd860b0af623347f280491f5a09d41cd860b03ae3ea41f58e03079e22044dc82410a9a3ed43238fee919b01247d682750736182c0eb8fa907d6380ca96839d0c921914c0e8fb51fde3f54120854d112d0e6e0228e932a5a0e6c7f280f124550e6e1cd8fef18fa27021cdc39b07d6380c53c8275008a3a4c0248fad043e15542ab8fd51f520f3c4408241119a3ed24e0c3eb1c0627041e88fea87370fac70180491f5a54b40eb8c811f523fbc63e8a51138215341cd981d1fa9320e07884409903087c1d085790b8129e653c83eb1c0529e653c80451d2601247d6826d1f6a0904b008fa887d70114749827500aa016c02c83eb02fe06047f28feb1f3e3c9428f960487370e741cd8fe5079e3f5253cc0451d2601247d6826d1f6a093c00180590f125384701457b9faa09ee1cd981c84eb011474980491f5a54b467b8cf51902021c07780f11fca15ec13a827904f63f2c2f995ff268a3fbc32887712a5631f45c2832514f115ee0228e93190203c47f280eb1c0603bc7da808500923eb4a968c8303fe55b42bd85791f523fbc328824118fa2272641c0451d263204042808700923eb4a968cf719060114a198e92990707d40fd9225015302a40694c81808a3a4c0248fad2a5a33dc6408c8298fb31f431b8fb4990703340138025014e)) (q (ReplayFast.packedGroup 6 0x18d443c896d120e222c448888d0556150443fc6b330b5203e4078cbb12fd203e407887b188624aa43dc031133d208e018823f11ca310c456480f80fe01f4161831d11e2264417e803f262221ea3c0c6c306561c82240c4811491175634c9484890316542c68a66888f50ac284837a87d714fc2a08a5d126229aa1e4c3d1225900c60188996878f1a8ca0b403180620f1c31a807d00f601fc04083eb0786111c24089fb0d3e171c643859b07922faa2cdc4ff083646e2240c3eb007a010423884b100620f1c34e95f308ee11442cd97b7140212044ff459b90e24954395955714350fae01883c70bf200f402083eb1362166c34e95f308ee26a422897b7135a21ac27d87290e15166e01883eb136200f4020847109620f1c4fd89c50d3e1a8c4db982913490fae01883c70c6a28da1e4c59525bd00c61e38635007a00ec0188019007e010403f80810baa0f244fa8471261e0fac8f583ef0b8e1024295973106f6472c87e8e671eea467c0a291ad0422037cb0743eb807a010423884b10baa4c3c1e38617007e271434789b9298a1624b5c89b687931a7434683c707d662d442c83c923aa166a2eac3c70baa1e0434698b48f0317541e385f90c2e329c3c088f5316a1a3c9878a2c8f03329c4fa989113fd175642c91d5261e0fac1e4859b94224d944f743c990b24754bdc83c78b36262a125c6050a7e073412591e5078e1bd4430877f079220a21e3c3c707a664742ea424b8c0a201c40787b710461e0442f824b07961bd22cdccbb10fe166c48f887b12fe14fc31286050df608c4383886111e235243bf8829039a47941e4c3c90495221635186d490ff1a5434b890e8b3722e4466887f110a32ec986859b14a222fa3fbc6290fed233645c889a917f223464f88909173250c4c588f123d221648ea823f117e4c344e2893d117122fe8f4885923aa22fc46689c4917f47a442c91d5148e3c3c35191e910b2475411f948f117d243e65d890e9287262c038860d12bd24c63058930927b1a8ca474931807e0104c19491f847e22ca483c60d10fd22561558caa91034a643c397da8af70a7c194857a8b9f21bc41098148ae7185c31d4569a3aa1e4211fc23f110200f402085cf2be61a742b98a150d5a22542b488a310de352411f891f292a22662c48d928ad315cc4408041047e00f4af98a150d5a22544378821102e1a7401f8a5d13065ae42b485a30c2e16242eb85df0bea29ac31d89311079225611f8881256a1c445358617261629c22b9c23f0d3a010401e8899243615cc4e885f9008208fc01e95f30ae6225435e8313154e1c1c3858697121613ec48348998ae608fc020803d2be64c6444ac88110b2475495a8899112a5edc4454895847e4c2c44d4573847e010401e95f3110222542b992b514124d944f24573808208fc01e95f3112a181c34e8881007e21bc435881710421ca48f4890112261ab430e9319121e5ae46c785690b12245c2eb85df0ae618ec498c1df05160ca41404895847e2204985967b0ee2162444a886b0e5247a498c890e912b2254c8689172f6e240244aca4f2f6e28122e7c5cf112a08fc34e8041007a57cc440803f1296255449e91eb1b1e24c44a8861711ea329c4a14983808229746c78a70912b265c2e7898313a222544408617047e1a74020803d2be600fc8f5888b10fe23d4653888c93a308fc02088951b1e226a4c1c5cf13062764435888113d6188c020823f007e27444f085a32d7127ae900888093b308fc020872923d2262c6c7890e9307260c47849d5808e1d3a4c1c8810c2e181c35789378d2e50822e7c9370b9d251e35c85a50dd524de987823e8b9f24dc11f8881007a0104af9869d130624f44a386ad08ee1124228894312aa1a542e74983930621b43ec9319047e1a7401e804125c2010411f803d2be6285444086af007a0104a2e84709307274431888810d5e08fc020803d2be6006404092991306262a4dfc695271924de44089370d5e08fc020803d2be621648ea89d1137e4a64440885923aa283c9b289ea93a322043578711256a188c4f249bf8082020400c823f007a57cc316898386f61fda49bc23f008200f4af9885923aa220449b893c92ef1a74a3f4937a6ca24da4b6c89b262e22622cdc03b008215fe1dc95ee8737185c4c1423f807a010411f859b137e0e6c34f857f123e29740e6896d196611c24b6c03d007e010465b84708aff26fc2cd860907361a34383885923aa08fc1f5888112ca4d944b6439b932e15fc11f8ca712ee166c4e8839b0afe329c4df888112ee218442c8d4923aa241ca4a8a232f7232ec51549d191021a3c351803d0082633c53b885e8aff08fc4fa8ca70b3626fc304888112ee1a8c2bf868f13a210644ea49d1910249bc27e926d13a115fe020803f0b125ae411f89f512ee00640408a5d13b216343168a6b06f632442bf49f5807a010422784bf08e9276652e859514e126fe44089770d4608fc01e8019008202044df862d1976228c44a868f110a11c464883eb0962222c1bd93652b1a29e495f8898937f166c44089d90d3e228c65389bf1119276644089770d4608fc44d88950b2a29e444283eb26ca222a4dfd26f110925de2cd823f110200f402083eb142225dc52a869f197629f423b8c0308a2185c47a8a2c92ef29f42cd8601047e220434a83eb14221ab420c89ee91eb) (q (ReplayFast.packedGroup 6 0x229428d88e507ee4282472c04d04ba3ad2452c04d114923564bd8969018a22cc47884150e9e0ee4b3c88eb11aa104c20b851f0342062c0c6928510d61ca4472860d2eea01440268ed10086007c03b81d91d9200dc10292a70eae05d4a7f8e7691cb29cca1a8a5291ab235428f88e491d705c4bba860d13192396029804d009e237e73f83f71f2d2356029804d009e38dc7ed474f91d625ec4b480c5082a270c03c88f100420dac4dd88b300a601343a788f4914b239475b474f88ae014c02888d911aa271c2588691101216242c68583137903163a7807911e20084062836b120223ac4bd89691166014c0c58197250a21c439585290962235428a88df13551d3e0278fe6818b23c44b48901120e22cc1dc9679018a013c485874f0c1a5dd41f6817106aa245c4c0928510de352448988a523ca248a48bc18f032e3e62489d285121f645c435474f80a60144021804f00ee01e42e391bd234e3f9c888838d04161d3a483c8b3077259e4027890692171144a1788d90a29241e7f38f6f031605bc8534901809a3c323adc101027a1d6a475c97b11d625a247ec66d0ce612aa47dce1921460f3c84848f1933623c447e88fb10d61ca48f4888691f7014ca49948d256a279c49c91d1118123d628a8baa91e322cc478896107724a2a478c97b11d7266c02684ff081a3c24472c05323720fdc8d548df88fe469246cc053009e130c35d84aa88230ec420880c50805235622b8053009e506433684aa919f0f446f148cd9bfa0f447e948bf831e063474948b98a364292459c51300a601344598bab238e275c27d89f69167144c029804d17562772456d39926f616fa455c2e50d1517360db85cc91531244a2a48a382aa044ca7a8131026e1284a9f483ba59220ea44dc5a9260d22460099202911b4d1c06880cf088a10fc053862d2d11222e009963285ef00cc17b487f9c7a39a43678e6090f70d241c3835890f3088c34594fd0ab6171cb068629317d21d635e86f09067113c35d8d609047021c04285c4902b1a9c30c83710b1e203e2b8881507f9159e009867b0dd659fc11594308acb0bbca4582f289031a74239440181be58d21eac5f70d4e12ccac542b78c3220843e4840f2f9d094e405879d0d520bf4b6a82cd047f1624b9541fb876218641fe40818d761a749c5407f8bfa08c4147824480fb0aac17e85d480f748bcaf6407188365f42020cead20b6095c82f403f8026023c96982290dd900f68398ead07ee41c201dc60b0b5e5aba00cc039079e0e3c9f4401783a23c62009c87b003208fc01e803f04a601f49658071002e01ec00988df119e17e401d88d90d4a3ddc4ad90fe802f00fc02085672dba1592009c071002e01fc11f887b00fa4b2c0fd81d1002501c643d807d259601c400b804100fe02042e085c52dce175cbb541d1a316097c88c407b90f601f4965825300e2120401d8a690b162952009c07d002601ec11f80cd1dee005c03f823f10f601f496581fb002601ec0668019007a00fc7698ecb1cf2095415a8ee1067e3ba203ec91f00fe01f443d832b00760c7415b801300f608fc066801912ca500c4c8403b80f60204038930f088a00ec02083ef03a2257a15bc87b065624aa129c07113150946394966a83a3259403d808100e20f0c220823f007600fc03f81d111aa103c15393e110e9074612886090462094c1d8887b003201c40e8840f14e21be48f488612ea650ac53341d180f601c411f807f054e02041e184410026033400c803b056e100412081d11bcd0ade304823100f601c411f807f054e189c1d880810786110400c803d007e35b47a990c71ad20adc8ec971f1066218431e870714e1094e1ea80c704a50946038889b04a2228a1eac87b003201c4207840d14e228fc34b85090a0e283c9c08a2a83a308fc01e803b002e00fc6f98e231c5a0ad412c825703a1094e03d8071047e01fc1538627076202041e184410026033400c803d007600fc0208efd1bce3b1c73a82531db6100c1ea8241056e1f149d088a2880301c403d808107861104009823f019a00fc0638ec684a317ec00c86f90d2e094438342538076010477e83d31bcd094620785fb0c4e0ec403d808100e20f0c220887b002608fc0668019002e01fc43088590f92208431e86390b12094c2008cb506da5ec4bbc825103f63b3a129c40f0bf608fc01e8017007e01fc12c825304ae5ec46a88d9719ae34ec0fc82d9056a3612223c6972fb50fae0c781971f1d00c615a9044803300644858071122e08fc455807b0026020406684452ce223ea00cc447047e22ac018892700f6004c00b807f0032033447d83eb06fe07ec48980c711d6078476a444780e2245c11f88ab0062249c00b807f01021afc35b86c303f6244c48c85c526aa23aa00cc901047e22ac018892700f6004c00c8081019a23ec1f5837b26be244a1f5c23f002e006404097c5088e5b3a125d3170b4a1af498a82d90dd901c6018807d00f6010403f808111e2203c6c780710c1a0fac1618c4310462a1c4548a65139e1be4118824b0c421a74acd8a6e87d7203c4788041007a57cc34e807f047e005c0fc931700e218346c7930f194e21e41f5895514ba29ac4e48a15148228c4155869910fd21e603f823f002e07e498b860d0082363c34b88791166257c118933f12fe092c31082c090f301fc11f801703f2) (ReplayFast.packedGroup 6 0x188c62648c790e252ac43184fb118d23765a58aa9292a2fca469c6b90b564c721bbd84706ed231e94287150e2e19642e4870d1899230e585930b172922f65fa8b4d292a2aaa453cb0b0e2d21ce5a68aab0b1252545fa47d3835205923dfd60901811e5e14797148f271bf4c27477b9fb614747ec46b3806600e47258e350d9e391a2dac037006a3d222cfc1ab034e20aa2b4c5f9297e5eda2a9c5af0c990f6e019803907b512f635d84c726790dfe34e84d1057b1adc37742478746110202fc43b27fd01761608553131e017452d869b00be2a1490486b711ba134437586ef123a162417d831312a60c841ee405f931e1344160805d131e154c52d805f14261874355869b057a364c379895305f6091c48e42bd80be284c34d8589057a1bbc35e89530c3a4804437881714a10af630e86ab05f60c4c48e8953048f0aac192812925de480202fc69b098e1aec6e586ef123a162417d831312a60c9402f886d28da27ca02fc2ab0d561e741678127089e488a02ec98f0aa6017412382c100be5204530869b057a372c50c42bd8d36364c4ac837f09a24e2437989cd057a1e5c3e489f906e207ea02fc24700be25f222cc507263e0f862f2939680bf017c4fc85890bf20b0430a84d129062564359837f08b221342b88a1906da4cd452993ab057a28d44e687970f820f8222cc81310321e4c96482bd266a28641b88955146a07eca0e89cc857b00dc01a82fb124a1a5c15e437f8556249202fc5b50d361624160803900c60dfc2b4805f09a2482445e86b70dde0bec1898935064212f202fc5070d6e482434d858909a21bbc18982fb0b3e11644268955102625043c9805e88b324ec19084588b3f230c4aa88c68ad31a6c26894730d6e1bbc19d8536897b24d41ee88f888b324ec47f83dd85564b021bfc6b70dfe0dfa123c2c10a8200e403182470dfe482435b94810b120f7434d85b50b5e27a446980c7097a0dfe263837f0a1211649959864897b27a41608033070228341b889551452141c72894e11e090f764ef8a4d2b0a2f6c50189551441091e37c8033006e00e4530887314ea16bc3058db3097a229c4fc88e3139a181c11883b12f621dec3df82472de60f7202ec05d12c512f634d85af2fde4f744e784db147d017e01b803505f6017c482405d8aa625f4160861d0d56263c01980390d3615a41b8936510de1f0440b85710b12364c02e84d1271224bc30283b114aa0f7202ec2c1131e15a41b8861d0d564d9443788170ae2162443687d90f2a1f242a9805d03f600dc01a84d127121bcc17d88f300bf1a5c527405d8a32018402f859f0fa61f8c094805d00c212f42424915864626aa2b4c4d10ad122264358729316915a648a869b0c3a1aac01b803511fe1a5c4448a0d129e16246c986f312760bec15589e10ad20af2444c6972d8e16bc305893b111236cc30397451185253e30e89e1035e253a4f0c6ab2f39245646c84c70d764cf434d86ef05f60c4c3758589122a16d430e89e1256a253e2fc886f104218e4204853c922b00dc01a894f122a1a5c15582bd0f224754a364a5588124f7a529c6bb2e9d0f860198039076613f41f04a51909a27ca2a9c5531329293e15582bc94930c6c18c89e1085e14f21edc41b07b5154e2ff93190cee154a523d45f256e518a520c03300725c8a51fc31b0de5154e01b80390d2a154a065d1a3079e393a009c013019528e600992d69057004c4154a378026632a518c0132ca528b600991f49457004cc604a23802662522b0c0130ac1195e009865686cf004c1b34a1b80265f7250ac0132e91284600996ec89ef004c27b449b8026126a507c0132e1d10be009842e9413004cb774a0580264bca500c0132d5527fe00992d29143004c45049fb802647fa4fac0132b7d27be009955c93d7004ca6349e580264e724f0c01327912766009932e862b004c18a49d18026356a4e7c013259d27260099264895b004c25649c58026497a017c013005d023e009808e9387050c67043c993860f2489d83cf225d0f261e983c8938738bc71683cd1c5526e64aa8ab4935707844d549b7840e084c88349b1828223d21e0caf706462e1a056c0ad07811a16342980300c5241eb6a8907109126b637f97929357493c931984c935307fca29821f0de520fe29f8699055620fa4d2c6850cf61a0433994f2933f5bfcc5a4997906e62da4c8c01307524b0a4c5d36d032e063c7d1498387865be23c1c6210f05209e30f882691d7012c475407b81be01ea005c0df00151ebe02587ae8eef08243bb47a38df21e8a1f1c6f907c525fe348958c92f71a7cc2e496d8d2e5f7a05dc603017507ee20781fa86ff1b041bf49658bca62c24afc54931b5255630f92c4823f04f408f49518a1631f24a5c6c12c91250e30b8b4891b3113c46c4275808e09d249ec50b1c5124c6194829903d609fa159c65f056524ae41b9840924f1794bec49238d8e5bda48fc47b2a19246637d981292271a649804803864e200a485c6fd2ec5241e349957e92031b1c95648f58072583a08fc101023d00661e780090e8202dc001800f003123c616f93ca91d7039c63547dba16e46240c78f16890f112c243947d0f921f6a472d8b910dd23567f68f13031642ca459c1871d212296362975e8e9f113c2618480818b268c4bd89691166014c06284150e9e0ee4b3c88eb11aa)))) (q (q (ReplayFast.packedGroup 6 0x409a0f2c0e503c935660a28d589abb35747da4dc7841a084c8234d0d81d234326e1c0091b86003e01c87350e820f4cb0a800f27d1370e3a095369b6f5a4c0174db5840657346674dab841e085c8654da7871e35d26d1c20f056a34423d6ca6b02d9153601b854d07261eb26d0c049008a3a0a6ccd0d5042245926c4c0471b11365ea588e0c9b2b3f040c58ee89b17362c80c4d919dc640640c88fb89b1741b40c28fb88b2f4d6c1adc98b1df242240c58fce80330f3cb1b80190e82165c3d9835a9b13011473f4c81993a32026c2cd4517d5360e0128d81805205b26bbc147028a04f47c84d73ac2e05b253ec04d14f935c6b0b80c0836f06dcc824cc3997a330c0c7818d1cf935be0d584449adb11dc4a0969b011d35ae6b591bd071a469a6b5c397071246ba6b4c1ab035e5b926b3c0d701c63b6a6b2cd6501be039c7164d659c1e038c83141ad835a3aac06b8e0e9ac7358c6b38d649abf357c7594d6781c603746ee4d659c2e035c7594d6381be039c06c8de69ac3401475e81911f45357e48b90809abb062c76f4d5b9e1a062c7f34d59829604fc78f4d55ae3a1f6a6a8c04d01d6023a6a7d4412bc535368c2851f22f5352ea6894cf1db535162c79798835b037c06c8dde835306a40d6808e9a870eb426e4d418a3e44f269fc5f90d1e64aa69dcee320da062c7dc4d37874e0d2c13d85a306f934d627d91c69a6713ec42d4d318bb617b41f84d27a6321a54a694d259e723c8c0c58e749a433ce479581871ce9347678f8f33031639ca689c2131a21342e81a8d0b214d34460a3953906192bf611b93590505297631a8afd14ba2c02686c0db1d65342e0c28fe69a133a840c58f829a0b090405c4cff9c0a33fc72a4d03808a3a32680ce1d01c23402095c0db01c23772080c1010255340682b8fa11c3a083412094ef13a933fe1c689d499f7503c1bd835186a211da4e1c047138533ae0728cea99ef3fcc0c58f1899eb062c7f74cf183163c92677c18b1c0533b61cc838d1ec933ae06d8ebc921b012c4864121828a04849188c96912705144494ce9821e04d2673c2792ad9339631a844499c7051ca9d812099c336cc14f84a299bf0e7c2498cdd82ae137266cc6ff0e02144266ac10719aa51a4172877499af041c0a8847b026522ae455813099ab0bacb5d4cd385d204c2668ccd12242083486a4cd1841e084c8644ccf999e334410a82072211334666791010416448a667c209042e084c8814ccda216081c8924ccb8be613b4b934c1982963062664c4b328b1331e36284aa920f15042c7890699873dfc7fc818b1d3932f665e81950312064c73f4cbd991a061c0c28e889157122c4554c6b997a31ac0c28e92997b40046358eb899770fdc21540cb881232ec065918c99770f441e68e44997358c4c4e4cb7b12e02d265ac1470e6d32ce6598cb51cca0f347264cb5879e0f448ce4cb3a32a396c1e991b8996339ec1fb8f6a995f083c10990cc995b1fdc160465d86ba00ba132c1e106e2099232dc60704621be41da86270cb620a43f6886126ce19749d9465b8cce196c9224cab882a18641da84fb07fa4adcbed4ca789fe607a2f3c58f2b5d057e0af80f91115174e2f885e70a0e610a132c0c70c4e4ac4132879f0ba6619a51cc04d147132860de81d4993b05240a6814f1e65324601180cc991700d4a7c4c87aa7e56d263ec6312e2531ae0c38c9c988f0224beb4b498f0a519258fce991fea062c7bd4a6b804a29aa562ca9702522b12583c1271ffe06140c58ea2958342341e98e168b9b09042e64a878a4240d2542d023204a0f3c7044a5b8836296a53ec0ef011d29e67d58ecd0316416253bc4d72a9204ca008c20f056a004253ac3552afa018c98140ed81da03bc1a34a71ad1e4bc2537c04f00a20bba535c023056129a61558b7e94cf014410f808e94cb47eca114a63837e076a530c61b0c3218545834719818e1c6252ecb1f081e2c1252dc40f15812956043808d054d294e35d986e94a301c4a4d8be880e301c45d384151741293e80c90350c6e410a526c371080d28fe5bd8b7916fe4cc45bb4a358836301a514ca8906462a52510c039006e00cc7104a1986420c9c5c54a1395f60c945714a0dac02077414c828094071abc16649f986661bba4f9c10302023dfa4f4cb7705562cf24f0cb4305562df24efcb8b05562d4213bc277268e17ca44bc3b309f21392381c5cb0cba1c0c27046578fd21fbc9c945318d7a225a0d9c3bd077e00ba0d8c1b30362277c41584d90a62195a4efc1b3036227d441584392b81273606980d1004a02140fc49ab842635d242dc52710b61c2a4c7d5790fd921062c5949488fb1a9c928880b108215c423e86d092fb0bf435486d492b307e410e821f0dd9254e0459444929f1a5c9c04941b00a11ca49dc4c3097e2faa49ac10331e124be1b5869f08e5249628e814d2ba50f162fd8821078a20a248ec0e32c691d1eb1b83cf0e8d241602881bb141123fe10b96f091f327fcb9b48c78cfa1c044bd93890dba4ec2461c6af0d76130c99a844f01020bec2c482cf024e488a3f4c8710fd21c5a453c6b90b461a6c37647e98c4621c4a1188a70fd22efa453c87110c613eca4f47e990e21c5c45388c710e2188c3f488c2914f229c43887130fd22e72453c871250a231c4388713188e4c2c45348c790e252ac46388f38e2e) (ReplayFast.packedGroup 6 0x44da6adc0711ab63b4a7a4c6b70d3a1bb41998ea30d6e1a7400a86ff0a1e1a1408b84eb08ee542c6c9931d0e42175cb0c96af1ce9099619082649e0b356c8534b079e1a396c0498b069d4754643904a9386761bb2200c173002b1004549852d0a56005416e84691d660fba72cd07d1f460b2482e421b875a17141129658802b3d3c549852d29c200541958ea2802b3d3c20080bf152614b4a70852b1e0a0cfc00a8c8d043657eca2a81111cb13c1654992cb1e9e5384295852d0c6a0d1ca888f04802b00546464b57a59620dc5ab4015abf6055ca2a80150d860e947a44f4f952614b40c14f4b86661c827a4d7170e413d0e1dc850e9ddf04f40a38fc295271004954850e95172a2c5348a93051e2b72545ca8b051e2bba562c1cf1ac2052c47a8a979dde06147ef4a8b958a2a5c545954f15993d0619b8182995332a4c87412b81ca04aa798cff31f7218dc7f34f1f8c6e462a774c18107dd34362eb9808997b32f46864ebb85960b248a84da3a17e3d3c6d1910a9d1f3f3c7d782c51f8538d6189832b1bc536465278cb91b2218dc7f981911e3138a675d900303223e82522c19322f5272e52289cb09f228ca522c9b5148a13f450f42a7865a0a9a65ccf0d206a06447f3426f82ba350a079c26f24ad00fe079803e8e7b3b4c52781851a16362c31b8ff288033a3c39e84cf0a5a0b74200815d066a323402689e524ad1cf674782dd080232e4143817d066a1cf2711cf1f200a3e8c0c990888e7b38a464644019d1e18d465c8f150dfe3ba428c852d05ba10041d68f330e7a11ac231871b065a0cac3458a6b01a63bda200c2dd08d206047698a4f1aca100462b8765034a38d41998e22880339a465984009cd338cc73486371cb53ba665c82871c523a3c16e863519723c540ae8d43149e05f47748ed29bc720dc6f14f1f9e3e40ac0c68f8a9e3f06249fd4f1d80f201d426e4f1b9e623d5a747ce8f06863c7a782ced31e3a3c6c31b93569d1f1a1431a8cb91e2a3c14336867b0e3625047928e8f1e6638d279cd4e1030538d671a8ed29e4b14b4a8b4f15875214ac4a9c95309b93c1665c86351e4a14b4267818329c23c14a2a832b1e663c52782cf250a5a3c12799d2cb27860d1a798cf770c6e3dba795c1871df13c9674c83370306481419595e31d47515477b4e998e425eac2f296309c6b293c71a8e99031218dc8bd4cb99d46134416e86b70a1e32e41df817d1dee48140694eb1a372451c31b91c89d173ac46e5cdcb030e06147454f1f8306540cb9080232e160cd46464f1d9da6293c0c38f0c9e374d745274f159da6293c0c381891df13c160c18eb3a9c23bda684ceb31dd2342272ad0ed1caa3db277dc22528253bde6b08ee91ddf3a9c0c58f8a9dd3061c0c28e94963f2c7c716ce2d030e06147424e2d9d5606447c744218842459c7f68e2d1ee53b7e077803e9d47134431a843d0d3a3a8c3428e8f1db701c46854eb39f323acc0c88ffc9d47134435b8cb90bca0cdc3904cb79fce3dbc6b589d4960f3f9c7b78cb71cb522ce7518b0711663ffa2d6c5ad011d3b4e909906c9da340ec0c28fea8db71a1436d4eb79f3a065c75b4e999d3240a40c28fcc9d9f42047cc81931ff93b2e01a8d7499eb33d478a409f813e0302763d1eb251658044b2434f8d0a33ecb11869f004e00b41a7861125e939862c396cf1393070c90843ed8bb217a41f6465d939219747304eb5820e5fa271bc3891c6e59540c58efa9a07011c6814ea3960e3e12674c15719d13a867da8185202d3a7e0b1831c9d1f055c7474e9d842623d253ec08d2a4d08a61148a7c9d3306240c68f889d2f052c91c4e9388a25baca8e980a9d1f1bfc09994550d8654fa73ec2e903f935de2568e7c984716542c78c229ab335646bb439f873e0e0236dd50b07dd1b6636c86590db506f60de81da9d1b1514042821f019e03443188afc9d13389cb974e838d3e62b273ec69f315a00ba6b9c0151ae539e60678025014e48625abc633277d2d4e5ab8b5309f62d5265ac38d196939d62308ddf06d5398601784ad06a5396636182f09cab0ad48af4e4f9c9e3ce2018cf310062417a63ccf53223e0ad48634c3b876630ea427c84f2c1531d62fc95a72cd52bce5798c7918e9393e83982b5209d39361f983ed017e1112149c1450525385e1d692a29be300d401c80331be135966b28e169c9706340c58eee9a07012c6814e47891a0a1c90b4e45830a408a71bc389071e3f426bbcd771e3605047994e2b9c563e0c0c48fc69c6b38d40c481851f6538d6808818d1ef538b610989d49c5706340c290249c53143c9a096309c4f0eb42e394010112380a712c50b02d9388e6f9813f02963ec431b8fc09b870f4c6e14e21a9fe5a7c7d34d6581ca359270bcd6501d2038470b4def806a00dc0198dee9a03415c83d906b1e820ad46804e0f804e5ca2704d73324220b8e0e182e30561380e1cf93769b333664107821721f1330eaf18c8c8d0b19c43424c8d9986323264cc675193136066c082389bfb377c1be4df3827e052c7dd4de38d8615926efc5472605374e52a8c4709b91cde6bb87369b43011c6d04dcb9d3e062c7c047378e6e27540818f78922f3a3c48b8fc69b4f039c1cb8d749a9700e40738da6836f3d2c7a88f43036e3c7265ec0e51a9532366468cbd1d2e065c7bc4d0d9a1a352a6e4c185031a)) (q (ReplayFast.packedGroup 6 0x416e81710c6a07fcb0d8421086b05dc3a541ff80224e4400082dd02e250ac31a843503fe14e414380d1156510d6008800108d611a40b8942b0c6a118c21a85d7066e1c92231c011272252ec00082dd02de364221ac3ad2e0e16f2210c3a91905086e0ba8ef682e300040bb8011274603cc00082dd0bc24e9435b942b0dfe11ac231868b1dee034406980851c6a29aa079c17d00030004a2a8011310900060b88011043603cc00083e982f21d2a10dcb1707520044000871f02e210d4a158635073e538422096e51a0606b410d83e90a3231ac85b84210eb6085401c8acd216d2c5e00880010e3e05c4a1586350a7254a455993912bc52b360728acd1ae91c7e00880010d6e353c0b885c182f23bda0b8c01102e20cf439194730cda19ec0d7943e82e30044a1593910b82586c00095e30c6a05c40d795291b211706008833728e510d614380f50a71000600886ff000210d4a2a970b0d86044438f85e12a16343221ac01127222c5c21a85c126fa14e22e0cb17086a17040089391050e2c7221ac435162e272221acb17000218d42e080112856086c9c4951d27222c8429c84cf09a60d6c21a832b0306360c6b9833303b631fa590cb170022000431a85c12856086c14396e515652c5e0008011272218d42e0942b04360f0cb0d951907de0e7ca5d8725074a0cf4a8b8e691e363ac428c8b171ad646ec5d584250fa21f3c3aa8c5729fe596c74a400180220004c429454963b4f5c0c14599a722374a000c5990c6a000458e80112722170429c8dd28b330d0c000c5c1002250ac31a8cb7000207fe1d695291046110429c4001996e00449c8942b073e170431a8183277604ac6818ab30752254c2208519010a33c4195833303fe35646678c6b2d9a42dc59081a500021d9c6ba950f0b322a645c34cf1ac3e3a7c1a34cb7802217040b081af09ba0e9464783370e4531ae67a90b4964306943b28753023a33c473d4b1d875247f2079c0f3271e495a58dc539099e47f24a9c3a912a52c5e0708d66962b45b431b916095332a6488741ad9aba41a2095c12b03592c1e7a790ae959b051409f8f268eb70e4c1c6918e8e9731ac82045c18c6a0044a1586b728e64e8c26884d50b821a742f285d71c9a249c1b4833331ca1bb22e0c0110e961704a6193a52776134431a843d08011d2e0b985c08db73a8483445c180223d04a39455987520fba230d06b1f6e062c77042a7954a162c56640ed8dfe1c74b93401587a20f3470a4011802a05dc00a81790022005431a80ed054e1564b5484608ab3005415396a901da0f0c008960707de0e9479285590a324e9c9d493bb010a035441b8e9f1cd23564769874b1e3515660088015054e0a1c9d342a781da004400a8635054e086c31786bf08c214ac7238e270b0e58048f5446184361afc31785450dfe0fbc230940f069d11861f7860f0ab25dd4b9342a7802218d4153852b26a10a9e00a80ed0dfe0fbc1aa8063054e141c58a871b08ce1b6c08b85c0854f03b41f7835500c6005423083a500222c1c6b1875b2c0e1bfc31a828714fa1374233835d0276058c0ee8def162a0c7c38d82a70db6045c7698eb105c63824196832b1b420dec6678da7196d2c5600880ed002a2c1cb03835a960f3c941d283ee8eb74e2407645579c02062c6f343f599ee42e21a7c3ad280103b600a8011069e4e9c9dd8085106e0cb474f80ec869f0d3c34284cf09a614b400a85071b06383cb1185190c6a004478a96070dfe340c3ad858928022c0434f871b0e3a0ccc196832b066a5c9c1fa8d592b9615542e282030aad2ac669294ff1c423eea2abccb30aae50f455893e08eb71d6c4e4c33506b5157e650855f0be51d6e6b18ed301fa35cc1018d6b2c0a3c6a1a7c75b0c6a004478a8287002a2c1c19693d70e3a1c6c78e96070dfe143c275816902d60cd46ad8e27075a54a434f8d77069e27242c34b078eb6004414380152c0e4e9c1ad475b8c6a004478a80152c0e05847928e03074a32cc03891a71ede3f9c3ad919496034b2c1d692611e652b4e7dc818d22552ae670f90b307a2429a559ced319ee34ec31b8f049563352c21049b984f24eea008c4d10021170619587ac8aaf2ae455889b915650fd61128d7331ce5c9c2ab81d707e9004631a8011075254942e046e381b2037c6f545f584ae44522e0c01107521adc00a86ff0c6a1a742fa92090dc61c74195850f09d611dc21e951319f61a141b4954727de170254cc2c91fbd2a3627f84f9162d2a2e5908b1509fa2c02371d2cb0e4210f42228d0d06d263922fac69d0d6e1bb4199801500225aa41d496070c6a111407c835a8abb2c742c58b1a88433c040c58fd6802300540bc8010880301c478240119e921b8c37483ad0b121adc36580152c0e1bfc31a80110e3a1004904832b160e3d0c36d8ea32eea33ec9dd928b07de17d49f783550b824da410f82250aba358c546831f287a34ec545851f08412a365528da31a4e2a6454681e115a53a8e08a87ac960f0044195871d1e921adc00a86ff0dc60eb428784eb0d0a11dc08b95471cea0ac42aa81c5199515769f08d65160d100619b80119e921b8c37483ad0d6e1b2c00a863525965eac75184eb08ee10041a393690a9615740388f6f21de00448b04f51a596629c6f14f4f9e26062c7f64f499e9205e400a4da78a3e35d46d383891516) (q (ReplayFast.packedGroup 6 0x2c1a189c88b9b002c2c2c33506861f6a18bc31704aa096476a44f789ee16140c981951d29161675381971f1513de77c8fcf032240aa247ca0f0f7512263dc8372880318d4a89434f9a52343c0c38cbe83af084410b8ccf03ae4302184d7a309ed03b61478aae801718d400585450a8603b4ca984c30b7903b6005806306aa18d41d484c301da05fc135968c81db018c2a185450c6a35ec6e78d2d2f6a0854034994d15e6068427f8dd511ea12346d8400b861205cc31a84c300160c241a783ad02c205fc1a083370b121004086817d0356299c24480ed0b8e16f474495810c2216148a58dd71d1a123a076c3ad14ce043422786350d3e391c23b94fb19061614027849501da080c0474585a28e39947b9903f21f6459c2e6911481db637c8a58dd72a7e04c451680911c422afc076824f14b6396c9f08788891f09fc4a180ed16a512261d6844f164216f4362895f0926320a1a7c17d069d100631a84c300160eb41848161089e05fc248848f091a05f40d5834f12be122428984f526821002244d205297610060388cb8869f0eb4227968d16423a12184c34f02f21004244834f0016130c31a818102e21a1c66f8495098a0eb405f938714ce16f41848587068e178cb8b8467115512261a7817909223aca200c34f00160eb46c8434f8c6a130c005834f080212240bb85850d0f01c48dd4585898a0eb49c385850b8e02149d3873289131314227818308d605c46eb849528d222aca7a834688033a14262875b1d0a23ec21e869f089e47ac2f68e17044a504ca3a434f80160eb426186350922123c2468687098a1ddc0bb895f069e1c040b581690912171c2de86111d1a1002244d797018a1c04247849109121a7c7238d7708ee5d445169505038a15541a38ccb066209f4200434f8c6a130c00586870eee05dc289848d091e1bfc580834f06561a7c3d6495faa324e1c2e385bd043e161a3bbc491030611a41f78eda8d0f002c26186351d0a1314343875b82ee368a343ce8511f610f434f91eb0bda0894a0992288b0b0fbc2348495098a113c1f78d311642119c4558309068d002e005817f001613040bc8d911d05002e00584910b0a1d6c63f458580161244227858502ee51a42358687068e53d47048d2e8d0f375c66a45858016124463f800b098a060c9ad810f0986337c24884950c6a3684c4687db05d2161421e9389162e472a005c00b066e0d043bb8eb102fa05cc5278f310d0e29123bbc00b0eb718d46ae400b801631fc005848d1d6239a47698d651ad63cc409f873d02ee3c6ca9994ff0ea61d940d2851f237a08546a0400b801618d46ad8733b10642da0dad0fd056a3dd2005cac502ee18d46ad84c306b60ccc005843c81db03b4551828f151503b654684f909fe2b22005c6351ab633140e78d5907ea34ec10a835b091a340c095848f09820f0c9c480ed2f2e05ac0b484452a2601cc0ee865d1bde002c0da83f513160d6c22784672a16257c17183312d6634141278af30eee1a3c4cf859517f103b61e18d59042a360c0ed8def01da002e3ad89b11a1a1ccc0058cfe81db119c1f380ed0a252b1631a8d5b091a23ec31a843d02560f0c58f8e3f191a35846e5821506662b12742d513292d3a0e39e849118fd39c650a82f29cc740cc0c49178915754fc455499f8c2e267a413c6fd104d395e071993c990305146404d278bfe349a3cbc5fd0f2d39362fc98229c931ac493b497b8e0225ea080c13d0201391e2298e829b57084c6d5435f876e0d7a24dc0290935001e01b8006901f187c40742f781be0bda713c61523c5286e3628a1a9c43399c12090fc9c2b3c4c8598187207d38266cd81891a1d380e160858b17ed379e199835a9a0b379c82e47778eee38147938e951f56024c15a8d049bcf3ebc0c58ed487d73b641f58e85031a3aaa6e9c32714251eb60c19229022e1eb26e3cf1f22f52d4e55f8b53051e297463a8b029b4f147c7f34da3a70e10f26d0c9730879364631a9524808b012c0228f029acf448415a90c895930a3c56445ed8bb617b41f94d638d3616dc3764d5d875235ba65bcf75196e45aa67ec68f316933166978cfd031633126adc0f12dc9353e6fb82411f1934967ba94ff1fe134367ae8f631d3a3daa67ad03d071a40ba678ce711dae0ad475f49b1a0fa41b47d190a1212a084c4d84cb7856a43f2343cf1b149e39a477794eb07a2038c3434c83a08246240c98ff098ff46eca8a914a98570bbc5338d92984f58441a58c8e8b3b0e5c2ce4c2381b2039476e4551aace1542590c69f2aa91c7e38f91b71cc60f3c8cd4b1d8ea653fc0058dfe9637371c822820f20bd0f061e08c0a962f2c5c2c582c0962f2fd42c782c08023308c0084acda4a649642b94ac1829604fc7df48fb88d248dc0c14015802a23ea559d74107a20f4c8a9471f8e3e39241e68e568e3f0f441e991908b33175c2ef8280802b0054560455d8bf259a2231c1451eb506ce0d99630886b2f5c27e8bec884317dc2fe8aa4854f157414782a683ff3b448574171a6de42da079c0f127ad00466158c268003004400082dd02e203cca70843482e300042348635002207fc07981711636343419a872482e318d400881710b3207fe008800103fe0b74a708421086b05d43a5442183fe05ec00041ff800211a40b8801105ba4e440ff83ef2c364df421a41ff8022) (ReplayFast.packedGroup 6 0x12a27bbd16d1eee0ad487f42cb8596442a371c6e31dc2387a23ac3690d3e11d2076c0ed15f53f4e31282629fa30c5c895910504be3b8a24ec49d03f13f362ef92fe986b0ad4826449d9136080224bc49d092e30d279ec44f08ed09c61a4838704e20dca231cf3d0296118a79ed077028e3cf27e5c4b925c610aa7e4c44f09553cee10993b6840f0834109820721753a36746843e9e5f0e641c9908e93d7129c02989ea9dbb19b433984a89a0b0e1c1c59196993b00d401b8f2e990303c490b424d849a15e441145ad990232742d64a63829a3b72247c6c5091d16b683a814702963cea2d5c5ab0b5906fe53181bf1a0937b611281d49647163c2ca8b229b2f365c6f64dfd889e5fecbbb4c35874237f2609c45108e5303e6098c0f083630d2609c41518253f1e20a980099bf468c23f8fe292fb12cc4be46998d32337a4e0c58f2fb6496c72645cba576270442585cb30693f062c4836d2ef20b025dec5230da210242c48bbc9f430b047d09568995b0db41b88cac87070e7c1c14fbf8d2625f2440c6a30d1e220237bc3890ded154e305855290eb0c4c25888749f7b47ac5fc45518bee15427dbc5410c421e4a7dac58910e90c8e35683229f671ad444a4383a59a0e0a221c231076a1bf422186630cce476cbfa4443876a1bf49b384430fda19849264fb18c16194a191c62506460aac9de97d29f5b181c92642898dfa187c1444fa98c625da25b9c68f16e61a5c63d4fa7876a0ecc5d042498bfa0a3c11882489f431dc45bc495f8a82257a7ced3e32ead3a1611a8e849f371a3c3684f9782aa55027b2c6f32d1e0d1a203c6a30d5a2f42144c3710a82112c9b384071efe1fb4061822f102e3d9414447879e1e1e1ca574f938d4652e27c6c08f139e226a409c8130e5250d27c5c69b0dd53e2634f91f684a70aac1294f7d8c1e3df231cd70d0c713e1e33e86ee9f071fbc43194a49eff0ed492598569efb0da47bdc69f2e013de62ca9494856f17ec15b480f86e2203a7b7c29f249e21340ef85890b3236ca7b6c62d053e58aa7b2c1df249d3d8e98c87070c0e2a927aec58f1a7d3d6e35c869b2af527be0ae84dc92b30da44f741c38386256276bc4d709aa2792738c67d0dd907a60f4827e9b8f19cc33d86ec9b5736ac0eb90d7041a448a423cdc722550d46423924106a11b9676b86e5210d29be5378e709eb3082410991049dc31b8c06b8ebc849b0e841268a6683af08540eb4ecfa0ee3cf415a90529b03022c77040ab81563602715ce2b1d9d2a1e54390048b6316cc2d8808e936f083410989b72c02434a2e6c5cd216d0c560278155062a04da7a9d3470c92190cb414b019602075c8a44ed78dca3b5a7a7cef5204e06447e54f4988e20e8ca274f43a0763fac0c991829e670ab4adb4f27a2f6146c8c24edf874e299a752c38b1dbd37a66f48189319137a6813818f1d491b966f486e49b930a7cb5146e59b923e1a36fc6e50dbe1a2a792d721004a49ea78fd0051d7a06548444f1582220b9409c4de9831206147e54b6da31206347f8491596b62d8c48a8b6c99df386c6778de89e073bd47e5818b210d3ade13682ee9907320c75b977c9cb7162417d8e5a9ddf5f245f74ee18106111276ec1431db93b7e1cc909e9dbb053c7c84edb829604fc7de4ed9a3823fb423f91aa9daf40040c98f9e9da319ec2374eab9d56301a75fc3b908793ace22884808b9f173ca114eb1810e612a755c32517093a8e35e85649d1307dc17747ad8f5a301a717ce891c5e146c28e90809d4303d404f4e9d82823e6a74dc17508e13a4648a82c09d1b0e8c1ce83529157181c4554e899c5e45d428f90829d0b07cc1414e83864a2e22734c311061e023a72dc69310cd38c628a951c9c5f45f48bb85212109388634794989c330c9c57c48678d46219c3694e098d221b4a6d1d57d27a2194245cc8b91b4535ae6b594369ab7356c8e34de38d3a506263bc23518ed372e339867b0dd5368e6d190ae9b6f20ac3754db5886e10c40474db1811660c26d1d1b70a4246fa6d0c4511b3314542784d91a30214748444d7ba9ea21d26b5d1b5215a146c8534d618d3a511a45ccd61117242aa6b0c51d0a3e46ca6aec0f50f7d356e85b851d238534e69cc87ef0fd134c65e1840d176134be75c81971f3d343e2ee85e50ca51536031854d11ea34e2686c32b2596378cc1282ee9a0b183cb804cff80c60f4c1e68c9299bf21b43ca886f1a92073466ad1e530a60afa446c0f1111910d621a8ba699973f7c7f9856d1f5d33168d691cb0ada445a581c27b2efe48ca57fcd831c1e043c6db4a8d951a2bfc27d8b02997f3df474d818b1fed32e61d683a90ca1320e641818d03163bca641cfc9031e3a425a9c0e501be38c2580c215042645a2564cac920ce038470c4ac981ca037c7174ac59b6a366255fc27f0c5a07cc0f493be94b70ea4b454a45875a0ea432a4559874a15624e4c06307260e1c6d749b183d60bba4c5c16d0e950a861a18335139e013c026835a85370a6c150808e8e13181427f840d10b51c0e38587030e1123ee27d88fa92bf1bec35593db2569250e35582c091f749a49358708915717fc55247ad864e2bd23bbcd83030509a69a082688eb7013476f400b8982002a2e6c1892311002e2e6800b009a495c26289e48c23471c8dd851f216d17362e684910c211a1e36087228c23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32160078c8694ef003c53b47bf801e1efa451c00f11452236007888c90f3003c43c49ad801e26b23bac00f0ee930ae00798d8945b003c5164c29801e5d42612c00f30c9306e00797268937003c24d4b9f801e5a4a5cac00f24392d7e00796ac88cb003c2324b11801e584a55bc00f29e1045e007811685ab003c16a4a8d801e571a545c00f2a7d296e00795ce9447003caa64a0d801e551a434c00f10d120e600788388217003c0854a01801e48d24ffc00f245117ce00785f28d17003c34549eb8c2e5ee49008b9e87bb0bf41ee49cb825e27aa1b9c34906e50986190826093931964bed49c5827204dc0118083019d270e00786bb266a020445189bb9a6e12aa4d9c10f27da569409940af8cd202ba49ac1391ded23e64e68ef690ef182c328482d864e2bda2a3c715291a52ac2a3480da5060d6a2f5cf9d0bd51ece30b96ff194917ae35285ea8e8f3fec7fe83cf1c0d1cc69cd98a88d0b37dc7cc83cf1f2919e67c083cf1be909a692b800f01de09a2338c7ed10425d1a2f5c6152f7517a63b882c08bc31c3c6e945d98bca0efc50085808acf003c6bd454d972a2d7c17e8c4c8a932f142078bb28a8f1ab458845458d461b4a2a1c5431bd240040ca8eb88a8737a484344898cea3e1a184c31f1d4d099e34483088173023405c41c184ce07020dfc675037d02c60588ee088a7114c6b041d78b12075a1f6c6311d090be627e9255253219641d9866328d61382135c06d1c6d08861d28e7483cf0c4c6154019871e006208cc6b5105903a61098ce2817b06f450640b980ee23e2057c6b128f101a6339856680c70e2c4e1403f8c1e288a009ca8d151500461078934801f00fc009806306aa150c2a28549001e01dc0288053209e0044c908d2b1496076468f4011801e013c17c8013209e014c028804300ee02bc2a185450a9201a451d8011078620340ea81a10a990046008800f015e01a4039807900c60d542f48119017257c467f40b9801e01d4039807700f235c2008c00f015e004c1f6801108f63c72034c013001e413c027804d19f2062c66040118026413c02989c9009e0be4028804300c600e46798d571b52373409f820b069215b42448730801f018c1aa800f017a27140918684801f01a400780af0442296c342400f9b9e003c2c485e10bb201a467f801080d30604342400f9bb202bc007826b2f81003e110868502ba373c057801300c6150c2a285490a8e01a46958d23323609ac1d685eb14ce0e3c1e680e92c1a080c1128d171a3634540248123005e02440c08c853222003c05c8303157901a6342806306aa15142a4854700d2367c6dd8123005e02440c08c9b0e8e0d240f38dae80d301a4342815d0026018c2a18545323609ac1d685eb14ce58341018225030233fc33c851f1b72354c6c38c932a6a01240a586708cf3004c031854317d626cc60d8ab716aa642418181cd1a9634f2338cd07001d17ae009990a87db653c009904f00a6014402785451b9a355c6d48cdb20a1046600985430a8a271c4de858d137502be05782210a563752057c2210a8a151c0f381191b9e018c1aa83ed0bc217640578d2b1a460f34008c64d002615142a18011184a64d461440af80d204646e78063015e14642f085d90c9a018c1aa8d9f07da004c2a185451bb236fc008801300c6150c2a283cd09b6309461487d1326a1ecca978dae82330884009991b0231136e1e6842c89b301cc03c844484d7004cc7a40fb81f60ea44ff422982c628e208cc0130bc2150c2ec85450ca616f2057c3cd1b7d004e009803f82fa1a12009c06306aa1a141358877044219e43388013007e0ea408c80fb09b6111201fc8770cf219c496c8221002621dc342818102ba0eb41148dcf19fe05dcc9b92b3136a272c27d89ae80270884342815d0cf219c443b84d90eb600fc0bb85eb0bd202bc0098ca89a0f018c1c3838f1b49136e96e86ec807f136426d86790ce200fc00d972090ef018c1aa868504d6415c3428181044221dc52dc3a900c60d542f495f114b601ccc9b426b830209aa43bc5d90bc221dc328806306aa0fb433c85430ce21bb4ca98dcf1a0e1a140c08cff1a8e309243bc06306aa0fb482b8545044217842a185d90ca6577411286851b9e060467f905b10ee34b282dd8eb156d415e26882209a8f018c97e8d469a33127c09b40e980d2348c0748d18a0a7291426e50518ada282a706c0331c19001e120800694772fac51d858d1479413e03c80773179411625197c6a08718ac7fc503f9c864374120912a9d1f1144a1f8c1297e3561c7fc46f787ee1bda4e0c68f13810b2e3208bf0858f3a3c16382caa07b05040a58fa29f6318ac7d8503b8c161834a8393d10ca912762508eb48383177c0e0849ca0671e9c3c682949eb312b42394f1f8e02487a666cf5919993a9e78f818f03123a9a817c2b520a13e4628995530a2902a605485f29d0f182cb804cbf997e3a1c75681911f213a1e0c381851d0d40a60cb8df6a0471b3c8e44d959b2a41ea543ca8720713aee8868ebb1f9d405e4598e8b079a3422808c23729ed3ffe0a98a309ff31954a9886529fe70ad40034f279e4e46027f7c6531db7195431485c29d3b513c1d3847094c7298c76d8e9d20e93fae00580009fb7143cb4285129faf29f474f4475aa2211d42de4a31826604dc01481112b251eee22787bb1462) (ReplayFast.packedGroup 6 0x41b40088fb9032e0a4a031c2e50ee900460b98195227a05f47ab80110292051c8a1912507520262008c17d1eae40640818195227a054c0278011224a057c8a680990752018a04cd0190676065489e80f9009e39a404c4063a2860e647ab808d07460e748999139023a1d443ab87b90f6a21ec2a5980700c611eca73858d06e5018eadc8132802305f47ab90190206065489e82fb03761d643d48011070a0ea41d59143229a4d4cb5a94e7058611eca5e4011832a44f407c8153009e018c6bf808f0022122c1114011841644cc0a9804f032a44f407c808f203206ec3ac87a905f605f47ab810322860e4400882c3297a11eca73935314ce0b5c882420b82a6013c0ca913d01f2023c80c81bb0eb21ea40be8f570416450c16c81370586004600896b5219a08948a642d9a2964064105847b2286054c0278195227a03e404782fb02fa3d5c0818f1f29ce4d4c1128a67219a441400882d7858a0a4e19b912a8417054c0278195227a03e404780631afe082c8a54223aa2e1a7455b420b8922119c55b41bb82fa53ac7ab419582fa3d5c0b9901902060d04892814702fe38cc8a383d129da247204cc1530262008c89581ab0131036611194dd0d360c7204cc195019e3b8a04bc3ab14cd01962278f4880c706bc8368039833e00e46c58d3b01b23ee48a596a9227a018c0528f1d008e2b4c1708d7d1af201948a38d411aea06ec0d2820b1c661d943b483d118ae1ef4a4380b7084a10b42fe8099012e5c0c30c96fc8417084410590cd220a0b6467341bb8072067ca708d3a80cb067c01c8d8b01b201940cf80391b1634ecb548d41228d036601a80331eae05d4719406580723ee48a5819f1a76362c0528f1d05c25aa489e8063008e2b4c6ba89b91999018e1ca8389071e450c89c9133091a503a01cd14b08d6450c7a9846b22863b2c23d849f227200e480c80631eae00d406c838b00960b840328d7481b3037c06c8e3329c23b8a032cecb0932128401c9019184235fc0329125199a085c657914d2bfa296c345812d2c31019676584a10932127c6108d7f2cc24f2c47882d7225644140c7820504163b8c866914d0dbe21e404393a680c7012c17081751c66451c01980df0a3a0194031403988d6450c765849f22720e2c02584a1093211ec61082e11afe061c0c48ee3225659840dd82931eae51a4654846d228e44cc28e80390f56037c78e809d1c650a4e8a1838b009615dc0d182928aef450c1c595f8837744941018ccd042e32bc0dd8e7d04f20ba48a685772b953b861d1888c9d97067c16e8ecb227a3b84b548f389dc311ac8a18ecb227a3c7c16e8c21026605547ab813903de3b8c06c818f22560ba46668ee11ea714748a34f1f87220e2c8999139069653a2770c03505c235d2765cc210266020c765912b0312063c80c93a71dc53b2e2359143072a1484610813302aa0b7409c82e105d24414666804901ce3b2c7ab4c21821e40640c38ee3033e041c7ab80ff004611ac8a180cf01a6020c078913d0a420e54770847b18413b8609b88370a7a1452235c2e108d63b848a5912b2c0e57ec24888a9203200ac01182e9030e44146668ee30092538406796231c6603c489c913d07120bdc1e891469e3b03540674ee188d644aca64848b8922452a235c1892032581c8a542e19afe05340a5813f028a450c8928fb91eae51a416e82e105ae11ac245868a99af1efc305950880c70e2c03187ab19ae3ee2492c12d0d921314254451b8a36470a1a4c3491249270e325853c897b12f42638ea7099a1a742278eb904f6270c4194eb98d3a131c9fe4ea789a260da742c04f1ded209e11888269ceb18cc39047bb82621eea71bced505923a526fbc51f1e0937d69be8ef69bd304a467f49cf89a6133c4e74dd9804604e26eaca8b248d374e26380009b9f031c54e4dcd83c2403a6dfc1cf07ea1b3c8e24dbb8a1e50aa6dcc2fd039d36be8f793d5139d2a4e2cf8a929b534cac6494da58df23eb2122c607164a5b641224567aece159c9e54d9f951604e26c3c4030f9255426bdc0292d9d226634d88990c75358635d8c289abb0da49fe4d578bf65d1a6a9c5a125d65804a80435f889e1a7c59083690c1e4e24ae4812527fa0eb4047848d017e0d7c2f683f3077628b26a5c6151eb9351e34786a32f1902a6a1980a89a7b1aec34e844f0d1534b614f9297065253dc0fb97cc9657163c4aa47dd8fde1cac3ee84e30a4a061494f491f82523fa448f9283103e42b481c81871e210d161a2835a964f1a5ca5a91e8964b181c3834b23aec20b0233bd1e90cee3de2337c66f0d0211ca1f3c3e7326a2cac2ca8b2c87cf2c9c5918b2487cb0f9c1f285f29a571b949fc85429a471a3cad84d1f9f9a0a0a2e6c5cd2081286614f9297065207dc2cc4a139432284a68dc67505e1110e31184429a2f182c2d8864c956b181c3028ab49a2b186430d8ae89a0f1a6c52a936899ff1aa4bf34cf986261bca300c6010c122a9239dc73b0dad33ce227977699c71ac44074719864e1c6213ec21325ee0c2a13bd37d04fa09da66dc58918e90bd617a816514cd003e0078f1e8fc3003c3f042cb801e0b2a054c00f015133060078f968dbf003c36f4ca9801e5892652c00f1ea531de0078c769937003c6ae4aff801e2bfa649c00f2c51157e007855e990f003caa04afd801e2bf213bc00f04ed)) (q (ReplayFast.packedGroup 6 0x1ff440592670e5250d40a1817513ce27c42b7856d1f3505d61fc819109c9050e03a807300ee01e45138a2f144a15bc3479270827b013404c84fb13ae031c3d488c8818b25c400b813d009e3fb402991ab081211fc29187fd0e5211ec03a80c53296426c039807909b210fcab8887a827b11ec00b807300f204f4222843f24f2143c3158b950036007c3d48238827b13ec029804f027a3f7c7f4851d1f46426c00b807300f210fc0a18173255104f627d909b009a026400b807300f204f4222843f0c56050c9d88b95045e25a41b883f907f60f8c5254143944e0dc44eb413d80a6013c8d4851d27a6013404c8053032e0cdc8b940c580a6013c76c40438b42160a00bc0170086031206ec0dd11c1010e0d7836b12d100865a4886e802f0084028909b0086005c9c8988513ce230449c81e1222d005e4f680172136014400e801b009a279c04c813d0322050c49c812913a64e147128dcd1181050e02680992136279c028804f00ee01e441b8e35065623042e289f10b1e074209ec04f1f9e04f41958938827b426c4f38051009e3f3c7d7832d03c22302021c021002e010a06eca6d03c2255a021c053009a0264417836b0fee12f4063833b065a0cac4578552802f426c029804d00ee01e402180dd0d96171400b88d711a2163c04c91af237a0fdc460401780ee426c03c80dd0d961714026898d002e026412f882e81bb010c45b89932136013c03b83211c6a24b200bd09b002e163c4f34017863e0144026801680870c7c84d805300ee01e473a86c10d6e17140218a7314da27dc50b80dd1501010e03b909b00f20c7c73a86b70b8a1b04029804d00a209fc1458043131a0b044c9897101bb163c9b0404393da279c6a589f08043008441d804301ba4be436187dd12720c8446040dd93fa0c9c3ee88c0808700848bd805322e6013404c80dd00a244340278fcf10f220ec31a8043003e01dc0a18f61006a04f40ba86f7040a075486e417580a645cc1c4804d0132037431a81750fa210ac27f918482eb013c7e7875529fd050e010917b00a645cc1c4804d013203740278fcf107618d40ba88e922de11a48c08f2708fe050c7e5417581ba109c3e78c570322595c81581751c8523a61e6918490f320ec4fb47f7809a0264029804f0fed20ee0108053009a013c04c84bd032e1fde9d78fde897b45ec1fb9172867b08c47db402180420cf425e8969105e014c3fb8c430f520b0449681e1116d20be026809900a6014488783f7222112f601084bd067b27f4026809900a2031c1b588e9067a18b468f44bd80ee01e484d833520850dae026805327ea02640278f0503160fdc7ef4021897a013404c831f00a2013c03b807912d24a14437886b102e20ec43c80211206297c41783f71fce444416489570f6a170c1b58a6c905f014c028804f153220bc4ab87b514d9240e394868f1ec50dae2c6882f07ee46f2010c4bd107601d4039802100ee01e4481860d138e0dac6b88cb290f30c7c942886b0e5221b44058623009a0264029855310f22a0498c8a5890f31a8c48b868f10f2219a48bc05300a2297c70493c50b12160c5364903897a23b494b88da907720ec476c04d113f031c04c48798b125b0a41dc60b252e22da2a9d16107ee457225ec31f00a6014402687f7097a2eac8d69117237620ec4f3856d10de21ac6628d490e5216bc4f189f7286a1a542ff854f0aa60f3475389a68aa71c3c06244bd8e1e12f475380c4897b1c3c43c84bd0aa6145a43dc053286a46ac503920d1495154e010807909a23acc6f1853d02de58c41b585e50aa521e638788d90a2920ee95a928513cd1f76028804d2f511eee026804f003a006c4c547b98c1e5dd23dac05300a218a4b6247a9988618ac84d804d00ee0a7c19693be8dbf1b7cc57475da8121c2a3acce4d107607ea2b3c50b2a3a1b0422b870109861a7441c8a5310662a2c2b38d371bc51d468d88eb31bc60b74a078cde8e731864c0c44a5aa36512423884a50d3e09ea299c5330a6e05bc03246918d4656643fc463995d62bb49c18ae68aef0aac5a745718d7e398207ac0f5018113ce3ee886289e31a4c3488b6e894318e42b844998a0e13cc27885e50cf6560a24ac62b1729122e31298c288db188c0638d8688d713fc9c6886110b2218c3e491d50e5650ea212c39f2a3e1baa1c3c37122e50dce9b984fd1f050bae3f6886f113e1382172c4d331110b868498eff03163f5216cc4a71dba113cbff93fc80c70bac03142d782960a4e07289aa844f357c72589168447021c045808d0f75086e19b84f684174224795902a815302a457e80ce8377375424a9454832b130c000417b8d924af40fb91d10c6255cc11b83791436285409794a682bf1a7c01783611d0d052634e84d5128211c46e582272cfd04060879442816319b4768409981323bac1a08ebd01323bac0278e950666063477c409980a2013c74a8e370202052405880991cf502c60a4810100a2013c71b8ed504123a540a082fb00a63c1c476890305de1b2422784ab08d23c04789838702be37ac6e180e101620cf4008415f809e05ec10d4149803e01dc0a4804f056a39ec0be815382ee3bda0a4c1d51d9904060298f07009e3a5423f825d1e2102663ae810080730e540a78738802300e483680111f72026480c81930525026601c906d013259dc77140998072) (q (ReplayFast.packedGroup 6 0x2be41c38afb250a21ac394845906625b1c98c8af088b32be41c38afb15de2ba4942886b0e52462428a85130d76130c99e8af1286a26fc6c88ae70e9e05bcaa94387870e2ba2212cc4315c50e1e1c38aed084a2bbc22c958515d652042c485a512aa0b0222cc42515de2bd46e9845908ff113c2848eb92eee50ac9194459884a2bbca408589070e2bb4575845915ce255441582c088b30e1c5768aeb15ea10945778af90bf252042c4867126e5109628c83870d6e1bfc21293152d920b5634e850f089e130c040933505aa251c4518497095510961c388a115d90e1e22c8af5070e2ba42b38aeb0d6e1bfc1958ae302521a7441c8da903864c5c16084252b3d11661c385670d6e000422c833b131111662b3800108b20e1c2838aef15d61adc37f832b15c604a448f869d107236a45358fa300a65a5428e88d4870f11642838aef15d2159c23f931515ea000457584a1259638bc16096b7070d11fe22c8ae90a0e2bbc98a8af5082a159c00084a10d6e1a748bd89890dd6360407c84d888b351cc2b396c915ea000457586b70d3a20e4228951d1e2a11fc22c8aee88ff2ba4b648af515ce103c37f8519130610f457c8fe5025211fc571875905aa3ed2250c8a50ace0c7c98a8af500022bac452889f15de1adc57484150c324b2c16083710d621a7457c86eb0bf2162425048a5863e4c5457a86b715da22945778dd312964b2c5748aeb058225542c4858b0dd61a6c57848a595da2ba418f931511432bd420a86190d6e065434e86eb15f22b642c485f909f663ca44fc6b72d812246336966e911f3c34a5d881f2776342a445c3252d95221e094959e91071bdc968487d8a1250aa43dc2831ff121e634986a331a120ee5a9906901c2386a417c49f0a2920ae26886b911a6154c553474586c200ba2e5c4fb0d1e172a1b5c4990e8a0dac29b417b829a52a200bc01702f5052600b814886bf005c1af4827802e36ba3fec017139d1fee00b8a9282bf005c0af47f7802e345a07dc01701f51fb600b8f588b57005c2d547dd802e3b5a3e7c0171f191eee00b89588b63005c2d847b5802e36da3d4c0171b691bde00b8e688cbb005c57f429b802e0a6a133c01704cd06ce00b81b28b3f005cb824583802e35da2b7c0170cb906a600b81a88363005c0d84561802e167a2a9c017149101a600b806889c7005c4c844d9802e222a25ec017105512b600b8a36894f005c516448f802e28aa01fc017007d111600b856086cf005c1b3442f802e28521fdc01714210fe600b842e87c7005c5044283802e281212fc0171141097600b89fa840b005c4fa41d1802e4aaa0a1c01713c904fe00b89d881bb005c4e84099802e12b2017c017005d023e00b808e80f3005c4484075a2fe14848bc40539fd23e8c2908fe680a3138c27283b31745013e20a885a809b35348444043ab4e4ce200dc62b0be5005e02780dd002e1f744c64017809e263406e831f00f2006c03a801700a20134219829f0c5a0a0c11796630b12014c437881712d2213443e896105822464021853f1301014e03a80790d5a1c52027c04d013203740288017081201d403c86ad133617e402986170e2221bc41098150b125af400d81af009e1ccc29593d30316332c16040dd92d223b445b40c5827e05347f440739f5e443c23f9112803701cc00d80750e1e144403c825d03a101e600d897080ef17dc8f34073803601d43878142803f1a5c5a6401b9336013c03b804d003600760d78732803701dc062807300ea005c00d92b5292628f406e8948803701cc50f8053009e01dc25384b100ea007400d801f10da495440589b511b2113c49d848f0d461a3c7cd9271147501ce00b807300f2111403a82050ffa1fec93391d5256a097c31488a484bf289c4f384fb23e1081600b8053009e01dc25384b108120134c41852880ef097403b81af00a6013c47e825f040a0dae0b78c1284bf01d43878077035e144a03bc07704be01d4387851304ba115c029804f11fa05dc239425f80ee007400d850502d9081600b807300f2554c21f41d180a6013c0c8c191238504f68fd871081bb01cc03c87b50889031600b807300f2547421f4075818a01d44d14077809a3a1203ac1af01ba01d4039807700f204f46b940dd81ba013c0d7804d191a0ccc1bf40dd83a2310c3d49585002e10cc0d780dd027b141c12e853681bb426c102813d14da27dc50b80dd1c9104f684d825f137a2e8c44189a7027a22ec303882684bf181427e836b07c6097c46089d31f6e1fb49b9425f8a8213f430286fd0c3e3dfc12f97bf127d0f8e37e804d009e279c505894d11a204a431380c719463dfa1b5c36b118208c4443436b809a227c12fc8c52706236a102ca33144e223c4eb89af156a251446486f904625efa0e8c079002e01cc22081d12a3a06bc3dd41d180f201cc0d78075009a013c03b85071ae607441998c8c83a306bc00b852b21360b0403b909b00f217144c9805300a201340278dbe8087014c02880428323635c8d6417582ee4aa20a1c01700e601e4718843e818b03144d1413d974604a449940c5818a013404c801700e601e422289f7018e1ea447040c5809a026400b807300f2031422289dd018e1ea446540c5a136013404c8017081201cc0298051009e01e4062893d0d8223642278445087e6044258813d222a3fb48d585230ffe) (ReplayFast.packedGroup 6 0x13f47f6444d8d2e1a3c5a6442597a24e045ef441785ba515409c8137134a11cc238802b011651321c3c44f097e1b0428484a5070e12a2197d385065d0e1eb969468865f089c5f08c0917a61a9c5e1832f180a0cb496582c10c3e0dc49e08f6e865f089c5f083b3081e20549fb82c0847f310c5c44227878606f45ae823f0a1648245f68bc318122f4c69883b109662d3c196832f033e0e1c16086bf180210f4602800107aa38bc5fb818d0d3e3f8416e8226870f25fc40a8bf7180a182c495432f8d2612cc29488010ffe1f2440585bf25763efc16085890ee22e22113cbed1a622f4c604845108e625047478cdd050e1374c1e8163070e2e24197848f274e089a1c3c12905fa3eea168c5890b4a4cc4160423fa4124e5c2f885dd08a25e8c5ae8633065a510449597852a564abc5f68bc3181219b46028bd3058224148f084b309e24f920dec1bd047e2d745dc423f837a08fc5ae872f179108fe90481bd047e0b445f58b45070e310c5bf438787860bf4196892b2596182c55182c12abe2f92168c47b0a0e2f6c33686bf07064a3c160423f876248240de83c3070e08fc5ae8be8847f11ec1d88633081e08fc28384ad2c3a4e5c94182d10582473c1b888151fba04a45c342d18d7e07cc4b2423f881e0ec45f58b4516fe1a9c40a82fd14d204a416086bf056e1e7c42882d1047e5b521c3c47b2e5a0cbc2838beb14a22fa400088150582248cb7191d10cea4b320dec1bd070e48245e04387870e06f427f86050c6648245a68697271a502c43084b10f821f24c1785bf06aa0b0405882b71802300a1c3c1bd270a48245e841bd837a0e1c3978bb4870f06f4a2f886110421f0427f8605305e0d541c384b1283202c434f938517965cf46008bce870f1a3ca0541bda8be218c395885f10161a3c27f83c30d4e12cc36a82fb0a321494291819f318a294206fcaf9082e2bec56c80df15d60e1c17f8aef09661a9c2268af10bfe06f4a1a8d2310be16544058af51f7e10920dec44d15e20e1c17f8aef08b22bb420b8afb15b2037c57584b30d4e13fc57392a915d260a457a862b18862e545719283037a2a2409481cd1f55113622c8aed05fe2bbc06f83870d96139427f844c89cb0e1c17f8aef082e2bec56c80df15d612cc2f0885f10c6202c3958fbf15c6310c57a8fc715d1116606f8aeb070e0bfc57784b30d4e137c57c85cb0c72162422c938915e1116627d84f330e91136a068ae6882f116457c43ff89f61c0a1b2c3f931265dd41b28359817e023a17fcaf915b20bfc1ac850715f62ba41c38f0f10d61ca42b2435995d22bb406f8aeb0896145c1ac93670fde218c57c86f515110d660d780df15f213f45738a8906b22bd4000853d26fa0ed406f8aeb08960e1c34986a723d2218442f88591a92205c40587e709d2059cbfb8f7905822bc4be29271134a3bda1acc1af0866183431595ad0ffa194a17fcad915f20bfc57680df2c3a06bc9dd81690a6e5c2c39942ff8df20e1c34980df15d6112c17f8ae709fa4dc493687eb15f66214a158ae329660b0217fd88101be2bac22586f9070e2bd417f8afb310a50ac571890705810bfe57a85f92f120e1a06fcaf905fe2bbc06f8af50bf20e1c347835915da13ec386886110b220848ea97b915f62ba427d868f195627047e08e4c86b3113c17f8aef070e037c57a868f06b22b9cbc38afb15d21a8cbdc886f10da2084405973d24e22bc21acc2ff15de0e1c06f8af528be13fc20d886110b2389c8ea82c10d8a2ba47878afb0c5e0ada17fc38705fe037c57a835915da0be457393ab0afa2bc21acc4bf089e0e1c17f86a301be2bd4ac885052c3a4e5c5738ae90bca0ef416c84a52f3a043c0b7815110de14d491689b3056e492217fcafb097e1424227977706da0e1c06f8af50d1e21f4c4282c115c611342f540df81be2bbcac28afb06b22bb40d78ae924de12fcad68ae681bf0d6457680df30ea218c39588590fce217c40588610f9213ec22c8afb070e1a3c1ff82ff15d24d9c33185270da61024206858925362b9a17fc3870d1e116457d835915da13ec06f987510c21f2442f880b10b21f9c1ff88630e5635243608635116a22c447f8c4325f22ba457183350a4a149c17f8011096a105c9db43ff870e0ffc6218ae3089b0bf456c43ff870e4f141608ae9076a4d9c33184e50daa1b4c29085892ef20db40c383fe86b31164bca8afa81bf0e1c578867110be202c431872b0eb22b9c41584b5096e181442c87e710c21f0427d868f116a22c4574982f081a4d9c8fc83550a4e198c22680df1f120d642c48ad90f625f94369482b90ba2ba23acc67110be202c1c3868f089e611c16086a524e119c627d85e1870e1a3c9d98a8888b3116443587290bc111661c38f0f15d10e1e57b845915d20e1c57d853115c651b4435872915f2178656c8565a3d22a2222ccaf715f20e1c57d845915ea1594a11886b0e5259ac56c4565870e2bec2f083130d7a0c7c34e8af90bf2185c5778ae9193e2bb4380883914020ab456c86970aca62ac160456588a22ba434e8af9070e2bbc2b28af103660fec276816b04be14541bc835309860f642b783550b12329c573456595f250b47ad8ae7094312c4a05445988b22bda24bc3130d7a133424b4459899a0e1c57d8459063e178435e8313092f1a7499a8da92b364c9c2b2445995d2)))) (q (q (ReplayFast.packedGroup 6 0x56acc62891e8af73fc467491c28a9f0ee43dd84d7276114ce35b8f8a892f61842a743e98b0e58ec2c04307874602c213ed48309a20fa4183827d16890fa618986bd0c8e1694a41830704fa5b1c06f8119058213445518be517de525498d8842860f18b42bd83292d8e00ec18997af0ac202f432a8cf919c2640451c427d823214cc2d28519099a5b1c01d863506261af416186cb0d3a520ca4484d72a424f5424b93270ff636a425e83e92b0203542ee86450b82354413e96310a2205c213ec01102ee35646f7981b06a20c1c13e8caf1a223dac3d3943d11d64f822e0c5c101f914ce18985330c82037cb63811906261af46068bf7155a0b04355948f10de3524a4a86478b125482320c0df0a325b1c08c83130d7a22ac34b85a50d3a520c26b9521092e4c9c3fd8589063e0fa4306864117f22abc5d984ff150519063128943282d169618985328ae3034428a873287d30464261803b0a2a133435e8313068e15c42d295e307d1169608c84c300762914047851506261af4a90869d2d8e13342d28177277603f4749863f1835169626186bd0076133418983470ae2046428a81708ae3288ca90455f88ba0d4a16ac3b128c6189c3d187c482330b5490480df18860464bca86b7252a141c2af9315063e00ec5bb8ba1174615c42d286470582206440d81e106e24b24396876e8ae32ddc5d1812901be2e84063865526fa36c409b8e9485ab482406f8c4302325e5435b92950a0e157c98a831f10720aa40e1931705820b54199952285ab162451f86472a9e206409492c91792518c5da41198abe190408c8ba5088a2f646218b7d0c6a071490480df0d6e2a9ca918bd70c8e13fc40941198c6a07146218445023215c45c082d50d2a4e045bd45718c6a071408c86412412037c2b898b310c2205ca9186478b121694c6e41198abe310c4f4855f0c822a6c31a81c5088a2ea434a853f18862ddc90480df167a191c37984b109860462323c5890b4a52541608807100a4ae208cc1191745190619993148ae311145a382d50d2e4e045e542d58d6e4a5498a84cd0a120b522afc03b0c5618343298437309216e403c86b70b7647bc3d444db8cea39c20e1c67503850d963078364868b18bc2b84149810e052219cc339068912be1c784da893703c4b1742b98c46126a135c693057102e604280b88443113c49240e781ce09aa071c46704410066071801882331bf408c438387062fc224dc61d1f410c8e37d83228543157c0ee425d8046126a051c4c314ed00ee152829f0c8e0cfc1a1833502f2190415184af0076028c0ab8cc28147183415182a104ba0e94b8b920e8143135426b808e807713340608f250142028c01d82cb1b8e1a7426b8d6c8c8f12bc3ff87eb0c820d0c0c18ce9066a0a9414f93d706b51906257815d09aa0a82257c343054a0a8c3f5833f10020a7c3798647097a19043ff83352cfe1334092816510d24a0c2578542900303744e186f28fff0cfc99a47eb86261af441347b18e722f123cfcb5109c70c9c06f425d84ba138c37942c7858e3aea3bac2c314250c8619080de8d030444a1c4673a2a24604367918a85e719cc34086890cf6113c64282f28eb319b468d474d905a302a397d1672046470222dc131026e116c08889ac8e070cac8e645bf8a1216fa136c26d24ad1b7e35d93328d430eb45334671822e05b231cc8a30cea19b408982df043a23c468c86df005248f22f5d69127a1178608788f080f7090403d45cb98ae20722dfc6c1251116be025858b87160b5a2bec4bf00c9091e31a8246894b113c252457785ce0bb43ba44af8a1e13d42f296e70a2912a634e88a326690df622784a9095e13041be4223aeb2043c111837c8acb16940404551984a488a299c6b90b4a5482292c617189d13c6c819699192d0996430886f13924a62057c26502520dc4057411fa7fa48cc7e440678b16203a023d71b16450036023820f056a322c08f80670eae00343a644e99c0a37ac0c58e1e89cf16540e6855089cb1414aca96eb0a6512b62198ea71db660ea082d33b0462037a081c1050206139a241cd9f08b35154a34951a85a30e64a54423f8c4e60820e2d209180a18ac35b86ff047e2ec4c368ea717da11645f08b9510724aa45cf81c50471092e34e824b108a0ab4157856e847f037c602848305a208fa241cc052d921adc97c86ff0a12142c16a42d19786031c60286b725f20c7c3158bd30d6a04a4168931f17c232b424342d197a604a435a8bc317da518c16887c72a421e7417d8577059d116660296c9180a1adc97c86ff09be146416a441d882a1aac24143838b5e21da144c28905810cbe5e08bdf089a4de2028d20900a1089e2c6858f17e506f6287939080a3089c028832f037a2f845db838707062f5a1c3c68f30b10cbe1978051270606f6028838317822f7c028847b17d622b46dd82c080a34e145e9838700a24e145e840518d1e0cb49c2920517921a8427f945f10c2217c42c88630f92202c3f3872b083a13fc96582c10786116402881bd178d11660c38bb50c3e4cda20ec96f12d6093c2928527096e12d420d841d28b62f3c14f8010870f4e541138bc709fa0f0c41b84171fda0cb40d79185031a42ca1c1c3c3070e20dc20b832f044e116434793f705820f0c1c38837082e4814336938107062df44438bb688b320dc5c38bdf0252) (ReplayFast.packedGroup 6 0x14445680c701a63c221d7c0011d7e0ee452883bd075e12bc06f88db115a48245d7881509660b04b718b77082e04a47f044af9d7e0ee452883bf049e034cb3641d38b6e074cb5744a59162040220fc419177d0f7eab78bf68207302c0818c06862b2dac6338589034e06ac0d78c5b1596181caac88611a922084a4a8c610b6231947268c3c850b04cc09b8315022232440f594da84d747442498e88825f00ac011812f14dd002600487d1095d09466a1822118fe307460b8d35185d08ee5638acf09f62b52110c30920a508760468087027e0eac4bb42118c5a182c142417b978a05ec1088bef0c6a1b2c5ea8c0d097e08745d984fd17c6040c97285052b2a1b2445883bd04424a2425286fd2b4a05bc34f927d249248ac75885d8843b08445f78c0d17aa4eac5fc8b510cee2aba108c6190c6a303434784fb082a13fc5f18bb309162d445fc84e7155d05ee5e28619181a17e431a868f0df25f6c43087c1104205ec5f784150e725cf4c118bf90b124e245d9843d07620f7c6de88e9105105ee606868f2fb6217c40588611042205c5e2861917aa05ec5f184570202564428286c91766179c6ab928d058216243b880ec82f7303434797db10c220845e286190bf22f541da817b2e06355c5d98c0d0d1e5f6c43086f927562fe4c2a927304762aba0bdcc0d0d1e5f6c43087c9178a2f542ca8bf9020623449d5854928ad040e5c58b5102060bf4155821c8207303408184b104a23efa081c11b181a17e435482fd0d2e11c41aa810317660da40bd8bf88207303434b98b5269a046c2388355181a17e43548697134262d4135886110be21644ad82110f82202c3f385951f7e2fe434f8c1317c60ecc27e96870206107ca6c425184a2212a4bdd341274e58c24b8c62b25a925be1d68163011d25ae18e83468e0b1c04451445d8e0211746ef421d981a2abc5938b5081af0a7c92b40b5843a3a7a049c09301ae1c1405a4969903e4eec372435faa3a0d7ca0646f5876a1bd4430885931a636924b0d37d297614f24acd6a92cee14f2279c4fb0d1e1a9c25984f32fb5255e27d97db10c220843e485f9082a491461f86671215253631684bd0536193a2e0c69f0b81146e8e3851b23752526545970a867b1824160833d1159251651a8bb2928718cc1424941a92a2e0249fc511216d042e08596190d15236e4568ba690e70784160482d82ae236a186d033061912860ab8c86803f20b41e1801f0e9e2fac49d85050949007e3a7882d003e1d3c5e0938d10c21f0427f8605305e0d542508470905b24fc3a7844f175e2c84bc3885923aa21846a48bc11816524c95a9285105a2e1c16088730ee124fe3a789411e7a24fc1b48abd23d22d324a0cb4d0d3e22acaac493f8e9e4c645fa493dac6258742ee964692730cac051c6ff06261af4a41952101463d42499cc2b055e0ab40d94641a3d64e2477d8640925b0d6c9dd8e22924b10542e743c584621dfc1e28248923f07346a4877f292a01fc2c4877101bd2476355884126364a6248cc42f1855245e6b0955302d610ba483d3a7160d17068f5974b0b8117a62c4858d0bd124160e687b70f2a3352481c6932b1e525247fc3a7280123f68d785af217123b60ab84910db523a611e8aae91c32624379959d0161236ea2a86bd192520ae652937d1056592a46cc08d010a110246bcab31c724552458d5950a0a045445848d18b12163c46848d3afe256240f98a0e91a317a417f48cb824a0fe236dd4a305ba060a2b1c80b0f2a5b542b1826a835b06b49d386da8af319541d08579043e58fc7fc802d2c89232636d93bb03592316a8f838108721952245c3b9283a191a010c3270042122a460c09704fd22ee09b8139011200ac01481f907d11cb6196833f2c711a260be8472822b1a24156811507f504062829595020256540d785050e5a518245bc2c7170922d65b690b682030404afb853681f30eac07c808e91631b24614417b8b2a05ea457c3e508e122b602880de914b12fc000422792aa16249c4822691430ed41b8898f2b89010e2fc8042913f05dca8d4887a03a3b9c0c3907890fb00a4ae5487782c61ba46a14869864a2dda42ed58126d6193a422c0f92f81210e0638bbe905718b41424259a30a0964789481d84fe20746704827a1b243d436790fe903b025c44e481b800214da40cce632149204e30491dc8c73038414a4309897a1952105c3090415148e0aa863882f755949f340db8bf20ed430c8e4d082a1ce4c2b840307fa148c293821501b60e340bd480f889e26b2125c16b0d6e20e4285862b0c1a092c3f5480190be21b4a13415982b21bca3ffc6351b010a1611b8afd16be0a123fdc2ad2f491eee34f92108e873d547a682571ced0e4e1c98dc28e7f3fb485988d5031a1d0c8c245b998e61cfcc7b8c3280371bfc00d41b180760d1a03ac075210d05660d8815881ef06c407b84d102b314f421d843900f103de2688aa7273e546c2dd80f7024a0a0a07bc0f7273e16e43dd987a81ef1344553951b273e192cc3d80f702b212f23f5c16930e6003a3ddc1a90b765b5a3d3d07f1c8a3f123d1cfc51dda062c83f476f9bc237ec0c58e128e5b5aa439946fd804600a436489ca8c8f4e241b4860f25160fcc1d595248c83153c4bd45c1ac020fa20dfc44f0d3e0da48f581bf1359169678792592e79160662181291fd2)) (q (ReplayFast.packedGroup 6 0x6bc3f8851484a30e941d487f1035606bc1a1816109aa05fc0b98515196615646d082508fe3203437f8337035605f40d7834102c2545c04794730d6e1a74a918d630a1e2c447a881730fe120360b983a5066e05f40d78c8f1d311fc634e883908ba4aa4abe8c9883f307e41008a7d0d7254823ebc51118fd1f4628a8c7e8f3723341e983cd1c011d866b296a902551d462f897e08e4b5ecc2d9887a8e070a7c316832903d624c42cc92930bde02a237ec48102ee36620d4c1a90a6d122635b832b062612241a3435986b200fa1a6c4ed069a02b21ffc7f110ca0ffa376c50928ed01de03b82c08bd700dc70645e7805a17aa2e5d899019d167601281d4827b185caba841b0b1221d409e421d89a22a9c10e85528b2f1ae42d586ec878b072c555424984920f12297d0491f4a062c76143c58b2e082a124cc472d4603bcc9d8e22848b0cd400841cb844e037c6058c09064e2d3437d82310c360a3c2fe91e90d2e5b6c4309417048a1dfc3c288210cc21aac0e582491fa61e5c31e83c50a5d089e11380de8a5f595c2e5859c844f0a3c297822717d617f45a68c092cd621844108739178114be19a80110a5b0a3c06f4479865a0232220d4e1207d013e2fc804e846f0cd4046421f8d3e354a05cd2670e520ffa046c0b9044e4e3c41b92cb0dfe0a7c0469045043e14bc415964b318a166401295d08173089c9c782370a5a133c26982ff0286110405c8b568883089c9c782370a5a133c269814305fe20dc31996e7088202d42cc4441844e4e3c11b852d099e134c0a188370dfe18ccb738943019e02144b54237846e089c41b86fc846f089c73a867b0cda11bc31986ff27be0e8cb2580f1088208dc1f2408d844e20dc31992cb010e023473c8b56843f089c31996e72596194c8218655043e166217fc143068d089e4a582270c565e0437e881f277652ec7114227844e11e42f38bdc844f11e45df822705fd1bbe1a18010844f252c9658479180a189c1608bcf0dde255427e858906c2089ca408c028ddf037c1608843177e29345e74621868e1bcc37783ab25b512261898cf930fa1224adb8759043e3ffa23cc94b000225842f386210d8606bc105835b29460b740448d83132e4a1c23c4621929600044b086208dfb252c310c1af0acd179e28387230e4a19ecc1f45d9a16626148c245bf82520bf47e14567901a082a299c20b297a13da28fd7bd24165fca279c4fd0de90b2e2ef85dd0bb61dc416594f688ff1a5c34a8b46885f1c1c98c8697168d0d860288bb317620c845bb83d5175a09f45d7868f0d460d841608ba10c4610bca1085a10bfe2ea21b0c051176618740288bb317620c845bb83d5175a09f45d7868f0d460d82217c6c70ee25e3cb3395a101bd0f560288bb317622cf434b86170bf20c845bb8707319a50844cf886117461aac18f84e306d720841b543af8d460e6a1bfc03b2c550c865d08bb106422cf21b0c3af28410c8634b805117661abc1d7841880a30dfc5d18321175e1a9c0288ba706c218ac6218b7702520f545d2844b17423e9c21782c10d7e4b2c600831f01be22ec06384870ec20db40b38587035e23e2217c3710c3e02bc9e080df065a3dba1eac36118862ddc0288ba706fe2e8c283942b27220b0406f8ba1015f078431080ae86c301445d38321175e0dfc5d18bad06c22ddcbe2988517420b042838b2b17490d865d6837f174604a41618321175e00040288ba7082e06bc59e853d05fa609c46c831d1f8501465d88321175e0dfc5d18051174a0d842798bac86c30c845d7837f17462ec40288ba509f61a3c6218b77153633243eb93b280a32e841908baf06fe2e8c37f845108fe1b0c6218bad00020f540288ba92c621a7c0b594190d160d84217447f86422ebc1bf8ba309662ddc094847f082e3fa223fc37f17462ddc09483210a3200041439455175a60f47f38fed0a3e3e8ca8b834314890dfe1bf8baf06430c8408c8bac86ff0dfc5d043af8c0e2a6a1bfc37f174a0ebc5d69585174e2ec427d86c11802037c32d8a9a875f0ebc28481af114a14da1d7cbb10d1e0dfc5d28ba726f22e821bfd795175a0144b39432186422e9c1d78ba52412037c5d88b3d0d2e255c5d0432197620ebc5d2832108962e8c298837e875f0ebc5d38dd30a0e4a721d7cba10c6a146420a843d2412037c0638f0d111e4eecbc8437f86fe06542998195075e11fc5d343af8b122cf41d784af90c259aa1bfc1950d3a1adc37f844906fe020453a93fc875f20847268ba086ff065434e86b708922e8c2258ba50dd61adc37f869d14ea5062190c6f90d3a14c45bb83af17664824a40837f01be0c842c48b3d13d20bec18d92c108b60b042df85a317462ea435a8129107e1e6a1d7c53116ee1be41d78ba301022cf44f4869717421abcbce895f10da0b0444a85a317510ebe2988b770d5e1be45d0936510da1f6459e86971f6652cc5d4941105810dae00b82c080a3014428388a506d5014631a83b90bca0ebc06f88ad1742627c02843af8ace0ee41d784af1741159e31a85e517724a4402844af8c6a3afc1dc8a51075e2f0c27f84af176a00048d8875109662f02257cbc309fe179428590610ace0c7c5e08703167e517c7138b7910be094c16043af877e093c06986351d7e0ee45288051018e142c78540519d7e0ee452883bf075e2f245e98ba309fe) (q (ReplayFast.packedGroup 6 0x2a0a01dc6bd0eb20bbc36f8da88033011c01d811d067e0cd41a1828b003203fc6068bef18161a3c5578b2510c21dfc09980d706b6082c0bb810f0bb220bc0e984ff02d613ac5d9856f1642546c3fd810481af2abc606868f164a2184410860717de0a2c06b87b1180d04ce01d8047023a00645a88aaf17de03fc19a8343038a0584099800b0922301c6e48e22826704cc2884161981630340e984ff0e022ecc134835f0c1a2fe433b8c0682673684b03873e81ff0064023803b067e0cd46058b8b16a20bf48a88103053e1dd200cc0470076047419f833506860a2c0d88c0d180e2abc5a885f92cd6218442f8d490efe20843ca80ff13be04cc9b58bf926760734a4a85d523ca1744119824320b2052c00c863c8267303460385f917de0a2c453869b05821b7c30a8cd90ace18f4134860f128903fe01d8047181a2d441a18335067e06c4603966b10c21dfc14580ff188e04cc08240ff823a0cfc19a83430d7a03fc34d86df30fa33640e289491d6d03fe19a833f053a03fc1a181b102c2295c37984db02ae56da0b0c6bd067e4f540a141338d7a229c34d8d631d461b7c518404786860cd419f8047036200ec08e828b044e05846028aa9169604ccb6f80df053a08220b0c617284621bc410816117da2ab42fe863d08120132113c343066a0cfc02381b10076047414584e3064a0a74104861702c22ab45a78e830bfa03fc16092b5123a21bc5fb8821113105860b08514841330145548b4b170a47a407f88592b2e2fea023c33505160824271829f008e300c6028aa90d461a3c110c607083d011e2718617008e30245a68b830bf21a5cb3598cd284221845e886ab06d5011e30b97b910de20842ae8617155a3a0c2fe80470c75082608e833f066a0a2c104822710de21ac4108729044230245f68c05155a1a8caad8617302e17f45668bf72ade0f52113d4232956300a110c44d133e08665928aa884130d0c14f80df0c4a52344378785041208645f58aa310f22d1210cc29f01be523443587291b3a0d0cc7e83610c1a09a48c281c51b2108261458c0917da2ab4118826301860714339864b1c5d04165578b51020a2fe20fccb2531fa3d8c3208aba83d3106c20a8c1082c317e426186df0de61a342c498b524b615ca099c6af15522d2c30391e90d2e2184a10877f0ba2187499d8bfb114e2fca07fc6bd0ee23a245fe932b0b55033626186f280770cd401d80cd007603fc92b8781067e0d0c686811d066a07141058179021e29540bb8c471236546436d8113289e009c71240ff80760cd41a18c47049100ee08e803b066a4b2c19f834305160a7c9c28e75106e0584365856718de0b1c454849d026e4a0c09c808b005203fc930927b277219cc0c4813282c32e1454a8b891a9605845cd403b867e0cd41a1828b007607a414f829d270a20dc9048beb180617e42b38c6f169a59ac43088210e722e4c2b382c72c9a04e20f4c33503d20336b428c43019907ae43980de819b0a941a185671b9203346ec8e2283d307a46018227155507a619a92cb023a0cfc1a181eb1fd607a4686920b116d07a649c88a8838b0d6cb03820a807700ec9048c088077071401d8c08838b0cd4965833f03d207ac7f581c483d70af468386f283d3300c1138ad683cf19341d1982a82c317f43478b251a962184b8c8b8e8267403c8108f2d2056402c10482c531e104761a183350b9a047419a83430266623c3ed4133866a0d0c45a411d8b0a03bc9d3961c81d302f419b817301d24e1434394bb092213da074c173035602f40d7833701d25874b3c8491268213da074c341035e02f419b81ab02c2130404780e9026604747ed82030016079c0e9817302fe05f419386ef1cce45ac7ba90410c72051cb4b878a83cf3bbc5f7870309c5074e5f184fb181904760d58161017a1304047817302fe05f40d7800b068239947b986ef22ce051c01a820301c2074c3c5875529d653fc08e969f20123e140028225092633d439a41d381c2080c14b82950482095487d8219222904ce19b918901d20cdc0d78fda81d306ac0b080bd0982023c101817f02fa130c0d7800b066e0d0c1a086ef01d246248c28e431ec21244246823b01c23f3c8b9903f13aa08941c6918a81d31eb475582c30d9226c413581eb05e2124c2488bfb19323dd48b58cc501d253ec0da40bd835e1fc428a8dd70fe206bc0b0825102e6545c34e817d068206ac2cb83510a2a05fc0478203066e0d0c416827503ce04cc25e80bd229e3d7c8948e41230e27cc8b880e1196902f63658a130c5a3db405e81d2826706bc0d596e50265074e3778f7522d632dc689413382c20d0c0d781ab04a2088404787f1066e0e940e98133126207a413f4133826606bc128951702c206ac34e8341050a1a846c981f8850b074c3f881af04a2545c1d2869d066e0d041428341105a52f434194da850b0bbc1d441d38fe206bc128951702c206ac04783a50d3a0cdc14281d303ce284c8c441d3866e09440d58161011e06bca8b828502661fc40be83a503a60d0c1108341136259dca70962d004e008c0f485990b3e462475587d70b6e55f47a1871f10d216e20f4c6a118fe07a2099c0252c5a04ca0f4ceab231104ce0d5816104a2023c19b834303d206bca8b8341005204cc79987f1074a0ea60b98a131e9d074e34e8e9307c64e5c2ee81d2874b) (ReplayFast.packedGroup 6 0x1aec3a79469095612fc34e93fd02da34dc040417582ea2e1400e8c05292649541b04175970a00fc082949310d61ca42178c0482db13440d7821d0aa60d8c058413397e600fc1b04105980a078445540a1807e2fca00ec0a1003a2fa2050c0a1179e04140948133180612cc0b68175058602849549283003a3fb47f48287017a5b946d38fa282eb00745f48c05020a05d427f832082eb007421e80a1020a0b0c20b989b181e46e20b6c0a118a204cc601801d18b23014347810503ee217c405897d16d100765ee8133020a0b0c00e81f902523aac6018c07292621b43ce8cff16950076050850709320414161816d08b24e449dd801c826705d402a833302ea04141618bdd24121adc0508bcf177e037c34e883927aa02bc0e182c10c5e04cc2c341f981422f3a0bacc07020a524c4358729180a2d2c8f48aa881432f7408284570586028435d869d09861bac0ba84811bc651a44dd4175820a02842618457020305d424040a1af2e301c16181012f2e07e401f8c05014221acc8b8bf283f3300c5f48c05087a07e45d68c89177d07e66028c31280a312a0fac50b0d820df4afb8222820b04145ee8b850d9207e428285312c3a12fc0d792e524fa0f8c2528115254a17c42f296d1073a07d40e3869f17fd07e65f48209180a301c5a5869704320284435872903f1086622b8933098605dc240420986565e12082c10517b907de602931931fa317c01f8c1682db141c1f09582820b2e140828531180605b4050886b0e52301434782191809078601f946681430284601416d82da301a0c8c32923a21dc40b096fb17fa3a241d082dd19f505b62839884827f1c040d7803a820b2fa45e7813f0656015460184b3180a2efc1c38bad007e2fcc4bf8104827f2d2c5e78c07180a1a5c35680dd84422aa201dc3130d7a0ca41a3803b05320a740fb813f01ba18820b0d6e323a207dc491863102c1042e0b882db22d502867878bbe807f00fc08591eb271208941b480a1191e11c426884d31c2e0fe476340a1a71247ac11281d5007e0da40b68647077211c41d68e17014202fc1f78d6f0eed05b6085803f02da1794323416d86d2323c2e0403f821605b4a0691eb271208941b4869f07865d2cb00963b007e07842e2856b041214348d6919f04e2089c3638eb504de0642113c9650c8d082635f862f0b8107869c4836907563ba201fc16d021607840458181007d07868f59389044a0da42e281e1016205741ac41e1a3d64e2411288cb1d8d05b6a16810b2712162460282c116962f3c5548bbf18e22132085c44f0d3e183c8f5938906d2357411283ad1e7a130c2628e17011e1b1405f83f30bda0eec1db84a702150586a078027005a19d4b8085df255d04ce22e837a81f713bc0b6404d809a461407d8d90823b0e248ab90e5056a3d9a03dc33500f504465859242821f0a7c151834300321ff429e84330c96192432182830a6e043c0bb82e50cde0d345cf8a8d0542179c11c410f80320a8c1a187fd0a7a0a0c3218649086604940c1866f1935036621c853c814736442ec40759dca3eec0c5907280e71ab45cc4063873248ea02cc68f096a13ec3868d2310c60e5c9ba405780c651a202ac08d25964c5435b8e7500ae016402a80010fe22c3c629810706262e5c0888be680ab1adc73a807b01b2015c04697ab00aa24b4a5d853302de3aca02cc0a3021e041402c86b71cea4b2c4d48be700e6016403d8011051e2a52039c10f0d6e39d496580a31352041402c8057262a1bfc03a811d06e22e440f0869d00e6262203ac6b72596015c03a411da21e07845c24111af7a514ca90410f80ae1adc04687f1020e1b9c18986ff09421fc473a892c820f00641a34105a5960b0206cc0570d6e39d4965848880e70c4c66089a900e501ee046801880eb547c98e838080b74ed48b940598d6e39d406f40578d6e39d402b8059068224b202cc08d0032015c35b8e75068e52ec0b984f680af51cc37f84a880ab56acc63404b9a9e3e3a003c14b029e42aa002c00726fa52ec00284b1009614ec4bc404b823a09d400389cd05d24df4a5d93bb1032207c002804b0a42041484e4007800e0474b9681f701fd001e08e8279049e015413694e104ea51a4003914f225239047af82092c02436a003c27528d2538400394430262020c9d38182800f09d4a34811d04f2093c02a8005096209b4a7080290046043c067962d010a03c40fe8535103254ac77785212c02001a02ac0050962047413694e104ea015c2f082df02aa23c4ad59469139a00a4011811104f25744067962d2a561b1407892e90a6a206402a8eef0a4242da02ac0291b3644a47209027210e01d412e807b01b2436a002c11d04ea012c0b082c305d20b9c16f805500b60014249839f1246207a002c04b1ed24564025811d000a0164a9e82b50265016e083857728de36b202ac275023a058417682e729c2015402b805b00b2371472e822708ca46646e191be844f047413a816105be458c161800500b23dc4a9e82b52c0243c2104c05500ae016c1208ff282c3047413694e104ea000c02c804b139a093c0b0876d227e3974104992d21e10826b00811c82c344d47288789048204ceb0090e6823b012488b410584ea124c29d88b912f103fe024804b058215d44d0400780aa015c02d8e1b20d24c94003905481af22ac386404789fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac00a836080d735646f88d03197a06943b287690ea61ef4558806b05ae0f24216406f80de109e6fb88d480df35646f88d03197a00548458b1b00de4a9c3ea875715624fd421344db8a16114415192a92c6217741df83bd0d8a13dc23b84710d3a136c1438a7d2692182a362d72103051af695496310bba0ef41a184f683cf05bc1a8850b0546560c05e847108a205cc95496310bba0ef474e81e68ce73a349e8416f82ee05bcb18961d0a161af2134c5dd04d219ca35ec2dd0bba0e7c13b8ef682df0a8cac1816f255258c41a185dd073e06ac31697c109111a8672c943d15290c36109830c8d0729f42e1421f8d7e087a340c6c306a119d604280d084ef1bfc13b862c8ce74d1c290466f831e40a21a5d51b08e23f241a594508cab195478146638d262022321ce6d12ba3cda096c6c9089e022c2628125025a11c4321944e8a033c1427488d507a2140472b465b8cb6224c46f8f988cb73c8c73583f71e41001e0038ac120f1185628a86150cab22fc69746158a2a3c0a1c5c6150b1e010a0a0c68f0d262d3a02bc38b0732456a003c14b0282001c0a38d291f3e015c79f4653858e09da328c3ab1119065635b81951311193e297818f031a3a02326cd671ea9192e63682948aaf155c325818b1dfa0f4c784464b8f363f8a0b6c16d266916362c4858d04a20a745c0437986f2097a324d469198d191e4a08a948c8b114437e464386963f2204cc7ed0132048c3a2846e8c6b3284b0085b6803b5ff400e42438c6a090a0c8c635032104fe31a813e807718d401d40d981b200720f3c1e7003918fe392801c8c775a1400e410f821e007228fc51f00390846108801c843f087c00e41038c6a040a31cd69100390b2e165801c83ef07dc00e462d92e20072315c93d003918a64a6801c8c4320ac00e461f918a0072306c85d003915e62bc801c8c173fbc00e448b8c6a122a2c0c581003903de07b801c892b125400e401b803600720d8c1b10039092e125801c8bdb207400e4309861200720acc159003915962b2801c84fb09f400e4119823200722f3d88b003905d60ba801c895b12b400e45e190f600722efc8830039171e66b801c8b8b3db400e45c19d4e00720afc15f003916f631a98268b774b4400e45b99a5a00722dbd293003916ce3fb801c8b63286400e43e78c6a0f9a2d5d03b003916a63f0801c826704cc00e41c1838200722d3cff900390e0e1c1801c8b433f6c00e459f8c6a5cfa23ac63508e9165e31a8c808b0b18d46b7457f977a00722bbd667003915d62bf801c8ac31f3c00e455f928e00722aec89d00391566903801c86ff0dfc00e424d8c6a09322a9c5b10039153e31a8ebe8a7731dc00e45219a1e0072288c6351d611436af7801c89ef368c00e44f18f6a0072277c7a90039139631a8c1e89c32c0c00e41f983f2007214dc29b0039136e65c801c899b291400e44c18c6a35a225ec63512a512a631a9400894b338400e44a18c6a478224ec63514ad12662b0801c80bf017c00e437786ee0072249c98700391226bf9801c8903226c00e4465af1e007222ec63510451166b31801c888b12f400e443db092007221dcc01003910e6c1d801c886f111400e4433b0da0072218d5ad003910bec06801c883f24ac00e43f3ab0a00721f0d72500390f5631a892687774a5c00e43b7afda00721d9cc4300390ea6bd9801c874b5dc400e4283850600721d0d6c900390e7e97c801c873b483c00e4205840a00721cbd50700390e0631a952886fb18d49e1437ba61600721bad33d00390dce6c7801c86e34c2400e436ba62e00721afc4cd00390d666d9801c86a34a5400e434d8c6a485a190c6350b890bc62d0801c85db16cc00e42e78b52007216fc5a700390b1e322801c857b18fc00e42a58c5a0072151c62b00390a86314801c853f183400e429d8c16007214cc5bb00390a1621b801c84eb10cc00e42718c6a171a137c6350b7909b621d801c84d710c400e426788720072131c65300390976328801c84a3193c00e42498caa007202dc05b17a1039628c853d1da6134c25f801101ca097478d814504a20514124425d85ba05dc39e42519e62528c4278a4e8493039464a42438aaa23fa11dc2a90cea25b4bb68a82827304dc09c80831921089e1958226842f12fc272407d842e01f201fc235007d08ce04697aa844f0234bd642238d3e357206cc4cf01b1088637f89428433187c450420989da02b20a4c08b029107e6b848abe825f1b2409741f7821e4c2208ac11504cd0786173868082eb043cbf74133821e3ec2082c54f2819039e115896e81bb0ef42af40a98766189438b886b24ce13843338663102501ae03580e68143052c278400d8282003203ec39906e9014613480a8807f0094bd0401d81ba301c00e8c050df20144050885903c204cc29f8695007e13ec5f4808d020a0cac2258b8510222d2a01fc1e106c200fc0998051014221846a4801d180a01f41958055177e300c55488dd0cb617a406f407d83c204cc02880a110be1e545c281752412300c554807d1695078602880a110c21f2400e8c05115a0dcc0828be928c62efa050c01d180a4c6438584fd0265014660285ff0c0a0284028417581be00746028bbf0cb62aa2082c6ed179d037600e8c0501ba2fa40828c9f177d0376602817516961a5c2988c030d4603720e1c4bf089e) (ReplayFast.packedGroup 6 0x24750809f2e4214f4c3d8087038a588c0ec82a107da62fc19840d5aff21c04134963127760a944bd80870106021407781af04da61ec2f085b1049e0044a7089590a0a530c06a851912d609e41998177199a0d846ac829518da2ae206cc44d0e0d015e06c810f049209b4244963102d60304bfc80d9021e0924295826d12f61224b18845104ce06bc2828177289e00b472381db1bde015cc6a8de680af0364bfc810f049214aca8d850508e2503c2bb845104ce513c723802d03b606bc008826d12f633ac0f78159001214641a385ad1b56071c16185bb039e0ba40e881cb20fa015c6ba41d1a38a3c4462480c71661072e0e588fc839f0fd4bc181cf03970d5c3f296b4838f105c60580eb87ea5e0c36781ce81b35fe42828519035e043c06c8011038e017c269852b0a4258c4b3a816b0396021406a81d905e2074406980eb049e16c44b589b902ee0cccac08d590d42333432541d1aff206bc02f852b021e1484b1881d103950766042810f0b4e0a949dd81d182f203f20e5c10f2ff2017c29585212c6214142699675002206bc26f80090a3225ec07385530036027c0f781c1039e3c14ac0951f0a0213a481e943d04822f1401983d1052643ac1b78c2c80bf071c0d780d908a25fe4282870100be14f44bd82c7057a072c044812505ca546ca278367281e55ac013802d0b8658c42f98587047209cc2ef8566839706bc29e82bd058e5fe402f897b021e004406c85050e021464141856109b2299c112951f0f7e1b6cbc181cf1dee13a40bb80332a364a1c17a86a1014216bc9b141c7853213447598de300be04940e841c191aa528c70a416fab22085a099c235038e1d44b74410988020eac1904105882a18643e4882107fa5094c1140ad815a04143768bea820b0cbc60440ad95562f445ef8c090bf2072c319847917d613ec196850f178254ac1444099804603d2004c1af0011006e17382df011d002604682a30dfe006c05680990306538408783b3066610e408288a9001222ca082c05f0a7a099c071c5c708e10026151810f08720ecc046871b0a321bfc29588a9026632f46848b1f1ab232fc07182131d16405c1c78008813302341f982dd015a043c19680991bea092204cc08d065a04641d9810f07e60a8c082896126fa273406880d3099a04cc04280270132170a082c3f305ba3bdc056c17700d6383c1f980ad0a7a58f408297791b0614f4133805f07e60234151810f07660cb4128928304020a7419981db02ca08b404740af858202bc57c4105811a006c37f806b015a14f42188e0f041216a419680aa815b01ac046801b0e360a8c37f852b02f202b40848cb30209043616b88d68213383c2338397183504160bc85e706c102b600d852b021e092200dc3f300d61a0429b9455003602b4084988d0e6502b63408537003605741f9945528560e84151874b021e4e4426686750bc1006e00d83f30d0214dca2a874b2722578c0c1401b87e61a0429b9455076e023403586ff1c1e043c9c88179066614e40558d5927762324056801b0b522c1c67796cd0256084c2d58c6b07260b82057cbd3171202bc5e140998d7e0fa2035c06b01321c6ca8e86bf0d6e1b0c33e866d08a20a8c087832d020a5874c2281af01b24e5c29b85d32dd60944131851f09a618fc141980f044a04240e383fa820b0264196810f00d61c6ca8e86bf0d821adc361867d07c64e5c2f884890a42147c0e396431b62652c0584099813201ac36086c30cda1bfc241808d0d6e0a8c082810d02ee546c7eb8106821b58c41348c8c820b114405e846f02e61af204cc06b118e0a7420f806b118e0a7404686b70d8619b4151810f026609446d883ab087e57d4538406b80d61bfc228869f0d16041421b82a32b060d4404c810d073d026634f8451091e0abc156816b09da097c04c8583265a27ba086c6ff06a21144035869f0d160a7415187eb2c6209a40828f1500ea560c087813304a2211477b41058dfe1144035869f0d16142c08681152dd6087c0fa4075af0e0412035c2a300d6125411783512b0605bc0f384db09da0a7cbe1824b02d6142c22886ff021e0e7c1d9843b085e10f40e0831f25061fac11c85890d1600b434683e90d0658342388355039e0b0403a854d03b22f0417e8b3e83b3349c5c0407580ea2e0454a9755100e20144268b7a80eb037c05780c717a21e0c5e5406fa0be384475690470482024a035c6ff054605bc0f3958306a2136c087850b00d6503c228839f0766046421d83332506038c9dd8075010e021449781dd005a572c2e1806f03b20d4c5c38bd102523e8cca4877a86a70ecc6dc8b81152a073441341d982320ecc5a681d90966160459941d997462d645b28a4715b501be5f58b4500de36e42c68b9a80df01bc6ca407586a2142c035940f0546560c0b781e709b610ec9dd839f07664a0c68186ff01c60ccc0b28d59023213b408781790ec2114433982491ad656040e88beb1bde080c0ec806f1a3a01d45dc803d034a35d43b2838908162c720eccb3916c62d6c094865a80df0bf45bf406b821e0d44151958302de11c4285845108ee1a74143983d03ce136c9d38a7d2c0e13b4035802d265a0d4c0ec84dd02c60a8cac183b30af205e40e7806f084e1a82037cbeb19662e3417e8b5480d70a8cac18287307a29f4b11809f03ba0e7c19981cf00de)) (q (ReplayFast.packedGroup 6 0x3f4411383e714ba010a08ac173066e4e44c428687297614ca07dcbc30c321054387823702822ab45a784e7037e2fda072c361044e1a3cc6788630e5621643f388610f0a13f420d889726f2149c0c48187115a4dfc54e40d581aa02f407280fb28aa530c16d85cc81f70454072816301aa02f407d8732822b03940b180d5001a02f400084d10d3a0c4c26a86e10dd20c64a2a873304521d6c3eb40e581aa02f4072873301ca02f406a800d000204540b8916b02ee360c08b808909a607540da8190822f02f406a80e5022a03ee0b888b5066a03ecb54853881f7003400080fa822b039405e80d5001a0004268869d09aa041c00c800702e245ac122893f1bae05dc0bc988d022e084c5a98d251eea1b746138757006a472c48691ac81cb035407294c328aa055c05e85cd0652578c36d40e5ae16115401494c328aa055c05e80d5001a00041a788870a8632a419a869f0d3a076c12280e501f7350cca587d681cb0b7428c90b7036a04847ba40d5801a000428b400d81aa039438080bd000211446d0816901f621dc50681070032003408a81330661045606a84510002039407d8701022a2832006c00101ca368407d8877017a041c0b5800d0652034a006c0d508a200040728da101f621dc3808a0d1df6145405e817902ee00642588f750af6399caec883b21fa00348b540fb800203946d0816b02d211440e0854f0a2a03ea0e0c0d503821f74072800103cd04ce17196190562145409941c18002039406a869d017a07040e2cd930662041a0e0c0010e02035434e882d09aa135c05e86e106260cc450981c10eb60d6a0e0c319017a0d6c114884681ab039405e8001050e3684a618571000203946d0816b02d229f4143801902ee03541d6838104e2160c06783ec81ab02f400080e51b4205a40b580d5020e0064a618451050e1f4425e942f09160d3424d856f07ea0fb458b40d5a9860a1c05e887702c6652c06780d483232d34083831f169e351c5a840e5817a5fe429584d103820b7c0b184cf038a050c0c880e4838b2d3417d852b017a0004258879f038a03942c4832f0db10b7e0e084d12ff214ac28c80bd000212c416f879f038a2d341a3833105860c142c4832f05ca351c5a742e585ca2dd2197cb4d1096212439491d519fa151c5ba430580223b4c1828b1483831344bfc80bd00020cbc0e082df038a03b400841c5866a495c0e241c189a25fe429580bd099e0ccc19f81c1038a03949dd819186fa0644b20432f8c2e134425884070e2221b4435880b0e520cbc17d966b18121a4c36a432f89a20b7cb35802085ff56f4c618b9885eb3034010cbd3155a2f0c01080de85bf5fe4295800109620b7ca2a82f505fe0cbc19c8c7b0b7e315219cc9eb10da202c7df8c08865f0bfcbfc82df17110bfe2fc80d910b2475417f861704950bfe2fc80d910be202cbfc852b05be0bd400084b118163efc5c542f5817a00042588b4d169e134c267844d0bf2036417f814310be0c7c072880b133e1624172cb670d4e3e6a16fc0bd06520d1c0e093a90389064e172874705be064c34242e59c560b9417a81890cf10bd63d383cf1bf50b960c6818515090b860138e0f01823d0216fd07f1c260f3c840410b8216173206ac3f51e0a0ce406a42af9c16061470042ad938a4a0c2a1429991a22fb2144c69b07b1070610581c11c4509a692e8bd280cf2f0c5e98bed05821054358806707be338a12ed5bb2b021bc212bd2a908a605ac48c40ef8a7e1be440882ab100e1e4407785d484a31be422586b527b24dca125c5f92f6e59a45e841058c620412121c187203508de606822784860d84456824b0002093c4b08361042e30ec046831f0a322f4c4cc899517862f8420780c728ae1f1c3e2879d0fb2499c5a795c5044e2e2420b86b5025251641558237035e38b42438e7f0b160b3a125c6ed04870d84456836117da2f0ca3187c3106256a4556422fa8ca2ab210fc5890c7105861948160842f141cbfc41158a2a04520f3c1e718fd072eb2881cb22f508260cf81cb0a5107d61318249053a56020f4c29f07e1079e040851483a33b2412b90bc839f040428740f9880203e20e5c1e909c9071e087825c82930a7c1dd410182925e1c228810083830b7479c4101829204040cec17323e50406204814923e605e41f7940f0f720ee41f8951902ee01ac0008d6b02022fac121951b2ef200643c092051a8a3b4c22f93bb19ed04060a4806b000204020ccc1771d650526038806a80d34cd40a4869d017a01a4239415f921223dc49082f91251049e087834681df0bec47040d58c6e0042062c50900020022049cdff03163792043c20d0125017e0d780d52ff2021c02f852b11da03bc77b405f80be114406a97f90a0a14f47a482dd02a5017ebfc802b005a06cc077852b02ce0ef401380d5010e1b8c02b850509be1464087805f0022056420380c505ba105cb3a8e4718261a34bd7812700220c7c38a886b10e21ca43af82db033a066417485ad199e06943b287691ec61fcc3c685030bea0a52062c6e303de13a4bc183f500660e6410a815f2652024c0628ebc82bf09040af81db14f103be04380d52ff2141429e84d3298607042748f0507a20d82043c087005600b40bc81b2810f114406a97f90a0a021cb188ef70bca0efc16e86c50a4218ac7a4408784be05acbfc80d50a0a) (q (ReplayFast.packedGroup 6 0x217c430802b01be291c18f83b306c22a745bc833d04a62cfa024c0010052010c13b829f06c20a7401581191812037c5e08aab17ea14fc16a40438056000408c806b00862d346048bdf1782037c55584fb0de9010e0148333005600041d9806b0086037c0298b4f00922f0a029c4fb00a62eda021c029066600ac00083b300d6010c5db80df00a72df4a018b42808700a4199802b00020ecc0218b4f1786037c024d4031711010e0148043063e00ac00083b3021e1a3c00883ff01be33ac3cc87a130722a745bc8b3f0c0e0a3417e82ab19fe1aa415d805913a9010e19b8028806713fca50945e80530004004806b005100ae000800900d64e140de40298b421562009c4ff0eb9000e00082a3021e10f2000c07b022a0004001808d06560cb49dd80d312c2008c062924702e1000e03d80011fd6000c0098029006654ac01586c119e6510439380d12466175c22e93ac80573fac00980330006045437f807b00021a7c01586e500865cb44b4402b814a05dc0154043800600cc08a82ac80531adc02a869b13f1004e0098feb00522fac02480b106aa010a024c00300661c8a001c0131fd601ec00086ff00522fac00180a502ee11c41aa802b0d3e010e0218cfd17d9010e4308d492ac22f92015d51b182619c2014c13300a9000e01480131fd601ec08a8beb0066000c0218049051e2d145f688db0cee2f94015985e80934054893818920c9010e0098aa28067004c19682450a5a2a8a001c029000600cc08a8106806701ec08a86ff0666388c96588a30d3e09bc42381891da5000e021862f0d7e3d2c009802900f6000408a800306560cb4122903512ea401481089cd072a05341498049201d000e009804300a615ac5f5802900f6000408a94e11aca01d47fe8ff71fea381c08083950426053c36680330a1e045c23d87df0f56315c0018a43143a276c05b84fd0e6101d603d81151aca05340d287630ece1dcc97381172036382c8099025042600cc3d7902d049a403416282550851014e014807b149d010e014807b149e00a47f5807b0002045422e826f26821a7cb18802b01a2033c2878633065a029c110880f04460a042aa836103c2064a015c07b29c20002014c0131fd601ec00081150dfe165c9a3802926fa5aa4328964b2ca2093c19692092ef20094048809d014e088477084010786183c5f5872d0d660754b188dab1b0a143c23d802b00a6010c801901f0b5e40c2029d145226241ac1a491368087010c7298e3b0b5e3872021c0e1012a02dc120874121ae1ebc874402ba1e6450472f9927206d00a603d800100521b04a20937c805301ec00080f100564e9c014402bae5a4df2014c029022a1b9403d89c5000100a603d800101e20454195832d27ae04e40b840139fd601ec000811529c2004c02a920906660cac9dd937d01a2034c37989cd150e020c01280231bda00a2009c07b00020454009802b00861ffcb5480f10b96388a021cfeb032100ae03d8001022a0cac19693bb138a4df40b881cf1a15004e03d800129c23fac08a801306660cac19693bb139a4df406880d3150e021404180230b3a00a609886a1030a014a009cfeb00f600040619785015a004c2fc80d9089a21843e48821005218649bc8415266e3934b9e840507160d842c4836d04465de462e4029802602b45db80e5153a2cfc11186771775004e07d80ac8003045437f8001011a0154965810706b6082c3ed852311460554c6a81770a16044c13f8fd10bb2004c34f8475162e3c648c5818f217100060148001065a00442968333065a03341e286ed1fd64fcc6e780de800300a4196832b0666045400086f300220f14015858f0582010c67e8af9051e2ab2021c32d06560c7c42f80df051e2a541298a9080570fd49418e3e80530cb419581150b1204cc1e28075042e1bb4000881b005200ac29e871d0e364fc420483e914c2010c057407582660cb41958feb032a1b04227807528d202ac38e849f02121a7c2cf826f10fa04c2084c32d0656116c1a28108815750ac6fe869f04dd01d60998075032a113c36089751fd60cb41958333022a1bfc77b89510e6612ac0bb8d8301561c741268471069637b41f28120832b3fac08a81951dee1ccc0bb850f08e2304ca0783a70d3e12a20cac32b026e3c544d2859f0f760422090cccd03de3bdc53197831e0a05e41ca965f0d4104260458089064100ae0158e0f126900a60148d83126901d67f58133022a048403a81091b763fac0c882232ca1064608a8d6a821304246b54075af2e04040998121065a0f142c4870f032229840218075046d0646080813302420cb419581150c5e1afc45d8ef71e0a05dc3ff93872ca1048608a826f0a2218bc35f819102024a440908f05075633920c8c26f285618bc2cf8feb065a0cac08a86ff0a1e113c0c88ef7093e35ec098419182ee383c0558e9d115e35aa099c33303290486196832b026e127431788ba822f04041ca850f08f612e208ac337022a06ac0d78173022e52ec9a09385240a5afc287411780aa05f40b9817f0686004407492cb022a06ac0d381af0436044c08b86c3106e1e0453083c50bca0f5427a8361044e594411991d71966166ca24869f06aa0a9c69391df18d1045e02a8173043605fc9658115068606ac0d381af0a66116ca2186c10a164e140148721015a298410083d50d3e) (ReplayFast.packedGroup 6 0x1aec28a942f1685010e30b86310d72010c437886d10d621c43e488210f3a1ca43958b25167e1a3432c865f082a39342c487712e2250540ef836d080a2ccc1928a0305a60bec0c598710de1010e30b85f929265edca119299063e1964592886110422ccc00b8b40807f00a434b80430c0e00fcb7091e910c2217c42c88630f92475439592b50582013c27f84fb06c201d402c839b133e5edc332831f00a62df432084510d3a24145c040538c2e47a443088210c0e014a03ad1e910b2475495a82c110c220846a48607010a0ca403f8617002e092a027d1e910b2475495a82c110c220846a486970c0e5b84027807500fe02165bc8f0f170d01fe3b883a50b12525445e80779e1e2eea03ad2b505821ecc440861704960c7c00b8b86809f47a442c91d5256a0b04431872b10c220843e486970c0e5b8402c85690f66185c18f804f00a7014c00b967b1795013e5bc8b7b009e1054726818f080a16241b6958880b34ad4160807503ee0a7c1b0403f80022f14000803f06c2010c8f4885f101621846a486070d2e00a402c81d32fc61144718864102d605a45fc94950b12234c160807f2f36241434e8c0a80b300fc1b080290086181c02c804f10b610240a440598002267401f83610052010c8f488611042181c02c88630e56217c4058d490d2e06840d180850eba61fc2048413054a01dc14f81c7181616247df857f292a2e2c3528bf9074a0b02042c001007e0d8402191e910c2352404291e517f200041b486410a26466a042c001096247a442c87e710be202c3ca88611a92181c34b8355010a11c408d82bf039207347de4085800219a49b38be31c6200044ef8329055225cc48082c100fe19045fc407f8002277c159884104fa302a01fc0010052010c8f488611042181c02c88590fce217c40587c11a921a5c27f840d23f2502c384982f096206841aa839100fe302c1c38bd502f600fc04286690cca277c9c986d317c617a40018bf8807f000415282fd0d9e2e2ca4a832917f200fc14e8f7a810b00044b693fd0d3e2fe203fc0b3076247a443087c10c0e290441087c910b21be403b81fb0c3231d4946836d0b1208f47d4974d058101de00089a1049e09f42e289df17f2004479d896c80eb13fc34b96e1256a50ec160837b16f1010e03a80770652010a03dc4c304ad01de000807500522a7455788fb0c46010c550807710c2216441091d51e1e4d9495a8aab153e0b0413e85f9002d01de34b86411ec501d60008029153a1a5c1b0846b155d01661458739021d0146b28810f054a09fc2cc80f100a1010e0008aaf000200a40218a95153a51b4437882111f62a84bf1816b02d2016420a8e4d0b12190471888d300ee2a9202cc0012fc605a40b5853b04be0f8c28a856f06ba123474d857480ab00045614043808601260008aae8087037c0218a95000200a434b949310d61ca49c6836110e21d7c436880b064a2a8454e83312fc6031c0b393bb1dea066c77985150a3a3efc77884c31555010e0148a95292602e4435402980022fbc024802917da1a54021807500aa14fc365827d06be2d145bf8a6900b20d8421a825117921aec49d8d3d04762a8a02cc00100b2010e000804280eb01545eb406b80021912006c00100190156000806b00a901c6000851480b301645bf8b4500522fbc14f81f717722a8c160946d10aa21bc06f8d4930ee0d62035c00100b22dfc5a282ab17de00a434e845115461a64be5404380b22dfc5f7802917da1a540214059968a00045f68bef00d6037c312805917d6138c43c8aa280d701640148bed0d2a152c5f585e91ec662ec551405997da00a413e8aa300a747a44308d49123e2104160402997da00a402c827d0bf2014c5a286970e0e21648ea8be5154601acb3d82c10d565e7a035c27d0bf21a5c383886110421dfc30b80df0f2e0a3c03f85890c7a0724bb2807080b3000402acbef00932fb4551860717d61a3c383885923aa1a8cbcf402997ca2fb40148b4500920a7434f8beb0d1e2dfc2b1885f164a2a8a024c04900a700045f740498bf25e245f5402997da00a45f2400d88a20032014c00117de00045bf8029168a1a5c021ceef2d95003600686fc8053000414e837f0b8a17940048b7f17de043c1b880290d2e2f24000810f06e2010c5828c410646112c61b8515272d010e74880de8053245456e40098d76130c1ba40038d3e1c0414e810f0652084400185f1046a58c4c52825e8007000415284510e0217cc2db83bd03e2129c12f8da0800300040048029000604645f5400380520004004806b17ae000408780290012000c29f854117ca0ea41604003809200a4000800900062d1415582fd0896010c347806b267e1a9c23d866b0f425274287831f0ab1012600083b3005200245bf40038002000c01480091689000e0018029000200245e440038d82010c0148001001201ac21d8bb917ae037c00184350dea2a8a001c0010d8210ec06f8009005201ac5eb83b316fe2ee431d831f0d260a7c001862d0b121024142826b07ba515c16087c706ee15843db8be5098a04942ff849680870004004802917d900ae27f84f917c100a6024802b01be0004014804304ee0a7c1b0829d018601ac99f8aad17ee08c411f8bc2809300ac06f8049000200a40218277053e0d840358a47176e01240008029008609dc14f836128be)))) (q (q (ReplayFast.packedGroup 6 0x5bc06a8bd317861ab40108e8317120bfc09482ab10de21b46a488170f3a0b4ca4e81df05f61bcc556858903362134a4a82c118fa2fda010c005035e00ec010400b80e6002c5e1402f800a0c4c67c80cd01a9002e0828029082a0ed423680df0016137c0598005106600bc1b6836103f613e43e482ea805f001435d869d0986113c16c883308a61d3c237822328d2049409183632466097419496f502864044017400b820a00a430b8073076a1054236810709f20d8406f80670015041e9f58bd2820b137c075c1af01d6040e00286bb0a62070c553407389be00142fc82f906c201cc64f802902da03e60d780eb81aa02dc29b407380e65234435872901c359ac59f407381be0014070807301aa4a7402140e189be02dc039c2f906c2037c00286bb000a010c0d7821c80cf00a40028bc3155a0ed42fe80670d72041201cc6af00e5002e30b886f04d213ec1324005800a00e407583af001500e607580e1000a185c00585f9316a218442c882123aa4a04bdb8039170e2f4418f801710a503ae226800a81c3002c22680df000a002c19388890073508c002c103018a002c3478005316a2184410803906c2012406f95a9019d00e601c85890b2a4e2404640398016001401c8d151a7d00e607680058016031400283610d1e62d4430882100720b043b885891aae033a01cc13307150016062800b089a62d44308d49000a025c0248f790119001600293ab000a0ca4307816101d600e407040eb81aa06bc187831106ca0fe405b853481c322441779601094100e619480390ff63df201cc2dd01aa546a005c0a71812002c556401f818e2f0a005c0050a3217f40058e83064e0a64bdc886f10da20842b9981510160a44002851900160c9c741829902821a8c3688b4f0a8a0c0c1808999132a0c9470c839500721de4bdc886f10da352440b8f7917ee1eac00f80e102c20b02070c6170df65d6c23e81b903c500ae5a796d51711002e002800b0ff221b4405879d10de20842fe86a30c2e06bc28c802b169e1a4c4ca899917a6037c6f48b8905320ca456698150a8a1a44bb7821305220e5418182d70e6a42143fa850309be02da015c7f9169e007e00284bf089e05bc43788210f921f046a485fd1ef22fdc9d5869f06c2512c23783551786103cb4081fb1aae00ac1b6858f0c920b02005c7f910de1e14a328bc2800b04bc0c4801f016600141a085850746467c1a180110ffe03e48e5821503560d348d684c123860f0c8b5814f02fe399c07088f4800b007c0598dd7031204bc1e18029216e0684075810722d60914109800b2082061c78b94e1111a0014733838505ed002e3ff80292d5205e43998d5b00161b6a075c01f0166062420087ff05f60c7408596a91aaa1cca00fc12f031205ec0b481b32a3a01c400596a908021ffc014848b03ba00640bb940708e209c41ae825f03820d1c07583c5169a007c1f68af31eed03ae9dc80eb0e5e147424f8cd3238a48fa0e0c12f02f6062438081b32a3a01c40058409091610040ee817708e20d7412f835500320044b5487ff00520ccc18e85d91b220d6cb7a814d0a463454271867f062e01fa0d9c1bf025d06260978189036606fe0b9817a8367062401480b301d2146a0c4c029038a1842097c02906c2594420d81c10b3608dc8dd8071038a06fc8b08189063e3a0c70c86c90ff604bc0b981b283130d0c008821308f600a40c48361083617eca1185cf10de21c43e4872b0412053c1cc86cf14f629fc6268411295106feb28802906c2106c2cd8237237607146e0833b22f606fc5e18c091fce1694451869f17ed07160388029001635aa0e0c0b3237500ae5f0802b17863024014945711a106fe0c48197178630241d8840f08061f2c78741bd897e0d2a0dac79b0316155c1e688ce800300040e2419b80020bd20cac0011c61057e000815e8327000430a41038002040a0c8c0012921063e000831483130004292417b80025f8a0b8c00114250536000874c827300045b9413380021522098c0011f2103b600080ec824300041e041198002277a08bc001167504560008ae48227000419841098002239a080c00111c503fe0008bd481f7000458940e580022d9a06cc0011619033e0008bc4818b000460540b78002145a059c0010a2502c60008ae0815f00045c540ad80022f8a055c0011631029e0008c0c813b00045b0409780022d4204ac001151d02460008aca811b00045fc40858002311203fc001165101660008b7080a70a7c152829b0c520a14131404f854a043c021803f00522d3402783292f5e014c1b08149087a0a1413585ed012e22342f785b680a7322459f404f807e010c5a686a3089a043c014804f053a0ea41ac88530b1221b4435880b0e521b4495d945f09620d841118b40809f00fc0218b4d0d46113445596e108322cd2021c029007e010c13e8a91009e0d84c7e885923aa524c599404f8002043c008835f0b8a0a94365824f053e052421e860d050a09ac4468499088a01e4675813b061a45ac86c851304825f8c0bc8e3c808700fc54880290c2e17e401f804305824ad4355886f10da30541cd88570f9220843ce84ff0d1a197c59f83611c9a1ce42c4829111de013c6c98b32809f000416085930b2200a420a86ab01fe185c3658325009e47b474b8a03059e15b4c43404f8b1212c400086eb0cf6) (q (ReplayFast.packedGroup 6 0x2c05981a709ae356a00bc02b000a00a4053801f0fd24b240018b4f18122ab400b886d0f3a00bc19b8333007610cc02680b3178612c4308866308121624a2b835901bd00ee05384f9015200ec06f907d06520bf45c4404d800600a4021c0b31ab500ee05387e90fde13e444b80a9030a037c67f8329171100be00180b32311007e002810f014e0c7c2718e83155a2d3c604801f05824ad44378d49005e5e6c1a382f317ee03a434f8688805f0014053861d0d26043c17d830f0c6a557c433821f17ed007e002801e8057000c5f0401f859616e200cc00504fa1aec34e8565266a130c2658705023d000e0018b4e8013029c90087131739000e002800304fa2ab45c480a7001221b4a368bc280130014053827d021e1c0400c83730b8a124c0048ee10226037c5e180711005006600287d90f3a1edc15580a704fa3a0c5fb94950b12007c17d80cd17a64ac40ef801906d60b0200cc58905f61bcc25880a70d5e0b242b684850031007e155949d003302045e94003800600140878005014e3a0c00b886d0f3a202c6048b890d4600ac17e82ab1bd20b342c48bd303be092422c848907c258c40f596a90039000e002810f155a000c00c8329002e21bc6a487c91812037c00f82c12f362fdc0148bc328c619041b0401f800a08c405386fb05420ea45fb853f0c0652542c48465087a077c1b0947b1785006600c8003005200bc8c4917b003e01c469893bb2aa500be9be801f9df2007c06f4019800a043cbd780030e020a9400c802f00a2580422084a3193640fa017c005054a07d42ae9503207d000e00280a7181200a4087831f2f5e138c5e186231e1e21bc3e4801906c24cdcad180c306da000a00cc005054a043c0bd8149087a5aa414288c0800715748e88931094a000c5e64017814e52ac479400d8c46187461c400b800a0a9414f805304d60e72002c0050016029a002c00b002e006401780050052003401d8957010900ee005800d002e006401780050052255c01d96db00a900ee00b800b003200bc0028029001a255c04e402f8d2a1a5c02c40058016012404b800b00320234006828f0462002c0028531023217e40e6877d2626162417d939e801b002c00b8019001a17e4002809501622b7c03f802f005214c408184d1022a03ec22580ee805f002c006801915be04240808005002e1b2c27d80d710c2216443187c910421f9c39580db01b1006600c800b002e0034002809701be14c434b802912ae033a00cc00b001a0124057809701be1a5c00c82c1095e1e1413040198462186c00b85f9000a50b41b084fd319e218442c87930fce199c9b84017800a005c26180d4802f0014a41800d000a005c00c81af02de14f49be8113005e56ac0cc8c8c805f00347b28004803300340058019068603b40084019805200340b88d6b02264df40514017801a002c0558091051e03ac00c8010801b005c081800b0019008604b894f0159005e00b802101aa00ec0028017035e008406a853d027e16f409b80051bc6019c759402181f2005e00b8005035605f41a08068802f035401480711ab5003601f809680170084a11886b0e52002c00b800d2cd62d0a010c04d09c5005e0108017005e14640ca402f86c200340108519000a00bc02184e2805f008400684ff0f65005e00b82c3005d005e00b831f000a1aec010800b284621bc6a4882100e61a7426186eb0b1255d41b0822300f6191c59b407ba9060012039c017063e0084a11886b0e5221bc410800d000a00bc039869b00f60d8427f938d0cb204f203dc0050d365d2c48b4073800a0c4c039807b06c101ce00b831f0042508c435872910de20843e0800d066a11ec30b80050d9613fc20d83db2aea26fc22394c114ca075c48881a103460b42017c0170042003428c80050086044a00bc47b002e0134017802106c2106c00684ff0bf2185c00286cb09c653041328a650b9e508c0d081a30f8220841cc84bb10d60f6cc0b87e30e520854953844702bd00be02680050986088c00684e308fe267a00bc00d004200bc00b404d801a0084017c5190086001200bc0170042138ca11886b0e52003422b802f082a0382017c19f0042138c0068617298213fc0ce8360802f008400680050986138c6c887b2801b0084006942310de208400b858917860134c114017802e035401786f30009005e006942310de1e1400b80df045e2f0a00bc017009b17f45564017800a005c010800d005e2f0c492858909860a2200bc021001a508c437882117ee17dc00b8e0330462f0a00bc00b17c2001435d8021001a508c43786311786249415b858906c25fc4bb4955303e60de2006c02f0042001418f8e191d0600345e980170f6e130c556804d178617f4160841d0b120a2470140178c2e001441a886d256a0b043b885a30842005a026ce83169e386401780051eb61dc45fb987715590036010847b000a002c5f08519001900be00283131d060ccc01780050042013414583130a32072c0bd8073108e59047934073800a0c4c9e696a906820d6a026c0210dde004419a804c805f002c5f04021805206bc002802101aa14f401787010d3a378c2988eb3090600ec033c24701e2054a01dc005035e087444f92a8805f03e4010c021000a06bc0058617098e05bc29e8b4308121a5c4458b7d19b600ba010c0050016185c5a78be10e02) (ReplayFast.packedGroup 6 0x11a46818d59006a33c40d2806d0ed21ef421583f7223a3064862403780020014005810f09c20d840d78cbd0a7214f4290803f007611a46ac8035034a01b410682130ed23b0486887bd197500d60008005001606bc6ac81a50ed21ef40208035006e01847a38cbb1cdd01060058001035e35640d2876907a223ac0498179152d00fe00081af09a614f201ec005000206bc00f853d00660d840878b1b007e00f40188e4f193a0f34020804509a6010a022d06f2095010e0008005035e007c08785210a7a14e401d8d8900662c6c01f803d0062393c64e8361079a01041e88d9702f232f42708737071230d483840418016001479a84e10c8500f601e8360807f000400281af021e14e429e852100660d8409d803b1ab200f60c08469002900ee2489675016d00ce0008005001606bc08783c304ea052421c82a12a325c5c05f95e302f20604b4e9233197a00cc01d8031007a393c58d8ead193a3fdc8388423013625743e6813b0e923b7c02080c8807700ec0a28e73030e3ca201dc001001600140d7810f197a06943b487bd007e00ec8ae403f84863b92019c001000a06bc0878275029210e4a8c95e305425c5c919969d030205e41e18033007e052c690800b000200140d7810f197a06943b487bd1962108a01fc001001600141e182750292043c21c95192bc606bc0bc81812e2e5a741509233006600640188e4f16363274991864306062f02019c001000a002c0d7810f006a051c15a80330062393c58d8ea912ba4132019c00b0002001415a8147035e043c65e81a50ed21ef401990ef0077002c002967c8067401c0c38ec4803f0004002800b035e043c00f8275029210e415095192e2e578c0c0969d2466011465e84630b6a3b3c72a8cd1023a35d200fc0050002017c002800106c206bc00f82ed0c02049c2c480170d2e1c3443088591a92475401983290c8e00ec024946d153900ee00c85891506023403b8bf4806700141b0801f05da180400b858900762a0c046803317b100ee0028001035e0d8400f82ed0c02005c34b82e7024e0c7c024927f0581005e0008005014e0bb417381af024e0c7c2c48aad17ee005c1604033800a00040d786970e1a21648ea8127063e006406f8f9308862f02017c4d3011d00ae0008005054206bc29e83ad0a72043c29080b703b258c200fc001035e007c29e84bf000200140d785390053017c05b401f800a00040d7826d0506007c2958157120e07fa00fcdd1000200140d78283024e007c0a88177000a194c459401f80020014005810f035e0b1c15e8c9b159214dc141813b04ce09b409387d31e824e9c5cf865d02de13ac0079283194209cc2dd8cd11bde3b3c3268239034a00b43b4963b125e1e3402282951aea1d0c0e88d05056a455a00cc001000a03da00bc8e50e25004e002869704fa004c9c08bd8802700040d78697270200040568bdf154214f435684b11205004634b801127022a82008c2ab1506244c27e82fd17bd002e28c8000801356ac32a40038d1e1514433884b0b92507a000c00b000600040048bc10c4611345a68aab0c0e2c9420c88590d5e475403a814d0e2d0026002802900020024005801106c21a3c0878013068e0c7ca55886b0e5202e45928f630c822a82009c00500520004004800b00220d8414f868f021e0bec00986231e1e219c436886b0b12202c394824906b22214135828509621bdc1998787164a28a46c84013800a00a40008009001600441b0829f000a1a3c54e8607164a5e9c42f80df10160d642c4854480230014351868f021e004427f8605271a322440094291c42218442c880b063e1dfc8ea834712c6259c3888a9d05f6174431288852e6a004a005c0050002002c3478049164a21846a48607012e033c014803f01be291c11883612aee02b40bd83b902f214341aa836923ca0232009c4b5096e516a005c0030189002600280010016013c01f819f005200241b087090139002600280010016013c15280090c0e067c0878029029210f42048d33037e063a005c00501be043c0148001002206ac068800902fe0cdc0b98fd104b2580427f95d902620d82004c00500120a9406f8a9d018e01240d580d109c60cdc77c4009800a06ac0d3819f0006043c0008029001610240048361053e13bc21e84810aa62a940098191037e0242009c001121e214a005c0050492098c2d9801b053e2a941b089bf0012216420691d510a60152004c0331555000e0058005021e0024124800306be1a7413e81bb098602f41a383190452064a005c005021e002412484090052000c13e84d70962000408985c5001622ac009836080130014001835f0d3a09f40dd84c3017a135c00080290dd206c4089800b06c200fc027807109fe045cae180e48007000c00c806a800700a402180050d3a043c0d381ab061213c41838204800300140148003002e00241b080b30002013428d81a7035609ac1024001800a005c34e827d00120d8414f81f7021e000c05984cb003e00a426684d7017a18441428079088a0002004c0290056029c00f84e3002e34e400484c317a5002600280a709c6195c3348d390d3a09f42af8b2f001221b43ce80a717a62e2446182c0803f001401580170d3a09f41af80a700523a0c00f83610cae34e42248bd30d76130c2b2933501020b0418d85890aa1007e00b80030052))) (q (ReplayFast.packedGroup 6 0x924004852b024e4f3413693a702ee003c238940f094a048402d4011800a017c000400f800205bc0084009800a000408781af000e049c001824908b214dc0b180b50b6e34ac07984bf0011001e19980050002000c0878249035e003c29b8175000e3a84a818181097e134c01a874a800f004c00380de802700040d7800f0a6e12fc00397f90026005460480050002000c0ba83610d2e003200ac001000a003cbfc831f000605d41b08693002a181427e8bb70c4e0f1c0564015800a00040d7800f0a6e12fc00397f9063e000c0ba8361014e2f845568bc300720444304823110de2e2448582fd1b19004e00791c6800f000400281af0006043c007824f06b20a7441d80050002000c0878249035e003c29b826d02ea12fc20b8b01000e06b4000800b000a06bc14a878f0ed6069485b400f800a0004001810f049206bc199811306b20a7400780132d5209e4b258183004a076c11681250505004e000800b000a0ccc089800f00060d6414e824f021e0924295845902ea06bc00e812b2c0236ac0098a63002a05dc58f82950f1e1dac0d28d890bd638a49db8399071a3cbc13d9098802b0004002800b0666000c08782490a5606bc089800f08b200740098a6306b20a74b008dab0256093c6f78165050607b400a96b71a06005c0188cf108c235d40c58399071a3f6200bc001001600146818def035e298c087812b00060a549db878f0ed60694680806f1d4a40bc67640158002001408784590226007400981750379004e000811328d23d049ad9283011205bc24f8d832b1207f2007c001000a000c1ac85db054a043c124852b04ce09b40ba818101c5003606f800d004203fa006c6052f4e1092001c005000206bc006800302c610c4045813b062205540ad800f045606a4008c001037a02da007c001000a06bc218836127be0b1c15e822b0352043c3808c9b0666060c310816b09d6003c6418ca1002224bc0168239049e004c3b7866f1bb606346ee401387d6004c00a82410c9e3aa40cb804a802b2a54192804880270014005852f0482083404381e51d5d004600881710ede0f4c3d14011800200140b7827f03f2489c06e825e80070004002810f001a08ac1418521035e14f425883ad01ce0044001829d05e20e0c1dd8613002a0d840098017003718143048aac802f4cfc00c8589002e30ec16086ab1812007c00d8bc2803f003417d85890d261b5a00dc6ab10a2212440b975323aa20f4088825b01bd005e00682fb0032162434b801710ce006c6318b2d09e62b4200dc6ab126d005e00c96691781005600280bf03d1004e00280010b12006400682fb045606bc141853d09620eb4008800305e20a741dd810f0706184c0538139014e4cfc0628049019e02b406f82c10d4a181c1da82310a821cea001c0050002004400c800d04560c740d782830a7a0eb40878589095a0d8400180a7002612fc07f4003803200540018aaa802b0014000800d0456043c0d782830a7a0eb42568361002200642c4800317be2fd40238c088007003400186231cb5000e00682fb003216245e180031781004600080050032003411581af050614f4073810f02de00ac21c805e801b0004002800d0066017a006c001000a0054133826d00660044017800d002e04b4047400d8002001401781af00220054136803306c2007c093831f00321a5c30284fd025a006c056800d17bd00be0008005002a09b40198361003e06bc093831f016e14dc01786970c0a13f4269801b007602b4006c00d078d00ee01d802f800a00040d78015016e14dc133826d002e00ba01ad4c3026a02647a04011800a00040d78033002a09b4093803505c215f400081af016e4a840008005002a09b40198361003e0a0c2a9801709fa2f645e3803306c2007c27e80190b1200445be403b80660d8400f84fd00322f7a01ac001000a00cc1b0801f002a09b42c4811b024a0a0c2a9801709fa2f644f080bb154100560028001001600cc1b0801f035e049c08785210a7a14e401b80152a06359401a803d01a6093c13c803b2c6205dc6ac803f034a393c1e88d96807f001400081af021e35943b187650ed21dcc3a9878d007e31e40db83d129fe37e201fc005040e0a5201dc03b000100f600080a52c6200ee25f80b6806b001411281d503ea009415280d2802b000400281af003e043c290853d0a7200dc0198361003200d4ac0969d1df608940ea81f50ab600942f189ff0076020c06081b5002900ee002802b0aa500de0ab803a806b00040d78035006e05e4684403780160004002810f035e00d401b8cbd007a37cc0d287690f1a007c019853d007e31e49f08296807f00140058361030205dc23488d70792028415783d30482437a01bc9b7218e083c88f4035800a000401e81af021e32f400f85390a7a14840198361079a00dc021803b008a340c01a803f009a06046ac8040809b002c510810c806b01b41c480350302032a022c001000a06bc00f810f0a4214f429c8033007a00dc021803b06c20f34246861f003603f40bc8e8a8087000400281af021e32f429e8361010604ec264815702ba0104b1d8027018206d2020c00b1e8a0f34681803500da00fc149820d219d00fe002800b021e446c60c90c2806f00040d7853d09a60004002800b003e00cc01e8037021e13840d78cbd0a7214f429083610076) (q (ReplayFast.packedGroup 4 0x2600280010012000c008400b80020014001800900160046053817506c213f402b80ac80170014000800302ea0d8400483d7079606bc087800f0492102400385bb0586037c15c801100262a740058bc280271bec0638719080619844124011800a000406f80f704622ab4b348aaa80175b7c06f40098022003c00280110006092400081af000a0004004801305ba05441418203097e11ec008801500162b24a708c228017459c00580070586000c0a581a50ece1e94397830a802b001c161800320ee42c403e90a88027000400881af001a385400080050006001c00481af024e0ba40088ac5001a122400982751d422b2400a8037238d005600280010006001c232846305861cbc8e481ef2382459c02e806280270014008800304910046002810e801300140878009001f0004002800700060c4418782830491002600280010012043c0d7800d800a001c00185bb26fa0922004c001035e2352003c0050002000c00384d102b1001e0028001035e000c0ba810f0492001c0938009001a51a40c180f500464f2a006c001035e001c711800980020014001810f0492002429581af000e049c136840902ea0d840b393cd274e05dc252800f113e11c4a0785770022004c349800d17c22f0c5e982190581004e00080050006043c0d78175000e) (ReplayFast.packedGroup 3 0x32000c000800b001e0024b348b4c8003006c1b0800300020034003800b000a00242e08175086211345a6858909622022007c00d0c46002a006c003167d002e00180968013000c5a74007835e0002001c0050002000c08781750492001c0c08009000a00042958029000a000413680c1004e0192004c0050002000c087824904da05d400380c10046027c0d7800f001a14dc3a584bf2e15001e00280010006043c124800f035e00340058009000e21fc2958cef02ae12fc36d40078002001407b81af000e043c00785bb000605d41b082490812004406f8c0915562f0430282310762004a008c6231611)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35892 : (runProg 6 (evenMask 217) (s35892,get4 s35892 0) p35892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h106 h110 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R Z7304 u47 47),(R u1 Z5 1)⟩,⟨Z969,Z4594,Z969,Z969⟩,⟨Z2000,(R (R Z5580 u29 29) u93 93),Z2000,Z2000⟩,⟨(R u53 Z2759 53),Z6758,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4143 u86 86),Z7455,(R u68 Z167 68)⟩,⟨Z1177,(R Z4724 u126 126),Z1177,Z1177⟩,⟨(R Z2210 u47 47),Z5962,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2940 121),Z6903,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4278 u90 90),Z7567,(R u1 Z389 1)⟩,⟨Z1409,Z5251,Z1409,Z1409⟩,⟨(R (R Z2370 u14 14) u42 42),Z6238,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z4400 u29 29) u93 93),(R (R Z7790 u64 64) u128 128),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1816 u103 103),(R (R Z5425 u29 29) u93 93),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2661,Z6498,Z2661,Z2661⟩,⟨Z3534,Z7180,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R (R Z7352 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4625,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2047,Z5692,Z2047,Z2047⟩,⟨(R u53 Z2819 53),Z6798,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4179 u86 86),(R (R Z7473 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1218,(R (R (R Z5107 u29 29) u86 86) u93 93),Z1218,Z1218⟩,⟨Z2234,Z6030,Z2234,Z2234⟩,⟨Z2999,Z6926,Z2999,Z2999⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4307 u90 90) u126 126),(R Z7639 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R u15 Z1570 15),(R Z5296 u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2472,Z6322,Z2472,Z2472⟩,⟨(R Z3259 u128 128),Z7046,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4419 u29 29) u93 93),(R (R Z7817 u64 64) u128 128),(R u15 Z765 15)⟩,⟨(R u68 Z1854 68),(R (R (R Z5521 u29 29) u93 93) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,Z6622,Z2693,Z2693⟩,⟨Z3579,Z7200,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R Z4666 u126 126),Z1088,Z1088⟩,⟨(R Z2079 u103 103),(R Z5733 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2892,(R Z6853 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R Z277 u86 86),(R Z4212 u103 103),Z7501,(R Z277 u86 86)⟩,⟨(R Z1314 u30 30),(R (R Z5141 u86 86) u103 103),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2270 106),Z6094,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3037 121),Z6948,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4337,Z7680,(R u4 Z554 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R (R Z5331 u29 29) u90 90) u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6386 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z7080,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),Z4499,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u65 Z849 65)⟩,⟨(R Z1919 u103 103),(R (R (R Z5539 u29 29) u93 93) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2715,(R (R Z6672 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3675,Z7246,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3877,Z7425,(R u4 Z151 4)⟩,⟨Z1151,Z4689,Z1151,Z1151⟩,⟨(R u106 Z2164 106),Z5827,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2920 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4248 u126 126),(R Z7542 u110 110),(R u4 Z346 4)⟩,⟨Z1377,(R Z5207 u90 90),Z1377,Z1377⟩,⟨(R Z2316 u47 47),Z6174,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3088,Z6980,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4376 u29 29) u93 93),(R (R Z7722 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u106 Z1746 106),(R (R Z5372 u90 90) u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2607,(R (R Z6448 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3467,(R (R Z7144 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z935,(R Z4530 u103 103),Z935,Z935⟩,⟨Z1949,(R (R (R Z5564 u29 29) u93 93) u126 126),Z1949,Z1949⟩,⟨(R u117 Z2742 117),Z6722,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,Z7278,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R Z7316 u110 110),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),Z4602,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,(R (R (R Z5584 u29 29) u93 93) u126 126),Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z6770,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4153 u86 86),(R (R Z7460 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1181,(R (R (R Z5059 u29 29) u86 86) u93 93),Z1181,Z1181⟩,⟨Z2216,Z5978,Z2216,Z2216⟩,⟨(R u121 Z2944 121),Z6908,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4283 u90 90),Z7586,(R u65 Z418 65)⟩,⟨Z1418,(R Z5265 u103 103),Z1418,Z1418⟩,⟨Z2433,Z6266,Z2433,Z2433⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7023 u110 110),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4404 u29 29) u93 93),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u4 Z1825 4),(R (R (R Z5429 u29 29) u93 93) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z6514,Z2666,Z2666⟩,⟨Z3546,Z7186,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7368,(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z4633,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2054,Z5698,Z2054,Z2054⟩,⟨(R u117 Z2833 117),Z6812,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4186 u86 86),(R Z7479 u110 110),(R u65 Z214 65)⟩,⟨Z1235,(R (R (R Z5111 u29 29) u86 86) u93 93),Z1235,Z1235⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z6932,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4311 u90 90),(R Z7657 u47 47),(R u15 Z512 15)⟩,⟨(R u96 Z1584 96),Z5302,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6340 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3331,Z7057,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z797 78),Z4478,(R (R Z7826 u64 64) u128 128),(R u78 Z797 78)⟩,⟨(R u68 Z1862 68),(R (R Z5526 u29 29) u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2699,(R Z6638 u110 110),Z2699,Z2699⟩,⟨Z3586,(R Z7212 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,Z7402,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u30 30),Z4674,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,(R Z5746 u103 103),Z2083,Z2083⟩,⟨Z2901,(R Z6860 u47 47),Z2901,Z2901⟩⟩,⟨⟨Z304,Z4224,(R Z7508 u110 110),Z304⟩,⟨Z1349,(R (R Z5170 u86 86) u126 126),Z1349,Z1349⟩,⟨Z2275,Z6106,Z2275,Z2275⟩,⟨(R u121 Z3041 121),(R Z6955 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4344,(R Z7685 u47 47),(R u4 Z561 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6400 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z7091 u110 110),Z3382,Z3382⟩⟩,⟨⟨Z864,(R Z4506 u126 126),(R (R (R Z7851 u64 64) u110 110) u128 128),Z864⟩,⟨Z1931,(R (R Z5552 u29 29) u93 93),Z1931,Z1931⟩,⟨(R u53 Z2721 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,(R Z7261 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,(R Z7431 u47 47),(R u4 Z155 4)⟩,⟨Z1158,Z4698,Z1158,Z1158⟩,⟨(R u106 Z2177 106),Z5838,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4252,Z7550,(R u4 Z353 4)⟩,⟨Z1384,(R (R (R Z5224 u29 29) u93 93) u103 103),Z1384,Z1384⟩,⟨(R Z2321 u47 47),Z6190,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3098,Z6990,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4380 u29 29) u93 93) u103 103),(R Z7730 u47 47),(R u78 Z632 78)⟩,⟨(R u106 Z1755 106),(R Z5393 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2611,Z6469,Z2611,Z2611⟩,⟨Z3472,(R Z7155 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z944,(R Z4537 u103 103),Z944,Z944⟩,⟨Z1963,(R (R Z5568 u29 29) u93 93),Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z6728 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R (R Z7286 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,Z7334,(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z4610,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2034,(R (R Z5661 u103 103) u126 126),Z2034,Z2034⟩,⟨(R (R Z2805 u86 86) u126 126),Z6782,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z175,(R Z4162 u86 86),(R Z7464 u110 110),Z175⟩,⟨Z1198,(R (R (R (R Z5074 u29 29) u86 86) u90 90) u93 93),Z1198,Z1198⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R Z6913 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4291 u90 90),(R (R Z7622 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1426 96),Z5282,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2450 u79 79),Z6286,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4410 u29 29) u93 93),(R Z7805 u47 47),(R u15 Z716 15)⟩,⟨(R u4 Z1833 4),(R Z5460 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,Z6526,Z2672,Z2672⟩,⟨Z3563,Z7191,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z7381,Z35⟩,⟨(R u53 Z1027 53),(R Z4642 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨(R u117 Z2845 117),(R Z6826 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,(R (R Z4197 u29 29) u93 93),(R Z7484 u110 110),Z228⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5127 u86 86) u103 103),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z6938,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4322,Z7665,(R Z540 u79 79)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5306,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2498,Z6350,Z2498,Z2498⟩,⟨Z3351,Z7070,Z3351,Z3351⟩⟩,⟨⟨(R u96 Z803 96),Z4486,(R Z7833 u110 110),(R u96 Z803 96)⟩,⟨(R u53 Z1874 53),(R (R (R Z5530 u29 29) u93 93) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2704,(R (R Z6650 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3633,Z7227,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,Z7406,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,Z4679,Z1130,Z1130⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5792,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2908,(R Z6866 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4236,Z7515,(R (R Z332 u79 79) u103 103)⟩,⟨Z1365,(R Z5184 u86 86),Z1365,Z1365⟩,⟨(R u106 Z2280 106),Z6126,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3073 u64 64),(R Z6967 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4354,(R (R Z7704 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u65 Z1700 65),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6425,Z2582,Z2582⟩,⟨Z3412,Z7107,Z3412,Z3412⟩⟩,⟨⟨Z888,(R Z4518 u103 103),Z888,Z888⟩,⟨Z1939,(R (R Z5556 u29 29) u93 93),Z1939,Z1939⟩,⟨(R u53 Z2729 53),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,Z7265,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3885,Z7437,(R u68 Z159 68)⟩,⟨Z1165,(R Z4714 u126 126),Z1165,Z1165⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5848 u126 126),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2932 121),Z6889,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4258 u29 29) u90 90) u93 93),(R Z7558 u47 47),(R u68 Z367 68)⟩,⟨Z1389,(R (R Z5229 u29 29) u93 93),Z1389,Z1389⟩,⟨(R Z2344 u110 110),Z6214,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3102,Z7004,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4388 u29 29) u93 93),(R Z7779 u47 47),(R u78 Z680 78)⟩,⟨Z1782,(R Z5407 u90 90),Z1782,Z1782⟩,⟨Z2634,(R Z6478 u110 110),Z2634,Z2634⟩,⟨Z3495,(R Z7164 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z954,(R Z4544 u103 103),Z954,Z954⟩,⟨(R Z1974 u110 110),(R (R Z5572 u29 29) u93 93),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2751 117),Z6740,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R (R Z7342 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z4617,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2041,Z5686,Z2041,Z2041⟩,⟨(R u53 Z2809 53),(R Z6789 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4170 u86 86),Z7469,(R u1 Z182 1)⟩,⟨(R u96 Z1213 96),(R (R Z5100 u86 86) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2228,(R Z6018 u47 47),Z2228,Z2228⟩,⟨(R u57 Z2955 57),Z6920,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4302 u90 90),(R (R Z7632 u64 64) u128 128),Z436⟩,⟨(R u96 Z1438 96),Z5291,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2454,Z6302,Z2454,Z2454⟩,⟨(R Z3237 u47 47),(R (R Z7036 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R (R Z4415 u29 29) u93 93) u126 126),(R Z7809 u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1838 4),(R Z5479 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z6578,Z2683,Z2683⟩,⟨Z3570,Z7196,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4650,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2073,(R Z5727 u103 103),Z2073,Z2073⟩,⟨(R Z2880 u64 64),(R Z6835 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z253 u14 14),Z4206,(R (R Z7488 u64 64) u128 128),(R Z253 u14 14)⟩,⟨(R Z1310 u30 30),(R Z5133 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2264 u42 42),Z6082,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3027 121),(R Z6943 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4328 u103 103),(R (R Z7672 u64 64) u128 128),(R Z545 u79 79)⟩,⟨(R u96 Z1637 96),(R Z5320 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6374,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3357,Z7076,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z825 1),Z4491,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u1 Z825 1)⟩,⟨(R u117 Z1905 117),(R (R (R Z5535 u29 29) u93 93) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2709,(R Z6662 u47 47),Z2709,Z2709⟩,⟨Z3642,(R (R Z7237 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3873,(R (R Z7410 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1137,Z4684,Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z5819,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6872,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4242,(R (R Z7521 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1372,(R (R (R Z5194 u29 29) u90 90) u93 93),Z1372,Z1372⟩,⟨Z2285,Z6146,Z2285,Z2285⟩,⟨(R Z3077 u64 64),Z6973,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4365,(R Z7715 u47 47),(R u68 Z583 68)⟩,⟨(R Z1736 u42 42),(R (R Z5364 u90 90) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2600,(R Z6438 u47 47),Z2600,Z2600⟩,⟨Z3418,Z7123,Z3418,Z3418⟩⟩,⟨⟨(R Z914 u90 90),(R Z4526 u103 103),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1945,(R (R Z5560 u29 29) u93 93),Z1945,Z1945⟩,⟨(R u117 Z2738 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,Z7273,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4130 u86 86),(R Z7441 u47 47),(R u68 Z163 68)⟩,⟨Z1172,Z4719,Z1172,Z1172⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5866 u126 126),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2936 121),Z6899,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4269 u90 90) u103 103),(R Z7562 u110 110),(R u68 Z378 68)⟩,⟨Z1393,(R (R (R Z5233 u29 29) u93 93) u126 126),Z1393,Z1393⟩,⟨Z2350,Z6226,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7008 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z4395 u29 29) u93 93),(R Z7784 u47 47),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1805,(R (R (R Z5420 u29 29) u93 93) u103 103),Z1805,Z1805⟩,⟨Z2649,(R (R Z6489 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3505,Z7173,Z3505,Z3505⟩⟩,⟨⟨Z964,(R Z4549 u103 103),Z964,Z964⟩,⟨Z1990,(R (R Z5576 u29 29) u93 93),Z1990,Z1990⟩,⟨(R u53 Z2755 53),Z6752,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3756,Z7298,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,Z7305,(R u1 Z8 1)⟩,⟨Z970,Z4597,Z970,Z970⟩,⟨(R Z2001 u47 47),(R (R Z5581 u29 29) u93 93),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2760 53),(R Z6761 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4144 u86 86),Z7456,(R u68 Z168 68)⟩,⟨Z1178,Z4726,Z1178,Z1178⟩,⟨(R Z2212 u47 47),Z5966,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2941 121),Z6904,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4280 u90 90),Z7576,(R u1 Z392 1)⟩,⟨Z1410,(R Z5256 u126 126),Z1410,Z1410⟩,⟨(R (R Z2371 u14 14) u42 42),Z6242,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3175,(R Z7018 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4401 u29 29) u93 93),(R (R Z7791 u47 47) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1817 u103 103),(R (R Z5426 u29 29) u93 93),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z6506,Z2662,Z2662⟩,⟨Z3539,Z7182,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,Z7362,(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z4626,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2051,Z5693,Z2051,Z2051⟩,⟨(R u53 Z2820 53),Z6800,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4182 u86 86) u126 126),(R Z7475 u110 110),(R u65 Z208 65)⟩,⟨(R u96 Z1226 96),(R (R (R Z5108 u29 29) u86 86) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2235,Z6033,Z2235,Z2235⟩,⟨(R u57 Z3000 57),(R Z6928 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4308 u90 90) u126 126),Z7641,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1571,Z5298,Z1571,Z1571⟩,⟨(R (R Z2475 u47 47) u64 64),Z6326,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3260 u128 128),Z7047,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4420 u29 29) u93 93),(R Z7819 u110 110),(R u15 Z767 15)⟩,⟨(R u68 Z1857 68),(R (R Z5523 u29 29) u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2694,(R (R Z6626 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3582,(R (R Z7201 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3840,(R (R Z7397 u64 64) u128 128),Z88⟩,⟨(R Z1097 u30 30),(R Z4667 u126 126),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2080 u103 103),(R (R Z5736 u103 103) u126 126),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2895,(R (R Z6855 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z281,Z4217,Z7504,Z281⟩,⟨Z1341,(R (R Z5147 u86 86) u103 103),Z1341,Z1341⟩,⟨(R u106 Z2271 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3038 121),Z6950,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4338,(R (R Z7681 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6390 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),Z4500,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1924,(R (R (R (R Z5540 u29 29) u93 93) u103 103) u126 126),Z1924,Z1924⟩,⟨Z2716,(R Z6674 u110 110),Z2716,Z2716⟩,⟨Z3680,(R (R Z7247 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,Z7428,(R u4 Z152 4)⟩,⟨Z1153,Z4690,Z1153,Z1153⟩,⟨(R u106 Z2166 106),Z5829,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2921 57),(R (R Z6878 u47 47) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4249,(R Z7543 u47 47),(R u4 Z347 4)⟩,⟨Z1378,(R (R Z5208 u29 29) u93 93),Z1378,Z1378⟩,⟨(R Z2318 u47 47),Z6178,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3092,(R (R Z6981 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4377 u29 29) u93 93) u103 103),(R Z7724 u47 47),(R u68 Z592 68)⟩,⟨(R u106 Z1749 106),(R Z5383 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2608,Z6450,Z2608,Z2608⟩,⟨Z3469,(R (R Z7151 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z938,(R Z4532 u103 103),Z938,Z938⟩,⟨Z1950,(R (R Z5565 u29 29) u93 93),Z1950,Z1950⟩,⟨(R u117 Z2743 117),Z6723,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,(R Z7279 u110 110),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R (R Z7319 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4604,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2031,(R (R Z5585 u29 29) u93 93),Z2031,Z2031⟩,⟨(R u117 Z2780 117),Z6773,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4154 u86 86),Z7461,(R u68 Z172 68)⟩,⟨Z1182,(R Z5066 u86 86),Z1182,Z1182⟩,⟨Z2219,Z5982,Z2219,Z2219⟩,⟨(R u121 Z2945 121),Z6909,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4286 u90 90),(R (R Z7587 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R (R Z5266 u103 103) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2439,Z6270,Z2439,Z2439⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7024 u47 47),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4406 u29 29) u93 93),(R (R Z7796 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u4 Z1827 4),(R (R Z5430 u29 29) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,(R Z6518 u110 110),Z2667,Z2667⟩,⟨Z3547,(R (R Z7187 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R (R Z7369 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z4634,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2055,Z5699,Z2055,Z2055⟩,⟨(R u117 Z2834 117),Z6821,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4190 u90 90),(R Z7480 u47 47),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5112 u29 29) u86 86) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6934,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,(R (R Z4314 u29 29) u93 93),(R (R Z7659 u64 64) u128 128),Z517⟩,⟨(R u96 Z1586 96),Z5303,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2485,Z6342,Z2485,Z2485⟩,⟨Z3337,Z7062,Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4480,(R (R (R Z7829 u64 64) u110 110) u128 128),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1863 68),(R (R Z5527 u29 29) u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,(R Z6642 u47 47),Z2700,Z2700⟩,⟨Z3587,(R (R Z7214 u64 64) u128 128),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,Z7403,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1101 u30 30),Z4676,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5749 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2904,Z6861,Z2904,Z2904⟩⟩,⟨⟨Z310,Z4228,Z7510,Z310⟩,⟨Z1358,(R Z5171 u86 86),Z1358,Z1358⟩,⟨Z2276,Z6110,Z2276,Z2276⟩,⟨Z3052,Z6957,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),Z4346,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6402,Z2560,Z2560⟩,⟨Z3384,Z7095,Z3384,Z3384⟩⟩,⟨⟨Z875,(R Z4508 u126 126),(R (R (R Z7852 u47 47) u64 64) u128 128),Z875⟩,⟨Z1933,(R (R Z5553 u29 29) u93 93),Z1933,Z1933⟩,⟨(R u53 Z2724 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3686,(R Z7262 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,Z7432,(R u4 Z156 4)⟩,⟨Z1160,(R Z4702 u126 126),Z1160,Z1160⟩,⟨(R u106 Z2178 106),Z5839,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),Z6884,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4254 u90 90),(R (R Z7551 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1386,(R (R Z5226 u29 29) u93 93),Z1386,Z1386⟩,⟨Z2334,Z6198,Z2334,Z2334⟩,⟨(R Z3099 u128 128),(R (R Z6991 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4385 u29 29) u93 93),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1761,(R Z5396 u90 90),Z1761,Z1761⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨Z3473,(R (R Z7157 u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨Z948,(R Z4538 u103 103),Z948,Z948⟩,⟨Z1966,(R (R Z5569 u29 29) u93 93),Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,(R (R Z7287 u47 47) u110 110),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7337,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z4613 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2035,Z5676,Z2035,Z2035⟩,⟨Z2806,Z6784,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),(R Z4164 u86 86),(R Z7465 u47 47),(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),(R (R Z5081 u86 86) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R Z6914 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),(R (R Z7626 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1427 96),Z5284,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6290 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3233 u64 64),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4412 u29 29) u93 93),Z7806,(R u15 Z717 15)⟩,⟨(R u4 Z1834 4),(R Z5461 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,(R (R Z6532 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3564,Z7193,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R Z7385 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1033 53),(R Z4644 u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2070,(R Z5707 u126 126),Z2070,Z2070⟩,⟨(R u117 Z2847 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z244,(R (R Z4198 u29 29) u93 93),(R (R (R Z7485 u64 64) u110 110) u128 128),Z244⟩,⟨Z1290,(R Z5129 u86 86),Z1290,Z1290⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z6940,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4324,(R (R Z7666 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6354,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨(R u96 Z804 96),Z4487,(R Z7834 u47 47),(R u96 Z804 96)⟩,⟨(R u53 Z1879 53),(R (R Z5531 u29 29) u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2705,(R (R Z6652 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3635,Z7229,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,(R Z7407 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,Z4680,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5807,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2909 u128 128),Z6867,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4237,Z7516,(R (R Z333 u79 79) u103 103)⟩,⟨Z1367,(R (R Z5185 u86 86) u126 126),Z1367,Z1367⟩,⟨(R u106 Z2281 106),Z6134,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3074 u64 64),Z6969,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4361 u126 126),Z7706,(R u68 Z577 68)⟩,⟨Z1706,(R Z5355 u90 90),Z1706,Z1706⟩,⟨Z2585,Z6426,Z2585,Z2585⟩,⟨Z3413,Z7112,Z3413,Z3413⟩⟩,⟨⟨Z894,(R Z4520 u103 103),Z894,Z894⟩,⟨Z1942,(R (R (R Z5557 u29 29) u93 93) u126 126),Z1942,Z1942⟩,⟨(R u53 Z2735 53),(R Z6702 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,Z7266,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3970,Z7438,(R u68 Z160 68)⟩,⟨Z1166,(R Z4716 u126 126),Z1166,Z1166⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5852 u126 126),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2933 121),Z6890,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4265 u90 90),Z7559,(R u68 Z372 68)⟩,⟨Z1390,(R (R Z5230 u29 29) u93 93),Z1390,Z1390⟩,⟨(R Z2345 u110 110),(R Z6218 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3103 u128 128),(R Z7005 u110 110),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z4392 u29 29) u93 93),(R (R Z7781 u64 64) u128 128),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1789,(R Z5416 u90 90),Z1789,Z1789⟩,⟨Z2635,(R Z6482 u47 47),Z2635,Z2635⟩,⟨Z3498,(R (R (R Z7169 u64 64) u110 110) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z956,(R (R Z4545 u103 103) u126 126),Z956,Z956⟩,⟨(R Z1975 u110 110),(R (R Z5573 u29 29) u93 93),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2752 117),Z6742,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3743,(R (R Z7292 u64 64) u128 128),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,Z7347,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z4622,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2044,Z5687,Z2044,Z2044⟩,⟨(R u53 Z2810 53),(R Z6790 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4174 u86 86),(R Z7470 u110 110),(R u1 Z186 1)⟩,⟨Z1215,(R (R (R Z5103 u29 29) u86 86) u93 93),Z1215,Z1215⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R u121 Z2974 121),Z6921,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z440,(R Z4303 u90 90),Z7635,Z440⟩,⟨(R u96 Z1439 96),Z5292,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2465,Z6306,Z2465,Z2465⟩,⟨Z3256,Z7038,Z3256,Z3256⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z4416 u29 29) u93 93) u126 126),(R (R Z7812 u47 47) u110 110),(R (R u15 Z729 15) u47 47)⟩,⟨(R u68 Z1848 68),Z5489,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,(R Z6592 u47 47),Z2684,Z2684⟩,⟨Z3574,Z7197,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3831,(R (R Z7392 u47 47) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,Z4652,Z1077,Z1077⟩,⟨Z2076,(R (R Z5730 u103 103) u126 126),Z2076,Z2076⟩,⟨(R Z2881 u64 64),Z6837,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4208,Z7490,(R Z254 u14 14)⟩,⟨(R Z1311 u30 30),(R Z5134 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2266 u42 42),(R Z6086 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3028 121),Z6944,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z546,Z4333,(R Z7674 u110 110),Z546⟩,⟨(R u96 Z1638 96),(R Z5326 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2505 u128 128),Z6377,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z4492,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),(R (R (R Z5536 u29 29) u93 93) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2710,Z6666,Z2710,Z2710⟩,⟨Z3644,Z7242,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3874,Z7412,(R u4 Z147 4)⟩,⟨Z1140,(R Z4685 u126 126),Z1140,Z1140⟩,⟨(R u121 Z2125 121),Z5822,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4244,(R Z7536 u47 47),(R u4 Z340 4)⟩,⟨Z1373,(R Z5199 u90 90),Z1373,Z1373⟩,⟨Z2287,Z6162,Z2287,Z2287⟩,⟨(R Z3078 u64 64),Z6976,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4366,Z7716,(R u68 Z586 68)⟩,⟨(R Z1738 u42 42),(R (R Z5366 u90 90) u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2601,(R Z6440 u47 47),Z2601,Z2601⟩,⟨Z3420,(R Z7124 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4527 u103 103),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1946,(R (R Z5561 u29 29) u93 93),Z1946,Z1946⟩,⟨(R u117 Z2739 117),Z6714,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3721,(R Z7274 u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4134 u29 29) u86 86) u93 93),Z7442,(R u68 Z164 68)⟩,⟨Z1174,(R Z4721 u126 126),Z1174,Z1174⟩,⟨Z2189,(R Z5872 u126 126),Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4270 u90 90) u103 103),(R (R (R Z7563 u64 64) u110 110) u128 128),(R u68 Z379 68)⟩,⟨Z1394,(R (R Z5234 u29 29) u93 93),Z1394,Z1394⟩,⟨Z2351,(R (R Z6230 u64 64) u128 128),Z2351,Z2351⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7009,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4396 u29 29) u93 93),(R (R Z7786 u64 64) u128 128),(R u78 Z689 78)⟩,⟨(R Z1813 u103 103),(R (R Z5422 u29 29) u93 93),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2658,(R (R Z6490 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3527,Z7176,Z3527,Z3527⟩⟩,⟨⟨Z966,(R Z4550 u103 103),Z966,Z966⟩,⟨Z1996,(R (R Z5577 u29 29) u93 93),Z1996,Z1996⟩,⟨(R u53 Z2756 53),Z6755,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3758,Z7299,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R (R Z7306 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z4598,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2002 u47 47),(R (R (R Z5582 u29 29) u93 93) u126 126),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2761 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4146 u86 86) u103 103),(R Z7457 u110 110),(R u68 Z169 68)⟩,⟨Z1179,(R Z4729 u126 126),Z1179,Z1179⟩,⟨(R Z2214 u47 47),Z5970,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2942 121),Z6905,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4281 u90 90),(R (R Z7577 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R Z1415 u32 32),(R Z5261 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2428,Z6246,Z2428,Z2428⟩,⟨(R Z3179 u64 64),(R Z7019 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4402 u29 29) u93 93),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u15 Z706 15)⟩,⟨Z1818,(R (R Z5427 u29 29) u93 93),Z1818,Z1818⟩,⟨Z2663,Z6509,Z2663,Z2663⟩,⟨Z3540,(R Z7184 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,Z7364,(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z4628,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,Z5694,Z2052,Z2052⟩,⟨(R u53 Z2821 53),(R Z6802 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4184 u86 86) u126 126),(R Z7476 u47 47),(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z5109 u29 29) u86 86) u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u57 Z3001 57),(R Z6929 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4309 u90 90),(R (R Z7642 u64 64) u128 128),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u15 Z1572 15),Z5299,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6330,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3261 u128 128),(R Z7050 u47 47),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4470 u103 103),(R Z7820 u47 47),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1859 68),(R (R Z5524 u29 29) u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2697,Z6630,Z2697,Z2697⟩,⟨Z3583,Z7206,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,Z7399,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u30 30),(R Z4668 u126 126),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2081 u103 103),(R Z5742 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2897,Z6856,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z290 15),Z4220,Z7505,(R u15 Z290 15)⟩,⟨Z1346,(R Z5158 u86 86),Z1346,Z1346⟩,⟨(R u106 Z2272 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),Z6952,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4340,(R Z7683 u110 110),(R u4 Z557 4)⟩,⟨(R u96 Z1649 96),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3378,Z7087,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),Z4502,(R (R Z7848 u64 64) u128 128),(R u65 Z854 65)⟩,⟨Z1928,(R (R (R Z5541 u29 29) u93 93) u103 103),Z1928,Z1928⟩,⟨Z2717,(R Z6680 u47 47),Z2717,Z2717⟩,⟨Z3682,Z7257,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,Z7429,(R u4 Z153 4)⟩,⟨Z1155,Z4692,Z1155,Z1155⟩,⟨(R u106 Z2171 106),Z5834,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2922 57),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4250,(R Z7548 u110 110),(R u4 Z351 4)⟩,⟨Z1379,Z5221,Z1379,Z1379⟩,⟨(R Z2319 u47 47),Z6182,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3093,Z6986,Z3093,Z3093⟩⟩,⟨⟨Z595,(R (R (R Z4378 u29 29) u93 93) u103 103),(R Z7728 u110 110),Z595⟩,⟨Z1750,(R (R Z5388 u90 90) u126 126),Z1750,Z1750⟩,⟨Z2609,Z6458,Z2609,Z2609⟩,⟨Z3470,Z7153,Z3470,Z3470⟩⟩,⟨⟨Z941,(R Z4534 u103 103),Z941,Z941⟩,⟨Z1951,(R (R Z5566 u29 29) u93 93),Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z6724,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3730,(R Z7280 u47 47),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7326,(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z4605,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2032,(R (R (R Z5586 u29 29) u93 93) u126 126),Z2032,Z2032⟩,⟨(R u117 Z2782 117),Z6779,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4158 u86 86),Z7462,(R u68 Z173 68)⟩,⟨Z1183,(R (R Z5071 u86 86) u126 126),Z1183,Z1183⟩,⟨Z2220,Z5986,Z2220,Z2220⟩,⟨Z2946,Z6910,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),(R Z4288 u90 90),(R (R Z7604 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),(R Z5267 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2448 u103 103),(R Z6278 u110 110),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3183 u30 30),(R (R Z7026 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4408 u29 29) u93 93),(R Z7799 u110 110),(R u15 Z711 15)⟩,⟨(R u4 Z1828 4),Z5447,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,(R Z6521 u47 47),Z2668,Z2668⟩,⟨Z3548,Z7188,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,Z7377,(R u65 Z33 65)⟩,⟨Z1018,Z4638,Z1018,Z1018⟩,⟨Z2056,Z5701,Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z6823,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4194,(R (R Z7482 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5113 u29 29) u86 86) u93 93) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨(R u57 Z3011 57),Z6935,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z529,(R (R Z4316 u29 29) u93 93),Z7661,Z529⟩,⟨(R u96 Z1588 96),Z5304,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,(R (R Z6346 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3339,(R (R Z7067 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z799 78),Z4482,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u78 Z799 78)⟩,⟨(R u68 Z1864 68),(R (R Z5528 u29 29) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,(R Z6644 u47 47),Z2701,Z2701⟩,⟨Z3613,(R Z7224 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,Z7404,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1102 u30 30),Z4677,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2100 57),(R (R Z5750 u103 103) u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2906 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4230,(R (R Z7511 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1363,(R Z5173 u86 86),Z1363,Z1363⟩,⟨Z2278,Z6118,Z2278,Z2278⟩,⟨Z3068,(R (R Z6958 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z564 4),Z4352,(R (R Z7687 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z5337 u29 29) u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6406,Z2576,Z2576⟩,⟨Z3385,(R Z7103 u110 110),Z3385,Z3385⟩⟩,⟨⟨Z882,Z4509,Z882,Z882⟩,⟨Z1935,(R (R Z5554 u29 29) u93 93),Z1935,Z1935⟩,⟨(R u53 Z2725 53),(R Z6694 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,Z7263,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,(R (R Z7433 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1161,(R Z4704 u126 126),Z1161,Z1161⟩,⟨(R u106 Z2182 106),Z5842,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),Z6886,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4256 u90 90),(R Z7553 u110 110),(R u68 Z365 68)⟩,⟨Z1387,(R (R Z5227 u29 29) u93 93),Z1387,Z1387⟩,⟨Z2336,Z6206,Z2336,Z2336⟩,⟨(R Z3100 u128 128),Z7001,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4386 u29 29) u93 93),(R (R Z7732 u64 64) u128 128),(R (R Z651 u79 79) u93 93)⟩,⟨Z1765,(R Z5398 u90 90),Z1765,Z1765⟩,⟨Z2623,Z6471,Z2623,Z2623⟩,⟨Z3489,(R Z7159 u110 110),Z3489,Z3489⟩⟩,⟨⟨Z950,(R Z4540 u103 103),Z950,Z950⟩,⟨(R Z1971 u110 110),(R (R (R Z5570 u29 29) u93 93) u126 126),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2749 117),Z6733,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3738,(R (R (R Z7289 u64 64) u110 110) u128 128),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,Z7338,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z4614 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2038,Z5681,Z2038,Z2038⟩,⟨(R u53 Z2807 53),Z6785,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4166 u86 86),(R (R Z7467 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R (R (R Z5088 u29 29) u86 86) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2225,Z6010,Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4297 u90 90),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u65 Z430 65)⟩,⟨Z1429,Z5285,Z1429,Z1429⟩,⟨(R (R Z2452 u79 79) u103 103),Z6294,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7034 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4413 u29 29) u93 93) u126 126),(R (R Z7807 u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u4 Z1836 4),(R (R Z5462 u103 103) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,Z6574,Z2677,Z2677⟩,⟨Z3566,Z7194,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R (R Z7387 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z4645,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2071,(R Z5721 u103 103),Z2071,Z2071⟩,⟨Z2859,Z6831,Z2859,Z2859⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4199 u29 29) u93 93),(R Z7486 u47 47),(R Z249 u14 14)⟩,⟨Z1302,(R Z5130 u86 86),Z1302,Z1302⟩,⟨Z2259,Z6077,Z2259,Z2259⟩,⟨(R u57 Z3015 57),Z6941,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z543,(R Z4325 u103 103),(R Z7670 u47 47),Z543⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5316 u90 90) u103 103),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2502 u110 110),Z6358,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3353,Z7074,Z3353,Z3353⟩⟩,⟨⟨Z811,Z4488,(R (R Z7836 u64 64) u128 128),Z811⟩,⟨(R u53 Z1885 53),(R (R (R Z5533 u29 29) u93 93) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,Z6654,Z2706,Z2706⟩,⟨Z3637,(R Z7235 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3866,(R Z7408 u47 47),(R u4 Z144 4)⟩,⟨Z1134,Z4682,Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5816 u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2910 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z334,Z4238,(R Z7518 u110 110),Z334⟩,⟨Z1368,(R (R Z5188 u86 86) u126 126),Z1368,Z1368⟩,⟨(R u106 Z2282 106),Z6142,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4362 u126 126),(R Z7708 u110 110),(R u68 Z580 68)⟩,⟨Z1712,(R Z5356 u90 90),Z1712,Z1712⟩,⟨Z2598,Z6430,Z2598,Z2598⟩,⟨Z3415,(R Z7114 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4522 u103 103),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1943,(R (R Z5558 u29 29) u93 93),Z1943,Z1943⟩,⟨(R u53 Z2736 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3696,(R Z7269 u47 47),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4122 u86 86),Z7439,(R u68 Z161 68)⟩,⟨Z1167,Z4717,Z1167,Z1167⟩,⟨(R u106 Z2186 106),(R Z5855 u126 126),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2934 121),Z6895,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4266 u90 90),(R (R Z7560 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1391,(R (R Z5231 u29 29) u93 93),Z1391,Z1391⟩,⟨(R Z2346 u110 110),(R Z6222 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3104 u128 128),(R Z7006 u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4393 u29 29) u93 93),Z7782,(R u78 Z683 78)⟩,⟨Z1790,(R (R Z5417 u90 90) u126 126),Z1790,Z1790⟩,⟨Z2639,(R Z6484 u47 47),Z2639,Z2639⟩,⟨Z3501,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z958,(R (R Z4546 u103 103) u126 126),Z958,Z958⟩,⟨(R Z1976 u110 110),(R (R Z5574 u29 29) u93 93),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2753,Z6748,Z2753,Z2753⟩,⟨Z3745,Z7295,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7350 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z4623,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2045,Z5689,Z2045,Z2045⟩,⟨(R u53 Z2817 53),Z6791,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4175 u86 86),(R Z7471 u47 47),(R u65 Z202 65)⟩,⟨(R u96 Z1216 96),(R (R (R (R Z5104 u29 29) u86 86) u93 93) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2232,(R (R Z6026 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6923,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4305 u90 90) u126 126),Z7636,(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1444 u90 90),Z5293,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2467,Z6314,Z2467,Z2467⟩,⟨Z3257,Z7041,Z3257,Z3257⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4417 u29 29) u93 93),(R (R (R Z7814 u64 64) u110 110) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨(R u68 Z1851 68),(R Z5501 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,(R (R Z6600 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3575,(R Z7198 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R Z7393 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,Z4656,Z1079,Z1079⟩,⟨(R Z2077 u103 103),(R Z5731 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2883 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4209 u103 103),(R Z7497 u110 110),(R u78 Z263 78)⟩,⟨Z1312,(R Z5135 u86 86),Z1312,Z1312⟩,⟨(R Z2268 u42 42),(R Z6090 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3029 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4334,(R (R Z7677 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u96 Z1640 96),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6378,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3372,(R Z7078 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),Z4496,(R (R Z7842 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R (R (R Z5537 u29 29) u93 93) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2713,(R (R Z6669 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3645,Z7243,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,(R (R Z7422 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1141,(R Z4686 u126 126),Z1141,Z1141⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),(R Z6875 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4245 u126 126),(R (R Z7538 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1374,(R Z5201 u90 90),Z1374,Z1374⟩,⟨Z2293,(R (R Z6166 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3086,(R Z6978 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z587 68),Z4368,(R (R Z7717 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u106 Z1743 106),(R (R Z5368 u90 90) u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2602,Z6442,Z2602,Z2602⟩,⟨Z3424,(R (R Z7127 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4528 u103 103),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1947,(R (R Z5562 u29 29) u93 93),Z1947,Z1947⟩,⟨(R u117 Z2740 117),Z6716,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,(R Z7275 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4136 u29 29) u86 86) u93 93),(R (R Z7443 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1175,(R Z4722 u126 126),Z1175,Z1175⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨(R u121 Z2938 121),Z6901,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z384,(R (R Z4272 u90 90) u103 103),(R (R (R Z7565 u47 47) u64 64) u128 128),Z384⟩,⟨Z1398,(R Z5247 u103 103),Z1398,Z1398⟩,⟨Z2356,(R (R Z6232 u64 64) u128 128),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7010,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z4397 u29 29) u93 93),(R Z7787 u110 110),(R u94 (R u78 Z690 78) 94)⟩,⟨(R Z1814 u103 103),(R (R Z5423 u29 29) u93 93),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2659,(R (R Z6491 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3530,Z7177,Z3530,Z3530⟩⟩,⟨⟨Z967,(R Z4552 u103 103),Z967,Z967⟩,⟨(R Z1998 u47 47),(R (R Z5578 u29 29) u93 93),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2757 53),Z6756,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3759,Z7301,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3775,Z7313,(R u1 Z10 1)⟩,⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2003 u47 47),(R (R Z5583 u29 29) u93 93),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2762 53),Z6764,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4148 u86 86) u103 103),(R Z7458 u47 47),(R u68 Z170 68)⟩,⟨Z1180,(R Z4730 u126 126),Z1180,Z1180⟩,⟨(R Z2215 u47 47),Z5974,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2943 121),Z6906,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4282 u90 90),Z7582,(R u65 Z415 65)⟩,⟨(R Z1417 u32 32),(R Z5263 u103 103),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2430,Z6250,Z2430,Z2430⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4403 u29 29) u93 93),(R Z7794 u47 47),(R u15 Z707 15)⟩,⟨(R u4 Z1822 4),(R (R Z5428 u29 29) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6510,Z2665,Z2665⟩,⟨Z3543,(R Z7185 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R Z7367 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z4632,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2053,Z5695,Z2053,Z2053⟩,⟨(R u53 Z2822 53),(R Z6803 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4185 u86 86),(R (R Z7478 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R Z1231 u86 86),(R (R (R Z5110 u29 29) u86 86) u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R Z4310 u90 90),Z7655,Z493⟩,⟨(R u15 Z1573 15),Z5300,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6338 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3263,(R (R Z7052 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4472 u103 103),(R (R Z7822 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1860 68),(R (R Z5525 u29 29) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z6634,Z2698,Z2698⟩,⟨Z3585,Z7209,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,Z7400,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,Z4670,Z1099,Z1099⟩,⟨Z2082,(R (R Z5745 u103 103) u126 126),Z2082,Z2082⟩,⟨Z2898,Z6858,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z301 15),Z4221,Z7506,(R u15 Z301 15)⟩,⟨Z1347,(R Z5168 u86 86),Z1347,Z1347⟩,⟨Z2274,Z6102,Z2274,Z2274⟩,⟨(R u121 Z3040 121),Z6953,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4342,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u4 Z560 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5334 u29 29) u90 90) u93 93),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,Z7088,Z3380,Z3380⟩⟩,⟨⟨Z859,Z4504,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z859⟩,⟨Z1929,(R (R Z5551 u29 29) u93 93),Z1929,Z1929⟩,⟨Z2718,Z6682,Z2718,Z2718⟩,⟨Z3683,Z7259,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,(R Z7430 u110 110),(R u4 Z154 4)⟩,⟨Z1156,Z4694,Z1156,Z1156⟩,⟨(R u106 Z2176 106),(R Z5837 u126 126),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2926 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4251,(R Z7549 u47 47),(R u4 Z352 4)⟩,⟨Z1381,(R (R Z5223 u29 29) u93 93),Z1381,Z1381⟩,⟨Z2320,Z6186,Z2320,Z2320⟩,⟨Z3094,(R Z6989 u47 47),Z3094,Z3094⟩⟩,⟨⟨Z599,(R (R (R Z4379 u29 29) u93 93) u103 103),(R (R (R Z7729 u64 64) u110 110) u128 128),Z599⟩,⟨(R u106 Z1752 106),(R Z5389 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2610,Z6466,Z2610,Z2610⟩,⟨Z3471,(R Z7154 u110 110),Z3471,Z3471⟩⟩,⟨⟨Z942,(R Z4536 u103 103),Z942,Z942⟩,⟨Z1962,(R (R Z5567 u29 29) u93 93),Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z6725,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,(R (R Z7282 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R (R Z7331 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4606,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2033,(R Z5654 u103 103),Z2033,Z2033⟩,⟨(R u117 Z2785 117),Z6781,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4160 u86 86),Z7463,(R u68 Z174 68)⟩,⟨Z1186,(R Z5072 u86 86),Z1186,Z1186⟩,⟨Z2221,Z5994,Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z6911,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4290 u90 90),(R (R Z7617 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u96 Z1425 96),Z5281,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6284 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3211,(R Z7027 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4409 u29 29) u93 93),(R (R Z7802 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u4 Z1831 4),(R Z5459 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R Z6524 u47 47),Z2671,Z2671⟩,⟨Z3550,Z7190,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7379 u110 110),(R u65 Z34 65)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z2067,(R Z5703 u126 126),Z2067,Z2067⟩,⟨(R u117 Z2843 117),(R Z6825 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z225,Z4196,(R (R Z7483 u47 47) u110 110),Z225⟩,⟨(R u121 Z1277 121),(R (R (R Z5114 u29 29) u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z6937,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z535,Z4321,(R Z7663 u110 110),Z535⟩,⟨Z1597,(R Z5305 u126 126),Z1597,Z1597⟩,⟨Z2489,(R (R Z6348 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3341,Z7068,Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4484,(R (R Z7832 u64 64) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1871,(R (R Z5529 u29 29) u93 93),Z1871,Z1871⟩,⟨Z2703,Z6646,Z2703,Z2703⟩,⟨Z3620,(R (R Z7226 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,Z7405,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z4678,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5752 u103 103) u126 126),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2907 u128 128),(R Z6865 u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4234,Z7514,(R (R Z329 u79 79) u103 103)⟩,⟨Z1364,(R Z5174 u86 86),Z1364,Z1364⟩,⟨(R u106 Z2279 106),Z6122,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3072,Z6965,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z566 4),Z4353,(R Z7702 u47 47),(R u4 Z566 4)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5338 u29 29) u90 90) u93 93) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6414,Z2581,Z2581⟩,⟨Z3388,(R (R Z7106 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z885,Z4510,Z885,Z885⟩,⟨Z1937,(R (R Z5555 u29 29) u93 93),Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R (R Z7264 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,Z7436,(R u4 Z158 4)⟩,⟨Z1163,Z4706,Z1163,Z1163⟩,⟨(R (R u106 Z2183 106) u110 110),Z5843,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2931 121),Z6887,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4257 u29 29) u90 90) u93 93),(R (R Z7556 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1388,(R (R Z5228 u29 29) u93 93),Z1388,Z1388⟩,⟨(R Z2342 u110 110),Z6210,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3101 u128 128),Z7003,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4387 u29 29) u93 93),(R (R Z7775 u64 64) u128 128),(R u78 Z679 78)⟩,⟨Z1771,(R (R Z5406 u90 90) u126 126),Z1771,Z1771⟩,⟨Z2633,Z6474,Z2633,Z2633⟩,⟨Z3491,(R (R Z7162 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z952,(R Z4542 u103 103),Z952,Z952⟩,⟨(R Z1972 u110 110),(R (R Z5571 u29 29) u93 93),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2750 117),Z6734,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3739,(R Z7290 u47 47),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7340 u47 47),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z4616 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2039,Z5683,Z2039,Z2039⟩,⟨(R u53 Z2808 53),Z6787,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4167 u86 86),Z7468,(R u1 Z181 1)⟩,⟨(R Z1208 u32 32),(R Z5095 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2226,(R Z6014 u110 110),Z2226,Z2226⟩,⟨(R u57 Z2953 57),Z6917,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4298 u90 90),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1430,(R Z5290 u126 126),Z1430,Z1430⟩,⟨(R (R Z2453 u79 79) u103 103),Z6298,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4414 u29 29) u93 93) u126 126),(R Z7808 u110 110),(R u15 Z722 15)⟩,⟨(R u4 Z1837 4),Z5477,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2679,Z6577,Z2679,Z2679⟩,⟨Z3568,Z7195,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,Z7390,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),Z4646,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2072,(R Z5725 u103 103),Z2072,Z2072⟩,⟨Z2878,Z6833,Z2878,Z2878⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4200 u29 29) u93 93),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1308,(R Z5131 u86 86),Z1308,Z1308⟩,⟨Z2261,Z6078,Z2261,Z2261⟩,⟨(R u121 Z3026 121),(R Z6942 u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4326 u103 103),Z7671,(R Z544 u79 79)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5319 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6366,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3355,Z7075,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),Z4490,(R (R Z7837 u47 47) u110 110),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R (R (R Z5534 u29 29) u93 93) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,(R Z6658 u110 110),Z2707,Z2707⟩,⟨Z3641,Z7236,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3868,Z7409,(R u4 Z145 4)⟩,⟨Z1135,Z4683,Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z5817,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2911 u128 128),(R Z6871 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4240,Z7520,(R u4 Z335 4)⟩,⟨Z1370,(R (R Z5190 u86 86) u126 126),Z1370,Z1370⟩,⟨(R u106 Z2284 106),Z6145,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3076,Z6971,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z581 68),(R Z4364 u126 126),(R Z7714 u110 110),(R u68 Z581 68)⟩,⟨(R Z1734 u42 42),(R (R Z5361 u90 90) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2599,(R Z6434 u110 110),Z2599,Z2599⟩,⟨Z3417,(R (R Z7117 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z913 u86 86),(R Z4524 u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1944,(R (R Z5559 u29 29) u93 93),Z1944,Z1944⟩,⟨(R u117 Z2737 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3718,(R (R Z7271 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4124 u86 86),(R Z7440 u110 110),(R u68 Z162 68)⟩,⟨Z1169,Z4718,Z1169,Z1169⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5860 u126 126),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2935 121),(R Z6897 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4267 u90 90),(R (R Z7561 u47 47) u110 110),(R u68 Z377 68)⟩,⟨Z1392,(R (R Z5232 u29 29) u93 93),Z1392,Z1392⟩,⟨Z2347,(R Z6224 u47 47),Z2347,Z2347⟩,⟨Z3105,Z7007,Z3105,Z3105⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z4394 u29 29) u93 93),(R Z7783 u110 110),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1799,(R (R Z5419 u29 29) u93 93),Z1799,Z1799⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,⟨Z3503,(R (R Z7172 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z961,(R (R Z4548 u103 103) u126 126),Z961,Z961⟩,⟨Z1984,(R (R (R Z5575 u29 29) u93 93) u126 126),Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z6749,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3746,Z7296,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,Z7351,(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z4624,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2046,(R Z5691 u126 126),Z2046,Z2046⟩,⟨(R u53 Z2818 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4178 u86 86),Z7472,(R u65 Z206 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z5106 u29 29) u86 86) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2233,(R (R Z6028 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6924,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4306 u90 90) u126 126),Z7637,(R Z464 u42 42)⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨Z2469,Z6318,Z2469,Z2469⟩,⟨(R Z3258 u128 128),Z7042,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4418 u29 29) u93 93),(R (R (R Z7816 u47 47) u64 64) u128 128),Z758⟩,⟨(R u68 Z1853 68),(R Z5506 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2692,Z6606,Z2692,Z2692⟩,⟨Z3577,(R Z7199 u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R (R (R Z7394 u64 64) u110 110) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,Z4658,Z1082,Z1082⟩,⟨(R Z2078 u103 103),(R Z5732 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2891,Z6850,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z269 78),(R Z4210 u103 103),(R (R Z7500 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R Z1313 u30 30),(R (R Z5136 u86 86) u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2269 106),(R Z6092 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3036 121),Z6947,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4336,(R Z7679 u47 47),(R u4 Z551 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R (R (R Z5329 u29 29) u90 90) u93 93) u103 103),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6382,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7079 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4498,(R (R Z7843 u47 47) u110 110),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R (R (R Z5538 u29 29) u93 93) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2714,(R (R Z6670 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3671,(R Z7245 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3876,Z7423,(R u4 Z150 4)⟩,⟨Z1146,(R Z4688 u126 126),Z1146,Z1146⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6876,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4246 u126 126),Z7540,(R u4 Z345 4)⟩,⟨Z1375,(R Z5202 u90 90),Z1375,Z1375⟩,⟨Z2295,Z6170,Z2295,Z2295⟩,⟨Z3087,(R Z6979 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4374 u29 29) u93 93),(R Z7719 u110 110),(R u68 Z589 68)⟩,⟨Z1744,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1744,Z1744⟩,⟨Z2605,(R (R Z6446 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3465,(R Z7142 u47 47),Z3465,Z3465⟩⟩,⟨⟨Z917,(R Z4529 u103 103),Z917,Z917⟩,⟨Z1948,(R (R Z5563 u29 29) u93 93),Z1948,Z1948⟩,⟨(R u117 Z2741 117),Z6719,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,(R (R Z7277 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4142 u86 86),Z7453,(R u68 Z166 68)⟩,⟨Z1176,(R Z4723 u126 126),Z1176,Z1176⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨(R u121 Z2939 121),Z6902,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,(R Z4277 u90 90),(R (R Z7566 u64 64) u128 128),Z387⟩,⟨Z1404,Z5250,Z1404,Z1404⟩,⟨Z2362,Z6234,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7013 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z4398 u29 29) u93 93),(R Z7788 u47 47),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1815,(R (R Z5424 u29 29) u93 93),Z1815,Z1815⟩,⟨Z2660,(R (R Z6492 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3531,Z7179,Z3531,Z3531⟩⟩,⟨⟨Z968,Z4590,Z968,Z968⟩,⟨(R Z1999 u47 47),(R (R (R Z5579 u29 29) u93 93) u126 126),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2758 53),Z6757,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3760,(R Z7303 u110 110),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35892 ok35892)

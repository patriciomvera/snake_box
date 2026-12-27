import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s13155 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140749300269104) (lf 90117) (lf 90117)) (lf 14027399365) (lf 3326241) (lf 112158642536524)) (node (lf 2214797335) (lf 827491) (lf 3359103) (lf 1022413883442593828)) (node (lf 8560118009301034123428) (lf 893029) (lf 126452897923174) (lf 78071499849742)) (node (lf 31339772698647) (lf 8523800679) (lf 112155958018100) (lf 1044931877552914464))) (node (node (node (lf 1105927) (lf 140751984590908) (lf 1105927) (lf 1105927)) (lf 13960323268) (lf 3277113) (lf 131949851967584)) (node (lf 11476967587) (lf 1892455) (lf 95666572099630) (lf 124806918537272)) (node (lf 130304007577765) (lf 7449927727) (lf 94566456148012) (lf 936826793993306126)) (node (lf 172627285393450) (lf 141303956283625) (lf 1117024657037197364) (lf 107764890763296))) (node (node (node (lf 1646761) (lf 140750776664134) (lf 1646761) (lf 1646761)) (lf 101553901350691461164236816) (lf 3227993) (lf 124809065988108)) (node (lf 1368103) (lf 66527500738633) (lf 9060483126) (lf 738672804676943884)) (node (lf 105015105904783) (lf 141303419117745) (lf 1026916379263402030) (lf 1153018271696814102)) (node (lf 1613893) (lf 208914994790460) (lf 131948912312374) (lf 140753058463776))) (node (node (lf 3288473615) (lf 1777753) (lf 3457393) (lf 1022424877619511318)) (node (lf 3288670245) (lf 893003) (lf 1117004866834595916) (lf 936845484885409804)) (node (lf 11879686313) (lf 135256306630834) (lf 1026916381008625710) (lf 1044917583902113814)) (node (lf 15503777987) (lf 3227913) (lf 131948912230458) (lf 140750240399398)))) (node (node (node (node (lf 548871) (lf 1044936275599786040) (lf 548871) (lf 548871)) (lf 15638077641) (lf 3309863) (lf 9150621000632472748108)) (node (lf 5972959257) (lf 1859779) (lf 3473791) (lf 124805576359972)) (node (lf 11745468587) (lf 16175177957) (lf 783720897055146028) (lf 792711605917188110)) (node (lf 66524279136309) (lf 16712130791) (lf 1117004865827602484) (lf 891813885987192864))) (node (node (node (lf 581639) (lf 972891881472720976) (lf 581639) (lf 581639)) (lf 14027382927) (lf 3350935) (lf 1080989263351119972)) (node (lf 12013887651) (lf 108203214782563297027211302) (lf 95666572345390) (lf 1022435875957178438)) (node (lf 129753983303844) (lf 16175194287) (lf 1035922479140782124) (lf 1153049057485979662)) (node (lf 4094074925) (lf 141303956185305) (lf 6442926134) (lf 127556100358176))) (node (node (node (lf 5033271307) (lf 140751447752784) (lf 5033271307) (lf 5033271307)) (lf 16174948553) (lf 3375457) (lf 1022399588314824718)) (node (lf 88858040197222780681601030) (lf 136905372803301) (lf 9060483130) (lf 107756703186956)) (node (lf 8781442908838841073806) (lf 9445818464107209818288) (lf 1026916379263418414) (lf 1153022669743390742)) (node (lf 125907840311491) (lf 210015244697710) (lf 125352782102582) (lf 828752497564123172))) (node (node (lf 3288604689) (lf 12691900407449987383320) (lf 3408249) (lf 1044959918186889238)) (node (lf 7046832169) (lf 13355938164704931299370) (lf 131950455947350) (lf 6174507020)) (node (lf 16174686377) (lf 8121131061) (lf 6442893364) (lf 90166127788064)) (node (lf 5436416071) (lf 3178765) (lf 136347495694394) (lf 8560118009296671146032)))) (node (node (node (node (lf 548883) (lf 127556100358204) (lf 548883) (lf 548883)) (lf 44535388872717) (lf 3244337) (lf 8456503382)) (node (lf 19193397262) (lf 107598678076773038304280612) (lf 94567060111404) (lf 1022418281623388198)) (node (lf 1417261) (lf 15906676909) (lf 1026915279751774252) (lf 104463134588942)) (node (lf 11511308765289750265880) (lf 13872496543863466164312) (lf 126450683084852) (lf 1044936275599491104))) (node (node (node (lf 1630343) (lf 1044953873557291096) (lf 1630343) (lf 1630343)) (lf 1630351) (lf 3227975) (lf 124804636262412)) (node (lf 88253503491431971867082756) (lf 9076870068535266394278) (lf 9060483124) (lf 124809066020952)) (node (lf 105015240155307) (lf 62129454063665) (lf 8855355984270085161004) (lf 972859988789952534)) (node (lf 17248542897) (lf 9445854497302812360888) (lf 8456192054) (lf 140750776483872))) (node (node (node (lf 1171471) (lf 140753058463836) (lf 1171471) (lf 1171471)) (lf 16443449541) (lf 3375461) (lf 1022425976594284558)) (node (lf 8486285992611741450374) (lf 136904835899561) (lf 126452897726522) (lf 17180131340)) (node (lf 11215841098488869093392) (lf 958547) (lf 1026916379263451182) (lf 140747555176470)) (node (lf 15369609413) (lf 17249018097) (lf 112156629106746) (lf 1044925280483508260))) (node (node (lf 14026940559) (lf 191321466445900) (lf 3219847) (lf 124806918242336)) (node (lf 12416524455) (lf 1958115) (lf 131950455947360) (lf 972891874627551244)) (node (lf 3691421747) (lf 16712114405) (lf 8456159284) (lf 972868784883023904)) (node (lf 5973286981) (lf 3162383) (lf 1080990361923141690) (lf 140750240481328)))) (node (node (node (node (lf 13020446854) (lf 972891874627551292) (lf 13020446854) (lf 13020446854)) (lf 100344827939107644646129676) (lf 3522869) (lf 1080989262411497568)) (node (lf 1297089471455625232) (lf 130307497435301) (lf 1035922481355735084) (lf 1022435874480783408)) (node (lf 33538124849165) (lf 7584211047) (lf 94566456131628) (lf 104463134851086)) (node (lf 1414163272303001642) (lf 141303956299993) (lf 1080989262411497524) (lf 118753161871392))) (node (node (node (lf 1384583) (lf 8560181070686570725444) (lf 1384583) (lf 1384583)) (lf 62128917192781) (lf 3244369) (lf 124806381305868)) (node (lf 94569275629730) (lf 1908841) (lf 131950455947316) (lf 140753059471464)) (node (lf 105015240155279) (lf 141303419363537) (lf 1026915281496997932) (lf 7305658333195195957270)) (node (lf 17181376688) (lf 9445854496202495295672) (lf 6443155510) (lf 1044953867785797664))) (node (node (lf 11745239183) (lf 16376332484) (lf 3457383) (lf 124804636344342)) (node (lf 2751782949) (lf 9150634525732254580904) (lf 1026932874287022156) (lf 90166127788044)) (node (lf 11879702701) (lf 2007267) (lf 95665967808558) (lf 891795195766030358)) (node (lf 56630687883331) (lf 3514795) (lf 1117004865827602490) (lf 91265639612454))) (node (node (lf 5838659603) (lf 53332287299617) (lf 3441021) (lf 124809065988128)) (node (lf 15637749925) (lf 1941613) (lf 1080989263955099748) (lf 7305586271203111387150)) (node (lf 33538930286629) (lf 8523817079) (lf 126450682773556) (lf 96761050169376)) (node (lf 7047159881) (lf 3490079) (lf 131949851967546) (lf 7969930285327948841008))))) (node (node (node (node (node (lf 155653) (lf 140749836877880) (lf 155653) (lf 155653)) (lf 14564270277) (lf 3195173) (lf 8486529206778466173004)) (node (lf 3825410071) (lf 843875) (lf 3383707) (lf 1022418281489170468)) (node (lf 1400875) (lf 7315693613) (lf 131950456062064) (lf 140747018076174)) (node (lf 11437512781245968695318) (lf 8523800663) (lf 1026932871938015284) (lf 140749299908640))) (node (node (node (lf 122887) (lf 127550328897596) (lf 122887) (lf 122887)) (lf 15839396045) (lf 3359035) (lf 136347898544224)) (node (lf 12013838499) (lf 57731273252903) (lf 1026916381612605486) (lf 1044959920468590648)) (node (lf 96768634470564) (lf 8523735087) (lf 918828887084318764) (lf 1153040261392826382)) (node (lf 33539064504365) (lf 141303956283609) (lf 131949851967540) (lf 114361960628256))) (node (node (node (lf 109962438246534) (lf 8560262142076933308496) (lf 109962438246534) (lf 109962438246534)) (lf 14027432137) (lf 3277145) (lf 15234465804)) (node (lf 56628003282983) (lf 132506789404901) (lf 112159246352442) (lf 140747554865164)) (node (lf 105015105872015) (lf 9445818464107210014928) (lf 1080959575597154350) (lf 7674674279463350894614)) (node (lf 11953832472922519257092) (lf 208914994659388) (lf 136347495694390) (lf 8560036937906308562980))) (node (node (lf 2214731789) (lf 66526963769431) (lf 3482023) (lf 1022425977131155478)) (node (lf 3825541157) (lf 892971) (lf 112159246762060) (lf 96763197653004)) (node (lf 11879686289) (lf 2007157) (lf 8855473078959908634670) (lf 140747555438614)) (node (lf 1035937878814244998) (lf 3260681) (lf 125351037239354) (lf 936839988132839462)))) (node (node (node (node (lf 155659) (lf 108864402407484) (lf 155659) (lf 155659)) (lf 15638143177) (lf 3375405) (lf 9150666036628746534988)) (node (lf 5973155865) (lf 1859747) (lf 3506559) (lf 1044959919126413348)) (node (lf 11611234467) (lf 16175177933) (lf 94561624293420) (lf 1153018271159943182)) (node (lf 66524279136297) (lf 16645021926) (lf 112158642372660) (lf 936849882931986464))) (node (node (node (lf 1171591) (lf 114361960726608) (lf 1171591) (lf 1171591)) (lf 1958097) (lf 3547567) (lf 1080990362862747750)) (node (lf 8338730055520019054755) (lf 131407277777063) (lf 112159246352436) (lf 124807858061382)) (node (lf 129754184655012) (lf 1958119) (lf 1080958476085575724) (lf 82467398877206)) (node (lf 1564846) (lf 141303956185273) (lf 125351036928054) (lf 17181425696))) (node (node (node (lf 9887652990688889487364) (lf 1044953867785830488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 16174948497) (lf 3408225) (lf 124804099473422)) (node (lf 88859811120682653817520134) (lf 132506789388489) (lf 125353386082362) (lf 114354578259980)) (node (lf 8781505959783715651726) (lf 9445818464106941382832) (lf 918829986595946542) (lf 104463671459862)) (node (lf 15369543875) (lf 25636626550) (lf 1117024657037197366) (lf 8560118002699601379364))) (node (node (lf 5436088337) (lf 16711885001) (lf 3424633) (lf 124805575901216)) (node (lf 7046897705) (lf 1958125) (lf 9060728918) (lf 17180360716)) (node (lf 16174686353) (lf 958565) (lf 125351036895284) (lf 91263491948576)) (node (lf 5973286983) (lf 3195149) (lf 8456503354) (lf 104465416290352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17181425724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 51132727140365) (lf 3260721) (lf 1035953265466703958)) (node (lf 19193315342) (lf 107598678076771388835266596) (lf 94563771711493) (lf 124805710577702)) (node (lf 33538393350181) (lf 15906480301) (lf 1035922479140732972) (lf 972855590743670798)) (node (lf 11511308765289616048152) (lf 13872496543863466164280) (lf 131948912312372) (lf 140749836845088))) (node (node (node (lf 598033) (lf 17181425756) (lf 598033) (lf 598033)) (lf 1958031) (lf 3260743) (lf 15233974284)) (node (lf 95119098552483) (lf 8781695141208057757862) (lf 125353386082356) (lf 1044959922616074328)) (node (lf 97318524510351) (lf 13577312605488510992464) (lf 918828890439909420) (lf 82469546360854)) (node (lf 12752191664) (lf 9445854497302812229816) (lf 112155958018102) (lf 114355383959584))) (node (node (lf 3154255887) (lf 1777861) (lf 3391845) (lf 1022435872199081998)) (node (lf 1035920284480454790) (lf 136905372803273) (lf 131950455947322) (lf 90163980304396)) (node (lf 91882494582086001678942224) (lf 958515) (lf 1035923578652409902) (lf 936853186164686870)) (node (lf 1026932878649893058) (lf 17249009904) (lf 1026932871938015290) (lf 6789194543922755797030))) (node (node (lf 14027202705) (lf 53332555800657) (lf 3375485) (lf 124807723647008)) (node (lf 15637749927) (lf 1958059) (lf 9060728928) (lf 118753430536204)) (node (lf 3959857203) (lf 2040053) (lf 112155286782004) (lf 91265639432224)) (node (lf 7047028805) (lf 3162391) (lf 1117019159478976570) (lf 7674728336952530599984)))) (node (node (node (node (lf 106501) (lf 114355383959612) (lf 106501) (lf 106501)) (lf 100344827939109294114897932) (lf 3359031) (lf 1117018059967332448)) (node (lf 1335331) (lf 9003074085041039229124) (lf 1080958477629521964) (lf 124806381666352)) (node (lf 90673421238059478307651620) (lf 8523751535) (lf 94561892745260) (lf 140750240202766)) (node (lf 172627352576050) (lf 141303956299961) (lf 1117018059967332404) (lf 6174507040))) (node (node (node (lf 1646727) (lf 7969930297422576746566) (lf 1646727) (lf 1646727)) (lf 12396716473473078755400) (lf 3260753) (lf 15234203660)) (node (lf 125355601207458) (lf 62129454243941) (lf 136348502523956) (lf 78067473170444)) (node (lf 131404458762415) (lf 141303419347153) (lf 95661404356654) (lf 1153012774138593302)) (node (lf 4765294659) (lf 7852499005) (lf 125351037157430) (lf 140751984590880))) (node (node (lf 95667176464518) (lf 48934106488855) (lf 3457387) (lf 1022407285433204758)) (node (lf 3288670247) (lf 9150666052579047833768) (lf 1035940071326973957) (lf 91265639432204)) (node (lf 11879702697) (lf 2007219) (lf 1080959575597514798) (lf 936831192039817238)) (node (lf 12027664485213765386246) (lf 3383707) (lf 112158642372666) (lf 140748628918310))) (node (node (lf 5838921751) (lf 1585320401323098192) (lf 3473789) (lf 15234465824)) (node (lf 12416589993) (lf 7584194661) (lf 125353386295396) (lf 1153003977508569102)) (node (lf 93091568025198314593337380) (lf 8121147495) (lf 131948912001076) (lf 936845484885409824)) (node (lf 13490512069) (lf 3211553) (lf 112158642454604) (lf 936845485690978352))))) (node (node (node (node (node (lf 548869) (lf 936853188446388280) (lf 548869) (lf 548869)) (lf 15638012101) (lf 3227941) (lf 9150611993433217990732)) (node (lf 5972893719) (lf 1876195) (lf 3408255) (lf 1022425978070679588)) (node (lf 3959791659) (lf 893005) (lf 136348502573176) (lf 1153011674090078222)) (node (lf 11437512780695877238806) (lf 8523800631) (lf 1035940071326974004) (lf 101159096746016))) (node (node (node (lf 188423) (lf 17180622908) (lf 188423) (lf 188423)) (lf 15839371460) (lf 3391803) (lf 8855473108646722584676)) (node (lf 11476983971) (lf 108203214782563847118798918) (lf 1035923578652311557) (lf 17181728828)) (node (lf 1062946280693907620) (lf 16175194343) (lf 94564442914860) (lf 1044913185855602702)) (node (lf 4094124085) (lf 141303956283577) (lf 136347898544180) (lf 118760007204896))) (node (node (node (lf 1006739467) (lf 1153040265822011472) (lf 1006739467) (lf 1006739467)) (lf 16174948557) (lf 3277149) (lf 127558583386124)) (node (lf 56628003266595) (lf 136904835916005) (lf 5771837445) (lf 96760244731916)) (node (lf 7010555477762724118670) (lf 9445818464107210014896) (lf 1116988373152989230) (lf 828744800982728726)) (node (lf 11953940561512800755716) (lf 208914457788476) (lf 8456503350) (lf 6789194542823244169252))) (node (node (lf 3288473613) (lf 12691792317210438467608) (lf 3252619) (lf 1022435872735952918)) (node (lf 7046766629) (lf 909355) (lf 9060483158) (lf 140749299908620)) (node (lf 16174686381) (lf 991349) (lf 3892756532) (lf 1153049058022850582)) (node (lf 1646665) (lf 3293449) (lf 126450683084858) (lf 1153040263003439142)))) (node (node (node (node (lf 286731) (lf 118760007204924) (lf 286731) (lf 286731)) (lf 1679437) (lf 3457325) (lf 1080976069211586636)) (node (lf 2214780943) (lf 57731139018789) (lf 3539327) (lf 140752723410980)) (node (lf 11745452195) (lf 16175177901) (lf 918828887084269612) (lf 828740402936217614)) (node (lf 66524279136281) (lf 2039929) (lf 136347495612468) (lf 972878680487821344))) (node (node (node (lf 1237127) (lf 140751448555600) (lf 1237127) (lf 1237127)) (lf 1712271) (lf 3227973) (lf 1117024657439916144)) (node (lf 1351717) (lf 135805324288199) (lf 5771788293) (lf 1044959921408114758)) (node (lf 1433647) (lf 1958063) (lf 1116987273641410604) (lf 104463671230486)) (node (lf 12819308721) (lf 141303956054201) (lf 126450682773558) (lf 936856480001851424))) (node (node (node (lf 9887797105876965343236) (lf 140751984623704) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 132505178579089) (lf 3490145) (lf 1022407284896333838)) (node (lf 96218610196643) (lf 132506789388457) (lf 126450682773509) (lf 118753161641996)) (node (lf 8781505959783715618958) (lf 9445818463007429755056) (lf 95663283453998) (lf 972859988790181910)) (node (lf 13758963909) (lf 25636626542) (lf 131949851967542) (lf 7674728330355460833316))) (node (node (lf 5436219409) (lf 16644776136) (lf 3449251) (lf 124805710135328)) (node (lf 11342766245) (lf 1941731) (lf 126450683084805) (lf 12751437836)) (node (lf 8855234388183685070992) (lf 958517) (lf 131948911968308) (lf 104464745021472)) (node (lf 7047028807) (lf 3244301) (lf 1035953265466703930) (lf 96763197751344)))) (node (node (node (node (lf 1335431) (lf 140750642249788) (lf 1335431) (lf 1335431)) (lf 51132458639373) (lf 3309873) (lf 1080990361923141718)) (node (lf 6509830169) (lf 134705812644005) (lf 1026915282100977708) (lf 1044959919260631078)) (node (lf 26941055082509) (lf 1080994217999302828) (lf 1080958476085526572) (lf 78071500079118)) (node (lf 16711622825) (lf 13872496543863466033208) (lf 136347495694388) (lf 12751175712))) (node (node (node (lf 79791760605869320014184452) (lf 140753059168360) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 130855843971214) (lf 3342663) (lf 124805575901196)) (node (lf 125905424130211) (lf 9076843046387410583718) (lf 126450682724357) (lf 140752723837016)) (node (lf 105015240155303) (lf 13577312605488510992432) (lf 1080958476085887020) (lf 140747554947094)) (node (lf 17181425848) (lf 9187586568371679461560) (lf 1026932871938015286) (lf 1044949469739221024))) (node (node (lf 3154239499) (lf 2007257) (lf 3457381) (lf 124804099964942)) (node (lf 1035923583015338118) (lf 136905372803241) (lf 136348502523962) (lf 891802890870751244)) (node (lf 11216124826914795094032) (lf 974899) (lf 1080959575597203502) (lf 104463671722006)) (node (lf 1630279) (lf 3162371) (lf 1035940071326974010) (lf 8560081975002093977638))) (node (node (lf 114361021636750) (lf 53332555800609) (lf 3391869) (lf 124807857881120)) (node (lf 11879653541) (lf 1859755) (lf 1035953265466703877) (lf 127550328897548)) (node (lf 3959873587) (lf 2007269) (lf 6442926132) (lf 140748628738080)) (node (lf 5973352521) (lf 3227927) (lf 126452293746746) (lf 882802290162434096)))) (node (node (node (node (lf 303109) (lf 140751447654460) (lf 303109) (lf 303109)) (lf 130306155323589) (lf 3408183) (lf 125352782102624)) (node (lf 2617548835) (lf 9003074085041039229092) (lf 94567060717612) (lf 140752723509296)) (node (lf 90673421238057828838834188) (lf 7584210991) (lf 94564442882092) (lf 891790797719519246)) (node (lf 172627352576042) (lf 136905775456441) (lf 125352782102580) (lf 127550328635424))) (node (node (node (lf 1384593) (lf 936857580318883910) (lf 1384593) (lf 1384593)) (lf 12396644407632368042000) (lf 3342673) (lf 124807857881100)) (node (lf 125355869642914) (lf 66527500755045) (lf 9060728884) (lf 792711602964119564)) (node (lf 131403519221903) (lf 141303419314385) (lf 918829986595897390) (lf 6789194535126662774806)) (node (lf 13356277955) (lf 7315628093) (lf 126450683002934) (lf 127550328897568))) (node (node (lf 1140973581) (lf 12618104419557713788950) (lf 3285391) (lf 1022413882503069718)) (node (lf 3825541159) (lf 9150666052578913616040) (lf 1035940073541779532) (lf 140748628738060)) (node (lf 11879702673) (lf 2023651) (lf 95665968119854) (lf 1153035863883120662)) (node (lf 98531217821732469624815622) (lf 3178761) (lf 6443155514) (lf 936853187238428710))) (node (node (lf 84023517546404981246148614) (lf 1585320401323032608) (lf 3506557) (lf 127558583386144)) (node (lf 15637815465) (lf 925805) (lf 1080990361923141637) (lf 792711602964267022)) (node (lf 11363716797751741530148) (lf 8121147479) (lf 136347495383092) (lf 972874282441244704)) (node (lf 14564270279) (lf 3244321) (lf 1026932871938179148) (lf 1153035865627951152))))) (node (node (node (node (node (lf 90119) (lf 104465953423416) (lf 90119) (lf 90119)) (lf 14564335817) (lf 3260711) (lf 8855473095452583051340)) (node (lf 3825475609) (lf 1892579) (lf 3441023) (lf 1022435873675477028)) (node (lf 3959808043) (lf 892973) (lf 783720896652492844) (lf 1153012773601722382)) (node (lf 1515577) (lf 7986667575) (lf 1080976068271767604) (lf 104465953128480))) (node (node (node (lf 319495) (lf 140753058463804) (lf 319495) (lf 319495)) (lf 1712327) (lf 3522875) (lf 9150666049822886068324)) (node (lf 12013854883) (lf 108203214782563847118798886) (lf 1080959577141149742) (lf 140752723673156)) (node (lf 129754184655018) (lf 1974511) (lf 1026915279751823404) (lf 140747018567694)) (node (lf 4094124077) (lf 136905641238713) (lf 112155286782006) (lf 12751437856))) (node (node (node (lf 2885787659) (lf 1044949469739319376) (lf 2885787659) (lf 2885787659)) (lf 14027432081) (lf 3318163) (lf 17181728780)) (node (lf 56628540203047) (lf 136905372803303) (lf 9060401210) (lf 4026793996)) (node (lf 8781505959783715651750) (lf 8892402629997261095088) (lf 95661404373038) (lf 8560117995003019984918)) (node (lf 13758931139) (lf 210015244697710) (lf 1080989262411497526) (lf 8560081973902582349860))) (node (node (lf 5435957261) (lf 12691900403601495359512) (lf 3375481) (lf 124804636835862)) (node (lf 3825606697) (lf 614443) (lf 126452897726550) (lf 12751175692)) (node (lf 132503030833297) (lf 8121131109) (lf 112155286749236) (lf 104464610787360)) (node (lf 4899528773) (lf 3326217) (lf 131948912312378) (lf 140748629180454)))) (node (node (node (node (lf 548875) (lf 12751437884) (lf 548875) (lf 548875)) (lf 51132727140421) (lf 3211569) (lf 1117004866230616140)) (node (lf 19193397270) (lf 107598678076773038304280644) (lf 9060728837) (lf 1022413883576811558)) (node (lf 95669055742114) (lf 15906676941) (lf 94564442865708) (lf 1153022669206519822)) (node (lf 66524279119897) (lf 66527500640313) (lf 125351037239348) (lf 101161244229664))) (node (node (node (lf 1368199) (lf 118760007237720) (lf 1368199) (lf 1368199)) (lf 1958087) (lf 3342661) (lf 124804099325964)) (node (lf 55528894341157) (lf 9076870068535266394310) (lf 9060401204) (lf 124808529150032)) (node (lf 26941189316623) (lf 1974385) (lf 94566456180780) (lf 936831191234117654)) (node (lf 17248542905) (lf 136904835801273) (lf 131948912001078) (lf 107758314094624))) (node (node (node (lf 9887797121270329483268) (lf 1153049062452035672) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1080978823225868432) (lf 3514795) (lf 1022424877082640398)) (node (lf 783718705347707014) (lf 136904835899593) (lf 126450682773511) (lf 6174277644)) (node (lf 1450033) (lf 974965) (lf 95663954542638) (lf 82469546590230)) (node (lf 15369576645) (lf 210015244697710) (lf 112155958018106) (lf 882795693092667428))) (node (node (lf 11879456911) (lf 6510321741) (lf 3187075) (lf 124806381305888)) (node (lf 11879653543) (lf 1941675) (lf 126452897726560) (lf 108857825738764)) (node (lf 1466419) (lf 7852564533) (lf 136347495350324) (lf 936839987327189024)) (node (lf 5436416069) (lf 3293453) (lf 125352782102586) (lf 104465416552496)))) (node (node (node (node (lf 1597603) (lf 108857825738812) (lf 1597603) (lf 1597603)) (lf 100344237589254090412032012) (lf 3424565) (lf 131949851967574)) (node (lf 6509830161) (lf 128108474179749) (lf 1035922479140667397) (lf 1022425978875985968)) (node (lf 33538393350157) (lf 1957999) (lf 1116987273641361452) (lf 140747018305550)) (node (lf 16644513960) (lf 141303956300009) (lf 8456503348) (lf 114354578489376))) (node (node (node (lf 1187975) (lf 7674737355146901635140) (lf 1187975) (lf 1187975)) (lf 1712209) (lf 3457357) (lf 124805710135308)) (node (lf 125905692565667) (lf 9076870067985174806694) (lf 126452897726516) (lf 127558583386204)) (node (lf 131403519221927) (lf 13577312605488510795824) (lf 94566456492076) (lf 1153011674626949142)) (node (lf 17181425840) (lf 9445854497302006923448) (lf 112158642372662) (lf 140751447654432))) (node (node (lf 9961448974183116652550) (lf 2007237) (lf 3424615) (lf 1044959917650018318)) (node (lf 1384489) (lf 8855486620552901755048) (lf 9060728890) (lf 972867685371379724)) (node (lf 11216124826914660876304) (lf 2023669) (lf 1116988373153038382) (lf 140750240268310)) (node (lf 56630687899719) (lf 3416479) (lf 1080976068271767610) (lf 8560118003799113007142))) (node (node (lf 5838675991) (lf 53332555735073) (lf 3416479) (lf 124808529051680)) (node (lf 12416524453) (lf 130857723248810) (lf 1035953267681312868) (lf 17180622860)) (node (lf 1466530) (lf 2023543) (lf 125351036928052) (lf 828759092217905184)) (node (lf 7047094345) (lf 3277079) (lf 1117024657037197370) (lf 1153030368069730352)))) (node (node (node (node (lf 565253) (lf 118753430536252) (lf 565253) (lf 565253)) (lf 129756332400836) (lf 3424567) (lf 1080990361923141728)) (node (lf 11208532131) (lf 9003074083391570215076) (lf 918829990555516974) (lf 1022435875017654328)) (node (lf 97318390292645) (lf 8523735143) (lf 1026915279751790636) (lf 1153030365788028942)) (node (lf 1414163272303001642) (lf 136905775325369) (lf 1080990361923141684) (lf 17180360736))) (node (node (node (lf 1646737) (lf 1153040265150922822) (lf 1646737) (lf 1646737)) (lf 12396716473473078755344) (lf 3424599) (lf 124808529051660)) (node (lf 125355869667493) (lf 66528037642341) (lf 112159246352438) (lf 140747017928716)) (node (lf 105015105904807) (lf 132506789224625) (lf 95663954493486) (lf 792716003963699222)) (node (lf 124258103099587) (lf 208914994790492) (lf 125351037239350) (lf 17180622880))) (node (node (lf 2214731791) (lf 12618104419557713690646) (lf 3375473) (lf 1022418280549646358)) (node (lf 7046766631) (lf 909421) (lf 1080976069815566412) (lf 882802288551657484)) (node (lf 16174686383) (lf 2023603) (lf 9150611976940543574062) (lf 1153040261929697302)) (node (lf 15503794375) (lf 3211529) (lf 126450683002938) (lf 104464745463846))) (node (node (lf 1237126) (lf 1585320401054597152) (lf 3539325) (lf 1022408385884373028)) (node (lf 15637881001) (lf 7584194605) (lf 126452293746693) (lf 78069352366094)) (node (lf 11363716799950764785700) (lf 8121147447) (lf 8456192052) (lf 96763197653024)) (node (lf 15638012103) (lf 3277089) (lf 1117004865827766348) (lf 972874282710007856))))))
set_option maxRecDepth 524288 in
private def p13155 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7b41f0491584a20d82489c0ff032d24461b080a301750a5614a80ba921f0ebc0cb490d87da012a485c04500ad24261e4890790da066220ac0f5017508fe22d803507ee105403e801103b508ee2178392806708ec019823e888f07ec2234619813a02c2133c45b04cd14d62c98619015e14d2482c31705ed110e1bc83ca84cf110c133490382e2060a480c07b030523fe1bc885e91fb02bc1b7829091f7069443248f986460f3247bc3a1055d23d6084812691e7042417b4531860a14c2478c237046923be063888890bf217c1df48ed87120ada2b1c3230ac517360ba85cc91d706942d14531860e14c2474c36d0b41239e08281a7110d2396217839491c70c4c470c10902b2049a46fc175111123760d2854291b70d9423645cd82e215ea0cdc175033516be0e382588adb17342d78425034a15b246cc48507ae0efa46bc30106d60efa46ac3130445234e11288d1821622a2467c2610721233644583c091970c5417b48c982e60694460445d89061174463c20b04d923061e088b1033522f60e18429006922d602d8234839b073412c48a18f761ec412d87348297052c0a6810d01a520fe20483e488bb0c3c22e47e58f821eec1c7879282ab0f9420481548907074412c43f380fa0fcc1ee4477861e2282237c15d02b6010a236c26f060a0efa230c30f08c111ae07a80be88cb03f416b446382c60584021446186ea11760e8862a88a70f94204815680a7041c0d0401380a6004a227c7e5054620fa223c1bd03c5004e00983dc87bf006c1ef42a785060a9a147c30d11810a06140828e8163007405841c3803e070a025c01b0095013600d804c809f006c027407d804a01f202bc02300ad032e01380ca8193009c06441c5803e07120eec02903b9076e01481da887711dc229441b8906106a203c45d080d104e22e84128867117421d443188ba10ca216c46508590fd623283f4885711942184419885610621fcc44f07f10ba623182e8887b118c230442f88da11aa20bc46d082d10a6214842e886b10a421e4415885210d2204c44708290f9e2238408802711bc009403587ce00d21f2c3e500690f761ee8034912704a4056829285230a04148429385020a4a0b3c30d02cd0f5618588bc826f03bc09b42db81fe0b6a067c02f019d034601780d081a700bc06940d5805e03520f1c03103c502ae14580aa837f0a240df42b7850e0ada02dc02b00b501fe016807e853b0a1414e42b5850e0ad2159c28705650ac614382b0855f0a1c157429f850a0a7a14dc30905350f3e017889280270f5400942a7863e0a9a190c32107020f3a0b3c16711690ee63d7828d0ed10ede1db8357077123161b98360917b0c9c1228348916b0c9c45a488386d60c041e04423850e108a20fc38700f611b420f8182881b118c2064865820e2192211c2c7071222f21aac3c111060d521edc3db0845230e0bb83609183059409548bf81b21a521efc03507be013a45ec32505610a6e142837105920a6a22ac46308a90f8623283e1006910e621c803487e711bc1f9452f834a149228cc519034a14ba1efc3eb07bd1106220846511770ff404c48b988da107a238c46508810fc623783f0854b0e0418f823503aa0f3c22b82a487d711c41f548b78496010a45ac24b069122be13482ab806a0aac221443987c2119421c440588ca1012038c071008522b60b581690085067608281a7033922ae0de825891130e1c4554481890215f221fc46d087d15be0398042884f10ac21344818b4a15bc28b83130b120c342d0831b11120f1c240848308e622b4457445988c611622b7c5a50ade120c2398105034e0be41e0834f06a60dac0cc859b084e0c2421585a1091a22322b7c1a708460414443856e86ab120421183c906aa0662459c32f07a522c643a8472915f0be41df83c506d6069c2cd83110a2d22b61378594915701ec0c248a9838e0062453c245046922960e3822491470814021445b855600d2174c45b05d111d6186889c87af0f5c23a43db87b611cc1e048a183a2087a44dc89b087d1136189812687b30f64226489f870a0f2244ec32705ed226e23684869133065c0dc4897877e222c44ac381063e0f22154c2830551224e143828b01a1224618383c088af115c243488f85120a2c00c443788c610da22fc85708bd223618d83c89117220c240445788da115a444c3850add221e0ba8198910b05d40d04883890611ca1f1c191006a1084155c45d07c504de01782ab026e0342440c0ed013e02ea43fc02f01de04d4067478190fe1ddc075878090ff039c074879090fb069c212413f827e0294087487b805e03c40214001801a000407180b085b708241d5833d05b5100e238840290f3065402148778412010a43ac483084521ce0ba8385034221c643683c88c570a1414d46078c0e18aa42ac8570891185603d808e8c0f17c430a83db08e62154303485b85c60662303c85b0c0d185624083cb07061852312c36d060e06a41e0460787860f0413782f90602181c312886983a20892212c86907b611cc430842507ae1214437c3cb079a0d3c16f83c090c3066c1a9886090db1214435c477084921a6211848110cf066c1aa83ca90cb05cc0cc4863850202bc1494861833a0b8c1e0485f88e621761ed84810795216e0d2859e90b30d9418283c090af120c240485586da167a429c3850795) (ReplayFast.packedGroup 6 0xefc17e85f1067a088239fc36d0af1187e0e081d110c617b22a1c3831119150605481768a0f043439f423f81d608fa0c5c30903150aa61c082a889230c0c47e444582ca111206ac0a501a9111622682f312fd0cce0d5883286330c6419941bd837a074a219c32704690b0e18d8332831b08ac17b418b864a0b0a0c2c37f030a0d944c9898f034a062c0c684450a1906360c58185071a11744c781a513260d941bf84910a220c0442f818d0a2a10cc0818107111e252c1948506881f0d1c10f82b9081d062e1b2818506fe11140c5898f034a0dfc0f8854108d30c441428974866b0dd423081d10572233c12c4271860a217a0c5c271131e06941b2818506fe062c180833508d2161c29f8541932a14f229fc30d02ca23d2234c93b11c6150c0b2844d020610ca0c5c18b088b0c1419ac26f10bd062e49d818a84e30dfc0c28365119a0634499848510d609bc4c781a502ea24ec0d0818b02060a1418881f10e7e14f20f8c1d112c906364998487085e187c13983908317160c4718540830b2664499848507ae25044cb899902ea0dfc4998487117206140c5848510d624ec0d081030b1e260429f4185804e00940c2418b86ca23344998487085e122422a831b06fe0cd44ae861f08d20e444b1806d031a062c0f8844504e126664c781a50b2626640b2830d11ea266a4cec88f0e7d266e4c781a506fe265429f4999931e06944cbc9930a1d265608384329327069c4c742d586d20b524c8c26104b10e461b38390931f0dfc1b28982931b0cb40a4498382ea0b8c1e089831309262e01e8196823f047c09082f6931306e443f81b4930f0c94159493b864624ea0e4c30f0032072410f49038312240a4c2c2e30699260e23982e510ea221a0bec2d5053a05f24bfc30b02ca25fc1a24981850a0c4439f41e78636079a4bfc165089a2594147810b052d25f629286250ae925ee17e83be886705d421983ca919b0c6c466443b857e10ec234443390da068211ec433047925e6179812692ef0c2431542a9863e0aa2432c1a510c925d6084873e92e722040a44959864e09141a3424d849a21ea432c95910c9256e194895a85870b0c1a3497186160914111496f848a23522fec3050bf91fe613b87f88833106423f496d83ee0f82480c38712010ed61c482ae86bf0d6c1af83b481a3027c06848c3802e230a39fc32d05ed1c26384808d0e7d248617d892092d70bac10f42b1858a0e2415847158e2a1e6c046874e853b0ae4056829c92570bcc45a429f853e24ac05c496982ca259e186834892cb0c4c112496385f60afc22a843d08d2083c1994961878222c4443495f90d606824aec2bf047708ec499433586360bec49982bf0669242623982e51211256e084830d05ed24a61e0888b10a523ee312888b11f110561898929082a049a46cc91b116223ea16ac18906fe0e4a169c2d305a90a9614182a4919b0bf446c41e785fa2332001c1eb000506ee0f381ba8197037c06548f7850e23da002c029000921c61c28870847f022c11f494f83f2253a49fc379127d11761ba845c913f0c6c44f494581f6251214bc0f9052d0a5607c8294921f03fc487461981b21862234c2fb08d122fe17688be855b082c156490b80ba242a298c2fd0a61120e1ba8482854f0e0415340cf81da033a498c023126121c6438888691b3236444f48cd919a227a4acc42708fe0f0a484c87503310b8e16f82e31211255e07d804287ef095c1b0423f871e0642001c02904b608fc002800307ee01f24aac025010a0f824a9c371053925461968234852f0a5c05d494f81d610b604583e083870c341a34009803e10b41f080090385104e20983fe90ef03f443b494d864e252e18582f6929304cc4a3c06f00b5251607b8122829b00fc1364145829a0bcc0a2485588f61154149427f911a215413f494390a618541fc848a92830bf448d493f86ca0d3249dc10710e504f609e81e2922f011402e804c825707f4021412382460bbc095443181fe010a164c2c906120d121f3c029122d0f960518176837700a40dd88bc83b7111c09ec32b056104ce099813d05ed032e01381ed05460f941f380ca800b10c422d800503b521de039887683e3007c0f8845a917f0bd4094893d024d1a2e49d88bf0d15064e22d838f0842064a49ec2850516105249dc0e501be19fa214c1fd0851187e17d861e926b0a1414589348cc700a4012866292730a1414580f9017510a6143828903c5071610081d2806b00d421481c4926f20fc0a8493581ee02ea499c31b06f20f22498c02500fe1bea155c2ab04c924be0538176925b220449683110c5524b604f80b892570a7c07c862a92530c4c094446986ce11a247bc38911ee0d821d2c39b074a0d82472c8e5090d249e0b28344924b03dc05f4343864a0b1c1a1434d919a0f1a1a5c34d05d60d2a45dc3e111750e4615f8390852305e4148440f83820a020a9c0e900ca012c0a983eb081d10ee21d839092470f241728198819f027c067461f86360de415f861f07910cd619a8488847708ec2434921857e0a4421d839288d30afc140443b887611a248fc30f0449247615d8280866b10f419a491b86da06941e0445f88be0f1a428c2a310a1187e22f83328c0f181c30f42d585aa010a479c32d11e524660788196855b0ab40f1484f80e6093a227c44f109d23ce18988f2922f)) (q (ReplayFast.packedGroup 6 0x10a079c209067d013e0c88253009d036603785ec81a703fc451405784b60992027c0d3051206441428939040a074c02b82ed0446119419f861b009e1a6434d8681011209d4079811301b21a3a089c205067e1a6414380f300fe1a3c32e8027088e08a434b404f80fe06440698205050a0a240e9893905da088c126811300ae0cfc30d8465041a0a1c305844705e219943438115009e0fbc20482d70d3e055c0a8832f011a04b41d9805b0ca50b5e14382db0d69093619f8285050e035c2e580e101b60b5c341824d0cfd0bc633182f1022a1a2432d868504ea08a2178c66307be013c0f583eb0d560fec13a80988227015c0698191040a0bb4142828903a6088c320864304ea044a114c1eb0bed044e0c88205067e18e449c863501c2015c044861b08ca08a431783cf0c76044c155c09908260542114c05701120644102833f0c3608a431e802903d622ea069c07f03220bc410082850512074c17a828b0bfe034c20a80bc81a7015c02f82870322111c2ef860b0cc6119406986450c82190c318863d0c6a09d412d80e50555034e0c8846500ae017c14282890402074c10682870516245c1f683e101ae034c34545ff850e06442238057050a0a2c2f885ff117e02f230dc06900c618e22efc5df0d5207e4356460b8112020433245ff88ca198c32b86530caa193431786490ca207e4044827501ca018c2fbc25b055517d62fa86aa85e317c40c882f1050a0bb4144822303a607ec11a4465803a006c31a405780ae17c432540578322015c33a8227050a0a240fd81d305da088a02bc1910bee015a1e7c12d025e0f3c31b442d85e208d219fc285050e0cfa1f4c1eb0859015e1428287051219dc10081d30c66083400d804500ba01341f683e907e2015c09685ff079e19b4097866f067f0cfc23245ff8cfa17fc12986788bff07b4011894f0ce224d433580e512aa01fc32c45f783aa014417888f08beb1ac412d8666832301fc0c886608be70d6412c4191832219ca1a0c341109d101e103826c832302342f8864e8193020c0c080c90322101c21045f18056223a2f6c13900b50036006804a8bd3046430c40c981ba0604064434586ba0a141438359068a0ec22f2c2fd060218a2079c287051603cc06945d58baa19d22efc1ed03d61aca2eac66d054619f22d8c30106d6215446b457f8d721a9c146868c8ae315c40d285b08a3314640d481a70afd172e07180e70d01170e19f81b882af039c034815687c70c1413783c4871f0e3c1f144578d1a1a7408a8646879f03cc1e743b3850a0a1c01f803d05ad0d161d9820b08c90bce17782f3068901c610380708553225422b82a88b5b1efc42682791091168613b82751089165644a811a876b0c9c018802b114d0b1616383b485630ac418882c5019e254a099c13300b514a61e5886d00a504ae018812a878717dc294848507ae0f0c0d285a0878713441e1888304de189c22e860a8a5314a43164579815e05fa2a9c1a7020a0c8e1918354878723a41e1452990a6172a170c41702fd086e23983c4842f086c170821685b30a1c14282d889a31344180861b060a17fc17c886889a317a429486230bd2134417285c3110e109c23f848d10dd1346311855308e6215c26883c88aa717a448d859486ab0d542a98353120d154e1e4834f06a914a60d2859489a30e142e144cf85fa0f02266c3851245067e1a9819e89231c443ca844b811a1d2a1edc751011a1c5a0ccc3db033110ee171898512120f021dfc70f0e9202343c9419d834e067445888828727089c0df43358616087a199c30d124d0ca60d3834c8633217422842c1835606da15dc88b079909c618d83cc84770aec18c41e3870a260a0c7c329129506361bc823a82df07f40f1411b8bca133c266816f06c60dd41b985ed0af217cc180818d0baa17d41bc85df04c609c44b28529015e18940d488fb08f611e449f8455081a10bc172831b092204741ca811b058201940c7839284e317940b783730be6177c13185f506f206342ea83750bda0d8c0e0843b12e217c20c6c5e506e617cc13782710be905be2f284d1066617c40b78529031a042c084855300320cd42ea823904de0efc12c826104f615e4225836d07ae11b21dfc5e504de072c2f688d708e6215c47c85f4866b071c4b2418d82de14a426883350baa2354189888f03190cd619985f102de14a417e85e5047209bc19a85ed06d6235c23d847d08aa10f41ec83bf066e053c09180ad052607044c8827a877f0c6c2fa43358bca08e417e8285062215e41b6846d08f610f4093814f120a0cda0b7c3330be217940b785d5047215e413781a9103601fc116871482df134444783330be20bfc0b7836106ee15e4312847310ae22342fa416f82de15e41b68625035211ec23c8455082e187c0bf8225015e0c3c2f6433389a20cd419985d5111e253419a83330baa13441df840f91a225921dfc5f5066a154c29488fb0af10cce2f285f504de154c47c848507ae236c2f983d106650cd62f284d10652057c1df85d504de0c1419a85f50b5a0e1442f827106d617cc16485ec877f0ca4185888f129604344528018866b0f442f983650bea0de40af832904e217541df830b11c611ec23c852908aa10bc18383350bda0914207427186ca0de4138439382aa039c074839288c3090c02143bf91ae17b423081d10e7e) (q (ReplayFast.packedGroup 6 0x1036109820f0d910f6e1ed879e879f10343e04299879e0a6417b405f80be018c35f44cd8f261cd40c0877480c301a403044c5866220d2260c92f02ee02a40a4412f807609b2061c77f0e661c043b9878f025e030a07ec06f01f90b8617087ee893300943ac441385da08921f8c8a9037d07ce012841281cf07cc42340e587e2039c3e280e50fd110b624c87b28083010413642e185c21c62214c429085904a617682f5025112fe1758978896b0db42cd44ad834e144a254c49b03a5129e0d2852c837f06fc00c41f383e607b441b447b88c606ca036c47b00d9104e0148412894b070402788ca893f129424f43f181ce0fc2252c081010e1cf4198874688f701a423d406d88f601b403286ca83fb07f413644a384da01040cb432983d20ca224ac49501c603ac3e844a1900a1d4c0c087dc893f0204043874289370a2446144998efe0cc43de4497804a125a155c0690555039e07480e101ce035c3e543f187e2035e06b892d08150fc607180eb0f8d0a363bb83310f2100d600e828d03e600d21a0c3f10681125e01480270e7112563e480e510110c5e18b876681df00bc077449384621fda247c71b0f5602343ab419381d6064a1f8c3f1121511ee23d806300d61b8223dc6c500ce1dea232c4650dfa0174362447788ee1fe43ff447784f209d43fd446580c6017c35e443784ee1ff221ac70b0f0602343a042c386360b0c1c0845e80eb016403a41fb806207ec0214415882a09dc13c884a882b211c13a88428827008c37c406180c2019435d41bb804a06ea206c765011a1ca20c9c1f903250dc618883710c55102e205840d01d2036c3eb440d88161f4c06f87e88817037407580e70fa9102604f887e880303ac4b6400783de001a100c201049d0fce08483ef850a0c4417b42d7820a0b5a1f4c87510ae05d426640af815e18921f1c3070aa50f7e08281a710e101c6015807087bb080442743cf814202e20ffc03103fe10c21d9c7ad042a1b2a1cac041049d0e061c28381070616f21c8c173072109a60fa8268872305c42d44323912a1642190c119051a0afa0b6c03f008205b218bc7a9051a1e82178c5a702e215ca15fc2bf0a4d0b9e1b681a503c50afe29c851106da06940f1851e8577039c45d423986c209640e0804e843306241bf839483af0afc2a140ed863e0c6c2b14057810a07ac02b4055834a0152068c0ed01a1068e00e801b03ae1b4c24984c5034612b210bc6ef0db60a8c37a41d98602085a0ebc01b003a1b5436b825b0d8104761d781b8820f08e426d830503ae076427e801f009e006c00e84ed04de0aec23d8437081a0864173811d092e256c083811a857708e426d826f060a075c1e2423983b213f4122830b03ae087c0e884f5060208e427f811b0522114211cc01d003e085e1b5829283b307640eb821683b3076426d826f09d9085e0ec84db05fa006c00f83c508f610dc10b823909d9075e0eb811a842309bc2d841d98236075c00f804f02360bf40ec849711e6041e252810709fd076600d801d034e041408e840b081a21d423d80c883af069425a41bb810a17da0cfc19f03761fec10887f483770854178419f8dc61b8410786de833b0aec267418d840e15ba064c307033d031601483e881870374064400f86ce003a03cc36d10c901361b38920801f0de44ae4003810a000a004c01f0375001e108800907da0134003800f064501de21a8401013101561eb886b02e6216c48d4013805600c4009823512a20c5c193832b00aa13c425384e90c0e0c84243848511720f5c03b888309f211dc1f184de80ef0e0c03b807906a623bc2b64079876611b423b84de80ef09bc1dd84df11aa126c0c684d280ab00c4015895100aa128417e84c911b212c202ac02b00620ee40098951046a0c5c02a8077112a122422a848507ae11b403c849f098624ec25f407985fa0e0410f81c1123a11dc46a8495031a132a03bc01300aa00c4015823506560c5c27383830a8612141eb846d09ba235424c818d023501560098031005608d4195834f00aa13bc446848b07b20dac03b84f708ee137202ac353002600c4015895100aa13942508321090e22e447784c080ab004c02a834f111a122c1ec836d095601de11c826f07210156018802b002625441b5847706a60d3c2518529099500863b18727011a1efa009c01309c6235423b849d09f6067426b4013879e0cac28083270a060cb4254848f09e608e4275826f006200bc010802b005a1d6c3f1883d0e4201dc03c80c50186075c0ec805500250f3e015803104690ee617582348767235c27c419181b620fc0c84391805600b43ad8721011a09f21aac6cf0f6608443d7434d834a10920cfc105034e067c1e0423384660bda1a0c01b00ba0f7219fc20706810ca60f781f710710c961be826307210b8609787de815f068c0b980af06de0b8423c40fd8086255c07e83b08647007c10881ef11790bc610987f285b70e0c1a642c5864a0b12083c10706450b5e0d38354857f222c4bd429190ea215c433426586d611b20bdc18902e205ea126c02507e508a61dc87bc840b05cc0d28984837b07ec0de4191825e05420c6c3070651045615f831b06020de44468489127e063422a8290822704540c88067022619da0c8c11500ba044c116864a82af013c0e085f2822b18cc089c06300be17c431740ef81de) (ReplayFast.packedGroup 6 0x181c1e18205089e09d43f240a985fe117a04ec003048e090c013822b0152089404e82ef020e21e402183d3099e0b02083c1b90a3e0f4a054c2270456000c1238243004e087417b810701520b02083c10710f20f4a083c1b3035602a608683f0813b0e4c00c408f8036085c083408581da0f32001c027045a08ac11381470006052c03f822d044e08ac11b8085036e06cc1e9839b07560abc054853101da0e041e3848509160f6404781df0139023e26f827c8007009c03f822d028e089c11582370356023c28f83dd040200f4001833b03be0082001c4c1118a0e241bb851f071a06bc1cb80030153146438a851104de1cac030c5fb00f616da001c3cb090a14c404e84c1025a01840e582990032068c08680ab0182000a04ec3d710d60f1443083c104de0db42b940038796122c1fc83d90912116429881df04f6217c001836d05860a9c2cf4061890a0f5c435853103e602fc25281a3027e01841e28861110609bc2e9406189160f6403081df013a09ec08b8148811f023c1e9833b037214640ef80a90261052e0a8851f07ba08040db81b3007a0e6c1d582af0295054604783d30369023e4c58395032d02160b6884e800707e403081f3022e1e040478085000601ec133411783f209d404484950e120f841aa8411032605e40a881170db105263de8725011a1d82001c1f9010a000c22d8789084208fa0a3c027045608b403f81470292070e28f83dd036e06cc091839b07ca23120a4c3d3091d051e0d5814582b2042409183ef12e502f6125824907a202f2078c1ff105209dc3d240bd90f20edc01fc33d0b8500a60e981bd007e22d2013c971004e00a2045c1b9011606da013c16902d6009c02182490a0206c40f081fe81430afc0d381a90aed00a601481b70a0206e4045c22d0492092c193843110f60bcc0a481aa80530f440138327011600a405085130a3201d405e81af028d02f603a8513064e0f440d980a905ee05040ea81c30236069425640a1867a08b4124824b0672028402180bd01e206bc0a240298116009c014810f035e07fe417882b04f21e9a087c1ab036502a617c80a508ca1202052c36511fd00a619383d1067a089c116824904960ce4050810f00fe02a40528043056602f40d7838b05c20d841fb83750052137c114414783fe24640a341ff85ee0d1c08681ff01a606fa045c0270116078627281df84de077c2b981a90a45077e0d281a70a19075611a81df03c2010c00c810d099d070e1938235054a075415c82a9068e0304177814881170c9c1e8833d044e092412583390086028405e81af10f60acc2a0838b04720fdc1b18375038609bc045849c838709bc2998295062e09d441840bd836604fc08040a1814200640e580bc805315842a48551030a157a013c16512de070c2288111065e11d408580190396009c3f6879b103e09e4044806910360cf4113822d104600a407481f908a6006c374402789ca0cf411682490496009a045c35706c60abc045847311060f0430185830ba6181416f837b0229022e42b82910b29009e0b2811100fe0a3c03080430a2222044a287790f321bfc36387850ed61e740fc801b0116009a0e1c45104ae11d44ad810b0032072c14b81c304b2070414780ad0b6217bc2ce80790ac10a5e23a810b0032072c1e881c304b222ac0e0828f015a220414b85b1130e14cc182835b06ca12d21adc85f112e0e0c30941c382160d5c1ad83f7038511460b2845084af059412b8451836e256c0d54295852a069408d82bd0bb1095e23a810b0032072c12b826f0bb606942c541cb86ea072c12c425788ea042c00c83d108a2095c0e142958b120af42c241c3864e05940df8227051e0a540e1445188ea042c19382591156070414780ad052e2204159826f07760ef4299829308a2215c44a84430c1114ce2c181a50ba514b61c183850b71149e272851286770cec41245018a0216b228fc37304b1063e086818e8897251c03f844b0e21144e40f879b04f2206a272c4e504ea09dc40c451184ea1d3404687128a0316843dd82730f6d13fe1b985ae89cb1e6413987968677208413a879e86730ce419d449d8b1614cc27285da806b013c01a80090d090f561938245093a0f5227ec61d0bc606142df44fb8c42179c0c285c081c303a407080db0f8513e619c896a8447088c19c82f6841f013c10a820f0c7d129e34486a101c6013c33d8643094e001c35744f7809e070420944f5890e13c620b857886770cec17b44e98b2e13a429b44ed8796121443583d712fa0154064850e840f082c103834689d30d94272c30702e604140cc44df8eaa023438c432986521dfc03286ce865301a403186e281cf0ca407344db8416081c1a544cf819a0522262c37906d2214c0c488e4893b252411a4205908221443f3419d820a127209dc30b12b103f601580fc826304c409d82f680cf1dbc0c0872e800f019c003419186360672013c027032104561b6820481870da408a409d8ee6030c04e876889331dd439d808d0e0d1036262882c805300a4011871c876701a403587fa81cb00a424c40d781ae03921aac745011a1c32175c3b306a9051e17582ef028d0ece20683b2851b0a343c544a7810e02043a2425f87060f1c44d825e87470e8c1e9445f86360e0422f833685ff0bec17f82be84ff0e0413f44658352129a030c06108c9)))) (q (q (ReplayFast.packedGroup 6 0x44c0278287051200240b786ad0cc600d2013c4f70116009c1e880a5111d022e0ab85f10851009e053835d06b20ec417682f5024e009c04540a7823a055a045c2f505da049402781c1050a022a013c28b004d029601d8037049d028615184e6811f07e44aa408b8afe115c15f4089807600e416c4085810a19c40418658810b0204043865e80bf020c043873480671e1c0c0876c803f017c01986d0803b007c00e87ce80f30cc4120407789a2165c2b481850ae901b61b784f480cb0da410c405d859e073c1b84057861e07441ba829e809b220c1e08307057d01260e8891e808f09ac237402380460d0201ec40d0fe100ce02f805d0e05009e07b80b8801f0b341658042800b0e9c1ce83608007055c0078003004e01fc076881f0f361d3c4078715011206ac116823101b2050c1d9881b102e1fb43ec809903ea096c06d800507fd009e00b8111004e003c001803d0a3e070402381ab025a056419683f3028a048c0a180ad0066207c3cd87ed0fb2022406d82aa808f0e340e1882f0f4e1bb4415808900c61104134403d87a61efc42680890dee01fc03187630042026411883fd108211c402b40338b6203e2013c027065e003c00180ed103e1e6c044803d041a091440d806b00ee00ca01ec003004e03b4007807f101e1c540d581390115009e007800312b611d40858019004e13444b781cb007a02942f5855d00f2165a01ec3010bf900a61e88342804f0c9c1e880bd12d1003e007800301da0124013803d0052011c026403d8052011c0d5402792e2120c00180ed00fe00f401381b3036e088449283d3074a0e6c1d5806502ed00f64b88483000603b401484ff003206ac28382f901420e441b6803d118214d40c885ea805303b401440498006003c076807f010a023c053804d02ba0cb40ad806d0092065a036c15b065a05740da83d30093147c024806d03f60c540998234814f03b40af804c811f000c06c81b101da0f6a032c0a703b6068c3f5874b101a1b9c405881100ca03840fc81ba810b000c007808501da0284047852d09d9023e2f585370b8a0414298836d12c102160078003011602140db408b864e000c042808b03720d2c1a480ff011e147c0cb408f811e034c1dc80590355021607683d10053134405a80f0801f003c00bc08511a9003e001800f02b20cb4234895b0212048c0a28233015a0f9411882f90052005c01ec0a107220db40bf84190781005e1dd80fb002e03e2014c51f037e0f4c0598898802f07041fb829306ee0c62007c07f000606ac014800f02c2058c4a38463009a00f400b404d88961e5200bc3bd077603ec07c848f019a09c41e984890a3e070c22a81c103f624ac1dc8892801f005c1de800e8053059407781b3128a065a00bc123097e01340148016809b147c1e986eb102a08542e884250c0100f61ba81cf04b1003e09184bf001e00a60e580b70031003e05680f9002e147c26883d30372061c066800f009a0df43084017837a00f411a8029002e016a01ec1c50402005e00b803d017503ee2f581a50b2d03e62f181a50b1d03c627485ea81df05941e881b681db03b40d4852e81db15d40d3850e819b179c2c988d90ab502d61bc84ec81570db40b98198814315d42128596813b03ac1f34091849222da013c245036606dc01383d2811f06f40c58446810b019c121846280cf0c4c469844c80930dcc1ee8258804f091c12188788007000c2808027035e0122013c0270006019a023c373039a11ba013c047000606cc013830f039206ac086899c804f000c02388d50a02149c013810f07a601cc46a82ff09fe0dcc28f8519003207340e0827100ea010c24480cd08aa02841b58293050202b415c810080e715b428c8853090a01cc0d481a70af501ce28a80550a5501b628f81cf08dd019e0338500808f000c280804700cf06c4024c0f103fe09cc13a87a2808f000c0138047021e14041e980750a3e072c0e78019008602d406682d10201011e0d9810f015601fc0018027008e012418a899d028225440de851e80930cb409685270a020444091814511020f94028823111ee01241cb807280930214205849700da02442b8804903f2023c146842d04e6019a024c40b092e01b4076801b00921dc43c681810e610246205849700da09c424583f9013a07e4048808f88ee022413a808f126d027603680ed0036012413f83310ef9012623b849f066224dc0f6883a808f06cc08780ab00fe000c013856d065a04b4280851f038206f44a880510282050c17b849705f20c540888123015a0f9446288f7072e181c2058049008e0212024c60d042218a2023c28300da214c18f848909160fe402381f9012211dc0448275011e114a023c0ed008e054c04e40478092011c17440ab8006009c05540ed8de21b3413b86f281570f4c280409d88ee1df2042c4150f6a1ef413987b880e70e8407c8910800708b4001809d00e6021407d8460810b027400180270456089c121813109060214039814f046e21dc23180ef08de0edc159833b020e045c28c408584860f4c0d88227045601fc039823710ee118c077846f06be11ac05582b30206053c0428519089603b2098c003044e0fc2076c7950e5a1db43c381810ae102160428487117203b417e845e81db03b4303856d0b9a21cc2aa88ef0bc1045e0768085091210f417e8336820f) (ReplayFast.packedGroup 6 0xc0401c811b0656034c2a182db03ae121c45c842f064a17642b982f1000601ec444894307120dcc13081830182037404b8277012a126c050804f04be05e415b8009044e006405187cc8073176c07885d306d602042e8832f0542034c01d81d7091210f405980388103176c01b85d90ba2034c13180de806f175c2ed8853006e0f4407885d3090a122c1eb83f911ae174403f80d300f6185413b81b901021d72078c0f10bb203cc2eb8327005d03ce07980d30236176c18d82fd065e15cc1b682f100760b6c24381a91172148c23488ef005103ce07885d901a60cac2ed831b05fa15cc1b682db0352148c23482b081e317442b980f10a46189423c842f00ca098c06940f18ae606241ba831105e20d940788487082e10bc0be40f190a6176a077c3ad000503a6290851b069a142a05dc5e5060a01243064079885e105c16a829d00f1015602a841d017503861c482b48017002c48640df8ae613142d340db8a6e0336268851d030a1492064c5bf0b9216ac06485b5019a0db42b540c98b760e0c1e5848510d60f5c0648013057d0336236847310ae0a4447c8271034e15242e3853f057d008601080d9106500560b4804302d604ac2194007802a128413b80068117150404540bd87a60012059c277128502b60ba8385019902160d2800481030654042400f86ea003a03cc36902f5013e128804e80df01bc056406b81be1c3a01bc16b02d200dc034c26b005900de1e8816b00d200dc1db406982d600ac135800280a7014c0d481a50a35014e0298564801f073c0078976800f1f7c3aa8181100d00163758825000e20843cf827500c6006c03f8751010200941ed8813045a036440e806b042607d40348803000a209c074843900f100163cf8063003601fc3a88081004a0014489892f071a1f6c06d88ae800f20943cf807f000e09dc40e822d07b5001e3758253102a006c03f87510f3e020401283db102608b406c881d00d607bc003806901d2200c4878826814b1b0c35f808d0da102461b68365006900a62ac80290a9e14ec2a68263098a151a014c5590a9e00a42aa8271090a0f5c29d836d0c4a11b428480130a9500a62ab854f064e15642a38853090a0f5c017855104ca00a42a5402f87a20a6c0e7802f0591005e199820912d1004e0098016808f004c023400f8026003a042c0130121000e009800280cf004c1f84057802611ea021c013031900de00982d28067004c23740318026118a017c013115900660098018805b004c021402b802621e200ac0330e59004e018802b005a004c01780b3006e091401d8489087a08dc00a8057010a0bf4033811b0476132a033c2fd005a00bc00980b3046e0d34033823b09650216269834d097100ee2a180bc805700bc0168013014a0f44015826f010a0d34255403985f608ea01bc037005900be016802f006f12bc1a684c6805f00bc018c02d09620d34264402f805e00b401a834d09a900be01683830026101c01b8031005e00e401d826304560384077824f08ba0f4c16e82b3089e12dc1a6811a81df00b40098245010a110c242826f00aa12aa070c02d002608dc13d885d089102ce1958031005e23b2042c4c304de1322033c02d069a12da016c02d010a0f44033405783e2015a042c50509e6004c11b808506ca0ed4271846d04de11f41ec827b04c613aa042c3d30059020e04180e0805b004c033824509c613cc137802b805600b40104067802608ac01b803b049e140c042810300ce067426b408585fa12f404284d6800b001448940678626022a029c1a70a1500d6029854501660f0c2be84810b4a0c6c01a88e10a2d014e03385890b4a13442be88f9090a21ac1eb846d06a6014a033c0b307860c7407785170b4a16341c183c911aa08dc1e182fd0976122421e8337029e019a077c57d07c61692059c5a50afa02cc2a2853f10fa145a059c4d10afa169405983e311f2145c242844507ae1624236834f06a614a2059c4d1090202cc2c4826f060a16941e9858d004e0e0c2be81030796217c242835312bd02ce2be83d3090212ec2d280b310fa103c28b4069810e01a415d40e181ba0604126406b8f0601fc21a822d0ffa03bc03580e1100210dc04c86e507fe084c11e40ef83d2124a035c06b045a1ff2070c08100fe1d0206fc70703021bea05bc07b017500a6122830b07a200a405b84470669034e2fd85b30b9e0b9c2c040cd85c60fa410d40bd912a181a05dc37f1205009e013889c800b009c00240b9804e063a05bc02707a902d601384748167009c11140ad804e04ca055c027023d029e01389148143009c462408b804e0bda044c02706c101e60fb8078810b0694055404f840612a201ac30705ad009e0138287111e00bc0188089006a19ec2ea84ef04de13dc26e4035809e07042098085111e022c015802d009e00d410a8631011a18ba042c88f004e04bc042408b911e009c044802d0cd200ac0468656810b009c0448031005e00b414386b70d261aac2fa80a0806b009c142828709c2137415e84d8804f009c0458157014e0ea4447802f015a00b4042893d006a083419f820f094d02b605680eb01be1a42056c6a301ba1a52053c02706ba0d6404583b101e6029c0ab802b0851029e013835d06b2022c1d88157041622b41a2408b82ae0eb41d789350252013c14286a50d72191c190868c806b)) (q (ReplayFast.packedGroup 6 0xa006c031000a06ca000c00300620014000803b04d900060188005002a0034001803b0026000200ac003075e0002009c01300550046004826f000f00540038011015e005c003801101da00541b7853703c603a2008c023002e001c2b485970a1e009447380050042109c008848d0645008e03b8007002e036c0d38015060613441b3802302e613c423c40178062001c01381a5002e13441a68032804f00c400b8076804b0c6c01a8568800f001c2f584d1002a00940618076804b001c012801b8006006c0028027021206ac25181b2804b001c2d485eb002a0c04268836501da24a2003c5a90aea05c42f58015000e0014010801701da149403680110b29001e2d485eb002a009444f848908aa07640e080070a3d00962d4857502e217ac00a836b113e079c2438179117224042ee40158052134400a84fc801f003c01640158052134403b8391002a06942d485dd0312000c130806508ce106c480401580ee0e44012801506ea13441b28039007a16a403c84791122216401780cc807b0de41b2843a807301dc26880338c2217142f580b7083a21ac0cd40258066165c01285ea8067134403b805d072206942d485dd03120de4446841f090d00a60148032806b143c1ef8574805300c40144033819218742c782e70bc500c60038002805f07c40044007805e001c1d4890f0001001e017837304d6001c0238033073e00ac0448059006100ce0178007008e00cc0178007008e00e4115822d098200d201cc007005e011c01c81430002016c1f2810100ea01a201cc007005e011c018803580b60002018c32d0981001e0178373006200d402d839904d606ac24d892f027a0384019802f04d606ac02b805b125e01fc0a78947092203b40298519000e08dc19f8049015100d60d581b4806300bc1b9807f04d60e7c07781ab006203f4247403181de06542478071007900be45984a3000100960d2805c8013002401782fd004a162c1b688c8805f0094004802f004202142c5402f804a183c00485b70b16018402a40178042005a014c01f005d005e002801f007200a400b804f005600fa012c00900be0b9c0c28035004a227c2438485091622e443583f90006034c03d88df110a24ec04980c1020614f4028804713190096004805f05ce061401a8031004a034c0608853090e22e446f40318012017c1738185006a161418f83df0a1a012c01880d50a7a031c0d580210fc1017e004834d0acd00ce0db80ef0365008e04883c08023008c008803280b70e6402d80888023089c006400b91660042002c00b0009017619780bc801f003c0024017802e001202dc32f0745009e0138004805f00bc002404f86660012026c0b9000900fe01f8004809702d4002404589f20012021c207000900ee26d80048073259c002403782760012019c2c5000900c629f80048053059c002402588460012011c2c7000900861e88004803f0c9c002401b861a001200cc30b0009005618480048027092c0024011848a0012006c34b000b003400284fb078500362b6807f000a0f0c1e9800d04c601ec3b1875f0e6a09dc203875c801b00141e1856d0bc2061430b4005800a17e42b6885309160fe424283d7090e10fc2f0807b070e179c03f8615002206ac3aa826f04ea00dc12e801306a201cc00640118bf215b4429848507ae15ec1b6862508da14ac4718036800b15b4002801111d6066a008c0050176109c23f891b0b450016002856d05ce164a002c42500e615b40ba8853090a21ac0d082e507ae0b9c1c28005002600441328598800b0c4402e80490ada005449d8005006623d200ac2e7015a161c13785928023161c08a85d6801b0f0402680490a6100060dc80010369002e001815f02d6016c00a400591ba00a2000c07f000203d400c81b1035a0014088815902c604840118011011a01bc005801f014a0f3c06780eb0036009402f849900d6003438f812b0e4607e41c7400d8036027406583ed0019002e0118011011a06c4002815900020484088801900be01bc00f80a5019e1264018803b0e461c7c06e801b004a07ac12d808307c2002a008c1b1000a056401180010242044400c805f01ea06b401086d100de006c00f8703008a012c1f6842b07ea00e43e080310f76010c03e801100761ec40f580c503ba037415080d10ee9010e450803b845e02aa018c20b006100e601280eb0802023c3db80430f75008e0d8873500020014361806300360484088801900be01bc49886fb008a012c1f68023013e1cec06e80388047000400280ab0362006402f87350002001436180630222048403786fb008a012c1f689310036008c01cc3e103ca00c2011c0eb01ba1d9409b873a800b06ac0d88139026a0574096801900be000407a80050df61b0c39d80dd004607940164005836204e409a8001000a06b401c802100a500e6046806b00a5008620484cc800306c40028001007206b402981ab026a01fc2664001803206c4002803b02f2013c0438039035a01fc04080d90932029401081190bd2142c000840500d602641f6826f122d020609a81aa809f03640d8801e807706c401d80d90e0900ee03f808d0e6d0006002817907f60fac201803b0002186404d804b13121b7201dc17901c602c201cc159035500660d681b100fe03641df40098b4e176c1c280f10ba60dac04085d10636) (q (ReplayFast.packedGroup 2 0xc020814d001606bc002800700fe06ac00d812d065207f4203825304aa231c00780e701ca067c17580d7017e025400e8154801700c4000800d00420014001801f0356004400c800b043e00dc026808b038e029c1568066802700c40008021000a0064001825304da0114021400d80620004010800d0946) (ReplayFast.packedGroup 0 0x31002600240008021001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13155 : (runProg 6 (evenMask 217) (s13155,get4 s13155 0) p13155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h62 h64 h74 h78 h91 h94 h96 h103 h106 h109
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u109 (R u106 (R u78 Z2381 78) 106) 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u111 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u110 110) u125 125)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u103 Z2429 103) 109) 111)
  have u107 := (R u111 (R u109 (R u103 Z2438 103) 109) 111)
  have u127 := (R u111 (R u109 (R u103 Z2441 103) 109) 111)
  have u13 := (R u77 Z599 77)
  have u69 := (R u109 (R u78 (R u77 Z634 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z635 77) 78) 109)
  have u80 := (R u78 (R u77 (R u74 Z679 74) 77) 78)
  have u70 := (R u78 (R u77 (R u74 Z683 74) 77) 78)
  have good : Claims4 f s13155 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7684 u64 64) u110 110),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u68 Z1857 68),Z3475,(R (R Z5692 u112 112) u127 127)⟩,⟨(R u4 Z551 4),(R u57 (R u53 Z2512 53) 57),Z3880,Z6354⟩,⟨Z1018,(R u62 (R u53 Z2758 53) 62),(R Z4708 u127 127),(R (R Z6942 u80 80) u110 110)⟩,⟨Z1349,(R u57 Z3010 57),(R (R Z5354 u90 90) u107 107),(R Z7432 u80 80)⟩⟩,⟨⟨⟨Z88,(R (R Z7762 u64 64) u94 94),Z88,Z88⟩,(R (R (R Z1972 u70 70) u101 101) u110 110),Z3585,(R (R Z5849 u112 112) u127 127)⟩,⟨(R u65 Z843 65),Z2613,(R Z4228 u112 112),(R Z6518 u110 110)⟩,⟨Z1115,(R u53 Z2819 53),(R (R Z5101 u91 91) u127 127),(R Z7023 u110 110)⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z3089,(R Z5412 u90 90),(R (R Z7453 u31 31) u80 80)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7829 u64 64) u110 110),(R u68 Z173 68),(R u68 Z173 68)⟩,Z2056,Z3727,(R Z6010 u70 70)⟩,⟨Z917,Z2680,(R (R Z4344 u91 91) u112 112),(R Z6750 u70 70)⟩,⟨Z1169,Z2905,(R Z5202 u90 90),(R Z7237 u64 64)⟩,⟨Z1712,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z5490 u91 91) u112 112),(R (R Z7488 u64 64) u80 80)⟩⟩,⟨⟨(R u4 Z340 4),Z2242,Z3829,Z6202⟩,⟨(R u4 Z982 4),(R u53 Z2724 53),Z4504,(R Z6823 u70 70)⟩,⟨(R u96 Z1219 96),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z5302 u127 127),(R Z7288 u110 110)⟩,⟨(R u103 Z1803 103),Z3353,(R (R Z5555 u93 93) u107 107),(R (R Z7604 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z7728 u110 110),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u68 Z1863 68),Z3505,Z5699⟩,⟨(R u4 Z564 4),(R u121 (R u117 Z2550 117) 121),Z3884,(R Z6386 u110 110)⟩,⟨(R u117 Z1053 117),(R u117 Z2780 117),(R Z5059 u93 93),(R Z6978 u110 110)⟩,⟨Z1398,(R u121 Z3027 121),(R Z5360 u90 90),(R Z7437 u80 80)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7782 u31 31),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u103 Z2010 103),Z3613,(R Z5859 u127 127)⟩,⟨(R u65 Z854 65),Z2639,(R Z4252 u127 127),Z6634⟩,⟨(R (R Z1127 u70 70) u94 94),(R u117 Z2836 117),(R Z5110 u93 93),(R Z7036 u64 64)⟩,⟨(R u62 Z1518 62),Z3095,(R (R (R Z5424 u91 91) u93 93) u112 112),(R (R Z7459 u31 31) u80 80)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z7839 u64 64) u110 110),(R u1 Z182 1),(R u1 Z182 1)⟩,(R u103 Z2062 103),Z3758,Z6034⟩,⟨Z938,Z2703,(R (R Z4396 u93 93) u112 112),(R (R Z6785 u70 70) u80 80)⟩,⟨Z1178,Z2909,(R Z5216 u91 91),(R Z7247 u64 64)⟩,⟨Z1744,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z5498 u91 91) u127 127),(R Z7518 u110 110)⟩⟩,⟨⟨(R u4 Z351 4),(R Z2268 u42 42),Z3859,Z6226⟩,⟨(R u4 Z989 4),(R (R u53 Z2736 53) u61 61),(R Z4608 u107 107),(R (R (R Z6844 u70 70) u94 94) u110 110)⟩,⟨(R u96 Z1226 96),(R u57 Z2950 57),(R (R (R Z5320 u90 90) u91 91) u112 112),(R (R Z7407 u80 80) u110 110)⟩,⟨(R u4 Z1825 4),Z3372,(R (R Z5569 u93 93) u112 112),Z7641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7739 u31 31) u94 94),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1937,Z3547,(R (R (R Z5801 u107 107) u112 112) u127 127)⟩,⟨(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),Z2582,(R Z4128 u90 90),Z6406⟩,⟨Z1076,(R u117 Z2786 117),(R Z5082 u90 90),(R (R Z6992 u31 31) u94 94)⟩,⟨(R Z1419 u32 32),(R Z3073 u64 64),(R (R Z5398 u90 90) u112 112),(R Z7442 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7789 u31 31),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u111 (R u103 Z2021 103) 111),Z3645,(R Z5962 u70 70)⟩,⟨Z885,Z2661,(R (R Z4288 u90 90) u112 112),(R Z6674 u110 110)⟩,⟨Z1157,Z2878,Z5134,(R Z7197 u80 80)⟩,⟨(R u96 Z1641 96),Z3100,(R (R (R Z5430 u91 91) u93 93) u127 127),(R (R Z7473 u64 64) u80 80)⟩⟩,⟨⟨⟨Z281,(R (R Z7851 u64 64) u110 110),Z281,Z281⟩,(R u106 Z2176 106),Z3775,Z6074⟩,⟨Z966,Z2707,(R Z4404 u93 93),(R (R (R Z6792 u64 64) u70 70) u80 80)⟩,⟨(R Z1203 u32 32),(R u57 Z2917 57),(R Z5229 u93 93),(R (R Z7256 u64 64) u94 94)⟩,⟨(R u106 Z1755 106),(R u96 Z3308 96),(R (R Z5525 u93 93) u112 112),(R Z7562 u110 110)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z2370 u14 14) u42 42) u45 45),Z3868,(R Z6306 u80 80)⟩,⟨(R u68 Z1004 68),(R u117 Z2742 117),(R Z4660 u112 112),(R Z6869 u70 70)⟩,⟨(R u57 Z1239 57),(R u121 Z2974 121),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z7418 u80 80)⟩,⟨(R u4 Z1833 4),Z3382,(R Z5577 u93 93),(R (R Z7659 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z7754 u94 94),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1949,Z3570,(R Z5839 u112 112)⟩,⟨(R (R Z784 u14 14) u32 32),Z2605,Z4172,Z6474⟩,⟨Z1093,(R u53 Z2807 53),(R (R Z5087 u90 90) u127 127),(R (R Z7005 u31 31) u110 110)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3084,(R Z5404 u90 90),(R (R Z7448 u80 80) u94 94)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z7801,(R u68 Z162 68),(R u68 Z162 68)⟩,Z2044,Z3691,(R Z5982 u70 70)⟩,⟨(R (R Z911 u66 66) u90 90),Z2666,(R Z4300 u90 90),(R Z6710 u64 64)⟩,⟨Z1163,Z2893,(R Z5182 u127 127),Z7220⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z3104,(R (R (R Z5474 u91 91) u107 107) u112 112),(R Z7481 u80 80)⟩⟩,⟨⟨(R u103 Z317 103),(R (R u106 (R Z2183 u105 105) 106) u110 110),Z3789,(R Z6174 u80 80)⟩,⟨(R u4 Z973 4),Z2716,Z4492,(R (R Z6802 u70 70) u110 110)⟩,⟨(R u96 Z1210 96),(R u121 Z2932 121),(R (R Z5234 u93 93) u127 127),(R Z7274 u110 110)⟩,⟨Z1779,Z3337,(R Z5529 u93 93),(R (R Z7593 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z506 15),Z2472,Z3876,(R Z6330 u80 80)⟩,⟨(R u68 Z1012 68),Z2753,Z4680,Z6910⟩,⟨Z1299,(R u57 Z3000 57),(R (R Z5335 u90 90) u93 93),(R (R Z7424 u80 80) u94 94)⟩,⟨(R u4 Z1838 4),Z3465,(R (R Z5583 u93 93) u127 127),Z7673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7696 u64 64) u94 94),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u68 Z1859 68),Z3489,Z5693⟩,⟨(R u4 Z554 4),(R u57 (R u53 Z2518 53) 57),Z3881,Z6358⟩,⟨Z1023,(R u53 Z2760 53),(R Z4720 u127 127),(R (R Z6945 u64 64) u80 80)⟩,⟨(R Z1364 u31 31),(R u57 Z3011 57),(R Z5357 u90 90),(R (R Z7433 u64 64) u80 80)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7764 u94 94) u110 110),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R (R Z1974 u70 70) u101 101) u110 110),Z3589,(R (R Z5851 u112 112) u127 127)⟩,⟨(R u65 Z845 65),Z2623,Z4232,Z6526⟩,⟨(R (R Z1123 u70 70) u94 94),(R u53 Z2821 53),(R Z5103 u93 93),(R Z7030 u64 64)⟩,⟨Z1505,Z3090,(R (R Z5414 u90 90) u127 127),(R (R Z7455 u31 31) u80 80)⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z7835,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,(R u103 Z2057 103),Z3729,(R (R Z6014 u70 70) u110 110)⟩,⟨Z924,Z2693,(R Z4376 u93 93),(R (R Z6763 u64 64) u70 70)⟩,⟨Z1172,Z2906,(R Z5204 u90 90),Z7242⟩,⟨(R Z1734 u42 42),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z5491 u91 91) u112 112),Z7499⟩⟩,⟨⟨(R u4 Z345 4),Z2248,Z3830,Z6206⟩,⟨(R u4 Z984 4),(R u53 Z2725 53),(R Z4512 u127 127),(R (R Z6825 u70 70) u110 110)⟩,⟨(R u96 Z1222 96),Z2946,Z5303,(R (R Z7289 u64 64) u110 110)⟩,⟨(R Z1815 u107 107),Z3355,(R (R Z5566 u93 93) u112 112),(R Z7619 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7734 u31 31) u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u68 Z1864 68),Z3527,Z5702⟩,⟨(R u4 Z566 4),(R u121 (R u117 Z2551 117) 121),Z3885,Z6394⟩,⟨(R u117 Z1056 117),(R u117 Z2782 117),(R (R Z5073 u90 90) u91 91),(R Z6981 u64 64)⟩,⟨Z1403,(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R Z5362 u90 90) u127 127),(R Z7438 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7783 u31 31) u110 110),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u111 (R u103 Z2011 103) 111),Z3620,(R Z5865 u127 127)⟩,⟨Z859,Z2646,(R Z4268 u90 90),(R Z6638 u110 110)⟩,⟨(R (R Z1128 u70 70) u94 94),(R u117 (R u103 Z2844 103) 117),(R Z5111 u93 93),(R (R Z7192 u80 80) u94 94)⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),Z3096,(R (R Z5425 u91 91) u93 93),(R (R (R Z7460 u31 31) u64 64) u80 80)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z7844 u110 110),(R Z249 u14 14),(R Z249 u14 14)⟩,(R u103 Z2066 103),Z3759,(R Z6042 u80 80)⟩,⟨Z941,Z2704,(R Z4400 u93 93),(R (R Z6787 u70 70) u80 80)⟩,⟨Z1179,Z2910,(R Z5223 u93 93),(R (R Z7248 u31 31) u94 94)⟩,⟨(R u106 Z1746 106),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z5503 u91 91),Z7520⟩⟩,⟨⟨(R u4 Z352 4),(R u106 Z2282 106),Z3860,(R Z6294 u80 80)⟩,⟨(R u4 Z990 4),(R u117 Z2737 117),(R (R Z4620 u107 107) u127 127),(R (R (R Z6847 u64 64) u70 70) u94 94)⟩,⟨(R u96 Z1228 96),(R u62 (R u57 Z2951 57) 62),(R (R Z5321 u90 90) u91 91),(R (R Z7413 u80 80) u94 94)⟩,⟨(R u4 Z1827 4),Z3373,(R (R (R Z5571 u93 93) u112 112) u127 127),(R (R Z7643 u31 31) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7740 u31 31) u64 64) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1939,Z3548,(R Z5802 u107 107)⟩,⟨(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),Z2585,(R Z4153 u107 107),(R Z6434 u110 110)⟩,⟨Z1087,(R u117 Z2789 117),(R Z5083 u90 90),(R Z6996 u94 94)⟩,⟨(R Z1420 u32 32),(R Z3074 u64 64),(R (R Z5399 u90 90) u112 112),(R (R Z7443 u64 64) u80 80)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u111 (R u103 Z2023 103) 111),Z3647,(R (R Z5970 u70 70) u80 80)⟩,⟨Z891,Z2662,(R Z4292 u90 90),Z6682⟩,⟨Z1158,(R Z2880 u64 64),(R Z5137 u127 127),(R (R Z7198 u80 80) u110 110)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z3101,(R (R Z5445 u91 91) u107 107),(R (R Z7475 u80 80) u110 110)⟩⟩,⟨⟨(R u15 Z289 15),(R u106 (R u74 Z2177 74) 106),Z3776,Z6082⟩,⟨(R Z967 u91 91),Z2709,(R Z4408 u93 93),(R (R Z6796 u70 70) u94 94)⟩,⟨Z1205,(R u57 Z2918 57),(R Z5230 u93 93),(R Z7259 u31 31)⟩,⟨(R Z1761 u66 66),(R (R (R Z3311 u112 112) u126 126) u127 127),(R Z5526 u93 93),Z7567⟩⟩,⟨⟨(R u68 Z379 68),Z2465,Z3873,(R Z6318 u80 80)⟩,⟨(R u68 Z1006 68),(R u117 Z2745 117),(R (R Z4672 u112 112) u127 127),(R (R Z6874 u70 70) u110 110)⟩,⟨(R u57 Z1242 57),(R u121 (R u106 Z2975 106) 121),(R (R Z5328 u90 90) u93 93),(R (R Z7419 u80 80) u110 110)⟩,⟨(R u4 Z1834 4),Z3422,(R Z5578 u93 93),Z7661⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7755 u94 94) u110 110),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1950,Z3572,(R Z5840 u112 112)⟩,⟨Z811,Z2607,Z4176,(R Z6478 u110 110)⟩,⟨Z1098,(R u53 Z2808 53),(R (R Z5088 u91 91) u93 93),(R (R Z7008 u31 31) u64 64)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),Z3085,(R Z5405 u90 90),(R (R (R Z7449 u80 80) u94 94) u110 110)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7818,(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z2051 u39 39),Z3692,(R (R Z5990 u70 70) u94 94)⟩,⟨(R (R Z914 u66 66) u90 90),Z2667,(R Z4304 u90 90),(R (R Z6716 u70 70) u80 80)⟩,⟨Z1164,Z2899,(R (R Z5194 u90 90) u93 93),(R Z7226 u64 64)⟩,⟨(R u1 Z1663 1),(R u62 Z3177 62),(R (R Z5475 u91 91) u107 107),(R (R Z7482 u64 64) u80 80)⟩⟩,⟨⟨(R (R Z328 u69 69) u79 79),Z2198,Z3806,Z6178⟩,⟨(R u4 Z976 4),Z2717,Z4493,(R (R Z6814 u70 70) u110 110)⟩,⟨(R u96 Z1213 96),(R u121 Z2934 121),(R Z5294 u112 112),(R Z7279 u110 110)⟩,⟨(R Z1787 u39 39),Z3341,(R (R Z5531 u93 93) u127 127),(R (R Z7596 u64 64) u94 94)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z2475 u47 47) u64 64),Z3877,(R (R Z6334 u80 80) u110 110)⟩,⟨(R u68 Z1013 68),(R u53 Z2754 53),(R Z4692 u127 127),(R Z6916 u64 64)⟩,⟨Z1310,(R u57 Z3001 57),(R (R Z5336 u90 90) u93 93),(R Z7428 u80 80)⟩,⟨(R u68 Z1848 68),Z3470,(R (R Z5679 u107 107) u127 127),(R Z7674 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7699 u31 31),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u68 Z1860 68),Z3491,Z5695⟩,⟨(R u4 Z555 4),(R u121 (R u117 Z2538 117) 121),Z3882,Z6374⟩,⟨(R u53 Z1032 53),(R u62 (R u53 Z2761 53) 62),(R Z4728 u127 127),(R Z6958 u64 64)⟩,⟨(R Z1367 u31 31),(R u57 Z3012 57),(R Z5358 u90 90),(R (R Z7434 u80 80) u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z7765 u64 64) u94 94) u110 110),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R (R Z1975 u70 70) u101 101) u110 110),Z3591,Z5853⟩,⟨(R u65 Z849 65),Z2634,Z4233,(R (R Z6566 u64 64) u94 94)⟩,⟨(R Z1125 u70 70),(R u117 Z2833 117),(R (R Z5108 u93 93) u112 112),(R Z7032 u110 110)⟩,⟨(R u62 Z1507 62),Z3091,(R (R Z5416 u90 90) u127 127),(R (R Z7456 u31 31) u80 80)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7836 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u103 Z2059 103),Z3746,(R Z6022 u70 70)⟩,⟨Z930,Z2694,(R (R Z4385 u93 93) u107 107),(R (R Z6781 u70 70) u80 80)⟩,⟨Z1176,Z2907,(R Z5205 u90 90),(R Z7244 u110 110)⟩,⟨(R Z1738 u42 42),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z5493 u91 91) u112 112) u127 127),Z7501⟩⟩,⟨⟨(R u4 Z346 4),(R Z2264 u42 42),Z3854,Z6214⟩,⟨(R u4 Z986 4),(R u53 Z2729 53),(R (R Z4596 u107 107) u112 112),(R (R Z6828 u64 64) u70 70)⟩,⟨(R u96 Z1223 96),(R u62 (R u57 Z2947 57) 62),(R (R (R Z5313 u90 90) u91 91) u93 93),(R Z7292 u64 64)⟩,⟨Z1818,Z3357,(R (R Z5567 u93 93) u112 112),(R Z7626 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7736 u31 31) u94 94),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1924,Z3531,(R Z5704 u127 127)⟩,⟨(R u15 Z710 15),Z2576,Z3886,(R Z6398 u64 64)⟩,⟨(R u117 Z1062 117),(R u117 Z2783 117),(R Z5076 u90 90),(R Z6988 u110 110)⟩,⟨Z1404,Z3052,(R (R Z5387 u90 90) u107 107),(R Z7439 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7786 u31 31) u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u111 (R u103 Z2012 103) 111),Z3635,(R Z5870 u127 127)⟩,⟨Z864,Z2647,(R (R Z4277 u90 90) u107 107),Z6646⟩,⟨Z1129,(R u117 (R u103 Z2848 103) 117),(R Z5112 u93 93),(R (R Z7193 u31 31) u80 80)⟩,⟨(R u96 Z1637 96),Z3097,(R (R Z5426 u91 91) u93 93),(R Z7462 u80 80)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z7845 u64 64) u110 110),(R Z250 u14 14),(R Z250 u14 14)⟩,Z2072,Z3762,Z6046⟩,⟨Z944,Z2705,(R Z4401 u93 93),(R (R Z6788 u70 70) u80 80)⟩,⟨Z1180,Z2911,(R (R Z5226 u93 93) u107 107),(R Z7252 u94 94)⟩,⟨(R u106 Z1749 106),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z5505 u91 91) u127 127),Z7540⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z2293 u76 76) u107 107) u112 112),Z3861,(R Z6298 u80 80)⟩,⟨(R u68 Z999 68),(R u117 Z2738 117),(R Z4653 u112 112),(R (R (R Z6852 u31 31) u70 70) u110 110)⟩,⟨Z1231,(R u62 (R u57 Z2953 57) 62),(R (R Z5323 u90 90) u91 91),(R (R Z7414 u31 31) u80 80)⟩,⟨(R u4 Z1828 4),Z3375,(R Z5572 u93 93),(R (R Z7648 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7747 u64 64) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1942,Z3550,(R Z5807 u107 107)⟩,⟨(R u15 Z765 15),Z2601,Z4168,Z6442⟩,⟨Z1088,(R Z2805 u126 126),(R Z5084 u90 90),(R (R Z6997 u94 94) u110 110)⟩,⟨(R u96 Z1438 96),(R Z3075 u64 64),(R (R Z5400 u90 90) u112 112),(R (R (R Z7444 u31 31) u80 80) u94 94)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7796 u31 31) u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u103 (R Z2026 u101 101) 103),Z3651,(R Z5974 u70 70)⟩,⟨Z894,Z2663,(R Z4293 u90 90),(R Z6686 u64 64)⟩,⟨Z1160,(R Z2881 u64 64),(R Z5174 u112 112),(R (R Z7201 u64 64) u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z3102,(R Z5448 u91 91),(R Z7477 u80 80)⟩⟩,⟨⟨(R u15 Z295 15),(R u106 (R u74 Z2178 74) 106),Z3780,(R Z6086 u110 110)⟩,⟨(R Z969 u91 91),Z2710,(R Z4412 u93 93),(R Z6799 u70 70)⟩,⟨(R Z1207 u32 32),(R u57 Z2922 57),(R Z5231 u93 93),(R (R Z7261 u31 31) u110 110)⟩,⟨Z1765,Z3317,(R Z5527 u93 93),Z7576⟩⟩,⟨⟨(R (R Z384 u70 70) u80 80),Z2467,Z3874,(R Z6322 u80 80)⟩,⟨(R u68 Z1008 68),(R u117 Z2748 117),Z4673,(R (R Z6879 u70 70) u110 110)⟩,⟨(R u57 Z1248 57),(R u121 (R u106 Z2980 106) 121),(R (R (R Z5333 u90 90) u93 93) u112 112),(R (R Z7422 u64 64) u80 80)⟩,⟨(R u4 Z1836 4),Z3425,(R (R Z5580 u93 93) u127 127),(R Z7663 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7758 u64 64) u94 94),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1962,Z3574,(R (R Z5842 u112 112) u127 127)⟩,⟨(R u1 Z814 1),Z2608,(R Z4188 u127 127),(R Z6490 u64 64)⟩,⟨Z1101,(R u53 Z2810 53),(R (R Z5095 u91 91) u112 112),(R Z7018 u110 110)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),Z3087,(R (R Z5407 u90 90) u127 127),(R (R Z7451 u80 80) u94 94)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7819 u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z2052 u39 39),Z3696,(R Z6002 u70 70)⟩,⟨(R (R Z915 u66 66) u90 90),Z2668,(R (R Z4312 u90 90) u127 127),(R Z6719 u70 70)⟩,⟨Z1165,Z2902,(R Z5196 u90 90),Z7227⟩,⟨(R u65 Z1689 65),(R u62 Z3178 62),(R (R Z5476 u91 91) u107 107),(R (R Z7484 u80 80) u110 110)⟩⟩,⟨⟨(R u4 Z335 4),(R Z2212 u47 47),Z3823,Z6186⟩,⟨(R u4 Z978 4),Z2718,Z4496,(R (R Z6817 u64 64) u70 70)⟩,⟨(R u96 Z1216 96),(R u121 Z2936 121),(R (R Z5297 u112 112) u127 127),(R Z7282 u64 64)⟩,⟨Z1789,Z3351,(R (R (R Z5552 u93 93) u107 107) u112 112),(R Z7599 u31 31)⟩⟩,⟨⟨Z517,(R (R Z2478 u47 47) u64 64),Z3878,(R Z6342 u80 80)⟩,⟨(R u68 Z1015 68),(R u62 (R u53 Z2755 53) 62),Z4693,(R Z6934 u80 80)⟩,⟨(R Z1312 u10 10),(R u57 Z3002 57),(R (R Z5337 u90 90) u93 93),(R Z7429 u80 80)⟩,⟨(R u68 Z1853 68),Z3471,(R Z5687 u112 112),(R Z7677 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7701 u31 31) u110 110),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u68 Z1862 68),Z3503,Z5698⟩,⟨(R u4 Z563 4),(R u121 (R u117 Z2544 117) 121),Z3883,Z6382⟩,⟨(R u53 Z1038 53),(R u62 (R u53 Z2762 53) 62),(R Z5057 u90 90),(R Z6970 u64 64)⟩,⟨Z1394,(R u57 Z3015 57),(R Z5359 u90 90),(R (R Z7435 u31 31) u80 80)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7768 u64 64) u94 94),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u111 (R u103 Z2008 103) 111),Z3596,Z5857⟩,⟨(R u65 Z851 65),Z2635,Z4240,(R Z6626 u64 64)⟩,⟨(R (R Z1126 u70 70) u94 94),(R u117 (R u103 Z2835 103) 117),(R Z5109 u93 93),(R (R Z7033 u64 64) u110 110)⟩,⟨(R u62 Z1509 62),Z3093,(R (R Z5419 u91 91) u93 93),(R (R (R Z7457 u31 31) u80 80) u110 110)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z7838 u110 110),(R u1 Z181 1),(R u1 Z181 1)⟩,(R u103 Z2060 103),Z3756,(R (R Z6026 u64 64) u70 70)⟩,⟨Z935,Z2697,(R (R Z4388 u93 93) u107 107),(R (R (R Z6783 u70 70) u80 80) u94 94)⟩,⟨Z1177,Z2908,(R (R Z5208 u91 91) u93 93),Z7246⟩,⟨(R u106 Z1743 106),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5495 u91 91),Z7510⟩⟩,⟨⟨(R u4 Z347 4),(R Z2266 u42 42),Z3858,(R Z6218 u110 110)⟩,⟨(R u4 Z987 4),(R u53 Z2735 53),(R Z4604 u107 107),(R (R (R Z6839 u31 31) u70 70) u94 94)⟩,⟨Z1224,(R u57 Z2948 57),(R (R Z5315 u90 90) u91 91),(R (R Z7402 u31 31) u80 80)⟩,⟨(R u4 Z1822 4),Z3359,(R (R Z5568 u93 93) u112 112),(R (R Z7629 u64 64) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z7737 u31 31) u94 94) u110 110),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1935,Z3546,(R Z5706 u127 127)⟩,⟨(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),Z2581,(R Z3970 u127 127),Z6402⟩,⟨(R (R Z1070 u69 69) u93 93),(R u117 Z2785 117),(R (R Z5081 u90 90) u112 112),(R Z6991 u64 64)⟩,⟨Z1410,Z3072,(R (R Z5397 u90 90) u112 112),(R (R Z7440 u80 80) u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7787 u31 31) u110 110),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u111 (R u103 Z2020 103) 111),Z3641,(R Z5954 u70 70)⟩,⟨Z882,Z2660,(R (R Z4280 u90 90) u107 107),(R Z6658 u110 110)⟩,⟨Z1135,Z2859,(R (R Z5114 u93 93) u127 127),(R Z7196 u80 80)⟩,⟨(R u96 Z1639 96),Z3098,(R (R Z5427 u91 91) u93 93),(R (R Z7464 u80 80) u110 110)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z7848 u64 64),(R Z254 u14 14),(R Z254 u14 14)⟩,(R Z2082 u112 112),Z3763,Z6070⟩,⟨(R Z964 u91 91),Z2706,(R Z4403 u93 93),(R (R (R Z6789 u70 70) u80 80) u110 110)⟩,⟨Z1182,(R u57 Z2914 57),(R (R Z5228 u93 93) u112 112),(R (R Z7253 u94 94) u110 110)⟩,⟨(R u106 Z1752 106),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z5523 u93 93) u107 107),(R Z7542 u110 110)⟩⟩,⟨⟨(R u68 Z366 68),(R u62 Z2362 62),Z3866,(R Z6302 u80 80)⟩,⟨(R u68 Z1002 68),(R u117 Z2741 117),(R Z4656 u112 112),(R (R Z6865 u70 70) u110 110)⟩,⟨Z1235,(R u57 Z2955 57),(R (R Z5324 u90 90) u91 91),(R Z7417 u80 80)⟩,⟨(R u4 Z1831 4),Z3378,(R (R Z5576 u93 93) u127 127),(R (R Z7656 u31 31) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7750 u94 94) u110 110),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1946,Z3566,(R (R Z5813 u107 107) u127 127)⟩,⟨(R u15 Z767 15),Z2602,Z4169,Z6466⟩,⟨Z1090,Z2806,(R Z5085 u90 90),(R (R Z7000 u64 64) u94 94)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z3083,(R (R (R Z5402 u90 90) u112 112) u127 127),(R (R Z7447 u80 80) u94 94)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z7797,(R u68 Z160 68),(R u68 Z160 68)⟩,Z2030,Z3675,(R Z5978 u70 70)⟩,⟨Z897,Z2665,(R Z4296 u90 90),(R Z6694 u110 110)⟩,⟨Z1162,(R Z2883 u64 64),(R (R Z5177 u112 112) u127 127),(R Z7214 u64 64)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z3103,(R (R Z5453 u91 91) u127 127),(R (R Z7478 u64 64) u80 80)⟩⟩,⟨⟨(R Z304 u39 39),(R u106 (R u74 Z2182 74) 106),Z3787,Z6094⟩,⟨Z970,Z2715,(R (R Z4420 u93 93) u127 127),(R Z6801 u70 70)⟩,⟨(R Z1208 u32 32),(R u121 Z2930 121),(R Z5232 u93 93),(R (R Z7264 u31 31) u64 64)⟩,⟨Z1773,Z3331,(R Z5528 u93 93),Z7586⟩⟩,⟨⟨(R u15 Z500 15),Z2469,Z3875,(R Z6326 u80 80)⟩,⟨(R u68 Z1010 68),(R (R u117 (R Z2752 u101 101) 117) u125 125),Z4676,(R (R (R Z6880 u64 64) u70 70) u110 110)⟩,⟨(R (R (R (R Z1282 u73 73) u90 90) u91 91) u93 93),Z2999,(R (R Z5334 u90 90) u93 93),(R Z7423 u80 80)⟩,⟨(R u4 Z1837 4),Z3427,(R Z5581 u93 93),(R Z7672 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7759 u94 94) u110 110),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1971 u101 101) u110 110),Z3575,(R Z5843 u112 112)⟩,⟨(R u65 Z840 65),Z2611,Z4208,Z6514⟩,⟨Z1103,(R u53 Z2817 53),(R Z5096 u91 91),(R Z7021 u64 64)⟩,⟨(R (R Z1472 u13 13) u61 61),Z3088,(R Z5408 u90 90),(R (R (R Z7452 u64 64) u80 80) u94 94)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7826 u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z2054 u39 39),Z3719,(R Z6006 u70 70)⟩,⟨(R (R Z916 u66 66) u90 90),Z2677,(R Z4324 u91 91),(R (R Z6730 u64 64) u70 70)⟩,⟨Z1166,Z2904,(R (R Z5201 u90 90) u112 112),(R Z7234 u110 110)⟩,⟨(R (R Z1706 u101 101) u105 105),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z5488 u91 91) u112 112),(R (R (R Z7485 u64 64) u80 80) u110 110)⟩⟩,⟨⟨(R u4 Z339 4),(R Z2214 u47 47),Z3826,Z6190⟩,⟨(R u4 Z980 4),(R u53 Z2721 53),Z4500,(R Z6821 u70 70)⟩,⟨(R u96 Z1217 96),(R u121 Z2938 121),Z5300,(R Z7286 u64 64)⟩,⟨(R u103 Z1797 103),Z3352,(R (R Z5554 u93 93) u107 107),(R (R Z7601 u31 31) u110 110)⟩⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R Z2479 u47 47) u64 64),Z3879,Z6350⟩,⟨(R u68 Z1016 68),(R u53 Z2757 53),(R Z4705 u127 127),(R (R Z6936 u80 80) u94 94)⟩,⟨(R Z1313 u10 10),(R u57 Z3003 57),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z7430 u80 80) u110 110)⟩,⟨(R u68 Z1854 68),Z3472,(R Z5690 u112 112),(R Z7678 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13155 ok13155)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s14947 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1153049058693939232) (lf 548869) (lf 548869)) (lf 130304007577765) (lf 6510223393) (lf 15033171973)) (node (lf 13758734477) (lf 94905178124558541550665754) (lf 17114718439) (lf 11677630510)) (node (lf 14563942553) (lf 7047094345) (lf 3178765) (lf 8265123241897275113548)) (node (lf 88253503491431971867082756) (lf 103971162662587912732344344) (lf 3260753) (lf 1153030365788028942))) (node (node (node (lf 303109) (lf 1153024870511509552) (lf 303109) (lf 303109)) (lf 105015240155279) (lf 1892455) (lf 1008926172358901850)) (node (lf 3288473613) (lf 34638576148511) (lf 8523800679) (lf 17046683700)) (node (lf 34636831121435) (lf 5436448837) (lf 3211543) (lf 846754801915494414)) (node (lf 6715398561535624495238) (lf 14899962058) (lf 3342687) (lf 140753058463764))) (node (node (node (lf 204805) (lf 1153030368875036732) (lf 204805) (lf 204805)) (lf 1080961229026328744) (lf 15638257865) (lf 123155906297886)) (node (lf 10182836929063844724740) (lf 1144019321196232862) (lf 1007707) (lf 139650460008506)) (node (lf 52231030431759) (lf 130855441318030) (lf 3309861) (lf 140750105632828)) (node (lf 12416524455) (lf 69825498701911) (lf 3449251) (lf 1153025968278323222))) (node (node (lf 1646745) (lf 101717107859607) (lf 1663147) (lf 11543412780)) (node (lf 7896026205551422750854) (lf 98531217821732469624815622) (lf 17249067249) (lf 123159932829786)) (node (lf 10625756950164884619280) (lf 48933972254741) (lf 3522875) (lf 78070694494222)) (node (lf 11745452171) (lf 122610245099679) (lf 86870479306782) (lf 140750105313306)))) (node (node (node (node (lf 286731) (lf 1153025969217847332) (lf 286731) (lf 286731)) (lf 130304812884133) (lf 140752589668568) (lf 1015813)) (node (lf 9961376916589078724614) (lf 12752224443) (lf 17114718383) (lf 139649654702126)) (node (lf 10404368998033136959498) (lf 15638012103) (lf 3162383) (lf 1035947767908483156)) (node (lf 94569074278532) (lf 15101272279) (lf 3211609) (lf 1153049057485979662))) (node (node (node (lf 1613957) (lf 972874282441506864) (lf 1613957) (lf 1613957)) (lf 131404458745999) (lf 128108608413863) (lf 1144034161180262490)) (node (lf 5436219409) (lf 69823216705567) (lf 7986667575) (lf 8264979114614571089974)) (node (lf 52229017165847) (lf 130305886822541) (lf 3162395) (lf 846764697520144416)) (node (lf 1384489) (lf 6107603021) (lf 3211625) (lf 6493974572352735019030))) (node (node (node (lf 335897) (lf 1153049060572987452) (lf 335897) (lf 335897)) (lf 3691421747) (lf 1080992019110232232) (lf 918821193724297246)) (node (lf 47832447049751) (lf 13356277955) (lf 14093884496544902529086) (lf 123158993305676)) (node (lf 105014166282383) (lf 62128917192781) (lf 3326247) (lf 6493929530858903093260)) (node (lf 15637749925) (lf 52232909938719) (lf 3391869) (lf 792721498568917018))) (node (node (lf 1006739467) (lf 104465886920854) (lf 7315693645) (lf 139649520484396)) (node (lf 3825410071) (lf 14430036163) (lf 3162371) (lf 14630748250)) (node (lf 1297089471455625232) (lf 52232775720983) (lf 3195205) (lf 720654011073822734)) (node (lf 33538393350181) (lf 17114587351) (lf 1105972) (lf 7010555469509138186272)))) (node (node (node (node (lf 1204363) (lf 8560136018197622521894) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 140752589619360) (lf 112159246417996)) (node (lf 11745353871) (lf 33539064504365) (lf 13577312605488510992432) (lf 9371954891426951331886)) (node (lf 12684894349) (lf 1679563) (lf 3326223) (lf 8265123247394833252438)) (node (lf 88859811084653856798556166) (lf 1008925627905540248) (lf 3391835) (lf 96760244682772))) (node (node (node (lf 319495) (lf 1153040263674527792) (lf 319495) (lf 319495)) (lf 8781505959783715618958) (lf 127558852591782) (lf 95668115193886)) (node (lf 10805715085) (lf 105015911309487) (lf 1908921) (lf 139650191573046)) (node (lf 17044242358287) (lf 129756131000460) (lf 3178785) (lf 846777891659677752)) (node (lf 7046766631) (lf 8389402709) (lf 3285391) (lf 1153009475603660822))) (node (node (node (lf 1187975) (lf 1153043563148984382) (lf 1187975) (lf 1187975)) (lf 31339638464533) (lf 909355) (lf 8265123216608507674654)) (node (lf 84023517546408279848181766) (lf 97926681115941660810297348) (lf 141304358887647) (lf 14630469716)) (node (lf 122606218043535) (lf 12396644407632368042000) (lf 3375413) (lf 1153018271025725452)) (node (lf 1400875) (lf 12913288357932669026334) (lf 3539325) (lf 792724797103849498))) (node (node (lf 11476787339) (lf 11511025036863824265240) (lf 15906480301) (lf 8265123224305089069100)) (node (lf 5972893717) (lf 1646665) (lf 3514795) (lf 139653010145376)) (node (lf 15100813465) (lf 122610110881991) (lf 3211591) (lf 7010555459613533536270)) (node (lf 90673421238059478307651620) (lf 6510338137) (lf 1008906381149601846) (lf 8191147090228696973344)))) (node (node (node (node (lf 1597603) (lf 8191183127821809025072) (lf 1597603) (lf 1597603)) (lf 97318524510351) (lf 811043) (lf 1144026464598868044)) (node (lf 2214731791) (lf 12685107373) (lf 974931) (lf 688180)) (node (lf 1540236) (lf 1663171) (lf 3277077) (lf 8855446081551400173658)) (node (lf 100617059360931) (lf 14899962058) (lf 3162463) (lf 140749299908628))) (node (node (node (lf 1368199) (lf 1153024871048380472) (lf 1368199) (lf 1368199)) (lf 62125695688749) (lf 62129454243881) (lf 102265185058846)) (node (lf 1543675923) (lf 140200551866543) (lf 15638143161) (lf 117660227125306)) (node (lf 52228882915343) (lf 16040648847) (lf 3326241) (lf 103360737443900)) (node (lf 7046832169) (lf 1826911) (lf 3482023) (lf 7969786155846221561878))) (node (node (node (lf 1253521) (lf 140752387293264) (lf 1253521) (lf 1253521)) (lf 34638441930775) (lf 1941707) (lf 9371954882630858309662)) (node (lf 6715326495144419672198) (lf 112163609419908) (lf 140754603065566) (lf 17046683732)) (node (lf 999903581619609742) (lf 6107603027) (lf 3309881) (lf 6493929531958414721038)) (node (lf 11745468587) (lf 123710025162911) (lf 3441023) (lf 882802288551657498))) (node (node (lf 9887797105876965343236) (lf 101717040758936) (lf 8523735087) (lf 8264961095818015064110)) (node (lf 10805780631) (lf 7047028807) (lf 3227913) (lf 17046683772)) (node (lf 2617548835) (lf 122060287959190) (lf 3342663) (lf 1153022669206519822)) (node (lf 95119232770189) (lf 53332690018337) (lf 13691314252) (lf 1153025968949411872))))) (node (node (node (node (node (lf 90119) (lf 8191147092427720228900) (lf 90119) (lf 90119)) (lf 103915728511117) (lf 53332287299617) (lf 15033171975)) (node (lf 7527046280383705464964) (lf 94905178124558541550600218) (lf 1958119) (lf 119858445107246)) (node (lf 14564139161) (lf 7047159881) (lf 3195149) (lf 981896877275037772)) (node (lf 88255274414891845003001860) (lf 12691792317210438467608) (lf 3342673) (lf 140747018469390))) (node (node (node (lf 565253) (lf 1153025970023153712) (lf 565253) (lf 565253)) (lf 131403519221903) (lf 57731273252903) (lf 119855827943514)) (node (lf 5435957261) (lf 69823216705591) (lf 8523800663) (lf 981902372551442484)) (node (lf 52229017165851) (lf 44535388872717) (lf 3227927) (lf 103360737280020)) (node (lf 8486285992611741450374) (lf 6510305365) (lf 3457381) (lf 792716001010728982))) (node (node (node (lf 204817) (lf 140750105477180) (lf 204817) (lf 204817)) (lf 1080961229026328720) (lf 15638257833) (lf 10604216350)) (node (lf 10182981044251920580612) (lf 1144019320927797406) (lf 1007675) (lf 9371954898024021098554)) (node (lf 88521357582479) (lf 130856783528078) (lf 3162407) (lf 140750105829436)) (node (lf 15637749927) (lf 53332690001951) (lf 3187075) (lf 140747555340310))) (node (node (lf 1646761) (lf 105015642742935) (lf 130857723052202) (lf 119858310889516)) (node (lf 1253401) (lf 12027736550504451858438) (lf 17249067233) (lf 14630551642)) (node (lf 1297089471455674392) (lf 5704818709) (lf 3350935) (lf 140747018027022)) (node (lf 12550758563) (lf 17114587355) (lf 11543830572) (lf 17180524570)))) (node (node (node (node (lf 548875) (lf 8191147093527231856678) (lf 548875) (lf 548875)) (lf 130303739076749) (lf 123709958062240) (lf 1089660)) (node (lf 9961448981879765196806) (lf 104466222637226) (lf 1958063) (lf 8265123225404600696878)) (node (lf 10404369013426501148690) (lf 14564270277) (lf 3211535) (lf 119855089664084)) (node (lf 94569275629700) (lf 14564384969) (lf 3227993) (lf 720658405899026452))) (node (node (node (lf 1105927) (lf 999895880608383024) (lf 1105927) (lf 1105927)) (lf 8781505959783715651750) (lf 131407143297191) (lf 123154363023456)) (node (lf 9731956877) (lf 69823216672815) (lf 2105577) (lf 12214501430)) (node (lf 34636831121423) (lf 112713499443340) (lf 3195163) (lf 846766896543399972)) (node (lf 2751782949) (lf 8389353557) (lf 3260777) (lf 6789122477532624715798))) (node (node (node (lf 598041) (lf 1153030369009254462) (lf 598041) (lf 598041)) (lf 3959857203) (lf 892971) (lf 8043744273325080887326)) (node (lf 84022336846697872777953286) (lf 13624713411) (lf 14093884496544902398014) (lf 131955086458956)) (node (lf 122606352326799) (lf 53331750395921) (lf 3522861) (lf 792710503452590092)) (node (lf 12416589993) (lf 69825364451359) (lf 3416479) (lf 855771894291628058))) (node (node (lf 1812045835) (lf 1515577) (lf 7315693613) (lf 981879282807242796)) (node (lf 5972893719) (lf 127008023044291) (lf 3195139) (lf 139652607492186)) (node (lf 10805829785) (lf 48934106488855) (lf 3260741) (lf 1153009475066789902)) (node (lf 26941055082509) (lf 14967038111) (lf 5637570567) (lf 7231916398394055458848)))) (node (node (node (node (lf 1335435) (lf 1153024869840420902) (lf 1335435) (lf 1335435)) (lf 34637904994319) (lf 827491) (lf 981896878013235276)) (node (lf 6420178585566483398790) (lf 68723570860085) (lf 13577312605488510795824) (lf 1008906378532012084)) (node (lf 12617777292) (lf 13758980291) (lf 3178773) (lf 9371927891819419615318)) (node (lf 88859811120682653817520134) (lf 1794139) (lf 3490139) (lf 792721498568917012))) (node (node (node (lf 581639) (lf 1153043562209460272) (lf 581639) (lf 581639)) (lf 8781505959233624260750) (lf 130857387475110) (lf 1008893184392462366)) (node (lf 11879456909) (lf 105015911309471) (lf 1777849) (lf 9371954895824997842998)) (node (lf 34636696870935) (lf 13624729743) (lf 3211553) (lf 855787289937690684)) (node (lf 3825541157) (lf 8389402701) (lf 3375473) (lf 6789194535126662774806))) (node (node (node (lf 1253511) (lf 8560181070686570725444) (lf 1253511) (lf 1253511)) (lf 33538661720085) (lf 811051) (lf 981871588507598878)) (node (lf 100615985488019) (lf 918844288368394372) (lf 141304358887615) (lf 15033172052)) (node (lf 122608365592727) (lf 12396716465226405969936) (lf 3211577) (lf 1153024868095590412)) (node (lf 3154485291) (lf 15101321435) (lf 3359103) (lf 828759092217905178))) (node (node (lf 13624270987) (lf 1405154423445192728) (lf 8523751535) (lf 981879285088993324)) (node (lf 3825475609) (lf 4899528773) (lf 3383707) (lf 1015908)) (node (lf 15100813457) (lf 122610110881943) (lf 3227975) (lf 792711605111881742)) (node (lf 97318390292645) (lf 6510338129) (lf 1080963975187660854) (lf 1153018272367902752)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153022671488221232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105015240155303) (lf 57731139018789) (lf 119855827861588)) (node (lf 3288473615) (lf 12685099180) (lf 974899) (lf 14630469684)) (node (lf 1302559) (lf 1794251) (lf 3293461) (lf 1008926171620704346)) (node (lf 127005338427555) (lf 1818843) (lf 3244383) (lf 140750105313300))) (node (node (node (lf 1630343) (lf 8560289150480558047288) (lf 1630343) (lf 1630343)) (lf 11215841098488869093392) (lf 108807456308923179341512744) (lf 8264979101420431556638)) (node (lf 1812111379) (lf 105015642808479) (lf 140753059381432) (lf 119859250413626)) (node (lf 52231030431771) (lf 16040845455) (lf 3178789) (lf 972880880249536572)) (node (lf 7046897705) (lf 53332690034775) (lf 3359091) (lf 8191147084731138834454))) (node (node (node (lf 1384593) (lf 140753058463824) (lf 1384593) (lf 1384593)) (lf 31339772698647) (lf 1941675) (lf 11543150636)) (node (lf 7895918115861830975622) (lf 1630279) (lf 140754603065534) (lf 119861129461846)) (node (lf 999903581552427150) (lf 6107619411) (lf 3359035) (lf 7010438366023221690382)) (node (lf 12550774955) (lf 17114603743) (lf 3473791) (lf 972874282441244698))) (node (node (lf 9887797121270329483268) (lf 1531963) (lf 16175194343) (lf 102266258800686)) (node (lf 12416393367) (lf 5436416069) (lf 3260681) (lf 981896874993287244)) (node (lf 11208532131) (lf 122060220711062) (lf 3178833) (lf 1153024868229808142)) (node (lf 103915460059277) (lf 53332689952801) (lf 1089620) (lf 999887084515360800))))) (node (node (node (node (node (lf 548871) (lf 1153018272636338212) (lf 548871) (lf 548871)) (lf 130304812916909) (lf 123710025179297) (lf 15033491552)) (node (lf 1171471) (lf 94905178115550791936065562) (lf 16040911023) (lf 123156980039726)) (node (lf 50031738740763) (lf 13490512069) (lf 3244301) (lf 1008918475039309900)) (node (lf 774711505958748292) (lf 12691792317210304249880) (lf 3424599) (lf 1153040261392826382))) (node (node (node (lf 1155205) (lf 1153029268558086192) (lf 1155205) (lf 1155205)) (lf 105015105904783) (lf 108203214782563297027211302) (lf 1035947770123173978)) (node (lf 3288604689) (lf 34638576082975) (lf 8523800631) (lf 1144034160575987764)) (node (lf 18144022421519) (lf 5436448781) (lf 3277079) (lf 846759199962005526)) (node (lf 8486322021408760414342) (lf 6510305357) (lf 3457383) (lf 82468741005334))) (node (node (node (lf 335889) (lf 1153040264479834172) (lf 335889) (lf 335889)) (lf 1080961229026295952) (lf 16175145161) (lf 8043699237328807100446)) (node (lf 10182981059645284720644) (lf 1597507) (lf 1711436586065690684) (lf 13690896460)) (node (lf 105014166282391) (lf 130856783495310) (lf 3211559) (lf 140750239850558)) (node (lf 11879653541) (lf 69825498701855) (lf 3219847) (lf 1153043560464629782))) (node (node (lf 7379454317793767374980) (lf 104465954168998) (lf 8389533805) (lf 123156845821996)) (node (lf 1677910037) (lf 12027736550504384708614) (lf 17248952545) (lf 126458467762266)) (node (lf 1297089471455674384) (lf 1761367) (lf 3547567) (lf 6493974567954688507918)) (node (lf 12550758539) (lf 14967070879) (lf 11678048302) (lf 140752387293210)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153018272770555942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304812884109) (lf 1153045214564909216) (lf 1015815)) (node (lf 9961448981879698046982) (lf 12617998506) (lf 1974385) (lf 981880384600621102)) (node (lf 10404369013426501148682) (lf 15638012101) (lf 3244303) (lf 1035951066443415636)) (node (lf 1368103) (lf 15101272265) (lf 3277145) (lf 792716001010696212))) (node (node (node (lf 122887) (lf 140749300170800) (lf 122887) (lf 122887)) (lf 8781442908838841073806) (lf 130857454854342) (lf 131950456045680)) (node (lf 10805715087) (lf 69823216672799) (lf 2105561) (lf 119858981978166)) (node (lf 52229017165839) (lf 129756131049612) (lf 3244315) (lf 846767996055027750)) (node (lf 3288670247) (lf 8389353549) (lf 3309929) (lf 7010483406417541988374))) (node (node (node (lf 598057) (lf 140750239694910) (lf 598057) (lf 598057)) (lf 3959873587) (lf 909411) (lf 8265105202209998159902)) (node (lf 84023517438318590189256710) (lf 55531042086981) (lf 14093884496544365527102) (lf 13691224140)) (node (lf 122608365609119) (lf 62128917192777) (lf 3457327) (lf 1153011673955860492)) (node (lf 15637815465) (lf 69825364418591) (lf 3441021) (lf 140748226035738))) (node (node (lf 1812062219) (lf 31339772813353) (lf 8389500973) (lf 1008900880974118956)) (node (lf 2214797333) (lf 15503909063) (lf 3260675) (lf 131956428636256)) (node (lf 10805829777) (lf 52232641372183) (lf 3342661) (lf 1153011674090078222)) (node (lf 33538393350157) (lf 17114587295) (lf 6711312391) (lf 792721500716531744)))) (node (node (node (node (lf 1335443) (lf 1153025969352065062) (lf 1335443) (lf 1335443)) (lf 34637770711055) (lf 843875) (lf 1008918475777507404)) (node (lf 1187857) (lf 68723570860077) (lf 1153054011731837160) (lf 12482723892)) (node (lf 1310860) (lf 14698520779) (lf 3195157) (lf 9371954913417183887446)) (node (lf 88859811120685952419553286) (lf 6376087579) (lf 3539291) (lf 828750296124751892))) (node (node (node (lf 1171591) (lf 1153049059767681072) (lf 1171591) (lf 1171591)) (lf 1450033) (lf 1908841) (lf 1144001175226843166)) (node (lf 11879587985) (lf 140200551866551) (lf 17248887001) (lf 112162668904506)) (node (lf 52228882915351) (lf 14966939791) (lf 3244321) (lf 882808887701962812)) (node (lf 7046766629) (lf 8389304397) (lf 3408241) (lf 6936768487716607623190))) (node (node (node (lf 1384583) (lf 140750776565830) (lf 1384583) (lf 1384583)) (lf 11363464596172608782372) (lf 614443) (lf 9371927861033094037534)) (node (lf 118209782145171) (lf 109964384813188) (lf 141304358756543) (lf 16107044948)) (node (lf 122608365592719) (lf 12396716473473078722576) (lf 3227961) (lf 140747017977870)) (node (lf 3959791659) (lf 15101321431) (lf 3383707) (lf 846773490995822618))) (node (node (lf 1155085) (lf 12416639145) (lf 7584210991) (lf 1008900882853265452)) (node (lf 5972959257) (lf 5436416071) (lf 3178761) (lf 15436054630)) (node (lf 1008894837821472912) (lf 119311441649815) (lf 3260743) (lf 8191147080333092323342)) (node (lf 103915728511147) (lf 6510338081) (lf 981886982408585274) (lf 1153024869437767712)))) (node (node (node (node (lf 106501) (lf 7010609521500759752752) (lf 106501) (lf 106501)) (lf 97318524477583) (lf 13134568226422340206660) (lf 6711574535)) (node (lf 5435957263) (lf 1564735) (lf 679987) (lf 15033172020)) (node (lf 18144022454295) (lf 1663115) (lf 3326229) (lf 9371954915616207143002)) (node (lf 127005875298467) (lf 14899962058) (lf 3277151) (lf 140750239547412))) (node (node (node (lf 204807) (lf 1153025970828460092) (lf 204807) (lf 204807)) (lf 11216124826914795094032) (lf 13282128667113555558440) (lf 10603888670)) (node (lf 1812127763) (lf 140200551833775) (lf 1024123) (lf 123157785346106)) (node (lf 34636696838159) (lf 130856783528134) (lf 3195173) (lf 999902478013808700)) (node (lf 11342766245) (lf 69825498701915) (lf 3424627) (lf 1153018271696814102))) (node (node (node (lf 1646737) (lf 1153049062854688862) (lf 1646737) (lf 1646737)) (lf 34638307581975) (lf 1958091) (lf 102266124582956)) (node (lf 7896026202252887867526) (lf 12027664485213765386246) (lf 140754602934462) (lf 14362312790)) (node (lf 1318945) (lf 5973385299) (lf 3391803) (lf 1153003977508569102)) (node (lf 11745452195) (lf 15101321375) (lf 3539327) (lf 999895880608120858))) (node (node (lf 13758472331) (lf 34638710399003) (lf 17114734831) (lf 8264979110216524578862)) (node (lf 14563877015) (lf 5973286981) (lf 3293449) (lf 1008918473160163404)) (node (lf 11476967587) (lf 1777753) (lf 3211601) (lf 1153025967741452302)) (node (lf 103915728511141) (lf 6510288977) (lf 1106004) (lf 140748226428960))))) (node (node (node (node (node (lf 155659) (lf 1153024869706203172) (lf 155659) (lf 155659)) (lf 103915460010125) (lf 141302345441441) (lf 16107233392)) (node (lf 81604190059559036492267526) (lf 94905178124557991190806554) (lf 2089199) (lf 11677958190)) (node (lf 10404224882845061103626) (lf 14564270279) (lf 3260685) (lf 1008926169741606996)) (node (lf 92370051022980) (lf 123709622509769) (lf 3178841) (lf 1153043559927758862))) (node (node (node (lf 1351813) (lf 1153030368069730352) (lf 1351813) (lf 1351813)) (lf 105015105872015) (lf 131407277777063) (lf 119855828140122)) (node (lf 5436088337) (lf 69823216705583) (lf 7986798679) (lf 102266795671606)) (node (lf 34636831121431) (lf 112713566560397) (lf 3326231) (lf 103360737280026)) (node (lf 8486322024707362447494) (lf 8389402715) (lf 3178857) (lf 140747554897942))) (node (node (node (lf 598033) (lf 1153043563014766652) (lf 598033) (lf 598033)) (lf 1080961228892078224) (lf 16175145129) (lf 8265060166213724373022)) (node (lf 1237015) (lf 4765294659) (lf 14093884496544902529118) (lf 119860458373196)) (node (lf 122606352326807) (lf 1071978770662473870) (lf 3309863) (lf 1152999579327774732)) (node (lf 12416524453) (lf 69825364451415) (lf 3375485) (lf 1153049058022850582))) (node (node (lf 1138699) (lf 101167352037526) (lf 7584194605) (lf 11543740460)) (node (lf 2214797335) (lf 14430052551) (lf 141304291786976) (lf 131956025983066)) (node (lf 10625756950164884619280) (lf 52232775721031) (lf 3178821) (lf 7010483402019495477262)) (node (lf 1417261) (lf 140202699612319) (lf 981880385338818606) (lf 140753058463770)))) (node (node (node (node (lf 1335431) (lf 1153022670817132582) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 140752589668512) (lf 1106044)) (node (lf 11745239183) (lf 12752216234) (lf 62129454063665) (lf 1008901982364893230)) (node (lf 10404369013426299748362) (lf 15638143177) (lf 3260687) (lf 123153624596564)) (node (lf 88858040197222780681601030) (lf 15101272217) (lf 3342681) (lf 828744798566531092))) (node (node (node (lf 188423) (lf 8191327243009885143088) (lf 188423) (lf 188423)) (lf 8781505959783715651726) (lf 130857454854310) (lf 94568603549726)) (node (lf 11879456911) (lf 69823216607263) (lf 1908953) (lf 12214829110)) (node (lf 52231030448159) (lf 1062962225558880396) (lf 3277083) (lf 846773493613166640)) (node (lf 3825541159) (lf 6510256205) (lf 3342697) (lf 720658409120333846))) (node (node (node (lf 79791760605869320014184452) (lf 1153040264614051902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 33538930286613) (lf 909387) (lf 9371909846634584522782)) (node (lf 84023517546404981246148614) (lf 97926090784102505085681668) (lf 115457101795695841518534718) (lf 14362001492)) (node (lf 105014031999119) (lf 62128917192721) (lf 3260721) (lf 6789194529629104635916)) (node (lf 15637881001) (lf 12913153249393756520478) (lf 3473789) (lf 792723697592205338))) (node (node (lf 9597722763) (lf 11511025036863824265240) (lf 16175177933) (lf 94566322176044)) (node (lf 3825410069) (lf 8486466154191170060422) (lf 3416479) (lf 15033401440)) (node (lf 15100813471) (lf 103367511432038939215151126) (lf 3162439) (lf 1153012773601722382)) (node (lf 33538124849165) (lf 1843297) (lf 918834388602028086) (lf 7969786161343779700768)))) (node (node (node (node (lf 1597587) (lf 7969822198936891752496) (lf 1597587) (lf 1597587)) (lf 91277957943850287122169894) (lf 811075) (lf 112159246745676)) (node (lf 1140973581) (lf 68723570810925) (lf 1153054011731837104) (lf 13690830900)) (node (lf 1540256) (lf 13758980235) (lf 3227925) (lf 8486511200076538052698)) (node (lf 127005338443943) (lf 104576584825607806998102042) (lf 3342685) (lf 999895880608120852))) (node (node (node (lf 1237127) (lf 8560136028093227171896) (lf 1237127) (lf 1237127)) (lf 26941189365777) (lf 62129454243941) (lf 8264961087021922041886)) (node (lf 1204243) (lf 105015911243935) (lf 17248755897) (lf 12482936890)) (node (lf 34636696870927) (lf 14966907023) (lf 3277089) (lf 891816086956720188)) (node (lf 3825606697) (lf 1567305452923551820) (lf 3457393) (lf 7010555464011580047382))) (node (node (node (lf 1646727) (lf 1153049061244076102) (lf 1646727) (lf 1646727)) (lf 1499191) (lf 1958125) (lf 1008893186271871006)) (node (lf 118209782210711) (lf 112163408068740) (lf 140203773386943) (lf 1015892)) (node (lf 999887088878010510) (lf 5839167571) (lf 3277113) (lf 5903633721598635327502)) (node (lf 3959808043) (lf 140202833862871) (lf 3408255) (lf 855780690384781338))) (node (node (lf 9887652990688889487364) (lf 12416639129) (lf 8523735143) (lf 100067235512366)) (node (lf 5973155865) (lf 5973286983) (lf 3211529) (lf 16107143280)) (node (lf 1335331) (lf 122609976533143) (lf 3293511) (lf 1153018271159943182)) (node (lf 103915460059301) (lf 53332690018385) (lf 13691297868) (lf 855771895499833376)))) (node (node (node (node (lf 172037) (lf 8191201142220318539824) (lf 172037) (lf 172037)) (lf 131403519221927) (lf 13134568226422340206628) (lf 9060712532)) (node (lf 2214731789) (lf 34638576148527) (lf 13651140118577370775602) (lf 1015860)) (node (lf 18144022454287) (lf 1679437) (lf 3162391) (lf 846753702403866636)) (node (lf 127005875364007) (lf 1794250) (lf 3318163) (lf 17180524564))) (node (node (node (lf 598023) (lf 1153029269363392572) (lf 598023) (lf 598023)) (lf 797232803100295312) (lf 16175145191) (lf 119857371365406)) (node (lf 1228947) (lf 1144019321196298398) (lf 1040507) (lf 12483264570)) (node (lf 52228882882575) (lf 122059348295822) (lf 3260709) (lf 1044938474623098940)) (node (lf 11879653543) (lf 53332690034719) (lf 3252619) (lf 1153024868766679062))) (node (node (lf 1384601) (lf 105015777091735) (lf 1958059) (lf 112161729380396)) (node (lf 7896026205551489900678) (lf 12027736542807803314182) (lf 140203706269886) (lf 139652339056726)) (node (lf 1297054836638023696) (lf 5973385237) (lf 3506491) (lf 792711602964217870)) (node (lf 12550791339) (lf 14967070935) (lf 100064618266629) (lf 140749299908634))) (node (node (lf 13758505101) (lf 94905178124558541550665770) (lf 1974511) (lf 112161863598126)) (node (lf 12416458905) (lf 5973352521) (lf 3326217) (lf 112158508220492)) (node (lf 55528894341157) (lf 53332287348821) (lf 3244369) (lf 1153029266276384782)) (node (lf 97318390243469) (lf 6510288929) (lf 14630838362) (lf 1153043561135718432))))))
set_option maxRecDepth 524288 in
private def p14947 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x141c28c42b18562077c1474269833e09a220fc4830ba505fe0bf841e863b0ab418e445588aa0a1a432c2af10c91666149859890cb11e41bf42bd89120af238dc1d908c516fe24185be8e1f22740af42b386ae0aca37fc0fd01bd17560e0818483b70a640ed42098412118a2e5c0f901b1171628a849c8b870c542dd42c3851a077c16143538e1e0d4a2dfc2ed067916ee2388081065916e62b2857e8b6f223c26245b181f603620edc1db0519072e0e58278846308bc11881dd034911a60d884f8859b11a416645af8506142a2d6c311067916ae24484d88b43121c1ed84d8883b1dac093875c859b0b3420e459f890e136219fc45d067d1586019871a8987130c2b04071806a01c22ccc4c310c9165e01786fe81ff072c07f459181f621f22c7c47511190c7625f831c883b104c20e40c1803e03020c1c021030506060108180859f008c16742d180460b4203bc01d00ed01e600e807880f7007403d40cf805e033a066c02f0199034601780d0819700bc0654087805a021a044c02d01110236016808c811700b40454191806206420c9c0310325063e018818e818b007c062419580620652061c01f01850b7e01982de85c300cc17042dd80660b72172c03305c90b8e01982e2899712fc265449f8baa127a006c5b1001915ae2d8856a8a7f16c429f45078b62141a2c0c5b10b55153e2d8854e8a1f16c428745758b6216022b9c5b10ae9148e2df85228a2f16fc28b45658b7e15ca2a5c5650a95160e2dc85b68ac7158c2d045798ac6165a2b6c5630ad915a62b185ae8a8f158c2c745438ac6160a2a0c5630af114ae2cf85ac89ff167c2a344fd8b3e1502141c5c5050513de2e2856889eb171429544e98b8613a2276c5c30b3113ae2e18542893f16ec24f404f89fe013a267c4fd009d127627b804e893713d4027400d89da0032141c4eb00190a061e582a9020a0a0424e84bf0506115424d84510982175c2e58591072d09fe261827e850f130c143428189860a02142c4c30509130625f84ce872f13041cb441f8826107a281c0370a05221e237888890d30f8c2ca421f837e087a214c039110d0bbe0e18428834300e40d041a38072068a0d2c0390349069e01d82ee830b00e40d340db806e036a06ec03701b9038601b80e081bf00dc06f4093806a024a041c0250105036601b80d8804f009c0c2418b804e062a0c3c027030d0626013818885a700a416942d780520b5a16ac02905a90b6601482d890c312f4434474d804e22da0f6c02910c107a60f681e90e9913a6274800c8e370bd438d4071812601c40398462918b1bdc45fc6870472199a0f8c46b02fe07c213bc277117d0e3e208838d871a0e3a461c47f11830c441a148bf84ea019245bc055001e061a279c4bd09e5132625e84c8898b12f426248af900e1e6c12888388bf70ed42fd486583ae2192455c1f508c5222623f84968993131444484c88ab70f1c26344f389e6156a383c707009d11f623e84da8b4716e42d14509805a170c284808889f316fc27c804e8a73160c0b085630a711c6e1aa870f9156013a34ac5870a3f170c28f438f871e019207fc0ff115d197634a865d0526196a34ac295052e1a5227dc4fb009d1c2e0b088b70a4516262c485158b8a1452383c8b309ed162e2c585bf0e0b14d40b446fd874e1bf2381c3ad074e1852380c707076a1c0237ec3ad07561bf237fc0b9019917062e086ff0e0a0ea438746ff87460e9437f45c18e361c0c1d7870a8a0703f406c410b8216140a2dec5c10b7a127a45ec5311177170c28448b982c2162c45bc5bf0a6922d635f82a30d5d22ce2e2850291630404457c0b500c913ee27d80c30b621462455c8ab09f122b62c588ab8b7e15fa2b0c2830ac20e5a2cac48709bd0a2e14c828a8b2712242c945618ac215942ca48a98902136a453c0b502e916162e08584914b15942b045a58b721692445c4c30546222a2e9c2ed085913262e9855b097e132424d827e90e321c42e348a3892208d411548a1894211dc263489f861a0192294c5c30a51227629b8427884e013a44dc461073d155629a85bf0aa915662cf855886df0d6c1b7489988de12522e4c473098d13be27785c889e713cc2e384c4912f0ae424484de899b02441a1437f897e133218ec4a509950ace1bf836e84870acc14442418486016c1204319863a0c6400d4895897e128423b84c8884b105421248838622220a2c9c2b909b50af615e84da89e313c42c943178b961642189c3170626006a2d9c85f0b65220e2388882912711cc448c4bf0991223e44485d2911b074c11c82169117093413f44c7897e131a444c5d50b8d15362dc854c910f068424281a4884f16c427d421f8072109c10f81a2910b009c0de817b030d21f612f8278843700e40df821b0341043628a810b8b8a14ca003c10d000e042a214c429061221f2441c1db08c52206081830f10fd21f601c887c90ff00e40e0806490fb069400c82ee90f700ec18480649003200424787fc8a7b171429e4877837a21da43cc0ff02e921de01c817b034915be2e1856e90eb12fc25282ad099d21ce02c839090e317542ad415b81ae056a437c5230b7e1432436c315073d21ae1ef886290d311b414b84c490cf175c2aec5cb0ab92196125827e8517076c145457b8a12170c2bd486386360e82430c2c9060a0b5242fc5d50ba5) (q (ReplayFast.packedGroup 6 0x132e0ef82b7051d08d6242822b046a10ba261c48511d6067c21a88a289330f2c082837f09961144227849909850c76262888f0639152e430888f10c907c614b81d3047221840f8854b0ba116de2db88908b3319b443885988b1311942c4492d81ce24b22bec0a30af900060198000821b03b40864673894a19ca4b2c30312c91c2e05e870a929f02744a7494b81ce252a47bc47311ed25b6075896c92d70bdc4b5457b860615ea489c0ef122525be04e88d0923f027448f4181835606020c3c1c9030d234e18682d2919f027446948c98152233a445c0fb1191165e07285968dfb02ac37e466f837a19ba002c02d000919ce1518673111516262db88f682db03c42c4416b82da05ac032496d86d602f4067496b86ce0b724b4c02f01d613e24b3c48b0681233605d80f1119925960dd80f709f115ee07b838488bf15ec1a8434788be11841a349639166256a46ec11f1211230e2a78536844711bc18888c3044602bc038432b91ba0caa4b0c1090a52144a47fc0b911fd24ae17d892a91cb0394472495f86ee036a2bec57d124d0b2e169893f05960cf22b5c56b08792576192895b80d2025c03c41f983f2118a4acc2c71271255e1f98395079d25560bc818e92a7008c17d84268a131424298410b821601e24a8c30700c9253e09b8088929b1504027494b823a0582383c30702020dc42028390864701ac051870706450b3e19082ce9293040448a41a5834a251e214842c928b0b1c16e4943861a0b522f5c5eb02bd24be49780c09283005c16280db06ca0b7249fc2c9060a0b4a49ec101015a052c0ba493b86160e42191c0a3064601e2494c0a3064a165603580788aff0fa42ca457d8afe15f42b288b3125224e617a82dc8e17039c08e870b019924de08080ad02e923fe07288df11fd235e04b88d6926b070413c493380d2025c044455582be15541394931818624be28a853302bd13861ca86e088fb138423e492d81720432495c2c706da0b72494c00b00f123b601988ec924f0bd41a8492585960b4a491c483085d248607688e2923f04b4044491d842a021a47dc1bd11f5246e09888d089f7007c27d4919803e03c417f84fa922f08141204915804a02c40324701867e0c4419e88f10dfb122c30e46fb87d2225a2e0c3e90b3d0ce619c85c10e020ec41d986fa86731bf42e0433386660ce423142238432088c23142cf81760d8c167491381760944060491181fa0dcc06d490f80ba016c16a8019030d243607380bd023a1c2c065490b817603c41af8589818616241c0487380ba21ca470c0e5017204d447040018ae6109c00082dc821b058408680c2921301b4043471781321c5a483c24f01de0302482c0e511ff02e4065418184a6060247cc51901851dfe055861d80de024a03bc06b00ed17b606686950701042e08581608bd714c428f80ca8ad714ac267442b89f2059a002c02f000a1d7220dc2510ea900fe07e837501b90016018876f000a09843bc80330f021d5401f878503da12bc3bf88850bda1e2201fc75500621dbc00282610ef2106c1b0803f0efd106e018876f0bd60944442876c807f00cc0f68780800b00cc3c0800503da1dfa002c75500661e0421583750f0a0ddc3c3836500621dbc1b085eb007e0014442876d083609443c484b10ef100fe1fb8782800b001401e803f07020b442b5858c885700c43b780330f020bbc3c489050f0a1874030806301ba005421581a48c3b24143c280330f0200c43b782ef0f12187447f80dc8c3b00cc3c08017002a069c215c75500661e04018876f085607b447c877f0eda0d8420d861c920b00cc3c080310ede0bbc3c481ed09661d543bf8779110a17b63b68251083617b2481c1c30975240618d834282cf14d40b348ff81f612ea47ec1c1034923ee0bd8026886306fc0e6843091f3061c44281c9085d0c5618a839c91ef129444848ef8a1e14ba254c0f901b5127e12484a9093d1c1607d80de8ab7128c2ad467589f21c12339c8a50bba2242338c1c9031508d621a8235092119be0bd81a08cdb0a4c26245b38b66131a335c66d0ce219ac1d3866e8ce30e8c1d886728cdb19b433883ab0ce914462a0851081b3005400980ad028603e4049819901b11126219844886630cc422c832a8a73029c29c8350851b078c14648e784de156428d42cf85e60b1c06188ef059d137e00e80a309350cb622d846106590d160268049008a162c1c0433f867e0d12240c48109bd14ee473853a91eb23bc06148f3890e2302478c45708ba0cb238dc4710e3523be2b6851c90bb123c42e450980da1422476c2f909f123ae242819f085d23a6188832c91cf13ac0c840838156020a472c0b90185174e2e980c291c702ec06148e18b2e237e2908515018513f627e851a91bb0b2416a48d780d2235a46dc0c11112033246bc08911ae142a46cc0bd02120334291852c91af22cc03c48d5821214a4280439986360f941cc489f816a21e238bc12501ce234405e850d0a46033232ec029113d0a4632e869f0cce0a4435f408380de020a386c3110b751c2637a87170e1a0e9c384471787620eac38b48d3813602643f648d180da0222467c0a7013a1d92466c35f0185232e057822100e1232612f80de918f158c293418182f2060245bc0f901bd2276241819d0865223606088898a2a14823b3c1310ecd21f60da84268ba7) (ReplayFast.packedGroup 6 0xa409b812102661d5a014c029023e04743ad41eb836606dc40241e983de07a40f5446b83aa17da219c46d08650f2605e82ff0cf50cce0dd801f01de23b20fac1f5040a0cca189c01101a6024a10fc46b0a220b7a0f9c17b043e00e418688fb03e60c4c49243c582020e42118c48b04610f0e057806487770eec1e186590e2a0f2438e41c38072070c03243c387861c4432843c387961932150c60b05520a821dfc7df0fc6123c3f342a185421aca1ddc3bb078a0f0c1df87128777192c32a83bb0c9d192e1e083bd0c950a8615086c2892f125c36186b3053e1a4224bc4970cfa0aac3544497854e0a8c33c440d80c6017c1c843d987b2103221bc43702fd116622c8496898b13141d583b50d8d1a5605c89068cf703ac1c1869508f519de051859484ff0a4c13f45bf8b7e19dc151867a90a302f409881088d971b2c11c867e89e705344534483812e25dc428447788ee13ca100c48312f2080223ac23908e91ad612d85ea85d70bac4b346978d6a0a4c34b49a9817a04cc0834899842622620c0c25b12e905ae0c082530a7e14640604025804a05aa228c02508a108060128200914b00944524163804a058a1c7c025071d09de0128276871b00941c648b1804a22c207fc02501fd0c4e012831290ff009443f4881804a220243dc02510f5006e012801a80cb009403244c58da20eb436241eb8ea607ac40342ed85da131220ec41d027a04ac3d8499381d2032a0a0c033028117ae05e85ea850f128c1434955815a264a060c0e50181251605d8906923f0bcc4a248dd815e26b245ec1ab12a9226604c88dc90a3025c44c45b1804a0c3c0e688b08abb247c1fd88bd0ecd030605c80c0889709842d84141814e26a2097c12f0c8504b609687f90ffe05043b5412f8c720a54317412d825a21440958786825b04bc096877c84ff13bc2ae824b0cda112c13f445988ae11641a047af825604f43d749b38b5a0cfc37e88f093630cec19a846291730dcc37f487d91720e0a429c0ad10f11f2e1b6870a8017143c2b9808900160b72137c0ef04a209ba3d6c01d0146133a3b3c12d02c109d613a82648c6f0bec18088528c17196431b82a30c7517ee010887c88f703ac066408b813a022a152c465054910fe27185a083df20843a881ef1009075e15381d6862f11ec21f41d783ae0c5a2fbc295099116f612485bc804b17ec01285f68bf717ec30545bd882616f2014c7cb0ece1eb2012c02500520cc222ec039006a118422e823289fb13f448945eb823a039c2f549af808e0114295843c935b053c1108092879f0fd41ca836d079e03324d5c0a502d126a617a8426934f0be4213486f90de24120c7c53102c10026004818e934b073c32e49a385fe0d44456838085af0c7c16b49a187fa242a1cfc0e5073d23661ca836d11b1262607c898891df23bc084407b864a01ea4cfc14302e926760538160933700c40d8849c8c3b051c06f44998442187211dc0f3014a126411d49998132021c4cbc8bb0a62057a4cac06100c609e24c9c14910f11ac6360829f0d61264617a84fa931f0a3c14d498d80b6017c0ba498b816a2622224c30f089126260a28174930f0eec375498581da057a4c1c6830472198a4c0c47f007600d44a8c3110681125623f8459092910fe21f842c929f16bc044489d873a1bb2260c32511ad11e607588d888a300ec4a84433852a0754153831788f21322143c3c706b610cc18b82870bae114426042b786220ada166c2cd0bb513ce25084c0850b13cc142488f854623da262c4650989078e0f1828e8d4f1efc092877a8b7f0a9c15586a686ff0ab4356431990ca1a0a166c5a305990bb6447837e8403080417685bf113a035418c488d81720394446492f817603b449744c788e60f3425184c691b70c1c0d348c38782172625185c882b70fac048815a914b04040328307067d2266034808690cf20c43cc8361104917b605982468bbb11fc44c4231812208c2140c2a9050105e60d5817888d701b44a74425894210920bfc46b02fd162607684fa89b30f5c26c455f87621b3229dc3d508150e7e05c88da872f0c6c1cf43178aba0c5c1cb44f188fe0d0224cc8c302bd115607585ec872f11541cb444f82f6061a140c28110ce1262219c8a50bba157c278835b078e1304227839685d71184116417982f214ec0c1420185da0dea0f9c1f30402118a111c47f04450596239858882c70bac219404382c6010c0b2423583ba08d21aec5d906ba16f24bfc09109161334474c461045d109623b84248c9b0f1c3264599890e136a152c2a50b310f3e46383ce87c30f84431415b8576056a388c3cd0e21221e422883f06c21e6a111c223110d0f9e1f3831488df11bc4744975817203944ba497d820205d216cc30b05b112061f68480817f035405f497b8576130a432c3dd10c9129e25e8357094d08d60cd823486870c0427c42b789160d0a0acc2b702b125e601c803b086525de45e8160821701ac04f810a92eb223406544a7882a129a1cec31b07a60e724b9c2bb04d125c60418114894f129c2de48eb810223c2451c30b05a5224619e8331060a0caa3f5c3610fd521c6193832908c5219618884cc89230c2c16a447588ea1242161c2c30511150e027854306a115ae180856a85d700ec175801a8ba303f406d457d864a15f20acc3dd01220562266c48b0999))) (q (ReplayFast.packedGroup 6 0x62e0ff818a82bf039c0af419b833608b211cc3c1130d086633082950d6d08160dc84268407026433e41f58d360a5c33141d588da075414241df806a1c5208ac86b095a045419c84af0bb9055e23f8950825f0eac1d486cc825b04bc3fe86ef07561b82094c3ab0dcd045643580810dee1b5404083ab07621c62040c081025a0454094833b066a055c10c8205131d055e2468205048104b609483df06e604542bf848d09ce02040ab855d083a203a094c1150afe1234273808102ae1574435812d0252203a096c12d0102055c2ae837503be122c19e83110b25077e2ae885a825b04542bf848d09ce02040ab855d10d604b208ac08102ae123408a837107d20f7c160822104720ce208ac157010212340fa84e709a604544658221122d0456246815703ea139c040855d03be04520fac081091a1704160848b0442240415b833882af12340408157012209041f581f506f6050c101415782ae04441984593840625c2160c24105320b022aec101114d04b6096880e843f0bd410f40a58f5e0292270c5bf0d6219521c5c06d0715133616382f305c111d61fd81608893165c0058524877f02643b3438b814e1572176c47305d901ee051807a8683119c23a426f836609ba067c0e5019d0cae0e38026841303e44c5417390461f7c09d8832814b1dc43ac81330ebd020625980a510c60ce40b980a501020cac088820902520dd43f3420982e602041958111014a12bc400859307ea19020b9c0a510c60ce424684e7014a0204195811111e61dfc37d8172814b0204195837106e60d0408884af0412194c4008769077e007c0528640868312341f484e6865721ac19c88f10716020408a893706220cac1a040a588021acc3448855014a06e4326408186620444256833102ae0f8404084490fe60244282444987c2020419c83eb0622133422488330fbe1acc270415787d60cfc1ba815686630fac19883e106711806300860308551a3e41187bd04b2206a346c51f0a622612345c06d10a118c631883a307621a32318c68b07561a3a198c8f10661020604083388b6710044ce459390b221744194457891623a44b3422984520894438422b88ae116c11544db89b6029c052882a89b71fc405487fa831707140c544938b66124a094c1290f9a1ec409a87fe825304a408e81230f891126207850487db02740548776857b0284051882c82531e9c09487e48137026c256859e848b1a9c3fa409f8132027c3a3409b87b6026a097c6d30dae0e9c368409b87c612b42068873091a18c43d08081048e026c24484db07da0af437f859312fa091419b822708920efc0974245824a1eda11cc31112cd026e439840d07da18c425687a10fee02044be848d048a026c243831106820d0c228812501c608e43f987df0cfa1dda3d0c3ed10e6215a282c48d0a0911c63d08834825f0a6c0978641108610043fa417382e6045a107c471041d1e864068423104d05ce08a80810535026e0b9809a8f3f06bc408463187b618c2348c665052e1a72310c6150c2e0e9431346158c2a18ac1d68620877f20041df811d0d221eac24787c68eaf100421546538f321e84247879e898b131436b86cd07521ba2323c79906c62092092c7570c8e1d8c09287a68c93235c3bb4647823e04743ae46458c8e194c32483a70c891eae3d587de9113110c032480190021fca42dc77f0229215e4be8114901f18f432087fd87620e8c37447f98fd204cc3e447b78c7a190c3cac3ab0c7d0cc6198831106160b54164833c8f1f007c33a478b805e10aa2afc78b0d92157c362478b8f161bbc1da86d28f170ebc1d986d68c630f8c19c4205840a22aa2f6c1cd078508262f6863083ef07dc104465f82ea02c408c420b8cbe1bba0fcc20b03f1195e076870e8407045410181168aab03cc2aa46318f1e1e2c07487948c5f18bc090811d0f6d18be3eb81270f4508e631882390c5d194612c85ea8c8f191c32b86508fef0fb43bf4657875a195a329c3a50766194a33ec06d0cf918de05381610a6a14dc27c81410c6d05ce05281728fcf01fc380409b813605ca38ac03b067d026e054809a8bdb03b438a4505930623141d38678857314144ae4233807206fc03241df840609042f6829b091206fc0ef82b904651f8e05680f9133d1ebe3d787d7027a1e8a3e1c7770fbe04c43de47af826e04c43db474b926623443a547ab8fe604743de47a587f6100c417441d883a1df43fc81250f811c760ee81d9004d00a6014871c8d97029c365478f81de03b407287aa85f70bec16843c3806a0f0a3b9c5190a0e1dca138c25b04e11dce494882c8ed31da442d82f910a91da618082f510ad1d8609a88d88eb720b44b787768e3b1c743b443b7872a0eda3abc7cd0ed604c43d8471d8f5e1fda38ac0f301ce1e3a389c0a7023a10044964711806a02ac03246cb81321e0a0b9c8cf11921dca0b8c17102e60192359c4011059197e1d686e08bcb1b2c32f45e38bca08e42f146918fc61ff408e87c28137026c3b446898802216a014c0290ec204943d240cf8172033a33ec997011119ee01989a68cf3199411c86848cb3089c33746558b7e1a22062c0ef11ce0312327c59711122392326c0330e1d192e080893a8c170c7c49f432385f60c8a288c96f0a22247a2fbc80f035a206a1a1c0fd08a108760dd834283df08740df81a08053) (q (ReplayFast.packedGroup 6 0x41c296852f0a2e143c4a2881b00da023410a89351019026602287e30eee208c07c81750fbe02c44168751026e1302042c7df00da02ec08d81110ea2025c1ca81090a5e143c3a5401b810a208c01b80450fbe04dc05580990512078c147845b08c20794085814701a60e8400d834705920444197833882170114088832d11361912055c8230fbe04dc13e8821022220b426087508133011431c86bd028e035c41984dd0d720f04360408985561baa022c045011220c407887988113011404484770fe502260b78405011205cc3ef8833072a0e6c31f4089808a02ac3de838911161e64077881a808b01143ef4083813214241df4045808a1fcc0ae882d0b6614c445d83ef02161d44053840f01561ef4468877702a20cd416b86fd0a72045c18f81fb010501160b787df008a20c44168405106602ac3de808906ea209c17a838706ca03f40ca89570b3626cc2b2895905a5065605587bd008a20c40448375104e0e1c1b28405106620b41f781390eee02b43cc82cf104a15f43a886fd0e020b2a044c04510621014419882d01561ef407e83ef0fbe0e543cc801f0176022425480df002a0e6c31f817304c6097c40682a1103616840188195049e094441088050222061c3a88835064a0af419e41958d460f3435240898236050c3bb83ed00da23bc04440458f320df4208837d081202ac3de81c301f60d7c00f83ef028e20b417f87df119a02ec48585130a2a0d94275888b0952037c00a825704c22034018804509f6266c0d58835030e2012022c80d008a18541f6821104560cdc45e81951362201414284708387070c46687de83870fbc28a853303861fcc30f838e8387070c05587bd10360d7c1f7851d0a8e15ec41a85190aea007c1be882d08120bfc0a3838106ca12a43ef80170716001421382a1110a07aa1c5c3ef066e209c1a882cf063e234c41241c390360e2c3a880b101561ef407c835f07de14742a3857b106a144c275837d008e0e041b287df105a10241f68337028e1dfc41384a901be0844167801504ae20940c381c3100a22f4406438f82ba05821c5c5190a0e20b419286770fbd0b4e4a082d3104905b6076838a815702ac3cc87df105a05b41af8831080a20cc09a838f104e0db423cc957118e165a1c7c16d03da191a1bbc111104105b63ef80e5017a20b41f780c30a2622ec1bb883108120bfc0b6836b104e0cdc3bb83ed12350dde07287df017a030c28e8579105a0fbc202883311c20edc1b6831f0642209c49f8824818f174c4ae40ab8fbe1fcc0ae80e7105a103c05383ef021624343a880c706ee1ddc05586fd01060cd40fd811686ef029c0ae80e70b6614c445d891a818f1fcc0ae80e7105a16cc29b85750a6222ec053840f07de0c7c1a8891b05ae1dda055c40f018e00d4055815510461a3c12e880d03820e3a03cc2bd00d60c9446a8078868b0e54035847886771ef41b4860283131954402415d831205743d542d785ea0ade19b8826831317740c4883107fe062441882b706ee209c3cc801f0c3e0bdc01984770cea062415b83650f3220c41af8344856f20b415b84e510450ade0c4883105fe100c08d82b701b603ec070847704c620341508031014e1e3c3cc42b7831220c408d847702ba1f7c09088230c3e20b420182b71116104400b86d310ce250c25d42b790620bfc3cc80b7002e0d940b6886705ae10ba0c4c11b08ee139430d85dd1046206c48888b90fbe0054131811f0f32203415087770062187c00f833b066e0cd4416882705ea050415b85191042244c40281f70311187e053882c8c371394411811b11160dcc2eec7df024620ca272c1210fbd11de076879888df0fb4468444791d6220a222c1af036220ea1c6c38d073a1a6a1c6c69f07561a62166c6230c4a186c166847682e3187c31383a90c2d01fe03f85dd088a111c2728171082101fe23785dd088e260403f838c82e326040b845dd89ca1772085c32502150e061af8380801322ec2758009010d195643b817b128d194e13e89a88c9b02f412e80ca8c7704ac1098998827b04f412e886f123918be3b7825b0eb9188605c8363018518561f680a30efe1d42240c16f0a75069e240857f034d002e04e800a8c0703ac05c859706be237a151c2a30d7517de15386828b8b0abc34140bf817e006a064c0c90d5d0aae34182ab0d590ab615688f684e303a4138419b890a066a0cbc485032d11b607a887c8647007c191423b836e08ea235c46d08d509c60d782708b83185431087030766184a08ac389022916fe1bb80de8b27081c19542eb89160baa150c2a10bed157631787f90f51144642283fd10850206040809a844b08944d84495836219ea231c82d104e1ddc41285110fbd117e0dd879e865b0cb4147420d803e13e20fdc1fb041a118a221c3f70fdd10be17f8351115a10ba220c441111110a60e084288793100c1e4442f85fe0e0a20ec103072107760ee86f886a70bd41a943eb93061b9a0eec68705561aba0cdc1dd0335065e0cb8443085d0a8e15186ac87d3160421e43df813a117c468437b908a1efc1b48846867b0c042a1428784960a1a198c6790dd90b0624a84f0856f007c2e28944854306bc0db880c850b05f40c34259836e06e441b421984321b5a087c5130a52043a0e1c30d0385080e08f8202845b09644c941ff85421b0c31d82ad0d51) (ReplayFast.packedGroup 6 0x9ac1334045911a033a021c35f09721e12012c03108d1006e02280430fe6006c02e87c30f7a1f7c099882312aa206c09a8833004a1e6402f875102220cdc3bf8821104e089c34a880d0a26096c28f896d126e20c202fc79900861fcc00d805d0fbe1f0c0568025008a25f44188773119901763ef80430fe6006c3de805d106203ac083879906be030c28988bb00c60dac413805f10660cdc3ad40638f32010c3f9805d1062006c30187bc80bf1e6402e883100861fcc00d833a80bb017402187f3004a011402f882d00861fcc02e8025008a21e419280430fe602b4324405d9036017441080430fe6006c3de8025008a1e64127869512ea060428c82570d1e2034283882d00c61d4403cc0b112f9018e03a807b12ba07a432c877680bb010c3f9801b0f7a206c074805d00861fcc0128045022224dc3cc8751020e20b43bb80c70fbe0e8c03c405d905a0094022805d1036018c4108799049e18ca031c0430fe60094022810702221f7c3a880790726203a02ec0430fe60404012804500c621e402e81150721017e02f875080c7010c3f98025008a046402fc0b110f1010e012815d008a1acc320402580c6010c41880250fe6017c3de811b0fbe0f24416406380be1ef4021883100c61ddc1b4836b056e20ca021c043004a1acc3f94043905a010c419805f0f7a1e6400f80250fe6029c073802f008a1f7c4a5890d0f961c2c29a8257104e0d94183841d1036087435a883505de2032021c05f0f7a00943f980a701ce00bc0318777008601140aa82d70fbe208c4a58651121a1c2c29b881b04ae09741b284b910e6040c406883508a217ec0c4405f80be1e62042c36708d9017e02f802501a1017e042802500be1fca042c7df0a66145404288cd106102163ef80250fe61454490804501fa021408a83910616191a042c045004a1fcc0318777029e1f7c0a88833008603f441683fb10462084089827d128a1c4435e881b04862652031c7df0f3200943f980ed0405017e08d8984804b046c00d87bd00be20cc0a68823004a203412e80630a1a148c482879880c7046c02f883302961f7c0a68823004a20343bb821500da0232012c05f106605340a58043010a00940cd81990461009601c8043004a0214108806300361ef402f88330fbe02f40a58777029a00bc021811b05e202ac41880eb06d6209c1848305105a20d441283ed00462424286852312ca25a4065881b036a095c21488050e3a08ba055c05f106605340a58085060e115a042c03900be20cc0a6882302961ddc3ef8043015620c407981a3084202141858307021103ce05588310072018c1b2801b0f7a017c41987df017a052c3bb814d005e010c08d801902ee078c0bd8805004203cc0ce88db104e0094036830b105a20944b782c70b5d03ce02f8833029a208c02180f303090426413882d104a0b1c10f40ab80be20cc3ef801b0f7a02f40a688230086046c07580ab0a4a08b4065881b04ae06842ea81e301e722a427040ab80be20cc3ef814b0236143c3ad406380be20cc3ef811b00361ef405e8063106211ec416814b0eee1494287846e810b010c01240638236017c419814b0156010c031803b0049018e02f8833029620b41f6801b0f7a1ddc08d882705ea11243cc405f80361ef4021805f106204043ef80850eee00d4056845100ca20b4413830b06da209449585650b36018a042c05f1062006c3de8043010a0db4413803b060e0092055c30b060e118a042c01b0f7a1f7c08d80850a4a165c3cc40858a1e25bc416405f80361ef41b4811b0fbe02f423d813d0a41010e3ef804300be046c04287bd008a1e642068365022a02ac1cf40858086021402283750819010e02f81a90236011441880f700861ef400d87f302120ffc41682ff0c01010e02f8831023603cc3f981730a3e14c41ff804282e7017c05e826b0236264c12d8903101903ce05e80f7023604f429080cd045a0da4079413d8a2a23343cc40f381e6208a085c06b0ec103ce0a68832810b0214022839906710216413808500361fcc02f80f3063e0424359801b0fe6046c0b085370aea249c41641098036034630f87f2810b209c02f811b0f7a03a404287f30fbe02f406883cf1065034602f87bd0fe61f7c068877702aa208c30f865081a31ef438b87bd008a0d941b5840d106102163ef80850eee1ef418f882700be046c05e806d01a20534411822d0a4222cc27a895b0ca60ddc3a840d18eee01b402f87bd01d2042a042c05f0f7a03a4413826b0236052c0a488330d1e1f7c1b680d10a4e158c41680638236255a02fc81b010a1fcc41680a7039e04240e388050042016c031805f10fe203401881a9023611dc3ab4109906a0c044164085820e006c3de805b00c6017c43f880d02361f7c0b981110f321d44072806b027a20cc04283950eee04240a4852d1046148c326413d80361ef40a5814d0eee208c04b813c82e71f7c00d87bd038e201402d806300be21fc406811b10421e6412989750182097428988230a5205340a488330eee0e54345410b8ec220ca083c01b0f7a02e43cc40ab849e208204cc1150789006e3ef80450fc6006c4c4882d0eee02c43a882b90f32006c0228145131a164440d80ef1312145c48988e3100a243c323401b808a1f8c3bb879901f2208c00d80990236051c3ef8833017601b4042882104fa)))) (q (q (ReplayFast.packedGroup 6 0x1cf2032c0fb0396006601e80e30e760424396801901f6097c39980d90e6a02540d481b1035a1cfc3978065016a02bc05987390e521c8438f840302560854241409581c61cec04a82ff0e71025612b8419082a04243968193082600642a4856909fe1c8c00f80d90e6a03ec018803d099e0254068843d0e7d036639180e30e760bf401e8361024a15b428e80d88033042439680e30e76095c20c84150e6206bc0c9854509ee1c8c00c873502c70bf409240198e62042439681af04ae106420a81930a8a14f4391815d0e56038c39d85490ad2055c39f830d030e006416a415d8832104c128818282af105420981bb060610f2092c41708260d84168410984c21cc412b841908260424442872b0e4609440c1853d0aa609ba071c0e3024a1cb4084c26102121cc2092c0e3035e06c439884b90e7d038e07181168217029c23a40e384ae106420a810b0e5a064c2a48541082e038c1b2837505ca1cda071c25708321054085872d0326151428a80310e46007c07e84170e4e02ec141806700da01ac390871f015a050c04985d101c6005c1b187350616228c388822904e9042e391825704c21cc40858729024a055c18583c5080e1d020abc7350e4e055c202839b0e7a0d8c1ca86d082af00f420a8413078a12bc17882730e7e0fa42ab412584c21cc43918257082e10541b283750e6e049439a82f305c215c40aac4f700830d8c0204125861604940a0c4af0e7d04f60df8052824b007c07e804b022a15dc04a8559007609bc0de872a822b0dd439b8033007a012c17c894c8217098c39982610e62095c085855502421c9a085c0a70e7104260d781b30e5a221439540e3807a238a06cc8e30e4d012e20b841506ca0dd439b82f905c1012618580cb030e19c40e4801902fa033c10788d28083105c20982fb0e7100f601e872901da1c8a01ec10b0e4e1c8c072872501e21cec05d8041007a01240718419082e045438f80b10096169c27584e900da1c840a180d902121cb2025c4b90e7e012c0248415082610f208ac7270e4603c439d84b90e7e02ec020803d0096012420c8417082a104c03582830b5210f2085c73101de1c8a084c419082a06440c9821104ae024c008850281b302b40e0826101b2220422888fd085210b2073c42b01ea039c1b74001814e0002083c2a908d5040e1d586d8801b003447c40ff903a135440f40f38d560ac434040eb877208041dd40e981ae25ca05fc2410035003e00780be81ab003c22040d1801e2692067c00f1291032e00785b0818f003c452409f801e2452032c00f0cb90156007827680a7003c4584051801e03fa01dc00f00c900e63d28828806f1e9441540358fe2027c3f6402b88e6124a014c81304b620e2007c029001e00d4303860f0056077c1e9870d019500d6014800f0c0e1814307802b074e17fc2e183b30bf100ae028803b007200d402a824700360bac2f1400f8052031c307800f005611f401d803508fe13c422c845d006e014402a828b047d00de01a803b09e2117418d83ad00a500ae4c085f8801f031c014884d0c1e12343a68809007220540d580210076212c01a800f006e1f04015879d013a03942b083b306a5031e01d8035018e0ee419f40c7818e183c01a803b09e20c6c4c080cf0c320eb431440cf930200d401d84f10636077c1ed85c0818f260401d8317053a00a401a82c109e210d418d8171018e184c1d58610818f0eb41664029818e00a430283b10bf9032e2ff83ad0bf1014e31485f5054e179a014c0cb018e077c316862b019e135426880d1005202642f0402980a6014401a8037023605d401440d1807600d41a489510c2d033e06384e68197031c01d80350c56260430b83a50c4e0c6c27840c783be183c1e985ff075617f2055c4af083d028641583f11051027e1fd8442813310fc2af83e7025902361f2831480c70ec435b405f85221c3434c869f076a1a5a02ec2c3057d015e32f8116808b1fa43b8811f0fad010e261819f090a08d40f0816301aa09a2007c755008a00dc09280450ed6010c007809e808b018c3bd80450ef200ec3c080390ede00dc3ae805102221d543a3876301ca042c3c3805f10f2046c0a6805d00ad017e01d878100c61dec08887470ec600dc3ae875501ca042c3c383ef080a1e0c3c282f506d6242a02bc03b0f02018c3bd81110e8e1d8c01b875d0eaa0394085878700ae23fc1af8785080a0262021c0370eba02e400f80e700be095c47f80cb0086149202fc0450ef2014c02a8278801f018c3bd80450ef200ec3c080390ede00dc3ae800f000a164c0888755024a1db43b5801f01ca06ac3c186cb00bd01ee462801a80c71d5401c876f006e1d7403d816b00c501ee3aa80450ef2003c0f3832b0eda094c2f440638e9a1db202fc2f50ead017612e877c808700e43b7803b0f0200dc3ae80e5092a1e2402280430ef1011601c80370eba18bc02e805f008a1d5202fc00f00aa106c3b6802700be081c3bd824f0ea9017e02a800f08361db4013805d007200dc317876f035e1d74074803b0f021d1c00e8755019e093c292877b03fa006c050867b030e1e2202ec05d006e1d7401c862f0ede06bc074805f0aae09ca02fc03b0f021e0c17a8039006e18bc2ef875d06da1e1c1b587850ede06bc07480050282109c3b584050be20d3c1a585f302ae17ba02ec0370072) (q (ReplayFast.packedGroup 6 0x21c286800904ae22e425888450f36212407883030419002601f877b0fc204dc10a804b00821e6c0048513119a12cc422404b813a210a020c1b10962212201fc117028e02b419a87e1007e12a445b801506261e6c12b82610422122c4098041080a046442288cd0a2613ac45e880703f20caa020c7e3022d00fe08b83d50fc500f619b877a804320e40d98021100d00ee17f8842806303b43cd402d82f623ec337821b03ce084411d801a804320e40d781bb1026113c42440198066001419b8840801b029c4214007838a014a001c04b001a1ca439c80030e4a1c9c05e811d000e1c840368030800f003439480030e4a1c9c08e8739014e00f42268453003213d420085b3121a14c427680210e6e0cdc39e839507a219cc00340218e720034394803d0b6614c42b78417082a0bd416f40198a66003439480030e4a047439c80a702bd003600c873500421cec185873900061c94017803d0832105c0808727017a003438f801d014601ac14184e90a0200b439080ad007606a424e82f50b2a182c39b402d80061c9405e81310061003639180190e6a008439d82d9003e006439a80210e760c2c06781a901621c9c080873900061c94017803d082a104c193800d005a00fc20283c510da0dc438485bb032e0354218866b0c621cfc39782370ad500fe39c80030e4a1cf409a8478805b006439a830b00061c941b283c5080a1cf41b68064801b006439a8329063e02c40018725017a0c2c01e80c30a3a15e40068365078a0fbc20283b70e7900360018725005e00f420c80bd003e105c006806d0e42019c32788e1023604cc39e8093044a1cca010c73900421c9c39182ff1341008601680030e4a008439081310e4d00b639c802d0e450086001872506d2008439e4031813a000c392802f007d00b60018725005e007c05c802d0e7a00c40108721013a00fc0368726807f106420b894e8063000c39282ff0b2e149c2a383fd006100b6001872501720bfc1b483f706be1152010c0030e4a0dac19b873680331ce43918019082e104c1b182fa80331c8c2b6851d00061c9401e862080071c8c08b872700061cd40118419082e02ec00c81430e4200b403684e90ace010200cc019022e1c9c05d80030e6a00f420a88b706ca00842b884cd0e6e0dd439d836111ea058a010c00302aa1cd2001c0190e72000c01f80210e52100c1fd873b11721cf2010c7270032000c39180210e5e172c00a80610e7e12c403787310a7e061c28c806880c3000c00c88b706ca03e401f8723003e008439787390152105c20a841303720c04247811508761cec2d383f70ade1cf417085bf0e6d00fe00c80030e7200843978415082600fc2e580610b0214fc037873f03720c04247843a80df005439184b10e6206dc0ae81870e5501860018019007e172c00a87270e461464030873f09621cc40c3806992261caa030c5190006006401f88b70e4e1c8c00f80210e5e1ce405481b9022a233439d403f80421cbc01e8729007e14dc4d5403f80061ce400c84170ae600fc37f836506ea24e439b403f8e721cec17f85810032000c01f83650e0a1cc40ab874109561cfa01fc73b0e46242c393400380061cec08d80210e5e1ce4054803d0e4e00fc39e814702a2054c39487210e66100c4bb8898807f1c9c39c80030e760bfc08d83f7007e1cdc03081430e42182c1ef40618e4e00fc39b873900061cec1fb83b900420064394840b00c2053c390816d0e45018616483050e660a244bf81a7092d00fe39c80030e760fdc17f803d082e25ac1b3856f0b0e0e0a001c7270e46007c01f8729061603f408d80210e5e1ce4054803d00c2000c036806b0e421c7c38881a90e1e0bd40324061817600fc394801f02361ce401e8419082e018439081510e7a042c29884e9006601960f6873680c31ce4010872f007a05b431d873d02a61cca01fc11b0e72008439780190832105c20a814502861c9c3998721043e084c016806d0e6e022c01f850b016e0a0c025c01f0e4500c601e838080430084025803106ca1ca439c873b08060bfc053873b0e5200f4391858b070100c601087290e72012c39d8403014e00f420c84170e46007c0188721005a018405b872700da047c034406180621c8401680190e46007c01087290e72012c39d840305fe029c0328731007a038408d8167007a259427c873f036606bc39581f30e5900c603a871f00321c8c01087290e72012c39d840305fe029c032873100de2374399803101ba0384030808502a21cdc20582c9034e0a2404884968063007c00c801503de1c9c3968121006206bc32b4075804201d4089406989d2063a025c0210e52019439887390616050407e80a7003200f420c841703760c04025872b038a00ec1e180b30e421c7c016801d09be01a408a84e9016e0372025c1bb0e4e1c8c27e815c804301943988019082a104c04a873b0616032c029813d0e7e117c0e2872d0e56008437f814502861c8c399872104a208540bc402180421054209804b022a26bc2bb4095816a03e403287310e7200f420c841505fe0254119803b0e5a06a40e681c500621cfc39581570042169c2b4852b009e13ac3d6809d03221c7c390821100de050c049409585fe03e400c8417082a0c34182873f0e6e055c2d3856f05c225ac1b2861d0e79021639d87390806029c08d8151010a) (ReplayFast.packedGroup 6 0xe541ce863e800f00043df879b0172039400580c31086005c42380010f7e1f8409a80210c820fec3fa879b0a26146428f859706da0f044208307002a001c2cf8634804300043df8017108e1f8409a800b10861e6c05c80e500421fd4061864f11fe144c28c836d1176147c4208307002a20e4116825b107a204c0a4813d08de1dea010c11b0172029c1fd810c802f002c42180010f7e1e6c3f080170e261fd200bc7e1002e002c421810100461f8400087bf0f3602e407280c311fe144c45d8529004a052c0a6877b107a01b4010829f1351009600087bf0f3602e407280c30a2622ec3f081190efe25bc3bd402380021efc3cd80b901ca00bc08d813102661dec41e877f09e625543a98337003620e40518841036e264200bc00b108600043df879b0172039401780170202008c3f0813102661dec41e84f312aa089c00d883910260a84054825b09f6030c06282f1000e1462011c0010f7e1e6c05c80e50016030c28988bb002e084442187e1004224f43bd4021813a242200bc00b108600043df879b017203943fa80a7002e0914498401780021efc3cd87f5014e084405c80e5005e030c49885190a2a049c2a78533107a05a411082270036204c0d68589069a08f2005c00b002e006600087bf0fea04743f040178016040408d805680171e6c005830b0061002e42180010f7e1e6c05c80e500160f141b280cd0a4a0054003839e802b00043df879b01ca007c01780510972006c42480a906020812003c0010f7e1e6c072801f005e20e44578007003602a40db842712a60c0441f80491091002e3f087f50f36210c05380010f7e02e4072800b06ca1a34066400b8fea210c05380010f7e10742f580010f7e1fd43cd8843014e20e4328883d04ae096c409892f005a22ba004c1350689001612b80010f7e12e41778028800300840058001000a1fd43cd800d021a02ec3f04001800a1fd4004884707ea000400287f50012211c00e884501fa008400c8873081a0e441a182f106160c3c420883f108621240198023014e009406e80170fc2005431b8083037206c43bd882103de204a018c363107d009600287f50f3603b40b080250a69008600287f500120084423402590921e6c00f8333004a20e41308812803b0d7c3cd4001803a00044438001107e210c0048847000a1fd400e884507f203d405383650642268a000c009108e00143fa801d108a0fe41b28001063e210c07a80a7085d0006000893f108100064218365003a211417b80050fea03d4004884707f20e0c2c3856f05c60b74162891f107e16342ba80a700020d541a88439063e234c424401d800a1fd40048847002e0fd44218019000a1fd40048847003a1904010c1230fc100761b283751082046c17a80050fea0024423810b0a7214c418f856f12b224e441f82c5114500660048005081d005e00280310fe9002e00287f500120fd442340058016001400484088017002c3f08005108a0024423884307ee190409c87e30ef5002e3f08005108a0024423811b02861dec03687e10f3602ec466839512c10016002816f0012211c00587e1072a12a400b879b07361b441b18491107d002e002884307de03e41b2838706ea210417a800b00a2006c05480190162027c43f81cf10262124247842306aa16e4171400b800a05bc0048847001620f43f08863072a04ec31f400b90720dd44208005070e0d9442183ef01f205143cd80ef0032027c00587e0803315f43a9400b8352016c3cd801f059e15f441f8753001602a404e882109321dea005c2f50066126c2a1856f063e250445140058fc200141ba884106ca0024423884305ea006408d81430ef6002c2ce89568033002400283751082210c17a801900660d9428180170f360074104801b0152124441f891f0a82007c25784b304b220e4077804e803b211c421883d09ba0a241f981fe8033001406b80790231001607c8009000a036c0a181190162103406340058fc203e400488470f36007401086ff000a02b418985ab07360eea002c7530ef604e449987530ef6025c00280150a1a142c00c88b3107201dc44f81e7065607a2010c7e1003a1d4c3cd80f90236050c002877b012e23442868019096620e200ec7e10012211c03c814501a60a2441e839b072a0a8c26e86ea8033007c13580ef004213e417883908013045c0a3800910721f8400c840506e61e6c0778707108200cc4218021003a01e43a9401d8646192c41f4019803200ec00e884080770cdc025877a803b007441f800910721f843cd884501ee0b3c421401d822e002441c80190fc21e6c422835f003a2084466851d0a8e03e44218511013a15ec3bd8849061a17b200ec0a91085006642280190ea61e6c1af87e10f3602ec004883901ee0074420803305ee13ec0db81b31042062c403401d8fc202ec08b80b1001220e407b80f9066e00ec00284fb035206ec43d88488033002441c884501ee045c07c8147007e210401d895f016e1e6c00e8019004213ea00ec01d1072211407b888700320cdc010893f0ef6127418f8962807f1f8400e80091072211407b803305ee00fc2138519119a1e6a01fc0210013045c07c8147007e204c0208009107901060a385911116097c4c683d700b900fe13081c1089616fc25880150349002601f877b0fc201b409b8117028e012c00282150082))) (q (q (ReplayFast.packedGroup 6 0x6402886d2804b000c0038447004a11941e583ab0d32198414b854b063a03ca012c005004900860028021004b040c0014021804200643674021800611cc003870d0756156c2eb84ef0cc2218434c4013874e000a006c27b000e000c232800d0132004c3868865004a00661d5800280270e4c096400f8e1a001a006c015020a09ec0038003005a0e9c007824b00261c340068281007219a2009c015000609ec01683a7001e001c1888003002a0e9c125810504f6001c140803100721bc401a8664801f1a7400380030e1a196c00686a108e6041a006c4870082004a003c03f0989000e0018007007600f2003c007000604b2003c00f0dba00cc37c80030dde230c2ec85850782128c36b82b3011a005400c85c3005d000e0228003002a003c36e80330df21a7c01086bf03b600cc37c800f0dba11cc023800700661be400786dd00061a7c333801500421afc23985db0b46153400686f505621a1c45f82af03a6085c0c68923086a05fc379400d8bb6168c34f8667086e1bca003c69f0006005400786dd06b600cc37c804b094611cc25f86af10ea009c2ec4003809e0f7400180330df2003c36e84730ab617642c285db0b0615340b7811b00960fbc25186090c1a1c344328667081e102c34388bf001a119c25b84b50682163c01587f109b6111418080e6800700cc0b783dd0006012401e870d000e12b4205404987521b5a007c0330df2003c1dc80490dde0e241ce86e9079600540b7840a80071be445a800303b9012600780330df20ef4024400f801e00541f086e900a601343774053801e0054028c3890901003e0288053005e003c35f839d0dd200cc37c8291050100be0198011000d003e02986d702360e241ce86e9075200f41ea83110a7626cc01782e900fa0444146800e80a71abc34f886b0dd200cc37c847310ea176425284bf0dae0d64013405180921c34027c12f0dad013636b83930ff900ce21f80330259012e1e38044809321ac37440478ab601161ce86e8807f0e742af403d8d8a157c1ce86cd07561b1a01ac4890e3500ce1f1886280631af41528684805f23c4448402d8526017a013c5bd0de5001e00382b100010096340821903ae1b62011c0630d79007e1d586b68027138c04c83db0026026c0184005891a001200dc48d0035001e2468006803b1234011400b801600f2009c2230079004624684e6801b12341204005800a10fc00686850d0e00441d9867e801b00fc0064011801a0f8c18a400d887e04b2002c0050422076c1204005807a001402284e30422003426a81db0662004418a8504802317941d988c4801b00141448869007a0114271821105321412002c04509c6004426a800d000a1f8c43188f306710016108804509c6004426a8025023600344c684d3005e09ec256801f02220074016813f026a004c3af879110a602b40498005004e09443e7402d8f1a1e8c3dc8749017623341ca806b021d004e08d813f026a1d7c42980ad0126001400981a1026a1f6c3e883f104b61a4a00ec11b0f761f743cb882f003a214c0568093119a001400980270a360684401855910160944138401f808a009400884e309aa076c256801f053a1ed407f81350fa9007e0168032803b011c3dd400d804a046c108885b004a011400884d509c600f408b8081003a0cfc36981ed001a007c01a87ee803f047c091877480230094024801f009200bc012811b042215742bf80df01c201640084049804a046c1088049015a121c038845b051d01260178025023602942bf88b6808f1dd409887dc808b10fc2cf804504220f8c0238007074e008a023c3e30b32135c4418338808b166426b8211008e01141984047842202fc2cc84d7008b220c36483e3041500c627180308083138c26c403f87c6225a01ec03d0da9006e01784e7003500f637b83b1113a04a437b40118022024a01dc6d7075e1bba01cc29503a900de24583d5118216b404782db05ce10940c6805504c900c61ed8408804f004c03981f7004d006e0038023048200c400d40358fd61e4a00fc045003e00d43e4402f856a10fc017812c806b011400f81370ec900ce34886ee80630e9c198402f91360a3a00ec035003a0fe401c402d81420ff41f9882e80530a8c375402581320052011c24107d6006a010c2a9020a0a1a00fc12b02421d7a002c7d3102e1d3c40c80050f65007601b87f08033032436e401784721b6c1de86de802b18f400a86410762190a00ac63d0c860e743ca400d8f221f6c1b087d8801701fc1ce84c4801305bc1ec4007848201ea000c29b05220002002c3690011000e0b781588003000c42280010f7e001c1bd836b108200f40258004800f00140238003108a1e6c3f085111215001600185110006211400087bf0f3602e40178005000e2464421400780021efc3cd80b901ca0014061851d0a8e000c422804d07090016001801d1089000e00087bf0f3602e407287430006001c1f7800b0fea003400a8005021a058429885330a3e14542cb890501820d5c124826d093e20e42a884b904aa06d44244005802e210c00a800700161fd400683ef00021efc3cd80e505ea0c04420884902c214c428f8597120a0d940024017802a001c00587f5001a0fbc00087bf0f36039400f878a802b0064005c00700021efc2028847001604d43f0400b800e10140b788470fc2) (ReplayFast.packedGroup 4 0x1b92009c00d072e000c00a8001000a1bac00786630d3621842e3885f098e1b6c00b801305da22541dc82010dc9005e0008005001200441ce8003001a003c00080050026005437586ad06fe0592009c39703e90026003886d002a003c0008005001a000c37586630d36007443085c710be0ab415886ac8003001c00485c300020024019839d002100260198013001a001c00186eb08e60024008870d0cc6041c219831900290026019800d0026000c0048017003200343758893112a128c37280ab0db5005e019800d0dd6004c003800308ca0aa401485f7002a005c00f88a10b921b9407486da803f175c277866d0d35005e0ad801710ca1b82004c033001a1bac23980130006119400482a9005217dc00a869b0002092c33681d90b9e17342e3858310be1b444bd86e51142129c1dc86db01ae0de2004c009001a00cc3758013000612f43a2884f0da2007c35684a5111e09341ae401f8006003400980330dd600242398465005a1a6c0eb85b7099209fc34184a103a216d426186e48013003400980330dd60a7400f86db08e6000c2328009005a075c17685b70d060ee425082bb0dca1024075400980660afc004812c803f003400184a3112600662eb827f0d35004e00686bb00060e74011400d801a004c00f8002802700840098025002a)) (q (ReplayFast.packedGroup 2 0x2c1cb812c8003001c4368001001e0024002800d00061194375847300221ab425281f50b6e132c044401180020034007866300060ac400d838d0d0607c43714009801e0004002800d000e000c23280150012004400b83970dd6198c34d847310c2173c2e385a50b06217c26386db00260a742e28043006e) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14947 : (runProg 6 (evenMask 217) (s14947,get4 s14947 0) p14947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h77 h78 h96 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s14947 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7488 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1115,(R u46 Z2469 46),(R (R Z4441 u32 32) u96 96)⟩,⟨(R u78 Z274 78),Z1470,(R u117 Z2843 117),(R (R (R Z5237 u32 32) u96 96) u106 106)⟩,⟨(R u68 Z590 68),(R u4 Z1837 4),Z3372,Z5680⟩,⟨Z885,Z2264,Z3692,(R Z7021 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7651 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1163,Z2613,Z4624⟩,⟨(R u4 Z346 4),Z1565,(R u57 Z3010 57),(R (R (R Z5351 u32 32) u90 90) u96 96)⟩,⟨Z708,(R u46 Z1935 46),Z3424,Z6061⟩,⟨Z964,(R (R (R Z2347 u77 77) u105 105) u125 125),Z3757,(R (R Z7172 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z7753 u64 64),(R u4 Z149 4),(R u4 Z149 4)⟩,(R Z1230 u96 96),(R u124 Z2700 124),(R (R Z4984 u32 32) u96 96)⟩,⟨(R Z461 u14 14),(R Z1603 u96 96),(R u57 (R u53 Z3122 53) 57),(R (R Z5520 u32 32) u96 96)⟩,⟨Z725,(R (R u103 Z2026 103) u104 104),Z3495,(R Z6565 u64 64)⟩,⟨(R u68 Z1004 68),Z2407,Z3861,(R Z7264 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z1375,(R u117 Z2751 117),(R (R (R Z5117 u32 32) u96 96) u106 106)⟩,⟨Z545,Z1789,(R u124 Z3295 124),(R (R Z5625 u32 32) u96 96)⟩,⟨(R Z780 u14 14),Z2151,Z3596,(R (R Z6926 u77 77) u104 104)⟩,⟨(R u117 Z1065 117),Z2440,(R Z4116 u126 126),(R (R Z7361 u64 64) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7538 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1120,(R (R Z2501 u104 104) u110 110),(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨(R Z303 u39 39),(R (R (R Z1496 u77 77) u89 89) u125 125),(R u117 Z2847 117),(R (R Z5246 u32 32) u96 96)⟩,⟨(R Z621 u14 14),(R u68 Z1854 68),Z3382,(R Z5763 u106 106)⟩,⟨(R (R Z915 u90 90) u114 114),(R u124 Z2274 124),Z3726,(R Z7036 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7673 u104 104),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1175,Z2649,Z4648⟩,⟨(R u4 Z353 4),Z1569,(R u57 Z3015 57),Z5424⟩,⟨Z712,Z1969,Z3441,Z6309⟩,⟨Z970,(R u46 Z2353 46),Z3794,Z7190⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z7768 u64 64),(R u4 Z155 4),(R u4 Z155 4)⟩,(R u57 Z1239 57),(R Z2715 u114 114),(R Z5000 u126 126)⟩,⟨Z512,(R u65 Z1689 65),(R Z3233 u64 64),(R (R Z5591 u32 32) u96 96)⟩,⟨Z739,Z2044,Z3506,Z6752⟩,⟨(R u68 Z1012 68),Z2414,Z3874,(R Z7295 u77 77)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z1393 u89 89) u123 123),(R u53 Z2759 53),(R (R Z5126 u32 32) u96 96)⟩,⟨(R u4 Z554 4),(R u103 Z1802 103),Z3317,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩,⟨(R (R Z784 u14 14) u32 32),Z2196,Z3633,(R Z6940 u104 104)⟩,⟨Z1087,(R u103 Z2444 103),(R (R (R Z4264 u32 32) u90 90) u96 96),Z7425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7595,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R (R Z2506 u104 104) u110 110),(R Z4476 u106 106)⟩,⟨(R u103 Z327 103),Z1505,(R Z2881 u64 64),Z5297⟩,⟨(R u78 Z692 78),(R u117 (R u103 Z1900 103) 117),Z3390,Z5789⟩,⟨Z940,(R Z2290 u106 106),Z3735,(R (R Z7056 u74 74) u77 77)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7681 u64 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1180,(R (R Z2663 u113 113) u123 123),(R (R Z4924 u32 32) u96 96)⟩,⟨(R u68 Z371 68),Z1590,(R u124 (R u122 Z3093 122) 124),(R (R Z5442 u32 32) u96 96)⟩,⟨Z716,(R (R Z1976 u104 104) u110 110),Z3469,Z6493⟩,⟨(R u4 Z980 4),(R u46 Z2360 46),Z3823,(R Z7201 u64 64)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7795 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1302,(R u53 Z2729 53),Z5029⟩,⟨Z518,Z1736,Z3245,(R (R (R Z5609 u32 32) u96 96) u106 106)⟩,⟨Z749,(R Z2052 u39 39),Z3563,(R Z6828 u64 64)⟩,⟨Z1023,(R Z2425 u39 39),Z3879,(R Z7320 u77 77)⟩⟩,⟨⟨(R u65 Z213 65),(R Z1418 u60 60),(R u117 Z2789 117),Z5165⟩,⟨(R u4 Z561 4),Z1818,Z3337,(R (R Z5637 u32 32) u96 96)⟩,⟨(R u78 Z797 78),Z2220,Z3644,Z6973⟩,⟨Z1098,(R u46 Z2455 46),Z4344,Z7431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7640,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,(R u57 (R u53 Z2525 53) 57),Z4512⟩,⟨(R u4 Z339 4),(R u78 Z1534 78),(R u57 Z2921 57),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106)⟩,⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),(R u117 (R u103 Z1909 103) 117),Z3417,Z5819⟩,⟨Z954,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3750,(R (R Z7117 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7696 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1186,Z2673,(R (R Z4966 u32 32) u96 96)⟩,⟨(R u1 Z389 1),Z1594,(R u124 Z3098 124),(R (R Z5512 u32 32) u96 96)⟩,⟨Z720,(R u103 Z2022 103),Z3475,(R Z6545 u104 104)⟩,⟨(R u4 Z989 4),Z2401,Z3830,Z7233⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7841 u64 64) u104 104),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1347,(R u117 Z2740 117),Z5041⟩,⟨Z540,(R (R Z1764 u106 106) u114 114),(R (R Z3258 u123 123) u125 125),(R (R (R Z5616 u32 32) u96 96) u106 106)⟩,⟨(R Z755 u77 77),(R u57 Z2089 57),Z3586,Z6905⟩,⟨(R u117 Z1053 117),Z2434,Z3883,(R Z7335 u77 77)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z1441 u90 90) u96 96),(R u53 Z2821 53),Z5215⟩,⟨(R u68 Z577 68),(R u4 Z1828 4),Z3353,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩,⟨(R u1 Z814 1),(R (R Z2238 u105 105) u123 123),Z3651,(R Z6991 u64 64)⟩,⟨Z1108,Z2461,(R (R Z4424 u32 32) u96 96),(R Z7460 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z7509,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1116,Z2472,(R (R Z4443 u32 32) u96 96)⟩,⟨Z277,Z1471,(R u117 (R u103 Z2844 103) 117),(R (R Z5239 u32 32) u96 96)⟩,⟨(R u68 Z592 68),(R u4 Z1838 4),Z3373,(R Z5685 u126 126)⟩,⟨Z888,(R Z2267 u60 60),Z3696,(R (R Z7026 u64 64) u104 104)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7659 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1165,Z2623,(R Z4628 u114 114)⟩,⟨(R u4 Z347 4),Z1566,(R u57 Z3011 57),(R Z5382 u90 90)⟩,⟨Z709,Z1937,Z3425,(R Z6129 u74 74)⟩,⟨Z966,(R u46 Z2349 46),Z3780,(R Z7176 u77 77)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z7758 u64 64) u104 104),(R u4 Z152 4),(R u4 Z152 4)⟩,(R Z1232 u96 96),(R u124 Z2701 124),(R (R (R Z4989 u32 32) u96 96) u126 126)⟩,⟨(R Z462 u14 14),(R Z1604 u96 96),(R u57 (R u53 Z3123 53) 57),Z5571⟩,⟨Z736,(R (R u103 Z2027 103) u104 104),Z3498,(R Z6567 u64 64)⟩,⟨(R u68 Z1006 68),Z2408,Z3866,(R (R Z7282 u64 64) u104 104)⟩⟩,⟨⟨(R u68 Z173 68),Z1384,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z5119 u32 32) u96 96)⟩,⟨Z546,(R Z1790 u39 39),(R u124 Z3296 124),(R (R (R Z5626 u32 32) u96 96) u114 114)⟩,⟨(R (R Z781 u14 14) u32 32),(R u46 Z2154 46),Z3613,(R (R Z6931 u64 64) u77 77)⟩,⟨(R u117 Z1067 117),(R u103 Z2441 103),(R (R Z4140 u32 32) u96 96),(R (R (R Z7387 u64 64) u77 77) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7575,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1121,(R (R Z2502 u104 104) u110 110),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨(R Z306 u39 39),(R (R Z1497 u77 77) u125 125),(R u117 (R u103 Z2848 103) 117),Z5285⟩,⟨(R Z622 u14 14),(R u68 Z1859 68),Z3384,(R (R Z5766 u106 106) u126 126)⟩,⟨(R (R Z916 u90 90) u114 114),(R u124 Z2276 124),Z3727,(R Z7038 u74 74)⟩⟩,⟨⟨⟨Z88,(R Z7675 u104 104),Z88,Z88⟩,Z1177,Z2658,(R Z4668 u126 126)⟩,⟨(R u68 Z361 68),Z1571,(R u124 (R u122 Z3089 122) 124),(R (R (R Z5433 u32 32) u96 96) u106 106)⟩,⟨Z713,(R (R Z1972 u104 104) u110 110),Z3443,Z6361⟩,⟨(R u4 Z973 4),(R u46 Z2354 46),Z3797,Z7191⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z7781 u64 64),(R u4 Z156 4),(R u4 Z156 4)⟩,(R u57 Z1242 57),(R u53 Z2725 53),Z5021⟩,⟨Z514,(R u65 Z1692 65),(R Z3234 u64 64),(R (R Z5594 u32 32) u96 96)⟩,⟨Z740,Z2045,Z3534,(R Z6767 u77 77)⟩,⟨(R u68 Z1013 68),Z2417,Z3875,(R Z7298 u77 77)⟩⟩,⟨⟨(R u1 Z180 1),Z1394,(R u53 Z2760 53),(R Z5149 u106 106)⟩,⟨(R u4 Z555 4),Z1805,Z3319,(R (R Z5631 u32 32) u96 96)⟩,⟨(R u78 Z785 78),Z2198,Z3637,(R Z6945 u64 64)⟩,⟨Z1088,(R u103 Z2445 103),(R (R Z4275 u90 90) u106 106),Z7426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7596 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1137,(R u57 (R u53 Z2512 53) 57),Z4484⟩,⟨Z328,Z1507,(R Z2883 u64 64),(R Z5320 u90 90)⟩,⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R u117 Z1903 117),Z3412,Z5795⟩,⟨Z941,Z2295,Z3739,(R Z7070 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7686 u64 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1181,(R (R Z2665 u113 113) u123 123),(R Z4945 u90 90)⟩,⟨(R u68 Z372 68),Z1591,(R u124 (R u122 Z3094 122) 124),Z5493⟩,⟨Z717,(R u103 Z2016 103),Z3470,Z6533⟩,⟨(R u4 Z984 4),(R u46 Z2362 46),Z3826,Z7227⟩⟩,⟨⟨⟨(R u68 Z161 68),Z7801,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1305,(R u53 Z2732 53),(R Z5034 u126 126)⟩,⟨Z531,(R Z1760 u106 106),Z3246,(R (R (R Z5610 u32 32) u96 96) u106 106)⟩,⟨Z750,(R Z2053 u39 39),Z3582,(R Z6847 u64 64)⟩,⟨(R u53 Z1027 53),(R u103 Z2429 103),Z3880,(R Z7332 u77 77)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z1419 u32 32) u60 60),(R u53 Z2808 53),(R Z5170 u126 126)⟩,⟨(R u4 Z563 4),(R u4 Z1822 4),Z3341,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩,⟨(R u78 Z799 78),Z2222,Z3645,(R Z6976 u104 104)⟩,⟨Z1103,(R u46 Z2456 46),Z4356,(R Z7433 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7642 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1160,Z2576,(R Z4560 u106 106)⟩,⟨(R u4 Z340 4),(R (R (R Z1548 u90 90) u96 96) u126 126),(R u57 Z2922 57),(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨Z705,(R u117 (R u103 Z1911 103) 117),Z3418,(R Z5821 u126 126)⟩,⟨Z956,(R (R (R (R Z2344 u77 77) u105 105) u110 110) u125 125),Z3753,(R (R Z7136 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7730,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1203 u32 32),Z2689,Z4972⟩,⟨(R u1 Z392 1),Z1596,(R u124 (R Z3103 u123 123) 124),(R (R Z5513 u32 32) u96 96)⟩,⟨Z721,(R u103 Z2023 103),Z3488,Z6549⟩,⟨(R u4 Z990 4),Z2402,Z3833,Z7235⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7842 u64 64) u104 104),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1349,(R u117 Z2741 117),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨Z541,Z1765,(R (R Z3259 u123 123) u125 125),(R (R Z5617 u32 32) u96 96)⟩,⟨(R Z757 u77 77),(R u57 Z2095 57),Z3589,Z6908⟩,⟨(R u117 Z1058 117),(R u103 Z2435 103),Z3884,(R Z7338 u77 77)⟩⟩,⟨⟨(R Z254 u14 14),Z1447,(R u117 Z2833 117),(R (R Z5222 u32 32) u96 96)⟩,⟨(R u68 Z580 68),(R u4 Z1831 4),Z3355,(R Z5664 u106 106)⟩,⟨(R u65 Z840 65),(R (R Z2241 u105 105) u123 123),Z3689,(R Z7000 u64 64)⟩,⟨Z1110,Z2463,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7476 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7511 u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1117,Z2487,(R (R Z4444 u32 32) u96 96)⟩,⟨Z281,Z1472,(R u117 Z2845 117),(R (R Z5240 u32 32) u96 96)⟩,⟨Z615,(R u68 Z1848 68),Z3375,(R Z5691 u126 126)⟩,⟨(R Z911 u90 90),(R Z2268 u60 60),Z3719,(R Z7030 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7666 u64 64),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1169,Z2639,Z4632⟩,⟨(R u4 Z351 4),Z1567,(R u57 Z3012 57),(R Z5396 u90 90)⟩,⟨Z710,(R u46 Z1939 46),Z3427,Z6193⟩,⟨Z967,(R u46 Z2350 46),Z3789,(R (R Z7182 u77 77) u104 104)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7762 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,(R Z1233 u96 96),(R u124 Z2709 124),Z4994⟩,⟨(R Z466 u14 14),Z1659,(R (R Z3180 u58 58) u64 64),(R (R (R Z5588 u32 32) u96 96) u106 106)⟩,⟨Z737,(R (R u103 Z2028 103) u104 104),Z3500,(R Z6597 u64 64)⟩,⟨(R u68 Z1008 68),Z2411,Z3868,(R Z7291 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z1389 u89 89) u123 123),(R u53 Z2755 53),(R (R Z5120 u32 32) u96 96)⟩,⟨(R u4 Z548 4),(R Z1791 u39 39),(R u124 Z3307 124),(R (R Z5627 u32 32) u96 96)⟩,⟨(R (R Z782 u14 14) u32 32),Z2189,Z3620,Z6934⟩,⟨(R u117 Z1069 117),(R u103 Z2442 103),(R (R Z4204 u32 32) u96 96),(R (R Z7396 u64 64) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7577 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1122,(R Z2503 u110 110),(R (R (R Z4463 u32 32) u96 96) u126 126)⟩,⟨(R Z307 u39 39),(R (R (R Z1498 u77 77) u89 89) u125 125),Z2859,(R Z5290 u126 126)⟩,⟨(R Z623 u14 14),(R u68 Z1860 68),Z3385,(R Z5769 u106 106)⟩,⟨Z917,(R u124 Z2285 124),Z3729,(R Z7041 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7677 u64 64) u104 104),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1178,(R (R Z2660 u113 113) u123 123),(R Z4716 u126 126)⟩,⟨(R u68 Z365 68),Z1572,(R u124 (R u122 Z3090 122) 124),(R (R Z5435 u32 32) u96 96)⟩,⟨Z714,(R (R Z1974 u104 104) u110 110),Z3445,Z6409⟩,⟨(R u4 Z976 4),(R u46 Z2356 46),Z3799,Z7193⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7786 u64 64) u104 104),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u57 Z1248 57),(R u53 Z2726 53),Z5022⟩,⟨Z515,Z1729,(R Z3235 u64 64),(R (R (R Z5596 u32 32) u96 96) u126 126)⟩,⟨Z741,Z2047,Z3540,(R Z6805 u64 64)⟩,⟨(R u68 Z1015 68),Z2420,Z3876,(R (R Z7306 u64 64) u77 77)⟩⟩,⟨⟨(R u1 Z186 1),Z1396,(R u53 Z2762 53),(R Z5150 u106 106)⟩,⟨(R u4 Z557 4),(R u103 Z1808 103),Z3323,(R (R Z5634 u32 32) u96 96)⟩,⟨(R u78 Z786 78),Z2207,Z3641,(R Z6958 u64 64)⟩,⟨Z1090,(R u103 Z2447 103),(R (R Z4291 u90 90) u114 114),(R Z7428 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7604 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1146,(R u57 (R u53 Z2518 53) 57),Z4488⟩,⟨Z334,Z1509,(R Z2906 u104 104),(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),(R u117 Z1905 117),Z3413,Z5801⟩,⟨Z942,(R u46 Z2299 46),Z3741,(R Z7071 u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7687 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1182,Z2666,(R Z4951 u90 90)⟩,⟨(R u68 Z377 68),Z1592,(R u124 Z3095 124),(R (R Z5509 u32 32) u96 96)⟩,⟨Z718,(R u103 Z2018 103),Z3471,Z6537⟩,⟨(R u4 Z986 4),(R u46 Z2365 46),Z3827,Z7228⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7822 u64 64) u104 104),(R u68 Z162 68),(R u68 Z162 68)⟩,(R Z1310 u58 58),(R u53 Z2735 53),Z5035⟩,⟨Z535,(R (R Z1762 u106 106) u114 114),Z3247,(R (R (R Z5613 u32 32) u96 96) u106 106)⟩,⟨Z751,(R Z2055 u39 39),Z3583,(R (R Z6900 u64 64) u74 74)⟩,⟨(R u53 Z1032 53),(R u103 Z2432 103),Z3881,(R Z7333 u77 77)⟩⟩,⟨⟨Z228,(R u124 Z1429 124),(R u53 Z2810 53),(R Z5176 u126 126)⟩,⟨(R u4 Z564 4),(R u4 Z1825 4),Z3351,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩,⟨(R Z809 u96 96),Z2224,Z3647,Z6979⟩,⟨Z1104,(R u46 Z2458 46),Z4392,(R Z7452 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7643,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1161,(R Z2581 u58 58),(R (R Z4567 u106 106) u114 114)⟩,⟨(R u4 Z341 4),Z1553,(R u57 Z2928 57),(R (R (R Z5345 u32 32) u90 90) u96 96)⟩,⟨Z706,(R u117 (R u103 Z1913 103) 117),Z3420,Z5822⟩,⟨Z958,(R (R (R Z2345 u77 77) u110 110) u125 125),Z3754,(R (R Z7144 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z7740 u64 64),(R u4 Z145 4),(R u4 Z145 4)⟩,(R Z1207 u32 32),(R Z2690 u60 60),(R (R (R Z4981 u32 32) u96 96) u106 106)⟩,⟨(R u1 Z398 1),Z1597,(R u57 (R u53 Z3110 53) 57),(R (R Z5514 u32 32) u96 96)⟩,⟨Z722,(R (R u103 Z2024 103) u104 104),Z3489,Z6557⟩,⟨(R u68 Z999 68),Z2404,Z3837,(R Z7237 u64 64)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7852 u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1358,(R u117 Z2744 117),(R (R Z5102 u32 32) u96 96)⟩,⟨Z543,(R Z1787 u39 39),(R (R Z3260 u123 123) u125 125),(R (R (R Z5623 u32 32) u96 96) u126 126)⟩,⟨Z758,(R u46 Z2137 46),Z3591,(R Z6916 u64 64)⟩,⟨(R u117 Z1062 117),(R u103 Z2436 103),Z3886,(R Z7340 u77 77)⟩⟩,⟨⟨(R u78 Z263 78),Z1450,(R u117 Z2834 117),Z5228⟩,⟨(R u68 Z581 68),(R u4 Z1833 4),Z3357,(R Z5665 u106 106)⟩,⟨(R u65 Z843 65),Z2242,Z3690,(R Z7008 u64 64)⟩,⟨Z1113,(R u46 Z2465 46),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7478 u64 64) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7530 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1119,Z2499,(R (R Z4456 u32 32) u96 96)⟩,⟨Z302,Z1473,(R u117 (R u103 Z2846 103) 117),(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨(R Z620 u14 14),(R u68 Z1853 68),Z3376,(R Z5761 u106 106)⟩,⟨(R (R Z914 u90 90) u114 114),Z2273,Z3725,(R Z7035 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7672 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1172,Z2646,(R Z4644 u126 126)⟩,⟨(R u4 Z352 4),Z1568,(R u57 Z3013 57),(R (R Z5418 u32 32) u96 96)⟩,⟨Z711,Z1957,Z3430,(R Z6253 u77 77)⟩,⟨Z968,(R u46 Z2351 46),Z3793,(R (R Z7187 u64 64) u77 77)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z7767 u64 64),(R u4 Z154 4),(R u4 Z154 4)⟩,(R Z1234 u96 96),(R u124 Z2710 124),Z4995⟩,⟨Z493,(R u1 Z1663 1),(R Z3232 u64 64),(R (R Z5590 u32 32) u96 96)⟩,⟨Z738,(R u103 Z2029 103),Z3505,(R Z6730 u64 64)⟩,⟨(R u68 Z1010 68),Z2413,Z3873,(R Z7292 u64 64)⟩⟩,⟨⟨Z175,(R (R Z1391 u89 89) u123 123),(R u53 Z2757 53),(R (R (R Z5125 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z551 4),(R u103 Z1796 103),(R (R Z3314 u96 96) u126 126),(R (R Z5628 u32 32) u96 96)⟩,⟨(R Z783 u32 32),Z2194,Z3632,Z6937⟩,⟨Z1076,Z2443,Z4224,(R (R Z7397 u64 64) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7587 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,(R (R Z2504 u104 104) u110 110),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨(R u103 Z317 103),(R (R (R Z1499 u77 77) u89 89) u125 125),Z2878,(R Z5296 u126 126)⟩,⟨(R Z624 u14 14),(R u68 Z1864 68),Z3386,(R (R Z5772 u106 106) u126 126)⟩,⟨Z938,(R u124 Z2287 124),Z3732,(R Z7042 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7679,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1179,(R (R Z2661 u113 113) u123 123),(R (R Z4908 u32 32) u96 96)⟩,⟨(R u68 Z366 68),Z1573,(R u124 (R u122 Z3092 122) 124),(R (R (R Z5441 u32 32) u96 96) u126 126)⟩,⟨Z715,(R Z1975 u110 110),Z3446,Z6453⟩,⟨(R u4 Z978 4),(R u46 Z2359 46),Z3800,(R Z7196 u104 104)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7790 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1300,(R u53 Z2728 53),Z5028⟩,⟨Z517,Z1734,Z3237,(R (R (R Z5608 u32 32) u96 96) u106 106)⟩,⟨Z748,Z2050,Z3548,Z6818⟩,⟨(R u68 Z1016 68),(R Z2423 u39 39),Z3877,(R Z7308 u77 77)⟩⟩,⟨⟨(R u65 Z202 65),(R Z1415 u32 32),(R u117 Z2782 117),(R (R Z5155 u106 106) u126 126)⟩,⟨(R u4 Z560 4),Z1815,Z3331,(R (R (R Z5636 u32 32) u96 96) u126 126)⟩,⟨(R u78 Z788 78),Z2212,Z3642,(R Z6970 u64 64)⟩,⟨Z1093,Z2454,Z4324,Z7429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7638,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1151,(R u57 (R u53 Z2524 53) 57),(R Z4508 u126 126)⟩,⟨(R u4 Z335 4),Z1518,(R Z2909 u104 104),(R (R (R Z5340 u32 32) u90 90) u96 96)⟩,⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),(R u117 Z1907 117),Z3415,Z5818⟩,⟨Z950,Z2321,Z3749,(R Z7115 u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7695,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1185,Z2667,Z4959⟩,⟨Z387,Z1593,(R u124 Z3097 124),(R (R (R Z5511 u32 32) u96 96) u106 106)⟩,⟨Z719,(R u103 Z2021 103),Z3472,Z6541⟩,⟨(R u4 Z987 4),(R u46 (R Z2370 u14 14) 46),Z3829,Z7229⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z7832 u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1341,(R u117 Z2737 117),(R Z5040 u126 126)⟩,⟨Z538,(R (R Z1763 u106 106) u114 114),Z3257,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126)⟩,⟨(R Z753 u77 77),(R u57 Z2086 57),Z3585,Z6902⟩,⟨(R u53 Z1038 53),Z2433,Z3882,(R Z7334 u77 77)⟩⟩,⟨⟨(R Z249 u14 14),(R u124 Z1430 124),(R u53 Z2817 53),(R (R Z5209 u32 32) u96 96)⟩,⟨(R u4 Z566 4),(R u4 Z1827 4),Z3352,(R (R (R Z5648 u32 32) u96 96) u126 126)⟩,⟨Z811,Z2233,Z3649,(R Z6981 u64 64)⟩,⟨Z1107,Z2459,(R (R Z4422 u32 32) u96 96),(R Z7455 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7649,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1162,(R Z2582 u58 58),(R (R Z4584 u106 106) u126 126)⟩,⟨(R u4 Z345 4),Z1564,(R (R u57 Z2929 57) u58 58),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩,⟨Z707,Z1924,Z3422,Z5989⟩,⟨Z961,(R (R (R (R Z2346 u77 77) u105 105) u110 110) u125 125),Z3756,(R (R (R Z7162 u64 64) u74 74) u104 104)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z7747 u64 64),(R u4 Z147 4),(R u4 Z147 4)⟩,(R Z1229 u96 96),(R u124 Z2697 124),(R (R Z4983 u32 32) u96 96)⟩,⟨(R (R (R (R Z436 u74 74) u77 77) u89 89) u105 105),(R Z1602 u96 96),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨Z723,(R (R u103 Z2025 103) u104 104),Z3493,Z6561⟩,⟨(R u68 Z1002 68),Z2405,Z3854,(R Z7256 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z1373,(R u117 Z2745 117),(R (R Z5115 u32 32) u96 96)⟩,⟨Z544,(R Z1788 u39 39),(R (R Z3263 u123 123) u125 125),(R (R Z5624 u32 32) u96 96)⟩,⟨(R (R Z779 u14 14) u32 32),(R u46 Z2149 46),Z3595,(R Z6920 u77 77)⟩,⟨(R u117 Z1064 117),(R u103 Z2438 103),Z3914,(R (R Z7342 u64 64) u77 77)⟩⟩,⟨⟨(R u78 Z269 78),Z1469,(R u117 (R u103 Z2835 103) 117),(R (R Z5235 u32 32) u96 96)⟩,⟨(R u68 Z589 68),(R u4 Z1836 4),Z3359,(R (R Z5670 u106 106) u126 126)⟩,⟨Z882,Z2243,Z3691,(R Z7015 u64 64)⟩,⟨Z1114,(R u46 Z2467 46),(R (R Z4440 u32 32) u96 96),(R Z7487 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14947 ok14947)

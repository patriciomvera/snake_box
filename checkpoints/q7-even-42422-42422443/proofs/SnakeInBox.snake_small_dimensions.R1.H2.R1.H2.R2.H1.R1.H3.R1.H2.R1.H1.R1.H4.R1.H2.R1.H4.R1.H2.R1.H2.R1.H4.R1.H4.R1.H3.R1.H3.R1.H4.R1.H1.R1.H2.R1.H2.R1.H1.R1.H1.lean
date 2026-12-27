import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1148555360443547838) (lf 1044912086343680012) (lf 90117)) (node (lf 10805829785) (lf 8925921326) (lf 891803990382542886) (lf 10805829785)) (node (lf 35738356228129) (lf 7527109350565335220276) (lf 35738356228129) (lf 35738356228129)) (node (lf 1826911) (lf 720658410395402262) (lf 1826911) (lf 1826911))) (node (node (lf 1384581) (lf 3309861) (lf 7010609502809062080526) (lf 1384581)) (node (lf 11879653541) (lf 1144016568994218042) (lf 8191246185913173721150) (lf 11879653541)) (node (lf 1646665) (lf 9150566947541339553850) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 1130506871300915232) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14027071633) (lf 3178833) (lf 882787994900316182) (lf 14027071633)) (node (lf 864788446778294416) (lf 1144052852743716988) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523106831) (lf 136354743648356) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 96763667480624) (lf 8523735143) (lf 8523735143))) (node (node (lf 10404369013426299748362) (lf 3416479) (lf 104457765847066) (lf 10404369013426299748362)) (node (lf 1126004372998078634) (lf 7084387488397454164012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 103367511432038389123694614) (lf 124804099424270) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007221) (lf 891820485003231300) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1138823) (lf 3482023) (lf 675618011176157198) (lf 1138823)) (node (lf 1351717) (lf 139647037456430) (lf 999895880608186416) (lf 1351717)) (node (lf 106115691421857) (lf 119858847760436) (lf 106115691421857) (lf 106115691421857)) (node (lf 139652943790294) (lf 1130507970141470742) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 13624254603) (lf 3211569) (lf 7010438369321756573716) (lf 13624254603)) (node (lf 24741897609229) (lf 13691297868) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 119859653066816) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 1044959918857977888) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1243022086067363844) (lf 3391835) (lf 747680005273993238) (lf 1243022086067363844)) (node (lf 33538661720085) (lf 1144001175226794014) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 137998642208788) (lf 14027432081) (lf 14027432081)) (node (lf 130857723298000) (lf 1022439173015715888) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 990895282853150860) (lf 136348368306183) (lf 6936768493214165762080) (lf 990895282853150860)) (node (lf 103916399665325) (lf 1116987273641574444) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076798002144061472918) (lf 855762001170251790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 1044959921408114758) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1155205) (lf 3162383) (lf 846754799297970190) (lf 1155205)) (node (lf 6641602578041397330052) (lf 102263507337270) (lf 891816085010481208) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 1144019866924613686) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 87967574261786) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3309881) (lf 738671706507608084) (lf 1171471)) (node (lf 6936768500368374268044) (lf 14630838362) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981896882577490058) (lf 138552156323916) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941731) (lf 1022431475628900388) (lf 1941731) (lf 1941731))) (node (node (lf 118207768879251) (lf 3408231) (lf 7674692293861860409366) (lf 118207768879251)) (node (lf 34638441930775) (lf 8486421095098641645598) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836819) (lf 738667311346778124) (lf 14832836819) (lf 14832836819)) (node (lf 2023669) (lf 124809065988152) (lf 2023669) (lf 2023669))) (node (node (lf 52228882915343) (lf 1035914784774340638) (lf 8560145022098342395936) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 1144013269854748718) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16711885001) (lf 81370504445972) (lf 16711885001) (lf 16711885001)) (node (lf 136905708339416) (lf 6936615359831718608908) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 335877) (lf 3293463) (lf 8117288046444081840142) (lf 335877)) (node (lf 126455112851590) (lf 139647037456438) (lf 1044956066809086008) (lf 126455112851590)) (node (lf 8412634141899923931268) (lf 1117019159478976566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 124809334456346) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3293509) (lf 1044916484390191124) (lf 3288473615)) (node (lf 91277957943850287122137102) (lf 17046683653) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849485) (lf 119861129461846) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 1130506871703568422) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825475609) (lf 3539307) (lf 8560289131788860375062) (lf 3825475609)) (node (lf 94300641405253634983526424) (lf 1116987273641312300) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098999269854691476) (lf 891789698677653516) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007157) (lf 936852083230507068) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 94566926106668) (lf 999889283538419748) (lf 122606218043535)) (node (lf 69823216705583) (lf 16643981358) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021967399051474) (lf 1022421578950361108) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8389369917) (lf 6125057699778824273932) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 548871) (lf 8523849793) (lf 8191210129628363997196) (lf 548871)) (node (lf 12953329817) (lf 112159112134702) (lf 7010609516003201613862) (lf 12953329817)) (node (lf 35738222010417) (lf 9371783757939645825076) (lf 35738222010417) (lf 35738222010417)) (node (lf 69825364451407) (lf 1022407285433204758) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1646737) (lf 3260711) (lf 7674701296663068655630) (lf 1646737)) (node (lf 3154485291) (lf 12885991488) (lf 8560289153779092930622) (lf 3154485291)) (node (lf 7047028807) (lf 136351925076026) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757233557544) (lf 882793494539173920) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1812111379) (lf 3342673) (lf 6125039690877872898070) (lf 1812111379)) (node (lf 3959873587) (lf 6862963501421172195358) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 138553901154406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 1130506872374657072) (lf 8523735087) (lf 8523735087))) (node (node (lf 12684894349) (lf 3539325) (lf 999902477677985818) (lf 12684894349)) (node (lf 68723839311931) (lf 9297996777246626889772) (lf 68723839311931) (lf 68723839311931)) (node (lf 135804653084887) (lf 738668410858405902) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 1022435875822960708) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204363) (lf 3178761) (lf 6493929531958414721038) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 837768495797583924) (lf 7305757426680649449520) (lf 88253503491431971867082756)) (node (lf 106115624304816) (lf 138550545711156) (lf 106115624304816) (lf 106115624304816)) (node (lf 139652943757470) (lf 1022425977131155478) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 1155085) (lf 3375413) (lf 7969669061156398088212) (lf 1155085)) (node (lf 33538124849165) (lf 1035940073407561804) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 138551351017536) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 1022413883442593828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12147957909) (lf 3539291) (lf 8191102048734865047574) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 8486313008707584557086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151171) (lf 138001326563388) (lf 5839151171) (lf 5839151171)) (node (lf 130857454665904) (lf 103360737280056) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 34636831121435) (lf 810734803271188510) (lf 891800691847659552) (lf 34636831121435)) (node (lf 139100906021037) (lf 119858310889516) (lf 139100906021037) (lf 139100906021037)) (node (lf 66526426882073) (lf 1022425976594284558) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 1044959922079203408) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1105927) (lf 3293455) (lf 972855590743392270) (lf 1105927)) (node (lf 8412526040113757855876) (lf 8926117942) (lf 999902477677985848) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 639030) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 91266109194266) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81605370651179753903570950) (lf 3440955) (lf 747678905762365460) (lf 81605370651179753903570950)) (node (lf 8707709974640019669132) (lf 15301927012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458688525) (lf 1117010363385823310) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958115) (lf 1022438072698765348) (lf 1958115) (lf 1958115))) (node (node (lf 7895918115861830975622) (lf 3539303) (lf 8560136009401529499670) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 8486466131094915432478) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832787605) (lf 1022408384273760268) (lf 14832787605) (lf 14832787605)) (node (lf 2007219) (lf 138003608223800) (lf 2007219) (lf 2007219))) (node (node (lf 52231030431767) (lf 1144001175697211422) (lf 8191345248612301635616) (lf 52231030431767)) (node (lf 35738356244511) (lf 12482723886) (lf 35738356244511) (lf 35738356244511)) (node (lf 52233044189211) (lf 1130491477332590612) (lf 52233044189211) (lf 52233044189211)) (node (lf 1040507) (lf 6051198665889813790732) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598033) (lf 3277083) (lf 738668407972724750) (lf 598033)) (node (lf 3288670247) (lf 102263641718842) (lf 7969849227131725791292) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 9298023806540972556346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 738678306463055904) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3227975) (lf 7231979442191768993812) (lf 5435957261)) (node (lf 35737416622125) (lf 1035953267547095140) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 136353804124246) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1022424878693253158) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780631) (lf 3391859) (lf 846764694902669338) (lf 10805780631)) (node (lf 34638710399003) (lf 6862999537914772619308) (lf 34638710399003) (lf 34638710399003)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 1022435875286089788) (lf 8389566565) (lf 8389566565))) (node (node (lf 999887088878010510) (lf 11543085063) (lf 7231979450987862016036) (lf 999887088878010510)) (node (lf 69823216672799) (lf 1144039658134208558) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 891794096724164628) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 7010510422517748121612) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 7969930265536739541004) (lf 286739)) (node (lf 2617548835) (lf 1105966) (lf 8191201136722760400934) (lf 2617548835)) (node (lf 4362575921) (lf 9298077846437966217268) (lf 4362575921) (lf 4362575921)) (node (lf 52232641437727) (lf 792716004433461270) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 7379454317793767374980) (lf 3440941) (lf 8191327224318187470862) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 1035933476337795136) (lf 8560226107782356140102) (lf 3959775243)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 16712016103) (lf 1130517866417356832) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161191059) (lf 3490135) (lf 7010483406417541988374) (lf 14161191059)) (node (lf 12550824099) (lf 9297933719155262193694) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 139654889193596) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1022424879364341808) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832279693) (lf 3441023) (lf 999917870841004058) (lf 14832279693)) (node (lf 35738221977645) (lf 105564659515436) (lf 35738221977645) (lf 35738221977645)) (node (lf 135804250415255) (lf 792711606386950158) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 1044942872669610052) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7231799294908138962958) (lf 1597587)) (node (lf 95119098552483) (lf 12080701492) (lf 8191201142220318539824) (lf 95119098552483)) (node (lf 106115489988768) (lf 9371981916323250487348) (lf 106115489988768) (lf 106115489988768)) (node (lf 811075) (lf 972859989528608790) (lf 811075) (lf 811075))) (node (node (lf 9887797121270329483268) (lf 3408183) (lf 81367618764820) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 119855827861582) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 9371981922920320254016) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 1022420480512458788) (lf 892971) (lf 892971))) (node (node (lf 1237015) (lf 3318163) (lf 846759197344727062) (lf 1237015)) (node (lf 846776247694688404) (lf 7527109338470707314718) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1794259) (lf 1022398488668962828) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 138001460478008) (lf 958515) (lf 958515))) (node (node (lf 52229017165847) (lf 864777998933950494) (lf 1044923081459957792) (lf 52229017165847)) (node (lf 139101174472885) (lf 138550008840236) (lf 139101174472885) (lf 139101174472885)) (node (lf 12691900403601495359512) (lf 990869989991612430) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 999920070199853148) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 581639) (lf 3227925) (lf 6125039686479826386958) (lf 581639)) (node (lf 30239724199971) (lf 1105974) (lf 990896377800671288) (lf 30239724199971)) (node (lf 11953940561512800755716) (lf 14630469686) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307497435301) (lf 15234170906) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 711647915559436422) (lf 3350935) (lf 6936768486617095995412) (lf 711647915559436422)) (node (lf 26941189316623) (lf 16643981317) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 15301640270) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 792724800526483494) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 3260777) (lf 8560145016600784257046) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 136350046027806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832836757) (lf 124803965452300) (lf 14832836757) (lf 14832836757)) (node (lf 2023603) (lf 1022421581634715708) (lf 2023603) (lf 2023603))) (node (node (lf 86441664369572064459407374) (lf 810742494416699399) (lf 7305658340891777351716) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 1144019866924613678) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961242) (lf 1022408384810631188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089211) (lf 8117243009348296425484) (lf 2089211) (lf 2089211)))) (node (node (node (lf 79791760605869320014184452) (lf 3211553) (lf 8191093037137563779086) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 1026922978548154426) (lf 8560172059089269456956) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 981886979388588090) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 1022408385615937568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3375437) (lf 8191210134026410508308) (lf 9731956877)) (node (lf 11215908654132547092496) (lf 1144039658738401380) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132676) (lf 9372081014206750490710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941677) (lf 1130517866820010022) (lf 1941677) (lf 1941677))) (node (node (lf 14563942553) (lf 3539315) (lf 990879885126008858) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 98967589650476) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65427317923927) (lf 1044912086344032268) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712114405) (lf 1044938474623098940) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 1035922481221517356) (lf 8191327236412815376420) (lf 1318945)) (node (lf 140200686117023) (lf 1144052852273938478) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853197) (lf 990873288526495764) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 8117360102938608271372) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 5903624714399380570126) (lf 1138821)) (node (lf 11476983971) (lf 136348502523950) (lf 8117423167627042734118) (lf 11476983971)) (node (lf 4362543137) (lf 1035926877187457076) (lf 4362543137) (lf 4362543137)) (node (lf 140202699612375) (lf 846759199962005526) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812062219) (lf 3408175) (lf 6051207677487115059220) (lf 1812062219)) (node (lf 12550758563) (lf 1144019867394883648) (lf 8560289168072744091736) (lf 12550758563)) (node (lf 14027399367) (lf 9298077853035035983936) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 999887084851019808) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 3277145) (lf 8191075027137100775446) (lf 1220629)) (node (lf 33538661834789) (lf 10603577374) (lf 33538661834789) (lf 33538661834789)) (node (lf 1513254010252525584) (lf 9372081021903331885156) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 15906709713) (lf 972874283179769904) (lf 15906709713) (lf 15906709713))) (node (node (lf 120957017686156) (lf 3178881) (lf 7010501426313609642016) (lf 120957017686156)) (node (lf 106115557187765) (lf 9298077842039919706156) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076798002144061571270) (lf 137998239203342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 1022438074980466758) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 106501) (lf 3244301) (lf 720654007852548110) (lf 106501)) (node (lf 99517413531813) (lf 1035926879402246196) (lf 8117450194722365145136) (lf 99517413531813)) (node (lf 5570617411) (lf 1135009369000722486) (lf 5570617411) (lf 5570617411)) (node (lf 1859779) (lf 1022439171270885398) (lf 1859779) (lf 1859779))) (node (node (lf 11611021453) (lf 3178809) (lf 7674566191972782178324) (lf 11611021453)) (node (lf 130304007577765) (lf 139647037456462) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 119860458373196) (lf 14698520779) (lf 14698520779)) (node (lf 811051) (lf 1022424878559035428) (lf 811051) (lf 811051))) (node (node (lf 84023517438318590189256710) (lf 3457381) (lf 999881586957025302) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 9297996769550045495326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 124803965206540) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 138001997414456) (lf 811091) (lf 811091))) (node (node (lf 17044242358287) (lf 10603446279) (lf 7305766425083811184672) (lf 17044242358287)) (node (lf 12685058221) (lf 9371981911925203976236) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 1044913185855660046) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 5903597691702104670220) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1630343) (lf 3162391) (lf 7010483402019495477262) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 136348368306230) (lf 990899676335603768) (lf 88859811120682653817520134)) (node (lf 15369543875) (lf 16912449590) (lf 15369543875) (lf 15369543875)) (node (lf 9003074083391570215076) (lf 124807723647002) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 86871016292486) (lf 3178821) (lf 891794094777892884) (lf 86871016292486)) (node (lf 34637770743847) (lf 16912449541) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082885) (lf 17046683726) (lf 114912724082885) (lf 114912724082885)) (node (lf 1663147) (lf 124805710282790) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 3391851) (lf 8117504223624242528278) (lf 5972893719)) (node (lf 66524816023607) (lf 9150620975343705309214) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832672917) (lf 855760901658624012) (lf 14832672917) (lf 14832672917)) (node (lf 1859795) (lf 1022424880169648188) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 837764097751072812) (lf 846766893926121508) (lf 105014166282383)) (node (lf 34638576148527) (lf 14362001454) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350227) (lf 124804502323220) (lf 122610379350227) (lf 122610379350227)) (node (lf 8389566557) (lf 6051252709085342334988) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1384583) (lf 3178789) (lf 846754799298215950) (lf 1384583)) (node (lf 7046897705) (lf 1116994971229945914) (lf 8560226102284798001212) (lf 7046897705)) (node (lf 1035937878814244998) (lf 1135009369000886330) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 124805307629600) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3408207) (lf 792716001010728982) (lf 10805715085)) (node (lf 12953460909) (lf 1144040758115811430) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 138553095848026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 1022439172344627238) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707987) (lf 3187075) (lf 91263223513114) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 837764092583657516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 47834326425623) (lf 675618016075104270) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072821) (lf 1022431477373730878) (lf 2072821) (lf 2072821))) (node (node (lf 1297071879269629976) (lf 1135001673158066220) (lf 8560081975002093977638) (lf 1297071879269629976)) (node (lf 1144019871287689374) (lf 1035926877187260468) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16980353243) (lf 1044916484390543380) (lf 16980353243) (lf 16980353243)) (node (lf 140204310257855) (lf 891789696731381772) (lf 140204310257855) (lf 140204310257855)))))) (node (node (node (node (node (lf 155653) (lf 1148555359906676926) (lf 8117414146134136815628) (lf 155653)) (node (lf 10805829777) (lf 102263507337262) (lf 936839987327336486) (lf 10805829777)) (node (lf 4362592313) (lf 837768491972378676) (lf 4362592313) (lf 4362592313)) (node (lf 52232909938767) (lf 1022405086409916438) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1646725) (lf 3162407) (lf 7969840194643703595022) (lf 1646725)) (node (lf 15637749925) (lf 918839886025949248) (lf 8191291221909447508030) (lf 15637749925)) (node (lf 4899528773) (lf 9298140900131284402234) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 855771896774901792) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14027202705) (lf 3211601) (lf 891795194289274902) (lf 14027202705)) (node (lf 1466419) (lf 1144052852877934716) (lf 1466419) (lf 1466419)) (node (lf 52232238784527) (lf 138553766936676) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 124806381371440) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805747853) (lf 3441021) (lf 855787287454646298) (lf 10805747853)) (node (lf 1548349) (lf 837764093925867564) (lf 1548349) (lf 1548349)) (node (lf 122610110882003) (lf 720654012348891150) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 1022425980218163268) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3514795) (lf 5903633721598635327502) (lf 1204359)) (node (lf 29140078338083) (lf 98964972421172) (lf 1044931877552980016) (lf 29140078338083)) (node (lf 106115691323553) (lf 125356405981236) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610177982622) (lf 882787996981035030) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 11476787339) (lf 3244337) (lf 7231799298206673846292) (lf 11476787339)) (node (lf 33538393350181) (lf 13691314252) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 125357211287616) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 747687704741068836) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12147925139) (lf 3440987) (lf 6936723451720333836310) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 6862999530218191224862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912656949392) (lf 137998776426518) (lf 114912656949392) (lf 114912656949392)) (node (lf 130857723297968) (lf 1130525564072607792) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1302559) (lf 774706006252159006) (lf 8191147090228696973344) (lf 1302559)) (node (lf 12685107381) (lf 1135001672419491884) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 1130507969604599822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1022435876628267088) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1220741) (lf 3211535) (lf 855761998686928910) (lf 1220741)) (node (lf 8412490009117514285188) (lf 105562042269750) (lf 936852081955274808) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 13690830902) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 124805307432986) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 25840603766799) (lf 3326265) (lf 7010501419716539875348) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 1026940570734198874) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 139651667968076) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 1130517866685792292) (lf 2056429) (lf 2056429))) (node (node (lf 118208171548823) (lf 3424615) (lf 7969840199041750106134) (lf 118208171548823)) (node (lf 31339772698647) (lf 9298077834343338311710) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352197) (lf 1022407284762116108) (lf 14564352197) (lf 14564352197)) (node (lf 2056437) (lf 124809334456376) (lf 2056437) (lf 2056437))) (node (node (lf 52231030431771) (lf 1116979578067157022) (lf 7674737335355692335136) (lf 52231030431771)) (node (lf 1564735) (lf 102258474139694) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 124804502077460) (lf 16711884953) (lf 16711884953)) (node (lf 136905574121688) (lf 7674485122781442850828) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 598021) (lf 3326231) (lf 8191075022739054264334) (lf 598021)) (node (lf 126455045701766) (lf 864793391962521658) (lf 1044957166320730168) (lf 126455045701766)) (node (lf 1630279) (lf 1144050653250650166) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 124809468690458) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3342661) (lf 7010609506107596963860) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 17046741118) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301381) (lf 9298140915524447191126) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 1022421580158320678) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972959257) (lf 3285391) (lf 747685501624123418) (lf 5972959257)) (node (lf 94300641436780481776779288) (lf 1135001672419229740) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1098997070428668052) (lf 1022425976460066828) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389599349) (lf 1022431477239513148) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592727) (lf 963864887183458348) (lf 7010609514903689986084) (lf 122608365592727)) (node (lf 69823216705567) (lf 16912449582) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126021967399051466) (lf 1130507970007253012) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727329366109) (lf 7010501415318493364236) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 155659) (lf 8523817025) (lf 8191237151226128269324) (lf 155659)) (node (lf 12953329809) (lf 117656670355502) (lf 7231970444888118886438) (lf 12953329809)) (node (lf 35738222010401) (lf 105565196386356) (lf 35738222010401) (lf 35738222010401)) (node (lf 52232909873183) (lf 747680008159674390) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1384601) (lf 3309863) (lf 7969849201842958352398) (lf 1384601)) (node (lf 3959791659) (lf 12886007872) (lf 8191291225207982391364) (lf 3959791659)) (node (lf 5436416069) (lf 138550948364346) (lf 5436416069) (lf 5436416069)) (node (lf 15638257893) (lf 1022424878290599968) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812127763) (lf 3408215) (lf 6493974572352735019030) (lf 1812127763)) (node (lf 12550840499) (lf 7527046288075924013086) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644900102929465358) (lf 139653412798566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1022421580829409328) (lf 7449731119) (lf 7449731119))) (node (node (lf 14832377997) (lf 3359103) (lf 1044938474622779418) (lf 14832377997)) (node (lf 33539064504365) (lf 9371783753541599313964) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610110881943) (lf 1022407284896333838) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 1022438074846249028) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335435) (lf 3211529) (lf 675618013189423118) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 864790093427638324) (lf 7674692308155511570480) (lf 88255274378863047984037892)) (node (lf 106115624304800) (lf 139650057355316) (lf 106115624304800) (lf 106115624304800)) (node (lf 1859683) (lf 1130512368188047382) (lf 1859683) (lf 1859683))) (node (node (lf 9887652990688889487364) (lf 3424565) (lf 8117243013746342936596) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 1135019265344110668) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 139650862661696) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 90166597713956) (lf 893027) (lf 893027))) (node (node (lf 1253525) (lf 3195229) (lf 8560036930209727168534) (lf 1253525)) (node (lf 103915996995749) (lf 9297969747952281223198) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839151123) (lf 639588119544446988) (lf 5839151123) (lf 5839151123)) (node (lf 129757943038128) (lf 124807186710584) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 52229017165851) (lf 810734803405406238) (lf 936836688792453152) (lf 52229017165851)) (node (lf 16980091067) (lf 125355869110316) (lf 16980091067) (lf 16980091067)) (node (lf 1549304248486510664) (lf 1022431474152505358) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8121032793) (lf 1022439175700070488) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 122887) (lf 3326223) (lf 990869989521309710) (lf 122887)) (node (lf 1368103) (lf 9060335670) (lf 1044938474622779448) (lf 1368103)) (node (lf 11953832472922519257092) (lf 14362001462) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134705812644037) (lf 124805710135322) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81605370723237347941498886) (lf 3473723) (lf 6936723450620822208532) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 15435874309) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140421) (lf 1135024762163740750) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 1022439172210409508) (lf 2056431) (lf 2056431))) (node (node (lf 963853893275631750) (lf 3178857) (lf 7969849206241004863510) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 119857371365406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14161584277) (lf 792710506875322380) (lf 14161584277) (lf 14161584277)) (node (lf 2056439) (lf 127550328954936) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431759) (lf 94566925844524) (lf 747687701855387684) (lf 52231030431759)) (node (lf 69823350956091) (lf 1116994970222805038) (lf 69823350956091) (lf 69823350956091)) (node (lf 51133398278171) (lf 738671709393289236) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007707) (lf 6124994649384040972300) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335897) (lf 3408159) (lf 6936714440123032567822) (lf 335897)) (node (lf 3825541159) (lf 981886982274367546) (lf 8191210156016643063868) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 9371810782835944980538) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 1022407286104293408) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288604689) (lf 3260743) (lf 7305766418486741418004) (lf 3288604689)) (node (lf 26941189365777) (lf 1117018060839911524) (lf 26941189365777) (lf 26941189365777)) (node (lf 121509793800333) (lf 138552827412566) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941733) (lf 1022425978204897318) (lf 1941733) (lf 1941733))) (node (node (lf 14563877015) (lf 3424627) (lf 855771894291628058) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 7084360466799689891884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232775721043) (lf 1022438071088152588) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566517) (lf 990895278759051324) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581619609750) (lf 11543830572) (lf 8191210142822503530532) (lf 999903581619609750)) (node (lf 69823216607263) (lf 1135033558256893998) (lf 69823216607263) (lf 69823216607263)) (node (lf 68725718605901) (lf 1022425976996937748) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054572732) (lf 6936768482219049484300) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 8191291194421656813580) (lf 548883)) (node (lf 11208532131) (lf 125353251864622) (lf 8560136018197622521894) (lf 11208532131)) (node (lf 4362575905) (lf 963869282075787316) (lf 4362575905) (lf 4362575905)) (node (lf 69825364418591) (lf 1022413882503069718) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1138699) (lf 3457325) (lf 8560262105793049591822) (lf 1138699)) (node (lf 11611234467) (lf 1035933476472012864) (lf 8560262136579375169606) (lf 11611234467)) (node (lf 7047094345) (lf 9298276008120105762874) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 972865487086747680) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 3178841) (lf 7231844335302459260950) (lf 12013723795)) (node (lf 12550824083) (lf 810734797835321374) (lf 12550824083) (lf 12550824083)) (node (lf 1513254010252525640) (lf 9150621013826612281444) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040927441) (lf 891809489886953520) (lf 16040927441) (lf 16040927441))) (node (node (lf 14832607381) (lf 3473791) (lf 999920069864292378) (lf 14832607381)) (node (lf 68723839311925) (lf 9371810775139363586092) (lf 68723839311925) (lf 68723839311925)) (node (lf 122609976631495) (lf 1022413881966198798) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 1044959921273897028) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597603) (lf 3326217) (lf 7305586271203111387150) (lf 1597603)) (node (lf 99517145063587) (lf 1026919680013271092) (lf 8560136023695180660784) (lf 99517145063587)) (node (lf 1597507) (lf 9372062981116543303732) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 1022435872735952918) (lf 811043) (lf 811043))) (node (node (lf 11610988683) (lf 3424567) (lf 720657307998093332) (lf 11610988683)) (node (lf 103915460059301) (lf 1105998) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107553867) (lf 9372081002112122585152) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 855774095798157348) (lf 909387) (lf 909387))) (node (node (lf 47832447000599) (lf 3514795) (lf 855766396733685782) (lf 47832447000599)) (node (lf 1098981675319574692) (lf 102265185058846) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728707) (lf 675616916563476492) (lf 1728707) (lf 1728707)) (node (lf 1007735) (lf 107758783856696) (lf 1007735) (lf 1007735))) (node (node (lf 34636831121423) (lf 86870478929950) (lf 7010609512704666730528) (lf 34636831121423)) (node (lf 12953559213) (lf 139649520484396) (lf 12953559213) (lf 12953559213)) (node (lf 12691900403601495359512) (lf 1022438071222370318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 113643491687329514818043960) (lf 1022439175968505948) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1171591) (lf 3277077) (lf 6493974567954688507918) (lf 1171591)) (node (lf 56628540203047) (lf 125353251864630) (lf 999903577189630008) (lf 56628540203047)) (node (lf 13490495683) (lf 15301640246) (lf 13490495683) (lf 13490495683)) (node (lf 9003074085041039229124) (lf 103360737280026) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 711647915559436422) (lf 3473729) (lf 846758097833099284) (lf 711647915559436422)) (node (lf 61026184060967) (lf 16644087928) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 15435874382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 1022413883576811558) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 3309929) (lf 8117450180428713984022) (lf 1677910037)) (node (lf 35737953558581) (lf 138549069316126) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443449541) (lf 137998104985612) (lf 16443449541) (lf 16443449541)) (node (lf 2056419) (lf 855787291548303420) (lf 2056419) (lf 2056419))) (node (node (lf 88521357582479) (lf 810742499986800684) (lf 792723698129174564) (lf 88521357582479)) (node (lf 35738356146207) (lf 13690830894) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608357357895706) (lf 792714904921833492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056411) (lf 8191029985643268849676) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1106053) (lf 3244321) (lf 747675607227482126) (lf 1106053)) (node (lf 7046766629) (lf 1035930177802911802) (lf 8191246184813662093372) (lf 7046766629)) (node (lf 127008023060679) (lf 12482887738) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 792721501991600160) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715087) (lf 3440973) (lf 8560145015501272629268) (lf 10805715087)) (node (lf 106114751766697) (lf 1117019160485757030) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117504253868195217548) (lf 125358956118106) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 972868785621631014) (lf 16980484325) (lf 16980484325))) (node (node (lf 972865490711134356) (lf 3252619) (lf 999887084514967578) (lf 972865490711134356)) (node (lf 94905178124557991190806554) (lf 8412526040109193527340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775720983) (lf 1044959917515800588) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040053) (lf 1044959920737026108) (lf 2040053) (lf 2040053))) (node (node (lf 35736342749201) (lf 1035922481355735084) (lf 8560280132286187012132) (lf 35736342749201)) (node (lf 140200551866527) (lf 837768490630168628) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353243) (lf 1022438071625023508) (lf 16980353243) (lf 16980353243)) (node (lf 8523735103) (lf 8191147079233580695564) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 6051198666989325418510) (lf 1204357)) (node (lf 12013854883) (lf 138547391594542) (lf 8560145025396877279270) (lf 12013854883)) (node (lf 4362477601) (lf 1135006070466002996) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099679) (lf 1022420479572934678) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5033287691) (lf 3440943) (lf 6124994653782087483412) (lf 5033287691)) (node (lf 12550758539) (lf 1144019867529101376) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 12885540928) (lf 14564270279) (lf 14564270279)) (node (lf 16712016101) (lf 1022439171941974048) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182836929063844724740) (lf 3293529) (lf 6125057705276382412822) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1026907583170330654) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513254010252492816) (lf 9372063008604333998182) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 15906709681) (lf 1022435874480783408) (lf 15906709681) (lf 15906709681))) (node (node (lf 120958896832660) (lf 3277185) (lf 747685502832132128) (lf 120958896832660)) (node (lf 106115557187757) (lf 11543363628) (lf 106115557187757) (lf 106115557187757)) (node (lf 8191327264458147414166) (lf 846754801915494414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 1022439174492110918) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 172037) (lf 3260685) (lf 747675606019424270) (lf 172037)) (node (lf 125905692598437) (lf 1116991672560844852) (lf 8117504237917893689392) (lf 125905692598437)) (node (lf 97322144410151951708749891) (lf 1144016568389681206) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 1130525562327777302) (lf 1859747) (lf 1859747))) (node (node (lf 13758505101) (lf 3211577) (lf 7969714097152671875092) (lf 13758505101)) (node (lf 103915728511117) (lf 14362402902) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 125358016593996) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 1130511269615927332) (lf 614443) (lf 614443))) (node (node (lf 84023517546404981246148614) (lf 3506533) (lf 7010609507207108591638) (lf 84023517546404981246148614)) (node (lf 1098981675319459988) (lf 9371783745845017919518) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14430134419) (lf 720652912837263372) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 124808529051704) (lf 811059) (lf 811059))) (node (node (lf 34636696870935) (lf 10604306462) (lf 7674701306558673305632) (lf 34636696870935)) (node (lf 139100905971885) (lf 9372062976718496792620) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564384921) (lf 1044959917650018318) (lf 14564384921) (lf 14564384921)) (node (lf 136905708437736) (lf 6051171644292049518604) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 139271) (lf 3211543) (lf 7231844330904412749838) (lf 139271)) (node (lf 92370185240710) (lf 138547391594550) (lf 990906273405468728) (lf 92370185240710)) (node (lf 13758963909) (lf 17046683702) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 124807857881114) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3195205) (lf 936830091722686484) (lf 1187857)) (node (lf 34637770711055) (lf 16912523388) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301387) (lf 1135032458745249870) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 137999849816102) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 3441003) (lf 8191291199919214952470) (lf 2214797333)) (node (lf 66524279136297) (lf 94561624244268) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443285653) (lf 1022421578413490188) (lf 16443285653) (lf 16443285653)) (node (lf 1859763) (lf 891816086956720188) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326799) (lf 864785695381127212) (lf 855774093315080228) (lf 122606352326799)) (node (lf 34638576148511) (lf 14630469678) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610379350219) (lf 846758100450377748) (lf 122610379350219) (lf 122610379350219)) (node (lf 8389566525) (lf 7305631306099873546252) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1646727) (lf 3195173) (lf 855761998687174670) (lf 1646727)) (node (lf 11342766245) (lf 1135009369605242938) (lf 8191327249606954909756) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 117660227125306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 137999447162912) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3440975) (lf 82467130392598) (lf 11879456909)) (node (lf 11879686289) (lf 1144040758250029158) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 139652607492186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484269) (lf 1130525563401519142) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707979) (lf 3219847) (lf 846767993437601818) (lf 50031738707979)) (node (lf 1126004373065261234) (lf 11543167020) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232641372183) (lf 1022399588314824718) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 972881979761164350) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297071879269629968) (lf 1144008872278605868) (lf 846767993437749286) (lf 1297071879269629968)) (node (lf 139650863194270) (lf 1135006070465806388) (lf 139650863194270) (lf 139650863194270)) (node (lf 1810637) (lf 1044959918052671508) (lf 1810637) (lf 1810637)) (node (lf 140203773386943) (lf 936825693676175372) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 8191201122429109239820) (lf 90119)) (node (lf 12953329823) (lf 105562042269742) (lf 990883183661088806) (lf 12953329823)) (node (lf 35738356162593) (lf 102266661453876) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 1130491477466808342) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1253521) (lf 3211559) (lf 8191201123528620867598) (lf 1253521)) (node (lf 15637815465) (lf 105562042384448) (lf 8191327250706466537534) (lf 15637815465)) (node (lf 5436416071) (lf 125356808634426) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 1022421579755667488) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3244369) (lf 990874387567820822) (lf 1204243)) (node (lf 3691421747) (lf 774706000413687838) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 139653278580836) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 846773493613166640) (lf 7449927727) (lf 7449927727))) (node (node (lf 12684894357) (lf 3473789) (lf 972880879511109658) (lf 12684894357)) (node (lf 35738222026805) (lf 102266124582956) (lf 35738222026805) (lf 35738222026805)) (node (lf 119311441748167) (lf 1022405085873045518) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 1022431477776384068) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335431) (lf 3547567) (lf 6051207674188580175886) (lf 1335431)) (node (lf 29140078370853) (lf 98965106638900) (lf 7010609521500759752752) (lf 29140078370853)) (node (lf 106115557105825) (lf 126455917625396) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144036915530088606) (lf 1022424877619511318) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 13624270987) (lf 3260721) (lf 7305586274501646270484) (lf 13624270987)) (node (lf 26941055082509) (lf 1026932874152804428) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 126456722931776) (lf 14564335817) (lf 14564335817)) (node (lf 16712016073) (lf 1022408385884373028) (lf 16712016073) (lf 16712016073))) (node (node (lf 1220755) (lf 3473755) (lf 7010510428015306260502) (lf 1220755)) (node (lf 93091568025198314593337364) (lf 98966650126366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 137999447515168) (lf 1728595) (lf 1728595)) (node (lf 1071986469257216176) (lf 1044931877553332272) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 18144022454295) (lf 774706006386376734) (lf 846764694902865952) (lf 18144022454295)) (node (lf 139100906021045) (lf 117659287601196) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777753) (lf 882783598934523918) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1022438075651555408) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1351813) (lf 3244303) (lf 882783596853805070) (lf 1351813)) (node (lf 8412526037914533249156) (lf 105562176487478) (lf 972880879511109688) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 1035940071326974006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 90166597550106) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863667727) (lf 3359035) (lf 8191093040436098662420) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 1035947769988956250) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688581) (lf 9298185946023162839116) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941707) (lf 972867686110003236) (lf 1941707) (lf 1941707))) (node (node (lf 118208171532435) (lf 3457383) (lf 8117414151631694954518) (lf 118208171532435)) (node (lf 65424767508519) (lf 10603839518) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564352149) (lf 1130493675819008012) (lf 14564352149) (lf 14564352149)) (node (lf 2007267) (lf 122052435230776) (lf 2007267) (lf 2007267))) (node (node (lf 34636696838159) (lf 1134993976442454046) (lf 7969885240535582031904) (lf 34636696838159)) (node (lf 35738356244535) (lf 442414) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117012018962432152) (lf 720657310883774484) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056315) (lf 7969633027961332547596) (lf 2056315) (lf 2056315)))) (node (node (node (lf 204817) (lf 3162395) (lf 6125057700878335901710) (lf 204817)) (node (lf 1384489) (lf 864793392096739386) (lf 7231979464182001549372) (lf 1384489)) (node (lf 47834058006599) (lf 1144052852273938486) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 127550328954906) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214731789) (lf 3162439) (lf 7969840197942238478356) (lf 2214731789)) (node (lf 1450033) (lf 17046683655) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 125358687682646) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1130507971215212582) (lf 8389501005) (lf 8389501005))) (node (node (lf 5973155865) (lf 3482023) (lf 792721498568917018) (lf 5973155865)) (node (lf 94300641436780481642561560) (lf 1144008871808188460) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1098999269451923604) (lf 1022431474018287628) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131109) (lf 1130517868296405052) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592719) (lf 11543085061) (lf 8117414159328276348964) (lf 122608365592719)) (node (lf 34638307647519) (lf 17046683694) (lf 34638307647519) (lf 34638307647519)) (node (lf 1126020867820241098) (lf 882786897469407252) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852565098911132447113276) (lf 8191093036038052151308) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 286731) (lf 8389599297) (lf 7674737324360576057356) (lf 286731)) (node (lf 864779649745617040) (lf 119855693643822) (lf 7305757421183091310630) (lf 864779649745617040)) (node (lf 4362575929) (lf 9371810779537410097204) (lf 4362575929) (lf 4362575929)) (node (lf 69825364451359) (lf 1022408384944848918) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1646745) (lf 3326247) (lf 8191210130727875624974) (lf 1646745)) (node (lf 3959808043) (lf 1026926277083037760) (lf 8191345268403510935620) (lf 3959808043)) (node (lf 5973286981) (lf 139650460008506) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 1022425977802244128) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3424599) (lf 720658407509721110) (lf 10134659219)) (node (lf 12148170915) (lf 94568603549726) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929432590) (lf 138555109113976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958119) (lf 1130507971886301232) (lf 1958119) (lf 1958119))) (node (node (lf 14832607393) (lf 3383707) (lf 972881979022753818) (lf 14832607393)) (node (lf 68723570860085) (lf 7527136367765052981292) (lf 68723570860085) (lf 68723570860085)) (node (lf 135804250415303) (lf 1022408384407977998) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 999906876060319812) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597579) (lf 3227913) (lf 6936651389728249266190) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 98964972617780) (lf 7969840213335401267248) (lf 88255274414891845003001860)) (node (lf 869299194305052832) (lf 8486529193584326639668) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 827491) (lf 1022431474689376278) (lf 827491) (lf 827491))) (node (node (lf 9887797105876965343236) (lf 3473717) (lf 8559964871516177481748) (lf 9887797105876965343236)) (node (lf 90673421238059478307651620) (lf 1144026464464650316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 8486529200181396406336) (lf 5302231115) (lf 5302231115)) (node (lf 1007725) (lf 124805576065060) (lf 1007725) (lf 1007725))) (node (node (lf 12147957909) (lf 3342685) (lf 6936768487716607623190) (lf 12147957909)) (node (lf 99517816152213) (lf 918821190502891550) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 1022395190134030348) (lf 6107586627) (lf 6107586627)) (node (lf 958563) (lf 138001326243896) (lf 958563) (lf 958563))) (node (node (lf 18144022421519) (lf 86870344515614) (lf 972865486348288032) (lf 18144022421519)) (node (lf 106115557138605) (lf 126455380754476) (lf 106115557138605) (lf 106115557138605)) (node (lf 1549287205854838808) (lf 972855591482097678) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8121032761) (lf 1044953867785887832) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 188423) (lf 3178773) (lf 999877188910268430) (lf 188423)) (node (lf 30239724216359) (lf 1089590) (lf 936853181466918968) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1035945568885194806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 96763667415066) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81605370723245044590043142) (lf 3506491) (lf 7010510426915794632724) (lf 81605370723245044590043142)) (node (lf 26941189349391) (lf 15436128358) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 14630469710) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1044925280483565604) (lf 1958091) (lf 1958091))) (node (node (lf 963857191877664902) (lf 3211625) (lf 8117423158830949711894) (lf 963857191877664902)) (node (lf 93696104730989123407855638) (lf 125354929586206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836805) (lf 1022413881831981068) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 127558583386168) (lf 2023651) (lf 2023651))) (node (node (lf 86441664369572614550798350) (lf 94567060062252) (lf 6936723459416915230756) (lf 86441664369572614550798350)) (node (lf 35738356211759) (lf 1144016568389681198) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905995) (lf 1022407285298987028) (lf 52232909905995) (lf 52232909905995)) (node (lf 1007675) (lf 675616913677795340) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598041) (lf 3490079) (lf 7231862345302922264590) (lf 598041)) (node (lf 7046766631) (lf 12483338298) (lf 8560145037491505184828) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 112162668904506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 1130493677161185312) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3293511) (lf 7674701299961603538964) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 1135032459349426276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130305886822541) (lf 139652339056726) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072813) (lf 1130512369261789222) (lf 2072813) (lf 2072813))) (node (node (lf 10805780629) (lf 3473779) (lf 882793492458504218) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 810742496161595436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106587159) (lf 1022439170599796748) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 1022438074309378108) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581619609742) (lf 1026915281966759980) (lf 8191246171619522560036) (lf 999903581619609742)) (node (lf 106115691405471) (lf 1135043453861691438) (lf 106115691405471) (lf 106115691405471)) (node (lf 191321265094732) (lf 1022431474555158548) (lf 191321265094732) (lf 191321265094732)) (node (lf 1139548160517701820) (lf 7231916387398939181068) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548899) (lf 3227907) (lf 8560262104693537964044) (lf 548899)) (node (lf 11476967587) (lf 126452763508782) (lf 7231979452087373643814) (lf 11476967587)) (node (lf 35737953509409) (lf 981883680853704756) (lf 35737953509409) (lf 35737953509409)) (node (lf 69825364353055) (lf 82470016319510) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1006739467) (lf 3522861) (lf 8191345238716696985614) (lf 1006739467)) (node (lf 12550774955) (lf 1116998269630611520) (lf 8560262142076933308496) (lf 12550774955)) (node (lf 7047159881) (lf 9372080998813587701818) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 1022435873407041568) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161207443) (lf 3211609) (lf 7969714098252183502870) (lf 14161207443)) (node (lf 837768498751226002) (lf 837756396002197534) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12396576851988690042896) (lf 9298194966416557129828) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040927409) (lf 1022425978875985968) (lf 16040927409) (lf 16040927409))) (node (node (lf 14832607373) (lf 3506559) (lf 6125057710773940551712) (lf 14832607373)) (node (lf 68723839311917) (lf 112161729380396) (lf 68723839311917) (lf 68723839311917)) (node (lf 135804653068487) (lf 78071969808398) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 1022431477910601798) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 8117243010447808053262) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1026919680147488820) (lf 8191210149419573297200) (lf 99517413499043)) (node (lf 4765294659) (lf 9372080995515052818484) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 990874388038123542) (lf 1876195) (lf 1876195))) (node (node (lf 13758472331) (lf 3473719) (lf 7010483405318030360596) (lf 13758472331)) (node (lf 103915728511141) (lf 125353251864654) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521091) (lf 13690847308) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 1022421580024102948) (lf 909355) (lf 909355))) (node (node (lf 47832447049751) (lf 3375461) (lf 972859988790149142) (lf 47832447049751)) (node (lf 1098981675319574676) (lf 8412553054010376405022) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728659) (lf 1022399588180606988) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 124807723647032) (lf 974947) (lf 974947))) (node (node (lf 52229017165839) (lf 981871589245796382) (lf 8117414157129253093408) (lf 52229017165839)) (node (lf 139101174472877) (lf 9371972904725949218860) (lf 139101174472877) (lf 139101174472877)) (node (lf 1549304248486395928) (lf 1022439170734014478) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136905775456473) (lf 1044959922884509788) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1237127) (lf 3293461) (lf 720654009463209998) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 126452763508790) (lf 1044939574134423608) (lf 88858040197222780681601030)) (node (lf 13758931139) (lf 15435874358) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229092) (lf 124807186710554) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 79174434898054) (lf 3547567) (lf 855765297222058004) (lf 79174434898054)) (node (lf 34637904994319) (lf 16643981319) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 16643981390) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 1130500274633703462) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 3342697) (lf 8191237156723686408214) (lf 2214797335)) (node (lf 31339772813353) (lf 139648580960286) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564237461) (lf 846753702403866636) (lf 14564237461) (lf 14564237461)) (node (lf 2056403) (lf 1130507972691607612) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282391) (lf 94566925910060) (lf 6936768495413189017636) (lf 105014166282391)) (node (lf 69823350956079) (lf 1135019264605519918) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584816600607743361050) (lf 1022413882368851988) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056379) (lf 720652908340920332) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187975) (lf 3277089) (lf 7305658328797149446158) (lf 1187975)) (node (lf 3825606697) (lf 1035930177937129530) (lf 8117504244514963456060) (lf 3825606697)) (node (lf 127008023044291) (lf 1026922976333381690) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 1022413883174158368) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456911) (lf 3457357) (lf 720658405899059222) (lf 11879456911)) (node (lf 11879686313) (lf 1135033558861054054) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 126458467762266) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 1022435873809694758) (lf 15906676941) (lf 15906676941))) (node (node (lf 50029859659795) (lf 3424633) (lf 846766893925957658) (lf 50029859659795)) (node (lf 105016045559987) (lf 8486313016404165951532) (lf 105016045559987) (lf 105016045559987)) (node (lf 48934106488855) (lf 666610816820346894) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 1022424880303865918) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625612834976808763408) (lf 1116987274514333740) (lf 792724797640802342) (lf 10625612834976808763408)) (node (lf 105565935583390) (lf 918833285130797108) (lf 105565935583390) (lf 105565935583390)) (node (lf 1810651) (lf 999880487781253140) (lf 1810651) (lf 1810651)) (node (lf 8523604031) (lf 846753699786588172) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 6124985643284297842702) (lf 1335429)) (node (lf 12013887651) (lf 138547525812270) (lf 846773490995888176) (lf 12013887651)) (node (lf 96716463925156082222497824) (lf 117659824472116) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202699612319) (lf 1130506870629826582) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9597722763) (lf 3457327) (lf 675621311724306452) (lf 9597722763)) (node (lf 837764100167843978) (lf 112159112151116) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638012103) (lf 117660629778496) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 1130525562998865952) (lf 15638241481) (lf 15638241481))) (node (node (lf 1243006692703223812) (lf 3342681) (lf 6936714444521079078934) (lf 1243006692703223812)) (node (lf 33538930286613) (lf 1035914782559289374) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513254010118275088) (lf 9372081032898448162936) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 15906513073) (lf 1022438073504071728) (lf 15906513073) (lf 15906513073))) (node (node (lf 120958896832652) (lf 8925921287) (lf 7010510433512864399392) (lf 120958896832652)) (node (lf 12953559227) (lf 1026915279751987244) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002144061571222) (lf 1022420479036063758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1130525565549002822) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 303109) (lf 3293453) (lf 792711602964217870) (lf 303109)) (node (lf 125906229469349) (lf 1135006071204577332) (lf 855787287454646328) (lf 125906229469349)) (node (lf 13356277955) (lf 12885426230) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1044917583902171158) (lf 1876069) (lf 1876069))) (node (node (lf 13758734477) (lf 3227961) (lf 6125057704176870785044) (lf 13758734477)) (node (lf 103915460010125) (lf 1144031962157006934) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 126457528238156) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 891802892817186852) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546408279781031942) (lf 3539301) (lf 7231970436092025864214) (lf 84023517546408279781031942)) (node (lf 31339772796951) (lf 105563719991326) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569923) (lf 1022405085738827788) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 138002668585016) (lf 679987) (lf 679987))) (node (node (lf 52228882915351) (lf 1026907585519583262) (lf 7969849211738563002400) (lf 52228882915351)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043081) (lf 675621314609987604) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708437720) (lf 6124958620587021942796) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 598023) (lf 3227927) (lf 7674566188674247294990) (lf 598023)) (node (lf 1035920284480454790) (lf 138547525812278) (lf 999913472794427448) (lf 1035920284480454790)) (node (lf 15369576645) (lf 1035953265466703926) (lf 15369576645) (lf 15369576645)) (node (lf 57731273252903) (lf 124808529051674) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3227973) (lf 972858889278521364) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 16912449543) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1135033558256894030) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 846767996055027750) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 3457387) (lf 8191327228716233981974) (lf 3825410069)) (node (lf 66524816023605) (lf 837764092583591980) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269854691524) (lf 882782499422896140) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1728691) (lf 1022425979681292348) (lf 1728691) (lf 1728691))) (node (node (lf 122608365609119) (lf 918828890909671468) (lf 891802890870915108) (lf 122608365609119)) (node (lf 69823216705591) (lf 15301640238) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 1022420479438716948) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389501021) (lf 7674566187574735667212) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1187973) (lf 3227941) (lf 999877188910514190) (lf 1187973)) (node (lf 11879653543) (lf 1135009369739460666) (lf 8560262131081817030716) (lf 11879653543)) (node (lf 1035945575462789254) (lf 9150548933142830039098) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500755045) (lf 846764697520144416) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940557) (lf 3457359) (lf 846759197344481302) (lf 14026940557)) (node (lf 12953460905) (lf 1135043454465704056) (lf 12953460905) (lf 12953460905)) (node (lf 44535523139655) (lf 9372081016405773746266) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906480301) (lf 1044926379995193382) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404224882845061103626) (lf 3375485) (lf 846773490995822618) (lf 10404224882845061103626)) (node (lf 1126004373065261226) (lf 1135001672419295276) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 103367511432038939215151174) (lf 1130485979371716622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 1022439173955239998) (lf 2007269) (lf 2007269))) (node (node (lf 10625612834976808763408) (lf 98964972404782) (lf 855775192826708006) (lf 10625612834976808763408)) (node (lf 139650796044446) (lf 1144013269854765108) (lf 139650796044446) (lf 139650796044446)) (node (lf 2072797) (lf 82470016073750) (lf 2072797) (lf 2072797)) (node (lf 1148555360443678942) (lf 972854491232010252) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 155655) (lf 8523849849) (lf 8560136003903971360780) (lf 155655)) (node (lf 106113677910169) (lf 105562176487470) (lf 1044926379994841126) (lf 106113677910169)) (node (lf 4362592289) (lf 9150422829054728552500) (lf 4362592289) (lf 4362592289)) (node (lf 52232909938719) (lf 738672808904917014) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1384593) (lf 3227943) (lf 7305766415188206534670) (lf 1384593)) (node (lf 1400875) (lf 105562176602176) (lf 8560262132181328658494) (lf 1400875)) (node (lf 5973286983) (lf 126456320278586) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757367775272) (lf 1130507970812559392) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1543675923) (lf 3260753) (lf 999881586956779542) (lf 1543675923)) (node (lf 3959857203) (lf 6641602572536254922782) (lf 3959857203) (lf 3959857203)) (node (lf 52232104501263) (lf 136354877866086) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 1022420481317765168) (lf 8523735119) (lf 8523735119))) (node (node (lf 14832378005) (lf 3506557) (lf 990895278289027098) (lf 14832378005)) (node (lf 35738222026797) (lf 9150422824656682041388) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610110881991) (lf 1130491476929937422) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 972885278296047684) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597575) (lf 3383707) (lf 6124994650483552600078) (lf 1597575)) (node (lf 55528894341157) (lf 837768495663366196) (lf 7231970450385677025328) (lf 55528894341157)) (node (lf 869299194305052832) (lf 136351522422836) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139652943790238) (lf 891795196235792406) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 909820592747806859) (lf 3309873) (lf 7674521155976508391444) (lf 909820592747806859)) (node (lf 33538393350157) (lf 1026932871938015239) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638077641) (lf 136352327729216) (lf 15638077641) (lf 15638077641)) (node (lf 16712016041) (lf 792723701014855716) (lf 16712016041) (lf 16712016041))) (node (node (lf 12147925139) (lf 3490139) (lf 8117315072439892623382) (lf 12147925139)) (node (lf 93091568007182266614972436) (lf 8412526032412612132894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107619411) (lf 137999715950628) (lf 6107619411) (lf 6107619411)) (node (lf 130857723101360) (lf 1044959919931719728) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 18144022454287) (lf 86870344450078) (lf 855771894291824672) (lf 18144022454287)) (node (lf 12685107373) (lf 9150548925446248644652) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882121) (lf 1022424877082640398) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147497) (lf 1022439175163199568) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1613957) (lf 3260687) (lf 891790796242763790) (lf 1613957)) (node (lf 8412526040113556504708) (lf 112159112134710) (lf 990895278289027128) (lf 8412526040113556504708)) (node (lf 1613893) (lf 117653516173366) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 124805575901210) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 8560027921910960783380) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 15301910628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 14362001486) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 1022435873675477028) (lf 1941675) (lf 1941675))) (node (node (lf 711652314142883974) (lf 3506535) (lf 8191201127926667378710) (lf 711652314142883974)) (node (lf 34638307680295) (lf 117658348077086) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832787653) (lf 747674510601535500) (lf 14832787653) (lf 14832787653)) (node (lf 2007251) (lf 124809468690488) (lf 2007251) (lf 2007251))) (node (node (lf 52228882882575) (lf 1134993976576671774) (lf 7969930276531855818784) (lf 52228882882575)) (node (lf 35738356244527) (lf 139646432886830) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 1022405086275698708) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 5534689831825006821388) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335889) (lf 3244315) (lf 6493992582353198022670) (lf 335889)) (node (lf 2751782949) (lf 102263507501114) (lf 7305766440476973973564) (lf 2751782949)) (node (lf 56630687948871) (lf 105565599039546) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 127558583386138) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 3211591) (lf 8191201126827155750932) (lf 3288473613)) (node (lf 26941189365801) (lf 17046757502) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724033677) (lf 126458199326806) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 882796793074057254) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893333) (lf 3359091) (lf 87964688580634) (lf 10268893333)) (node (lf 1531963) (lf 810742494550982700) (lf 1531963) (lf 1531963)) (node (lf 1098999269854576788) (lf 972854491970469900) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121131061) (lf 972880880249536572) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771900802154638) (lf 11543814188) (lf 8191201135623248773156) (lf 855771900802154638)) (node (lf 69823216672815) (lf 1135032458745249838) (lf 69823216672815) (lf 69823216672815)) (node (lf 1126021967331868874) (lf 1022424877485293588) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1139548161054703836) (lf 6936723446222775697420) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548875) (lf 211114555015232) (lf 7969885229540465754124) (lf 548875)) (node (lf 1335331) (lf 1089582) (lf 7969840207837843128358) (lf 1335331)) (node (lf 35738221944865) (lf 112162266251316) (lf 35738221944865) (lf 35738221944865)) (node (lf 69825364418639) (lf 1130494776001740822) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1646761) (lf 3375405) (lf 8191246159524894654478) (lf 1646761)) (node (lf 3959775267) (lf 1026926277217255488) (lf 7969930297422576746566) (lf 3959775267)) (node (lf 7047028805) (lf 9150611983537613340730) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 1022431475360464928) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013707411) (lf 3473751) (lf 6936696430122569564182) (lf 12013707411)) (node (lf 12148170899) (lf 8486276979910565527582) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 139654620758136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2089199) (lf 882802290632196144) (lf 2089199) (lf 2089199))) (node (node (lf 12684796045) (lf 3408255) (lf 999903577189629978) (lf 12684796045)) (node (lf 68723570860077) (lf 7896071249239915102252) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311441649815) (lf 1130494775464869902) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1022439174357893188) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335443) (lf 3260681) (lf 7010438366023221690382) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 12080685108) (lf 8117414165925346115632) (lf 88255274414894044227608580)) (node (lf 106115624206496) (lf 9371972909123995729972) (lf 106115624206496) (lf 106115624206496)) (node (lf 843875) (lf 1130517865746268182) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3522869) (lf 747678904554307604) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 1144026464598868044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996995) (lf 9371972915721065496640) (lf 5167996995) (lf 5167996995)) (node (lf 893003) (lf 846766896543399972) (lf 893003) (lf 893003))) (node (node (lf 1482901) (lf 3244383) (lf 8191147084731138834454) (lf 1482901)) (node (lf 103915996881045) (lf 10603642910) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761491) (lf 666609717308719116) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 124807320944696) (lf 958547) (lf 958547))) (node (node (lf 34636831121431) (lf 837756401035460638) (lf 999887084515164192) (lf 34636831121431)) (node (lf 12953559221) (lf 136350985551916) (lf 12953559221) (lf 12953559221)) (node (lf 1549304248486510616) (lf 1022435872199081998) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8120901689) (lf 1044959922616074328) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 319495) (lf 3195157) (lf 6051252710184853962766) (lf 319495)) (node (lf 56628003282983) (lf 442375) (lf 972881979022753848) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 1117010363385823286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 6644236314) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044522893318) (lf 3522875) (lf 792714902036152340) (lf 81605370723245044522893318)) (node (lf 34637904994343) (lf 15436144742) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 1135026961187029070) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 1044959919126413348) (lf 1958059) (lf 1958059))) (node (node (lf 963857191810515078) (lf 3228009) (lf 8191210135125922136086) (lf 963857191810515078)) (node (lf 93696104730989123407757334) (lf 126454441230366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482329) (lf 76972458180620) (lf 16443482329) (lf 16443482329)) (node (lf 2023635) (lf 855787289937690684) (lf 2023635) (lf 2023635))) (node (node (lf 86441664369572614550765582) (lf 810742499852582956) (lf 7010510435711887654948) (lf 86441664369572614550765582)) (node (lf 35738356211743) (lf 12885426222) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357961290) (lf 747678908648046612) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072827) (lf 6936651388628737638412) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598057) (lf 3178785) (lf 7305649321597894688782) (lf 598057)) (node (lf 3288670245) (lf 12483354682) (lf 8117450201319434911804) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 9298077849736501100602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 747685505717813280) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3342663) (lf 7969849205141493235732) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 1144039658604183652) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130306960629901) (lf 9150611998930776129622) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941709) (lf 1022431475763118118) (lf 1941709) (lf 1941709))) (node (node (lf 14563877013) (lf 3506547) (lf 972865486348091418) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 8043591158634331406380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232775721031) (lf 1130525561656688652) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 999902478013808700) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552427150) (lf 1026915279751708679) (lf 8191291207615796346916) (lf 999903581552427150)) (node (lf 140200686117051) (lf 1144050653250650158) (lf 140200686117051) (lf 140200686117051)) (node (lf 191323345494092) (lf 972858890016981012) (lf 191323345494092) (lf 191323345494092)) (node (lf 9335178535360133824700) (lf 7674638245168773726220) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 8191345237617185357836) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 136348368306222) (lf 7969849215037097885734) (lf 12013838499)) (node (lf 4362543153) (lf 12080234548) (lf 4362543153) (lf 4362543153)) (node (lf 12913288357382309134366) (lf 137998776074262) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1812045835) (lf 3359023) (lf 5903633724897170210836) (lf 1812045835)) (node (lf 11611234443) (lf 1135012668140126272) (lf 8191345275000580702288) (lf 11611234443)) (node (lf 13490512069) (lf 112163071557696) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 1022438072430329888) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 945853788350218387) (lf 3227993) (lf 8117288050842128351254) (lf 945853788350218387)) (node (lf 1482805) (lf 918821190502826014) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 9371981942711529554020) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040730801) (lf 1022431476434206768) (lf 16040730801) (lf 16040730801))) (node (node (lf 103364831641740) (lf 3539327) (lf 738678303577374752) (lf 103364831641740)) (node (lf 68723570810925) (lf 9150503889449974857772) (lf 68723570810925) (lf 68723570810925)) (node (lf 122609976533143) (lf 124804099670030) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 1022435875957178438) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 3195149) (lf 8191029986742780477454) (lf 1089541)) (node (lf 125905692565667) (lf 1035926879268028468) (lf 7674728336952530599984) (lf 125905692565667)) (node (lf 5570601027) (lf 12482723894) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 1022438071759241238) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835723) (lf 3522871) (lf 7305631310497920057364) (lf 112711552835723)) (node (lf 97318390243469) (lf 138547391594574) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 117661435084876) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 882795693562429476) (lf 811083) (lf 811083))) (node (node (lf 84022336846697872777953286) (lf 3424613) (lf 990874387568066582) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 9150422816960100646942) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698602707) (lf 76972457934860) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 124807857881144) (lf 974899) (lf 974899))) (node (node (lf 52231030448159) (lf 10604290078) (lf 8191201133424225517600) (lf 52231030448159)) (node (lf 16980123837) (lf 9150620983040286703660) (lf 16980123837) (lf 16980123837)) (node (lf 14564384969) (lf 1130525561790906382) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238745) (lf 1044957166320771166) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1368199) (lf 3326229) (lf 6936696425724523053070) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 126452897726518) (lf 936856480001851448) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 16643981366) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 107758783856666) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 86871083442310) (lf 3424579) (lf 882786895388934164) (lf 86871083442310)) (node (lf 61026184060943) (lf 16644104312) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 16912449614) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056363) (lf 91266109341734) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 3359083) (lf 8191246163922941165590) (lf 3825410071)) (node (lf 66524279136309) (lf 8486529181489698734110) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443449493) (lf 1022420478901846028) (lf 16443449493) (lf 16443449493)) (node (lf 2056371) (lf 882808887701962812) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326807) (lf 837764097616855084) (lf 8191147092427720228900) (lf 122606352326807)) (node (lf 69823350956063) (lf 639022) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825607806998102042) (lf 81370504691732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 972854491231764492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253511) (lf 3326241) (lf 6936768483318561112078) (lf 1253511)) (node (lf 7046832169) (lf 1116994971095728186) (lf 8191291220809935880252) (lf 7046832169)) (node (lf 963880284776317062) (lf 1116994970222968890) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8781695141208057757862) (lf 87967574458400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940559) (lf 3490125) (lf 747680004065935382) (lf 14026940559)) (node (lf 106114751766673) (lf 1135033558995271782) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 136354072559706) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 1022438072832983078) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738740763) (lf 3449251) (lf 990882084149297178) (lf 50031738740763)) (node (lf 105016045559979) (lf 9371756731943835041836) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641470487) (lf 1022398488803180558) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980549861) (lf 1022425979815510078) (lf 16980549861) (lf 16980549861))) (node (node (lf 1297054836638023696) (lf 1135001673023848492) (lf 6936768496512700645414) (lf 1297054836638023696)) (node (lf 139650863194298) (lf 12080037940) (lf 139650863194298) (lf 139650863194298)) (node (lf 14832853197) (lf 1022439171136667668) (lf 14832853197) (lf 14832853197)) (node (lf 115457101795695841518534718) (lf 882782497342423052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 666610813934665742) (lf 1597573)) (node (lf 8338730055520019054755) (lf 139646903238702) (lf 855780690384846896) (lf 8338730055520019054755)) (node (lf 106115691421873) (lf 9150548929844295155764) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699579551) (lf 855766399216762902) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 11476770955) (lf 3522863) (lf 6936651393026784149524) (lf 11476770955)) (node (lf 1417261) (lf 112159246368844) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 9150548936441364922432) (lf 14027399365) (lf 14027399365)) (node (lf 15638241449) (lf 1044923081460310048) (lf 15638241449) (lf 15638241449))) (node (node (lf 10182836929063844724740) (lf 3359067) (lf 8191093041535610290198) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1116979577059917854) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 137998105337868) (lf 14027432137) (lf 14027432137)) (node (lf 15638077617) (lf 999895880944042032) (lf 15638077617) (lf 15638077617))) (node (node (lf 120958896734348) (lf 112159112134663) (lf 8560036935707285307424) (lf 120958896734348)) (node (lf 139101174472891) (lf 1035922479140945964) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076770979996205891734) (lf 1130506870092955662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 1044943972181237830) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 565253) (lf 3326221) (lf 78069083881486) (lf 565253)) (node (lf 125906229502117) (lf 1144013270325116980) (lf 882808885621522488) (lf 125906229502117)) (node (lf 13624713411) (lf 1135012667535654966) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971973) (lf 1044959918186889238) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7527046280383705464964) (lf 3277113) (lf 6493992585651732906004) (lf 7527046280383705464964)) (node (lf 130304812884133) (lf 14630469639) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504331) (lf 136353133035596) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 1022425978070679588) (lf 1958125) (lf 1958125))) (node (node (lf 87421443301523) (lf 3359079) (lf 7305757412386998288406) (lf 87421443301523)) (node (lf 34638441930791) (lf 112160789856286) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569875) (lf 1130491476795719692) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 118753900298296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636696870927) (lf 1035914784640122910) (lf 8191210140623480274976) (lf 34636696870927)) (node (lf 16980091053) (lf 12080021550) (lf 16980091053) (lf 16980091053)) (node (lf 136903762043033) (lf 1022399588717477908) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933528) (lf 6493893502061884063756) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 139269) (lf 3277079) (lf 7969714093854136991758) (lf 139269)) (node (lf 1035920284480454790) (lf 139646903238710) (lf 999917870841004088) (lf 1035920284480454790)) (node (lf 15369609413) (lf 1117018059967332406) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 118753900298266) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3260741) (lf 999880487445397524) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 16912539772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 1144052852273938510) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 1022420480646676518) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893717) (lf 3506539) (lf 8191345243114743496726) (lf 5972893717)) (node (lf 94298575369917379513745432) (lf 11543101484) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 990910679371776148) (lf 1022424876948422668) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9224480056518695862450) (lf 1130512370738184252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014031999119) (lf 918828887084204039) (lf 990882084149461028) (lf 105014031999119)) (node (lf 34638576082975) (lf 15435874350) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956933029675210) (lf 1130506870495608852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389500989) (lf 7969714092754625363980) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1253509) (lf 3260709) (lf 1044913185855307790) (lf 1253509)) (node (lf 15637749927) (lf 1144016568860000314) (lf 8191345264005464424508) (lf 15637749927)) (node (lf 1035945575395639430) (lf 119859250413626) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498665) (lf 1022420480244023328) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587985) (lf 3490127) (lf 855766396733440022) (lf 11879587985)) (node (lf 12953460881) (lf 1144050653720461432) (lf 12953460881) (lf 12953460881)) (node (lf 52232238784583) (lf 126459138850916) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 1044959919260631078) (lf 1957999) (lf 1957999))) (node (node (lf 10404368998033136959498) (lf 3391869) (lf 103358120001562) (lf 10404368998033136959498)) (node (lf 1126003273486450858) (lf 1144008871808253996) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 103367511432038939215151126) (lf 78071969562638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 1044939574134726718) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297071879269580816) (lf 98965106622510) (lf 882796790993584166) (lf 1297071879269580816)) (node (lf 1581121) (lf 7084387492795500675124) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 124804636295190) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678910) (lf 990868890009927692) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p39191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c79153bf8e961d0c9df87bc98d301c4415897b109e047261fd3cb18d20f7461f53cb87960f4461c53c980e220ac4bd884f02414f1e9c388caa78b21cc0fb53bf8fa24efc688532b8f2615f4995865ea787240c9e0c97b106d4efe3e98cf9151e1a4435393b31a12170c9df860919ad4efe56f9397195202445f182fb17621e34380932904a631629ded39707ed4eee0b880ff01214ee61c7838d139d4ede4048ae6940f1f4454d87d514ca281c1f083f7148a094c77253b38e961b2c3a186a50e4212943dc53af820202429cfc0b9058d2a3e3a587430f7524863a587430f7a170c3a1874b0f761a9435387bd273e340c3e886cb12421c9c9d78af110124ecc5468a8ea75f0bfc9d749218e861d2c3dd86910d4a1a9c3e8871f27424ec4080842f124234129dac04d10b604e2490c3c30fa61f143ea8c8519fe2b1c5648cf30e021e34048852119a232ec30484b30dca17ac3fb898f130224841468bdca767170c17f93b1958e2b2404853af8fa24e829d6c41b03f94eae43d882aa7434e8468253a9a56222c2547caf101222024547482f80e220bc48c53a5a74a20b29d3c49102c616d428e8917274b25cc48253a385f6024243ec97310f92bc65778af101214e864048ca2a73f1d2c3a19398a73b1f443ea83f8a73703dc0484ccb8c12332a9ccc69b0f754e5e17f82fd0121159e145838f06dd157e2af87470acd4e569bf85e50db614fc29e8297052600d2955c3a725554e4e189831126854e463e8879f0e221ffa9bec79726f94c763e9931ca71f1f3c3bc85fd0fcd4e3607f820ca6cf4d9c3ff490d92ee243247fc93311fd4e2e0818090919f23544675389916a4e1e4b28944a6471af499188caa6431f341ee9320a70b1f3418483db06d54e0e965897ca7031f341e29320a5b71f341e4817727020db435d92daa7030f24951532d8c5e4cb29bfc6d10eb217929bec13506a14dee233865ea6f3115401a534b89460242490c92112b24d2a9bbc4b90a6217c42f253758faa4a7c1bf92a106220c4c9a3486592f221929b9c87526e320bc038529f8faa1b6414c829b253d4dbe4b988bc918324c4460536d8a4e15fa9b5c66f0d51209e413888ea6d31bbc39053678ea20de24aec95d0d794d9638787fca6c7119c84753458faa1d741888313268a179a4bfc7d50bc21d741c0481d903a25fa9b0c7490eba15829aec6fd26b94d7e14a83a726bb02f4163491f931a247a9adc70925a94d663ea829b06fd4d5e3bc93558bfa1faa960c7d52581200e3878802a6a714cc29a8034a6a31f541f988048b431f5499e459b8b421d3c2cd46638c5e198a9a7c7a10ff94d3613f827b0ca9097631b863b04b94d2e2e787390d79255e41389570d794a9635e82dd12b2260444c49278c6a1d2495292e304fe1952411c823124d4d264c08920a68f12fc9a2c4bd00694d0e25d84b700694b269648920a6834cc44c8533f8c7218ec01a533d8a6e186c2f348f592ca23d299dc6350dee4bba44fc62f0d7a256440e88991282263c17186630a0e1fda410c62f118e232c40e8821113225044ae82e30cc6141435e4825904a227a994c7c905124ca299cc6e30d79207e3e487f71322207c459898f103a231c1468309264e0dac99bc40906954cd6330933391364cc64bb8942a65f0a3416e52a7a54e1af2996c4670cc54cae4a28965121d4ca61ea82e9264f1fdc98c82dca64b1af4492932392ca2572990c30906d54c7e146830906e54c763bc85f30fcd23c62e784d5123e2634478531b923e26344be489d92ca227298cc89d12ca264a98bc0d901ae00a40428148a62b015c12d531386c601c445f882f92c620ba988c43d08f119a602b866904b94c3e02380a109be02fa19dc04504f6084c122433186621d2419d530d80ae09f412d530b82b6042408d81f92613213c983c97b10e14c1629b85e0a60703940fa41118222043c3af530186160de28e3c7510eba16622c1c5830b121d7a8e1d1c3238a12148e351c3890e12448e145958cde12742ca52ff8c6e19c436d52fd8426090c12092fb8efe0cd297cc21304854bde3c08334a5e3016497852f58c6a18e423052f384fa09ec16152f1888211da977c7d5052a1b6a2cac0570b294bb625c86daa5d725ec450459584be00cc23d45938b2a164c3af52e980b2127404852e78c6e1f443cf875ea5cb060c0c4833890f725ec43d52e384f6015c109825ea5c3015c13e8260a5bf01c4234882911cb25e447241d186e60744463898110d54b763e385d10ba60db448f8731104e25f43f245d18f8e23144668827104625f449385d10ba61cbc35787e4839b0f7c06281cca5b71cf42ea52d9852a0dfa96bc7cf0de61ddc3f452d58f921e441f487f6a5a7129c04852d1a59e1f944be8827118a259c1b586b90e7d4b3e35586b10e7e0dac966c96b12ee2322963c3ed258d4b2e4c688c4a59320744c7529da53a179a963c7d5052a0e6c1be52ad8c5a1db437192aca58b0c2c19c52c38c6a194a960c37b06fa1d2436387eea57f1f4c25c85e4a57b04bc0cd52bb82ee0dca95cc2090472024295bc23f256b18d422f8658a567263c958c981118d4abe183836aa55b089c32352ab852a0df2954c84112f22402953c98112b14a96188825ea5471f2c0bb836e931726344c552a18bca1d741bf529f8bca4a7629e853f00694a6e146828b16c1) (ReplayFast.packedGroup 6 0x1046c3c3b3059535161828353069534fe3678726999722744654a8fa59a1cfa170c7050f2a094c99a82e0912f263444b4a29844e3ac24ecc2671dfd250e6658070924301c466580b0917b0a541d382c88eaf1d5c02080451f7603948274757808201143ab48418e1e1ffa3e2c041008a1c8c36782c48eaf037c06e8fd88a0b0a2437182270a091d5611391cc8e97011402391cb240e19048ff47438e1a19d236ac61f26c9194e29885f50ac914163c687070f920f9c129906523a2141444f411b8c6a046a203c94312ee23ea08dc7710d36194a04dc09b15b6046c04d88090fa22b8a08dc09b008201140238a8f0cf6248436b86d502361c7c162874b09f217a456d89e70dbe010c02287570e860cdc203474b95422b6c3708043008a011c33d87570eaa1d0c2b285e9066e279c203c7690c5a1f145178397044e1f946cf8644859b259449c411b8136010c0208045008e24843ab86d50d961d0c39384f515120be419b8aa1008201140238a2f13ce089c7618ebb099a351204dca8f0d4e24849d9874b0d961d0c3d2809b059a1c9c4ec8a81080e21041ff82f9272e05443de8e7b02d605bc7028dc91c2e00ec083811b1cd9210616687430e964ecc54786a70d961c9c490809b13b22a042038e9114521e946c781a31c561ef473d85c30122036c17d80fb01ea38bc69f8d87062e012c04a80c9108a21044b98979117a240428d806f00da0d92717c7d517020f047404e2b8e861d2c3538a811c561a9c3a1874b15023a1c3e887d50f7a170c9de4d8f880e1d0c3a593b3151e1a9c36582cd0e4e248404d89d915021f443ea8d8f1c5e0fe47434e2f8e861d2c3538a811c57100c73d4d8f8e861d2c9d986cb0e4e2a043e8939d1d0e32ac3ea8c6707c62cf2532c7010cbd101e9d98921151e026c16686cb0e4e27645148d8f14ca101c20c8c9a905b25cc41680709c4324240fb88d110ed366628d8d53a74a01c2203c6a70fa21f5479e80ed0b86024407d80f51aa6366402580951936101c79883f903460324420897910de24040fb806d0a35385e31e87570e860924427c3af0669046e18f827106ca22ec4bd884f0235383e03893ab0451367e49b8977130528a65148d8f92422a3c04d82cd13b21b2c39393b30e961d0c9cb8d7d8b861ef2514d3b3151e0b34490809b13b228a434887430e9611f4632c5b90f792c0e1f08bce95034eec3de4a29951e026c3a5874314522a043de4a87922621664bc885895031a442dc87d118ca202464e8467194928a653285b9145129a69c3892494cb1d2c3a187bc94531f4c3e88b0293b31b2c3938a2913b125a64c089690e7d28a6029805900ae01543e88a511452385c7178d7d1c56383c19f85011c42299455c4a298fa21f545148ab914d20f74540834314ca3cc2540c7d11572015c7728a659012107c5434a299452015c0298a6506863bc42808d8e94cb3cf42808d989453016402b8f3906863bb24ecc05300b2015c02a86910d4e18f44ec8f651e5a367c7708f5f1c3a0d0c503c5011495276601287570faa1d0c50382f904860ccc4ec4a0780ae28a41c48a07152528a63e887d51502202453242cd9242026c54793b30e961d0c16687bc93b329d44ec8397145129d61c6838f13a528e653a838d14712e065ff8b81071a2daa5ffc38f072e2ffa671c1f719c6217276dc0eb03fd3b5648a8e9d92f6213a6dbccfb0bd6330a48bc91712e60cf2581c621160520de41b92eb05e12c0e5818f9c9b470e345c24d6f96ee0e345c54cdf891a16d2665d3c110550cf643981fe859b1c7c34886a7059a03f408080f70b72036c03a87d30fa2188423e8b031ade337c7a48f231f3a3a746db809504ea014419e8e3b035a332c17780c7114e24c4424433d80ea0cf4665c2d104c23bea19ec27501b6021403a82ef114e24c442480c703460532166c71f0d221a9c33d87690dbe18b43e887c50b72170c048805500a6015c6658a1114a22b3c382879504a619846c78edb1daa383c4a0894305aa0b3419e898112ee25644b489910d7a1cfc29385cd0fee2af2665c7d3158132ce083813898cb336467684671a152c0e3e88b03187f30fc66c860319d930fe3028609198d2c0e3e987d114fb33ec52ecccd0c1e33824cdccab1942181464e409b951e1a44353867b12424ecc36593bf0e4e026c53e87d10faa0fda4ccc16b028d203e9b788a281371d2c3a187bd15be2f8c04d80f70b86024216bd307106d026e3a587430f7a1f443e98adf04c20ffc04d82d713320b444078f2293331f4c3e88db7101f16e431042d78e961d0c3de85b91995026e3a587430f7a1f4452e8edb1daa363c13a82d7059a34443e98cf90f8a1e9468480e1009618b43c686611282250c4c0897712b226443fb860d0c12203c4cc899b12f2258c42088a501920bc404d933894fb1d2c3a187bd14ba3c3453e842f02e20404048805300ae368c77282d1143929f63a587430f7a29747988f0d082e32a252ec7d10faa0f0c52e8b03012205c42178a7c96070f0c080842f0fa21f5453ecc3f196632541e28c6494bb1f443ea8b0314fa0f7452e53d9860e0c245fd53d792ee22ca9eac76d27a725dc4b5873ea7a325cc48b53cf90de4f2e4bc884099e3245c671c97310e5337e9e58e9c99971f4c3e88ccb19fa337c3018cf099974f346658ce2a79b18143078ccea797)) (q (ReplayFast.packedGroup 6 0x28fc51b83e704a6473c1548fe8934f010c02289cb13f6273c4f883e704a6473c19090cc8eaf01cc040801d04b60104022804713521d5c3c889a713fa28cc51b870905120f9c3168253242a473c7f48641054a198499982dc934f01cc040801d04b6010c02289a714262ba41f38f5e934f089c4d383e7141d1d5e0228a1f147e2bbc57c82270ead26a64e589fb13e20f9c129839d2411269e022839d23c5093e0398081003a01fc12d8a43008a01044c087c7008e046c03e801b00321e941e183ef07da03440a389c9049e1e444d389e7072e27f44d48a370e120a241298a23223641947f081c7054e4c9a511c2890e120a8c15493271f96071c7de49a7808e046c5638081003a01cc03f80450082260412d8a4307da006c0a389e7145e006403e807307da03440228227134e28ac5668253141d26fe31689350c8a26b633d87ba934f0fb402289a7137e1d5e129839d2399093e022804113020fb400d807f00e6051c00c807d01a2020400e825b07fe010c01b801f008e020c529899d144628044ea89ad14aa0e5c1138a2b049e292423c80c520d641b4812906f203610840a984830eae4c4c83449c9803601fc0398147003201f40688081003a096c0228a1f147e2bbc52f89c913f62be41cb822704a628aa521c63724d928ae8e6911b20ca10840d6919493030be414a82c492b31e6442048b392ee22cc1a649398c5a24d44478645055a19ec463c2e50e45224e8ec911d06864732315c8ad07432594449437795b6011c08d8043008a026c1bb87450eb60e8431588c7066e28aa463c74d0c6e231c420880912b1231e3a683f707ea4d940ee80730102097431b8981141e293445ec253159918ae1d083770e9a18dc56d80470236026c315926512b24d944208a7303ba0fd2315c76b0e9a1f1c5468a0514c61b7c1c6862b0fca25f44c688c5255e0f0c1f08841153118ae3ac87450086011c2f48564874301cc040837704ba18dc03e8041008a18ac5028a91117a28ac79e83a114860c044ed82531da635241528ea4917b0ddc31b862b15222814039808104ba010c0228a4304a63b646e8831f1d4918ae1bb874d0da62b6c04d862b10124b3442083f3127222f4463930713f922f6020804507060e5479e88bc918f01cc040825d0c6e3a44463898104a60e8c51b49819ce2106476c48c78c6e3b7c79e8253146d22f616489ce8c570ddc56d809b10121d343a287bb0cf6011c08d88bd25d61d143a68081008e046c31b8f4910820fcc49c87bb0cf601cc12e862b118e294c7868ae8927301fc03e820c918f1b7c1c9876b0f8e010c02088bd033217a43f2898512ca24e4322822713cd0dde56d80470236010c039801d008a020404d8eed06ee1fc47968809151a28145318a2b0c5a1c2414683e104b6290c1fb926d0f222a441299215239e190433089411302231c990838306613cb67968a2b260f0e8c79ec043008a1dd49624f2d90120dde544837700e6020400e825b24da011c08d89590f324d94387884107ea0774517807d0086010400c801d0102020c79683b903320c0414e87271e7a1b6a4acc0730102007412d8045008e297c50f8aef15f20fdc53f83cd0c5a1c143ca8253242a473c1c4828d0c824e049e3866086ef4b343cc8841141e01cc3878081003a096c9368047023601f402180451d2228bc3ba830b06720e841bb83010db61c8c255867b159a2b1c36f862d0f8e1c143ca82530cc225044c089590d7a0a244f34e91808601147488a22a59b010c0228a3f1d231dd47484eed95b63f6477652658fe20204039801d04b6010c02283f7101228145318a4315220f847afc25323fa433418f91ce9ddb01cc040801d04b649b4023811b00fe01f404d8eed1e921e649324f49810201cc00e825b14be2a6450f8aef0e972be41e6830506a618b4382879504a61d2c1a5867b116e198446a89489ddb01cc040801d04b649b456d80470236026c7af8a7314be0fdc54c8a1f15f20f347764a8584a647f2539c7c70f3221041e18a73151a28145318a4315222a1436f838d051a4abc382879504a62082539ca0f072601fc040876b0f8e01f40218041010629cc7a4930694e725f4966898d14aa29cc462828d27014c1e3e387e50dbe4ec2966c98312fa25dc4c688b3118a4abc520879504a63512957c28d255d3d7e0408adb008e046c03e809b117a0c047af879926ca1c3c42092cd0e4d4bae5098a011d0e272a966c0430082006400f8f2d06ee066436d85db09b613027afcf5f15dd49b6348879b0e8549969b2884103ba08328ffcf9d0496474617282dc9fb320245444f9d8d223d9638687229ebf1b7c3b587c70086010454c8a1f13f60e4c14482e9044e0ab444a88d513121f947a4c5e903313cf626d85229e7319ec3b987ba9e633cc493648fd92ca23f2798c64124c93cb60218041032d16162c2875e9e47010c02283369d0f089c7434e17844e385a786c25306a63b6277dc3150ebd3bc63e6828d07b20daa6c3c2f91b0d3bb6129835323f93b969c48d449dc314c42b248bd8082011445e4ec3808601147154ebb80860114748c30b07460ce2743c6e30c5a1db41c8830506a6191473dc3231cdb24e44b288ac9c5f0a2c1c393809c570ebc1984e178eda18b437182e905120e4432282ad1c0b24dc4bb88909b1f0be46c74dc98cc24f1c1b54d8f808a) (q (ReplayFast.packedGroup 6 0x258c41d493392c62542452c9631149211e4b18846920f258c48348eb92c623aa40ac973102923a64b9894e91bb25cc46e488792e6221a42ec97310b921464b9885091ab25cc47448b791aa22da457c8d5115d225646a8894922324cc48848f7926623da436c93310d925564b2895c887725dc21d493792ee25d2455c977115524b64bb893691a3234449648e391a2238a4a9c8d112a92476468891c9213234448448ef91a223ba498c93112a5229e49888a6911724c4445488192622202409c97b102524ae4bd892a91b725ec46d481192f22042441c97911051cfe4b8873e92bf25bc39f495b92da1cfa46bc9670e7d1af64b086bc9067257c35e483192b61af221dc8d7087501c64198070905720c40384829905601c240dc82900e1005e40d8016902f205c00b48199032005a40ac815002d204e409801686d71f341b543738f9a0dca1b6c7cd06d90dc63e683708fcb1f1c3f247f78f921fda2e9c7cb0ba5175e3e585d68b9f1f2c2e745d58f961752322c62d0c89191e3168646956b016455a4a9d80a62a724b5c63912d5266602a899892b31f444ac48418fa221023a1c6370e851f3e37e935e81371f3c04d50258faa4aaa401c7d11005406e3e793549fd31f449b24fe38fa24d3a334c27d0cd13f8613d93149f971f3c9ab4fbd8c6a4d327afc05926213d263e9933c9e7b1f4c9824f2d8faa4c02786c27b25f1165613f859484bf015c12f426380ae098a23dc05908f511fe02c847e88f3016423c447780b211da23ec05908f920063e888008fff1f443ff47fd8fa21ff2402c7d11009098602b82608487011412145e38fa6178a2f0c7d30bc10e063ea83808bcf1f4c2f345df8fa6177a2f2c7d30bc91fae3e787ea843f18ec10f44458c72111206ac05301a9036602980d88cf318dc33c414980aa05220a5c0550295053e02a814e829b01540a640d780a6035a069c05301a502fe02080be828f01540a346558c6a195232bc6350cad19de31b86768ceb18dc33a46738c6e19ca120c045048109260228248848b01141224247808a091a230c04708c10de63ea837886f71f541bd437d8faa0df21bfc7d506fd196631a86588fdf1f3c3f747ed8f9e1fb23f4c7cf0fd11f9e3e787e694e71f1c5394a2d8f8e28b2776c7d326ed22f602288bc82371bac08d4e918fa64dfa12ec05704b93a1e02392f49023204400b4e2b99960b8a068c0d10146372605286da9b1f1d7c08b8d868a771b4c14d82990ebe14e629c853b0069361e36986d1014e4cfa6bed1f7243a0d0c8964cfd99fa469420b91a099fb106420d921c99070d4c743822723ba19748e54aef8e02198255ac44108f12aa63a2874d0f712a7605280d294e71f2c3e68c8294c71c2430a80c525aa4c641714a498ee228fe34d87b8946f1b8c11382ac946733e43068b52945b1f2c3e48cfc945718ec36982450589289e316862f1a29288e3b98d7c93fb105c20d91ae939f335c3078cea93931e742ce87470f7926a63ce877318c9267e2dc859a933b14bc2b147c399ae182467c47c18f821d043e1496b89361284222494582d61ef249cc7730a621d7a462d0b92032140485b48bd80f200941224757a372416428091ba8a0b416c88981b922d90dde8b8911703724182039c37700860114715807285d727544e583d913ad096e31787050f2a273a127c9f113aa272c4eb862f0e0a1e54129828d1b9101ce517804702362b1c56d809b06ee093c282875712b201cc00e808105d6096c50789451486089c02288bd239d0bae04d8adb06ee093c2828757141e026c4ac82eb14da0f8452f42eb8512089c3168adb0dce1dac1bb89a907fe1f1c0218041006e011402387a51fc6430c8f48a6d060e4abc462898d126a223c454897d1272191415683230fca1b3413b848f05d605742f484d1262613e44cf494587b20f9c53f450595b60ddc04d824f13521f1c023811b00e6007404083c3133a096c521850513fa28cc5138a370dbe0a34184836b04a61e543828821145914160398081003a026c56d8377049e26a44ce825b14860f0c3e38047023625143738505142629c45748289255e094c3ca870510422ad2282cadb01360ddc12789a9133a251437383050ed601cc040801d04b6290c1e187c70086011c316850514062854145836b0f2a2314464898d12ee25f44b587e50e7e17a43b985250ac9141604d8adb06ee093c4d4899d128a089c316801d00321b9c3b580730102096c52183c30f8e01f4020801f008a011c041828914da4abc462898d126a223c4be89390c8e0abc3f286cd0e1e17a426880d508f213e45548a9d0a0a2ab24a2c0730102007412d8a430786093c3e38047023627245098a7113da2ba495782f90c5e094c3ca870511961f144b2867b128a19824e4c041008a27246c389ca939f094c33049c980e6020400e825b1486093c36f83c30f8e272414692af1b1e27c412987950e0a20844f049c9808201146c389d6935301040228383134e4ee4513839713ad269e17c82ca933b093c3ab8a2f0dce0f0c1ff87c7008e046c01b87a50ed62904529899d14020a3418392af0c5a089c462898d126a223c45486450c8e0ab4191832904ee123c175898182ba4c4a413c82711891d5e02080451b0e279a127d30700e6020400e825b148601140208981008e046c1278959149a1d5c4d3839713fa) (ReplayFast.packedGroup 6 0x530406454c9a70e256aa63c0f1298b027406a54c39106095aa39c0f128e553064288844a97f03dc06a54bd820e0472a5dc217048919363268244a97301b4034806f0452220442a883d296f047c00580aaa96b524c11454b3882e0d92a58c22b295f220441e54ad90fa20e405554ab887a1204a4d54a982120472a4ad4950455529e034806f05a2025412b80af27822212a52c59708ed528e05180d4a9432594a4fc85b293b3a7408e549b88c252663458478a92f01b4037822d29260482a4ac88310f1524e4408854a9230d0c1088258a9030254a40548f900e32a2a46c11f28c204e2a45c0850a4552261878034a90f025406554818192520442154858b0e11f434885c4a907042c0bf813910ba219aa40d3c1015951fe04e80f101a551f614a8bff074e0c2c18882c7059251ee1408244a8f30c141a98322a8ef084411682590c7a196c354534b808e4d2aa3ac49101da3662a39c09d017d146604c80c88a27144c0348518a8e3099c6a945398a72167216fc28d05bd41be24b906ea8df0844114546d856e090a5c0c0f5060125b65c0896d07120e4c5b4546984a62632a26c29528d25132a35c29506f951a63a4837ea8cf05a40a65465844e41aaa31c0f301ad518674e885aa8bf0faca2ec7090fed516e0dc9058a8b31dec1d2830b0fd21b1c1bf544f879e513aa2bc3ef073a51561bd837d0ea21b3c3ff54539076214aa28c307070a0db2a27c1350f2e512aa26c6fb07521fa2a25c35328930c141a65447826a0d32a22c221088e1962a21c7810ebd510637d83b50fd132ce3848cb2a87f089c3b68644a87b1aec1b947378e6e1fdaa1dc38d12cd4eae1cd93aaa8731dec3f453e98cf619129f3c3ef073e4f9c9f487e8a86f1e1c9e954358ef60ec43f4543387be0a344b854318d621f92a17c0e5016150b60bb8370a857089c19154298ee61ef2a13c23f067150061d19400a84b04bc97b542389661c2c28754218e2219e2a0fc24b069d507606284ad05c6506e41286bc8a7714ec1bf54198f461d7aa0bc6b70b9d50163b586e72809505633d825aa8271e644005411813a00d2a07c4630a1d4b5638392d4a81b1e643ba52f58dca4bd23bac7750f79502e0b38146a813094c16e54078f2a094c12d9389a7120d2aa02c3970fc9500e317879527a55006185837aa16f1c2c85b53ff8f0204bc2b153fd85360df295bc77d256d4fee145838f27094fe6062870b05bd4dce9b981f4a7ef20b442253f586060de29f9c6d9058d4db609a879726d94fc625980c50e16142a9f7c30906d94fb60b5814ca7d70c8c457c8af0e7d4fa635f86c712ed4f9e3a087490ffe1b3c1bc53e584a648229f1c21d00694f863c0812f0ac14f7e2b0855f0efa11829eec6bb0bad203e40782f0a7b70c2c19a4bff874e2ffa15fc2bf0db54f1e0b48146a77f08fc9dec6f70cb14ece2b28171094217129d5c29506f14e9e25c85f70bc94e96185875e9aa7354c28b539d8152135a9cac0a301b14dfe14c937b85364d4a9bcc23505854dde1cc8f2ca6cf1e7c38887fca6cb1bf405e84f6a6bf19ec3dc53578a6215729aac21704814d3e1ce9374a69b118c33c533d887a11da2f8c5f10a624bac950845f095217140b78564a67304bc18693790ac92446488895ea66b06142af532b8e221e7c24d84a90ce54ca6297855ca64f09fc98a531f8896238c038531b8de61ddc3f343198632191298bc82312bd4c463b985c10f794c1e2d287b2a60b0e8c1bf53018afa243449152a18dea4a8297ec52f08be17ec2ae52f99056229c17752638f5e1eac9315299a532497a97ad31b0fc94bae29885f108be157296cc81310854b463ba8334a59f216440d52cd8f321ff295dc6f3271d4abe2f885e2a5571bd43be92a188be4b0a94ec0f701ad4a663d692988df317fc37c87eca4db1be42ff87e6a4cb149c2f592158962173a8f4c275262547761408248a39712cc2e742f785ee0bcc04851bb9056229c17851b98dbe1f928b6c28d06e5444e47d890d0af942e607a80d6a16f0a244aa506f887a11ea836d2a7128126fe3b689be849f0bac127489f8e16227a410c70b1041248601c8920a0b71f4c9ca4cb38f924c9a478c7cb11e1207e1f0881e97ff1f5496c41d18f9a0742577c7c725a1034602980d0945718d45154a658c5e4caa531c7d32539269e02292fc8d5b1ab4967498d87ca298a170c62f05c125ee07693a692f31e4c9bd49778fa24d9a4bac709265125ce3ea92a092e31f3495d496f8c5e2bba4b6c39517fd24e63e9893892cf1f349574965809a32ca4b1c62f14c91b563e886d492c31bc44d345678f9a159a493c057124d257602a931692a30f6498f494f894a148a1b7c7cd06dd190e31686428cbf18bc32f422b807a08aa116c03d045908a601e8228889b00fc226444b807e112a227c03f089d02be01c80ae815700e405540ad807202b2058c039016104ee026813a8273013409c413d809a04f209bc04d026d047e01d811e818f012c06340cb8096032a064c04b0191033e02580ce819b012c0664257809e095a12cc04f04b109560278254824300ec0904451807e1142117c03d045d047601d811c88d70144235446d80a211b2234c05108d111c6028847088df014423746618c5e198246bc98d11ad24fe4c6893e902f258c40b48df92c6237a444c963111121fe4b1887e9077)))) (q (q (ReplayFast.packedGroup 6 0x21c446d819b0aaa489cb2cc4cb0916595e2258433086a48a4b2ac49b08ed594e43881feaca3041caf2564f8af611a2b26c10d03be0522b25c28325d1592613f9232ac8f06ac8be564582c24872b21c5310bc1590625285c4a9a70144a69563f8036008c048563d842e0c52b1dc01900420242a5bd3c1296d5436a8681208027004c00584d129de02b2b1cc4d1015958de25296358202148ab19c43f08c158c64b489410cc558be252962d8b0e11dab15c79d0f3611eab14ccbb19e617ac68156278362566ab12c15b2951588e04f80a10db5001e01d81ff10e221cc74e882d000e0472b10c64f08c1587e28181b50191587607680e320a9586e3f085eeac330b6c063556784f6559ab0bc501019158560dc82d1018d584e0dc851898d300ec63456118076057c2488c68ac1f10d432e846a815f025426680aeac1b1de43f5560b808203e40485609890610d4234844b2c0f236c4735605870a0f1c4b356038212542ab00c5750271137607e84dd014202faaffc1092bfb0c7c08f55b784d656daafdc49d0cde2ad2678c1f719e216b2afcc16b0b1605221afc21111162304440822904aa0ba41af55f782aa042c0d28ce3026d57d6084815f2be70474af8ced50b5957be1338211045957b629785b90ee6158aaf5c153020e06f4a5055e98a46579e37784f8abcb07dc984811cabc7125c99e52d382064b4aaf0c25f00560352aefc03f091a4dc2aeec099018d576e0f280d0abb31bec3a283bf0fd1103e2078f07082a3caa207c40b081e3c0aae9c6d32ba5575e63383dd079630f2adcd5b91d5a3cac1908dd8abab037c6d555d3859256f416355d18cba3062ae7c31d02ba047aae6c1532b97041c09b55b7867e0d7aad9d5b31f26122c7d449d9ab6e276476755c9864251baae3c8530239571604e80d2ab87011402082c8ab830394adfc097015556f631a863b28f556ee0478244ab7356e46ee831b1b9956e618e831f1d6156de139826d1d4956d601f803d1d7156ce249848f1f09383e1088e0eab6303940768d64a96f3a74a5b4f27ab623c9c1348efeab6309dc1368ed2ab17126cac555af81ca025cad355ad92aa232c1b855ab85a236ea543c139150e16b2ad4c0e5012e0694ad3c0ab2b4b0b5c0fb55a390b204daad0c35917ed567e96588a89ca33944723831f1b8556763208e8aab37055409c559991be217aacbc051009a38a2acac74d0eb218dc31c84790b3d5646ac895938f561eb47a055919e9a1ebc7d7558f8c6a18ec14182449d0f49b4743558d926220aaac5c6370c72161c23d4ee58f2a0f3412d82531dc956262719587893e1182ac2c5272805560e7a684151e4d560674b8f43082a3c72abfc0fd0a4555f63078b44aaf718546634a5d8fe230fc52e55799cf239ac18f8dc6aaef55dc73c84171ce955de20c841b1e053eae7cd8fab0aea38e2abac27d04bd55ce3a287e6aae30efc3bb87eea6d712749b5482f905e16b2ab7c6f7258555b60b5858f02954dae13f936aaad7237c48c556990e607f2ab3c213048149b63bc926caacb0c4414c8378aac719e49938672aac3196414192c2aabf1bf4164554d8f325532802d00523ce0a94918555d81f6040c27a555b8bee4dd238bc71d0e2e1b6aaacd3452aae0e029a2c75d2689555e36c82990536298aaaac4b90bbd55165218f9d288609f4aa254438e1a1a4439053e98e5208849f45439874a50e297ac52f288522be93285eb25e91cae11388ae8e531cac35f872892f318bc4bc55538ede406aaa8c1690291553e3ae85d9253e0e02aa6c3ef0ffd552e3d08800aa9300bc98a53458bce12fc9a2433d905a0cf2a44c293052e522295ac77d2569551e14083009143039c17680ab27822282aa2c1030601550e345870d0e4155063878fe2927725544ad48afa8f20c1445748f78c86134c47b893aaa7f0a0c124553d860a235aa9dc74f0a661ee4a9cc4a308c151460bb945094cb119c532544591ea0e842699445055954de145836aaa6b117c08d537b8eba54449bd837ea56f1bf495b5533897212f4230553188aa1112950c5fb08be4a842af8565095254be29785c4aa5b05c4a95c101041954a618781230669549e29885f527c1549622f8564aa47096c1298949116e0d42a90c1d51331547e3538073012154763db87b50ebd546e0dc94808a7300bc01481410a7154660a59517822a044c3af551588d2544e477884a89f7074c06944f3820e047a277c4fb0d8a13ca270c4ef09c21b6a710c0ed1c421452a88c31105320dfaa87c11f06be54364608854aa17120c21a811d29ae112aa84c6f70ca9541e076887303ee068ca3f5505800a02b2a81c1a301a5540601c80e9103553fe32484e508c153f63338478a9f719ac2c6847aa9f3039401c804d020e31a248bc6c70db213da035c06f00d6019c48b85aca9ef1bac35454f58efe1962431c8ef10c553ce21a844aa2af01440269156a9e31c444024c3b878e0f3461d54c3a98621e2a77c44b11c620faa76c08b0b8953ae04285c4a9d304dc0088254a9cf1dcc3cc87baa9cb535c08e54e38a6253862fa85e0a9bf127423e52af89724abaa6ec7410e9e1582a6dc6bf0d9a13daa6cc5fb0ac1535e4718856a9ab05c42e254d3891220b2a68c6c50db20b0aa67c15f020e15d409d54cd8b8a1dcc3cd875ea997150c2a9875ea983054c08381c7023a) (ReplayFast.packedGroup 6 0xc4974968f10b63a74a4c9598ad1f05c48d0962d893a0414018968f2c5a48c2b47c1310362589c09b85690b2a35f2a4cc49d29315a3627992292cea43440a9804d026259ac082802900365a34974817318d25a3c0c5855ead1f3fac06e80d520ed5a360a9804d2cd60414b45c0db18d15a26074922a89e7533c2798131005e4c546be54cf890659d491344f3a1a2054c026803b2cd613cc91684a92cea489c21a968900e2238ca67863d089d533e01794cead13008c00d80db012205c48d080e501da3fac915957f0986580c8be5675805e193ca67d685048913ce0a98105005e533c42d8e9d09e6489c3279599acea0912279d4cf10b63a740a9959909e618f418b8244ab3310d4a679599089d5a1e0b8960aad0b0c3c97b56838aea16b2ab5c64f0d514aa6ab585ac8a374aa428d56818cde097ab3fd61322f959f624c8476acf704748685679893a11eab3bc4a90b8955be120956f048959d618b811eacd759ac90e49158b62527448a566f8ad215bc0a681d7246159ae132802f04d64c548fb54a187fe083232bc1a722f904f609e912d0b16153a09ec13d21a252842a7413d8a9e060c7f5917d012e042c91384d10bd200fc2b485872452120c21a813d20ee076c32b84a509de2cfa32bc0f303b62a7432b95e9245504f602680dd018e02b441c88d510ba2054236813d041e094432d826323ed528608381530ad25282b32c4e70a4557c60c39675245d571607484cd0159195e32b85690a9e48b42ba912d02d215bc91881d702920434868815f020a047442b891d090a16d4a90c7af2439195e7838f092be248b432b854f225a162c2c8923109fe5714917966b244e15542a990d12a2e5484912922f246245f479e85c92cca070c5a555f1890a59bcb3b922f030e43448be95f1295159be0ac966f225959de2d68915278259d486895f522f959d60c18feb22fa03a4b39c4cf2ce3025c056566f890a0194b37922d02be43440c181871fd645f491784cf012e02b441f89090a3959be2a7858b246213fcae2922f2cd6489c2aa966dacc64342ae2c54d0316489c7f588612c11195e32b922f2cd6489c2aa90d102a6195c917966b244e15548688107023a213442c89652cda068c07c917d0372571483b566d8cae48bcb3592270aaa067ab35c485086a132cb35844b0a0213fc46e9077246220e407981db01a651fc0498feb01d202b232bc1870a9a062c86892271fd6041c32b566b89965822b23c48508d153065aa8b53100e2d42671c155034a338c09c465782a62184a85454f8a9e45f4b23912d2982195c0dc946320ed59862fa89b78a62179232bd4c122fa591c896810b0a9e195c06d810101e603e491590771fd6026443080ad290220d42818865246205fc2e3862290c3133c266922f0a9a489a32bd4c122fa591c896810b0a9e05c4106965729aa1dcc4db923310c248746be87bb0ea21e6c97191d506662c9418f90d10aaa489c32b8641169921863d283ff243a055c13c813706c6230443049b78a9e05c4a60820d2cae53543d283ff22fa591c896810b243a055c4db95cb026e4344430885b030615442aa88c127823fac917922706c6025c0339638936f35f402b827f136e0242b2bc4a9094a1ca2a60d647225a153ca60923103ba4894b35917d0a9e530491881db20ee02640d19647225a042cae590d1030615442aa8feb245e489c06e84d12c7220e442e88dd2cae01b409b55cb82a6527cae554c18a9e068c8be9647225a042cb308187031643447f58153012e0474426885910ca572c4b2817f0c0659ac91281d9298241dab30c54f034645f4b23912d021648bc2e49661030643440a9811d109a216443295cb02fe026483b81d9244a59ae1a0921cacc345f491785c92c8e44b40858feb033e025c2aa817f244e219c43484d111ba20ecb1c80692cad591e2a781712c8e060c2a88555024a3fac9179227029213440d1820303ae074c91890772cc203749159481094a141caf492f12451591e8be854f02e24344b238feb031648bcb32814cacd3132ca85566781a641dab32c1090346075c0e9923120ee172404c817f2cca219ab23c54f0152067c2a685fb244e591c0d181d703a648c483b96612c6e48aab32c851023a598e0ae921cacc3037426685032901591e0b8814cac8b025406e80c8a9830374a6054bf8d361bac391454fa34252fc0d196472462153c86881252bf244b40d2917c8a9f04640cd91a1297e591c91881a30a9e17d4312917d2c8e48c40d18f071e1206940d4912d244a1fe40b59517029152fe8d09645297e154486896612cc621c40fb56639d3a58948be56618bf603940768feb24561294abf54bfa34252fcb2ec0db01ca037cb2dcfeb2cb3531483b54bfa34248bcb2d964503ee21c446d819b02de15142aa8125244e052ca5f9659245552fe89691a1245e48c40fb886f10ca52fc7f580fd22fa17842e4810b169605fc0f4809301a952fe43893c109a202b40498095297e41dab2dd1a12c8a4684b2d922b094a597406d80e501be3fac83b947f0a460794776819b0c4205bcb2fc9590b895976b2d922b094a48bc8d081f7033621c4439816f0aaa236c495936f0b8a489cb2e84c309a255fc7f5565d8bda171cb2b87a5094a01bc2478483246648a423e921d19fa188c31093910cde0d8c0f18d7cacb748bc8d080ed03ee)) (q (ReplayFast.packedGroup 6 0x3c242458491244e48b42a994fb0ebd14e609c885b278257c2269c1bf2c2d02be06f80e520ee134c7f54023815e48cc011922d092a59b48688105023a215c48e84f38f5616d2269c1e128fd0aae3d885b4830323bc0384023815e48cc155922b0926008c8d081812452126cb3690d1007659ac018847701da163c2c3912d246201340d884afa6e221d40fb42ab80460604914849b032e066c274957e830359b4057923321a259ac082805109120aac91584a5030244b40b5968b2c7d060601191a12cba008c8d082ab245612bc86880af24661224028966d007659ac0c044af834600a432b907708a303dc06942abacda02bc91990d1007659ac01191a101da534c4398023234203b4b368cfd03fd060640d8859020a04dc028966b015e48cc244966d21a200ec9b8885300464684082811f26e60d4c90e4023acda02bc91990d12cd6008c00d8171055648ac2498181225a01342289229095e582c0488feb01b603cca80907727961404b3f44af820a1284913968d092659ac0828c6888a30604896804d015e48cc155922b092605c4b3690d1007659ac011801b0936024406d937110a652a48be418182e200c47838f09022a044c0c09229093613ca0c0c0af24660aac915849302e259b4868966b020a008c00d80510302489c250968b01210606028917d092600ecb3581811fd6025c07489432b8906068be81812c050aae25292fa85431334a7795c48303132cacc413f89fe1404918907703c2034a057d0d100460604057815b02be4684165922c815f0604a6780af23aa434401d966b020a008c00d82a1027e48b425482cb23420aac04885c501b603c407e856920ee48ac32b949f12ca44b42c7917d2452026424293f72c2d0aae254966b020a00bc0b5921d063e047c4268853110621fc98a91f71afa51da09fc2a10302533c868966b020a006c08e884d10a6220c46f84d3027e130c1559227091a577ca798451089648a431e8015093a4ba49b586a923ee196c12c84af2342037cb2c44af82d235f209fd0d1299e06042698105023a214c43f85a52cd604fc915961101da46840c5922f095e127425192292cd2489a257c1810052062c05f80af095e157a09fc0af03024344a6784d3005202fc082811d10a621fc2d2966b094e58fc25792272bbe00a4011801b005e4d4c2af856303161d248d0811701be04fcb3344af8062118431e84ae89a759ac08280db01fa584491544afa3aa59ac14f822b2a9208448fb42ab820a047442b891d299e59ac01184e72456584424880db01da16b49a591a10ad205a489685752bc648a2150c7a5030202bc8ea90d12cd60414011811d10aa2304150922d059633f490e831f06c90a8608290d1023a215c48e87a5030200c41509227094616d42d78487092215a4914922b2cf2139c346846085434344082811d10ae24743d28cde83034344a678feb030212bc916815f0c96041408e87412cd600c42698539054231a4243847724510a86b1f922d02be039406e91a120ee05a415082ab2451192eb3581050902129cb448c688a733fac8688181095e48b43a4874709a658fc0a0811689a704140af811d10a6533cb35803101b65844aef922b244e192c2908460895f533cb3581050046006c25487b70aa6489c257912d02a60474426885909a602442e280db0ad231a4241848b245248ac2c392fb2462589c8d044d382a659ac0b8968f234248a424194f8895f12a4a67966b020a008c00d816b0122036cb318c69090648a421dc58f0b89060686896631fd643440828023003600c408e818101b6039407480dd234248ac83b84a725f602449168169055648a433582a0855744b44268859020a00a4a819600854300a4011801b006211dc06981db0a7106067f5810521a20474429883b109a219442c94cf015e475401d966b0052008c00d802f00623c147838f0918d21204a4c84c310c21694b08848d090e489c914846126a6158432485e90cd6545c896917d2d02025c8fb80ab04220aac1508817095e134ca2288f3119610ec294852d027204ec9c2818090c343447f59499299e0414b358c69090204744268859245a58b491388610a9a48ac97d81a0ac5b12040188f071e12120c2459229245653ec97d9517234258b489654cd8986120431e844908c2489aa4cc105023a214c41d80ad012e45f2335c66b08f10b2e254968685830b0436382ca815f4344057912d2cc6533ca6691a102d25264b3581050046006cb3a8c69244e036c04892e9094e48a4915968daa1603a42658feb2b33062c91754cf805e5662a66d0d1015e44b40ad94992cd604140148023003600bca6694cf2456129c048813f2b3231a406f9666ab33014402792292d0247daa67d4cd29324344076815b2cd604140148c692bca012c0d19666a99b4344057912d22fa056ca4c966b020a00c404480db18d2579402881ab245252949185499815e44b4089811500623c1c7848481299e48a4b3a9227091a48b40b584f38b1e533423d40afa1a213cc9149675244e02bc246922d020a00c4245922b2c5e48c424e92fb234206c403481532bc94bee0b881012c7d02be27992292cea489c24e90d102a6013401d966b004600bcb469499010a036c40d882d10b220e4b1691a12c1604040798feb245641dc057829f0482090c18792faa933054c082801b005e) (q (ReplayFast.packedGroup 6 0xa0c33386db042a00d412281272ce90a5e240843d299e52d470e8e1b00564cf47af94cd0a5e1e8c14b82c702060a04b1d85bb2286167424a94992292136433386daa99f13943288460a99b011c240933d1ebe14bc3d194cf0b3a533422f82431e1a0a0c3a154cfa99e120499e852f087a5264b1784e308be15843c08246a99f120499e8f5f0f4614bc70e8e1b0aaa156c8a1859d0ebe1254a4c832d2292117ca9f54cda96a52f62aa854d0902148c08081a0a96b1204a5a914101fa5992a5ac43d00b2011c2408e1d1c361244249914322921554b10864f050653ecb3a94cb042e090c05b8034a94352a487e549f8066090aa4cc481087a58bcb109143092a45229d7c1030a454ea607b8522a74b0c1cb02936bab3e0c9295ac169275d48ce184835127520daa917d2a9089548b63d08840a4571f549d2522981ea0342913c7470e9e1ef2912c6390c6e1d643a6859923ef126423c51a1876e3f2a8bec08929d51cce39a87330d793fae3f5876f0ef6309a784c5e30bca14dc3144cfd8d221f02325c5370c32177a2c9c70d0ce5153e08395ca8a73122c21a84ff2c9d04fe0a994bc827b164c99e40afa6e2008e48c85b2802b008c91680150ad2153a011c023090e04fc9144023802a48bc09e912d021a4344011808b2cd6041429c922900a215bc9188c69015e59bc8d045398062008c0478539002910ee3d785b0802b10ec9168015245204fc917813d225a043486881052be511be375865488770054914813d225a008c045808f00623c1c784858f0b8a58ac3b99516827f04f489681130046022c04780311e0e3c2409f9233092a123c91692270b1e1714b1594ca827f00c409e912d022a044c325922b00d248bc08690d122fa008c043966b020a00a413f828323ee475490e831f027e48b408f8853107621fca3795ef053e5334b38848d1fd6489c27380be827f04f48968113022a008c045808f1e0e3c24a8e843a802b04f48968113022a008c045808f1e0e3c2400a8487090612249169227246654742a985c50b22545a00ac13d225a04348688023244a47dc90e827b23aa0c7c13f923300a248bc01d917d0226022cb358f071e1257fc426885310ae239443f9371123a04fc9188cfd08de11a400a8435045a489c33e949920ee4ad42d8814d245a1644a654cfd8046021c014850726d504fe09e912d021a434401d966b00a248bc011922523ee09ec8ea921d22fa57fc4299371010e00a405791a103ae33f409f949f245533f609e912d021a434401d966b00a248bc4299371015e46840eb8855118221fc42688e5004648948fb921d04f6475418f827f2466022c043846f08d20054116867d19f948960118087005248949b5d07701a64ad609e912d028a074c8d0922f027a44b408690d122fa153c91685ad1daa5892912c13d225a45f404c92b50346528406f91a103ae075491892250a0e0b6c9b580cf002a5452a50c1a3027a44b48be809900a248bc08690d1007659ac41688450a325864283922503c648c295ac13d225a008c0438029256a04fc283922b2462527e917813d225a043486881150046021c04781050a464e9c311858b245a548448a52b5827a44b4917810d21a204149b58015256a11a29b5c051245e04f4896810d21a200ec8be80232cd64dac23784690cba10d491992270506475490e831f29324dc442995fea93348bc09e912d021a434401180872cd6041401480e301ba48ac7f584e7017e047c14f94b4a6d704f4896922f021a434408292b5a93a239a917c13d225a0434b36486191860d9209ec13d0ad221842a7922c91e70254a3b4861827a15d491480310046023c29cc56908ed04f609e921c83df1bd495a413d827a48b40ac853910c246840118087011e041401481ef21a2061c0c1917d245e3fac04b88f30272520c42d85c9278248c429184c328ee41dc97dc1db01a507be09e922d02b204c40118105023a213442c813b03de35f43d8964883df07bc09e922d02b221848d081310046022c043966b020a04e409d81a31afa09ec8ea831f19fb52841b241ef827a48b40ac81310046041445c88c310b2247409d8d7d04fe48cc24a87b10b6504f609880232cd6041490e8157027a0ffc0f7907725f635f413f92330f5a33f41b288b910b24dac09c4cfd804604c497d8d7d04f6475490e831f19f94bee90e8157020a04ec42d8e9d024a59ea0f7c13d10c24684011808700520814069413da43a055c43091a10a7204c4011808b010e041410681a322fa04e442d885f27823a7442392fb027a076c91881ef1fd6025ca4185c9245e061cb3d41efa46245f443091a1030657ac868413da2fa068c83b81ef013258dc26194771fd6062c273813d245d51de06e80aca5f7068c0ec81dd20ee48c404c94830b9248bc0c58feb01ba02b4261963699fb04948684539a45614e40ab921c8a734bec86888612342041467e8538a5f7008c04392fb01d2038cb2d53f789fe591a97dc04d25f64fdaa22c853023d4bee42d885f1d3a00ecb3592fb26e14fde0118087005225940d180d320ee4dae0dc917ca5f7008c082849324660a0c8ea95fd243933f68be88f38346008c04380290372599a430d17d10c241dc011808700520352430c0df020a338a346d5a50159008e09280228cd7126c04846578132585a325c4810926121491992291e0e) (ReplayFast.packedGroup 6 0x1db446588c9059a22ac32287ad06455076385941c913f1f2444f55e58c5e58c2003c15b000d547e352951e8a771f5429d522f891a48baaf0c1552ca104f624b813c922b057c48a553b82b657922a1c5432a75543e0ae950ea5431df4950547582c651d2478c4b111e1207e384881ea27f125489f4ce38216338a269c0e309a5577e04c9614aa370374a8d55238f2a548aae9c5d926e94a6624f85228be31df42f85263a4c64a62515c6c114554c2e01d930a934f09ec4d354f9861253e2a79c71129e553c637694f0a93b121ca4e42ab892a0aaa16bc15d05ad4ad602a92b4ab970574aff465781c6195aae4c0e32c2d5716071961eab53123cb0755a782b25802ad2c2672b91567e0aa95a8ab3303d4af0557182b60472a40c0dd2901523e405948e8bff1bd42ff54cf8f3e533aa65c16b299552ae14194aaa75b12749d6514985064522a7fc4a729fd53f624e94fc8c9b0a0c326556b82e25902aa4c1672c99550e2519620aa4309fcb40546f84ce51baa7dc6c12ba525e63818978a94b1bacaa154a389325292a26c3a92899521e06e9486a8db0a04a3652d58c2a4b52975c77d25d525be3c6896e92cb054c4b249638f1a258a36ac7a10da925463e68950a77f03d4a514ab58efe4efa361c4991569026e361809a9fc3084c7f04f5f892e3d7a786c0451e1953e614583dd06d553ce3cf95628ccf0c3c3335393a7260dfa2ffc5ff2ae14c6698c93f8a7e3182c9f854f1877e1fb2a77c7991fd153ae1018201012125de1f78976a9b70edc80d54cf8c3e53c2a66c2810481532e2c8814a8b5f25a4458834a8b5716ac03685aea74b0e149d254bd92662462a5ac49908f952ae251956aa943152c2ad875ea93b15bc27f8468a937078494e5499809a056441654458ee219526e4c0f501aa528c6e453ad8cde11e28a4c64f04894506084815f023944fe13c913d82ca20b27e7c6f10e490aae0b282aa801300fc46e882d0012112a02ec05d21f9245e20c81f485af0c7c090409f85ae07fa02ec09f227a12348a18483227e123c8a4805d213e010c0b7891725d21a9c240809f227a122c8a0848f2292120c89f848d2286017484f816f290a451c2a891450b92590c7e796412c6e1bbcaa087ed19ee33ec4038cf89f9f120404f913d091e4524241913f091a450c02e909f02de245ca429147221e06ac2a89643228a17245a5819d298a07a248bc09f227a122c8a0810101fa017484f848d2286245c2a89144922f17a40ce405d80ba042404f913d0916450403680690206040407b912d221e40b40d3949d10e24eb202ec09f227a123c8a4848b228201b4034805d221e245c74e88710e3e51dc896491780ba5894887443388360bc202ec05d205a5264429843280bb027c89e848d2286120c89f8059091e4524245914100d2120404c805d05963f3c2198853107602b4261852288670424036811c80bb042404f913d090644fc247914900da0a0c13f8285223a44c4891912d063e0844a22809900c6017444488170866245aa4cc83b013e44f4245914100d2120429184c32ce253147e75497882e0bba04fc06d00d2120404f913f090e12148a1914121fa155484f8109023a214c41d94970202148c26184e72ce23f3aa4bc09f227e121c8a1854d0c9151de20d81fea7c7069caee533d883207fa70ec6bf0d9e0b0a289c02708c10a5e4528874841f05c4080934a813f027c14b843d00d2120487e820f229212548a1962f228e144c7e780971c3a130c27191450b9202b441f88d10bd938762408297013e083c8a48495228652f4289c4e70a2519262aa819a841f027c21e8481041e3f3c273949a841f120421e809f29fe53f487e8297223a01a40378e1d1c36025c32486db2956130c10780ad213e20e4443933d1ebe196c3d1866f2246084412b871f225a245c167902d2276152c2aa80f72bb61672969c28525a5192604f848109b258cc3458ab48a2710f423084ed8efa11ba1afc1b5012a569a107c06d2942214c41d88f3205a03dca51409fa28212448a1854d228a155484f806d00d243f4084811d10a620ec04f96731f9d027e14b911d228212448a184932292027c70e843d0902386c230863d0aaa427c2a6820f0c920164023835f006a53f4b11420f841e525c18f913086bf01b484f90fd02120474429887f223a00bc014835f2d0244c4891831f2bdd027e21e8481228212448a18493229253ec14b911d00b2011c70e8e1b0a26153426f84ed0aaa532c04f8029020a0d7c165819a86bf427c036806f010e09fc1429123226244b4108831f023e213442a888306be0cfc89d819b122e40b40ec80d2922f01bc24082d104ae196c23c409f80b2245c04f93e2922f53f436d4513a28212448a1854d0a25199e18680348a270a5c7e784c32282124c8a484912286447421e80590902155484f86ef09ee11dcafd85bb0b0e448c8a382110a260a14898912d063e0a94a5c45139f9e4d2c333902d012a51dc281883f1212144a333c0f303410a5e21e8059008e120470e8e1b296a0a5c8a084910926450c8a496210c9e0a0ca7d94cb0aaa153410b967529b6245c12193430dfa1b6a14bd4b509024cf47af852f0f460a5ca4c94bd0b390a5e240933d1ebe1e8c14b843d299e01640238e1d1c36136422f8667229212548a194cb042e00d4187833b0e85199e21e8059008e))))) (q (q (q (ReplayFast.packedGroup 6 0x30a41ab87672ece0c94191834d1a06041c0a9813f04421df43758655109a19ec34588e510b21ecc68497710e02500c4b187f70aee10e42438468aee35d8c96a8138aedf15a4a4154c38422530c116576d8a221c9abb5c6ed271d5da6b8b88caaecf089c37195eaaecb1c1c30487f6aec71c1c30787f685731b14366872285630ac415c86daa60f19ec9835761a61a10c2bafc2f908615d76af18676aeb718bca64825aaeb31a4c3d1870d08e619cababc3fd0855135628884d4aeab02d40ce5753816a12ec27b5751818a1854846544986ae5122ba7c28d2705506631b9418ae9b0c241b956fd8e1a5bf434587a3261a1d0a95cc70f25715d2e17c935d0d9e4ae2ba4c113029d5d1e1c68bbeae8b1bc439142358dde0ecc17c92b9046a1c8aba1c2c72c7e1c8cba0c4a72afd4e0e9c1836aae7f0e3c9fd9383a7061f92b9ecd0b2e771c34b7e573995ce201c56f52b98de20be4391963f094e0ecc05e852112c24ae4218423585f217dc05e935d046a2584149c29322915cde4558322ae6b17dcb625733818a14329d5d3ab0ea22102b8dc3e50c5e5c6ab98c74920355cbe17c87ceae5b0c4c1bd572b80aa014c0f344d581521352a0cc53728315ca611391daae0f17e4b83572784a623249eb834aae4b26443fb572382ee3332a0bcc3707ce2f220fdc98312fa4f4c48f941683f307e403281faae430884157564787b22f92487d647121d5c66b8c8c8aae3f1e2c129825b0f5a0d2aa18d2b1103a50c41b55469851251a2b7ec6eb2df95c762538522adf70a34b7d571b84a65072b8cc80719195c5e3e6828b2cbb12b4b2e571584fe0982b89c6bb0d6e2a3c4b857118c3a5562b87c253179d50e61ed830902ee59ba796c3a51e5a1b1ca1c570d87be259a702ce05146d5c2e172842eae13089ca1f87ed9cda0ca21dbc3b70ef6406a37dc6fb0fd95c163719704ae0f0edcb065705860e0e2ca9b82272bd55c0e9658934ae0317e43bd83bd0fd55bfe3bd83bd0fd146ce93591b3036a4202b7ec68b0e455bee38584ad12ad5a76259969cadf32ecc1cb8c2a9003188c40056f787660be421656f58d9e0b1ab79c6eb25855bc637882c6ad0318bcb4056ef873a0deab76c7010cc55bae3028b46ab3309f4acc56e981e6034a1ddc77b0df60eec3f455c38db212f425f95c300695b9e3d0875eadcb1bb43f356e38c363cf2b70d2b12d424a9ab6fc6192a81502614482e92811192e32586cd1fc5168618593052c921b642d0414982ce05221e8c3d107aa2f12b6ec7a30a754a96317870504a64a92b6dc61319c15b66b028be4ad771f3495896baaafb1c245f1557baaf6184cabe557baaf62d1ab69c7092da54b2696491caadaf0f545e456cfad9e5b56b6a86150c1a3332b6accfb0c163362b69c70717ad5b46b688c2907222ec2b68c393072a2dc2b67cb55169618245a256cd87fe523c4068d10ad97531c0f456c987965b1e1e38be4ad8b02f40ce56c384fa0c02b60c61f10015afe019829cad7b1d143f44fe38c323f8ab27c61d07e6593ab5dd6a112d151461e49450ad73031483c53518f42187c9a856b78c3a4abab5ac6e5197511d623a9562ad6759ac27c56b182e20832a9ec78b2a795abe3888672a76b204c0a993b4ad5b011c0228658ad570fcca0040d181e60342b54c3f3204956861ae95a0a86f18bca1b56a7925e185ab52c6d10ebd4d1e1869346ad47199c3af56a18d721cec1b545718ae24f4a982c30b2609511e3cb9446ad3f1e6c339569d8e162552b4dc353064922264448874ad33015c02c867884ab0954444885ead2f023c12f53c3a7861452b4ad3cf03ed1a3604b80e50d1959ee317967aad27111c25580a909f15a4644588189df700c40198efaad1f4cc412d568d8152065ab45c7cd061238bc3cb8a8ead1318bc3818954934f269c19856818e06255ab3fc6bb06dd3fde7fd84cb1fed59ee3c993d2a6670b749998660843f0c3410f56798e221e7c33a5675826a44e2b39cccb27f159be3e6892312524f4c46786b906e5541e4169506acdb02cc0ce421f8526087ab35c6c50db20b22a13c04500820b0292dc77f284d3ffe92d84cd1ffd4bb637792ecacd31e8c3a1566781160214180566381f602fab2ec6e912a9596e82b910f038e46dab2cc43f098141868309117038e4722b28d651228e06d48165651836206b48425557aaae4d141bf564f87021b3c36c88050e9e179a2d7c62f0f2a094c2d7564d828e04a419a564987f60dea4bfc97f18660d4c631447580b211d401a4bfd8d9a179a4bfc35d06b22ff22f1c97f0db2178a8e3d1c71332168aab0c6592ac20902b23d3870cc558fe17c963b8de21c9ab18c28d0612094cb16c34b05ba58ae44e88b4a6f30a4c9bc4149821a0522b13c14d02ce0cd2b10c70b05d20a24a0d561f861205dc2938a8f27dd4d1e3ae830f268e179a29fd61f0bc2178c29f84bf0069587e29e84bd0bbd08d625c80bd0dfa13e210fc235043d585e1858bfeac2b12f425f80350246066aa0dc4b328364fe2b07c6f1052a0b0ab05c6ed10821d043f455ad8f9a56b2b01c39105d20a2451b560186a60f3491e55ff8f321ffaafec253271257ee33e825aa3ff47fc521555f893a11daa3dc6fd2abe51ec16355f38fda1fac35f87410ffd57c63e48709051a0f844aa88cb124a0dcc39e85d4aa6f0c1c1c59536abd7) (ReplayFast.packedGroup 6 0x2b4c1d392f32756343c1f4879117c251346838253273a33dcaad8bff269e555c65f89270bd21804372945f1322263c17c8cd527ae207416380c506961f940c8947f063a40729cec791074e38745a884d51a021bdc14a860d28be264c47a938704b61df433d92c325560be42238cbf058e1b9425885eb2739513697984d52ef234029d5d3ab25e70e9c62b87d709aa340437b9617184e0a54653839306a66024979879f0d161bdc3a18fe12f794bce5f08c571a0e094c97991fa9c3b1f5cb54902507da602254ec7a10f3e33a4ac28d0689ab0e9c54e84d5194e5134b6644d5a58e2d4426a8cf718ae2a746878791301a32fc3709617184e1db431e829515ae2b4ca88837f268a2f84300945f13260b3437882f91c3a583c16395bb2afd135662b8a9d1a1e1e44c068cbf0dc2585c613876d0c7a12c43068be128be264c16688f52f2e34342f586f11c3a1354a3e4a9d953a4eae1f793aa953b2a74a268d0c953b2f8414a8c57194e5aa45a89617184e0d4c31e87d507263cac378870f0db651f405c8a9d2d723352aa0c6012a825fa2c06c63d0dfa02f4a3e580b9012329ac04d6cd194d601e3f78d0cb00b1c241ea87f68df70a2ca9b836b184e0e0c1c78781203634321dac3b50df5600e18487c70e7e233c1b5980197c20f6462b57ff87c22f82791c7811e454bce9798260aff31f34bfc57fd87a658829b4c70f26d12ff65fe8804ad671bf4b5957fb8a4e05dc2eb57f98c1621ae0bb84b32fd6232c49294330e7a175a0e6c1770966073443593492562175c39e916cafef1c34ab157f5893a11e2b7dc7cd2df55fce278819509e9136e26d8720afe31c849d78722afdf1bc439057ed855e039c15653e987ce2f8270ec2f927d23872bf5c28d2d395fa63038ce8acdf59bc2eb57e787de2102bf2c8fd27e15f8e3c887f69c3b1bc470e87269e633cc48f147378f921c1c25689551196264c39b836aafc321fc45f490f921e1602befc7c906122a3c99057dd8bee188abedc60724c95f6638d86daafaf0fc442057d5acce4e32be5c7712f955f4e2118726afa3262cbb157cf85f25f3634d8728af971e649cc57c9893611ea9aec3b305f24d72be3c2f92de15f162ae81870ac54e7e378939eaf8716e431157c18c3a53babdfc3f112b11dbe3b794daaf7b1df432a4a3f8efa1e742dc8a3eaf7709f410c93148a1f23f42874e0f84ce383aa74c85d110e53a2bdcc095018d5ede15a9566af6b05340a3879d2a2d5b36b668d0d1012343abd9c6ed2f631dbc3f351eb844e47aabd7c4470abd5eb61d58fca8e570e4439557aba55e18d42f8858325d541b6836825a9963094c658497392e617e494f57a9825e1e0419c5737a80a0e5c113973713055e9e1d197a5825e5e8e3c093daaf43149c30191caaf3f111cbcec1190ac9000e5438003105d522630188aea4b70c9c655976b2d9908fe1dc812f156a08fc92d845929113036258895497272e4c1138c0ca987099ca61571187e65c42976c7d325d9134e04c84d2abbf0384aef57638f1e5d8abcdc7d328315bb63c696ecaf130fb4b77543f8dc650fa4b9c5f907560dfc3a4978912e54ce63a49338847f1bdc1dc812f156a08fc164925b08b202cc3334e7b8dc650fc1138e7aaf331bbc39157978bfa53c2bcac68b25555c9e18497271de14c8e14693231de120c6a01883096430f6c590578b85ca5cea239c6eb0d1611ca339c8ff119911ce3d1870d0e461c8433982ff08e6148ab57c79f2d5d24a617c978a8d73248c49493d3119e1ae41b85673851a59cc778579385060cc2b9fc6e72e7d5e461c58bbc9f7b3ef4130578f8e1e58fa3f5c3f127211dee3bd83b10fd55e3618483db034a0dcab56c6f32d595e2e9ae86cf04695d2e1d7974aaf131b143f754d1876608dca68578787b22f02a67c3f1299d5b063d083f12d813bc61848ef0a91b041ca465785851a0daabc1c5f92dc55e0621e8460a87b4ac49a4943c8eff1dfc097845f0aca1d7419a4a8782b22a1aa1ed43d0bad5dfe102819aaefb084c8a4577b8c5a1b84bba577985f25ceabbbc6cd09f15dd63e68709051a2552bb9c76506120d5c1139537071617ceb9b88c88aef17ccb0643279016201cbb98ca92ee6201c193820516a615dc67c817707ba1e2cbbb898f25625dd22bbd773100e0c9c1028b53041615dc1ee85310bea5de4bbd8eed0de20be42f286d90d9a5d0abbdc5f50a622ec4a9b8c290f0204bc2f2819f261e1592babc4a10ac90c9e2bb832706ce1fc4bab5779919e265c96a8cd6864f201cbb9857707ba1e2cbbd85fb064e33e4bbc977d2d8a2ec2bbdc5772ebe5dcc4038cc12efe17d467c85e907ba1e2c5d88cd70e0e5d94964977b13255dfe2bb975f2ee6201c2bb83dd06122ec4bbe88c91156066c08c812f18520d5c3b3838b06495df6a9b92bd18510c9e40397730aee0f743c583090a625d9c0cd85e519d6335c08c812f2ec630a44c8898f06ae1d9c45592b1064e54dc1108bb105f25342964d7650c124b22bbdc7392e2d5de646789972eef5d9466b577592a22f8abb9c5771f955dc68be930eaecf17d4b714577aed615dc1d7948e8d67233c4cb88cd1046149c30287f70d66175a4b1c59d0f463d7a2bbc80710165dac65488072ed615dc1d98bb08aef201cbb5838307ba1e2c18487cd29f2232c46488cf270e22ac9eb8937132e)) (q (ReplayFast.packedGroup 6 0x2ebc17c8ef107060a344b88b510cef0814218467589725d0a32ac62d0dc212b441945f3975e233400a8c891c5e315a26ac6790cea1104aaf44758e160054644828d0f2e0c2425985270f9a18bc2338253265a57944a0876126924ac495397a11de217a43f18383300d10761ec8ef104a6332c16e4085810a0ea600a980119110216042960b1a19021604280151912309c1c6920901862ebcab391e3044e34049c888410dd61d047de4127860e50ec1c6876b0be5030e17c8428810b315c5f0825312ed005656b8ad307522ebc26a8015083a54445f08c57010a343c1f793e706f6343418591eb184e22cc1cb939c810b0ea45d7841d17c20a2462b84d50e12049c683825308ea030c185837f06f61b1c36780851326227446382dc8187005420e8be118ae049c68382530c5e1e4438487c907522ebc14484d515aa2b4461383050caa1d243b0837b07da02145a88993132251a444e938727ae4f4c17182dd04b65bb41a8834b26fa10e406182e70912055c96f4655802a107462b8c27060a2f840938d0704a6544413187910e120ea45d7828909aa19dc9eb835106961e8c1f6808516a2264c44e82e3037219548bd47a3984e005420e8be118ae341c129951104c613541d48baf24120c6c1cb831d239e343486694cd2582061c2134677883a2f8462b81271a0e094ca88826309aa0ea45d78991010a482432ad01b072e343223ac015083a2f8462b81271a0e094c38483a9175e0a2426a867b04b62524998882513220b7404282e50851049e20e81270caa309c185837f0d9e11d444b87a30ced225e3c08fe106651e8e20e830b0f020ea4a8883330d0f0a0c1214475802a11d41f68b51083a315c32a8c2706162b4c56b87812dba33a409a8613010a264448687910fe2118c2c0852719ee18a4aab4655883a11d40428993059a26441d48baf024e34043168c570f221f2456b8ad3060a1db4a1f93d30cf619543a187a319d2149c67b85f526e919560938d010eda0ea45d786e3002a10745f08475010a264c16682270c8e50fc2478c57060a26449eb83ed16a2196c3c8951109aa2b54568824b262a225c1a8834b04ca030c34381572b1911d609387f1083a544456b8ad306f60df43a8831306161b3c14d8c2723d611d46868ce919aa183c80e89730c41049e20e83a915ae2b4c093837b061622ca093c015083a2b5c56983ed11a6309c3c0830b2dba589c20e830b06fe0a6c36786c715a62b5c3c095110d1619549618fe10e8619dc3a7843d006a049c08b48d397c21c2404289932f161bac345889d07420ea45d7841d17c20a2426a82dd04961d0c3a0901b0caa343411086e7072e0ab2459d51106f60df43a4875106261b1c367829b2ac2558c21e8034912f005420e8be10e120ea45d782892a221354125931505c609f444e8993010a10a220ec39d00290e9618882990701021600a83ed16a2315c96a8cd4802b021400a83ab1a19005600a980b1a1d00560428be1083a0e946868c57002a0ea45d786e715ae2b4cb888cf70f960fcc65382e9051213549c88d0727564a9220ecc2718ae00541f983a9175e329c5f082e909aa0d4c90f88410f3e341c9708a84810b2f840428ca7002a315c20e83f306f60c2cb008c26883b315ca88808507522ebc65382e9083a309c1a9921d3012533496b91d9044e340220ecca728b25b32042c3a9175e4fa46534015994e315c0428353184e234c20e88b3010a329c62b8353184e1e041998fe104424f6c1d48baf17c20ba4144951116a2135400a828104864b5c68686e7055a223c44b9584802b0054a058d7c91a70ea49828bae810b1f541d48baf194e2d44042841d17c20ba4459837f0d8e1b3c36988d3184e269c982c39527c9269e3ea83a9175e329c5a88085083a2f8417488b306fe1b1c36786d311a6309c3c0921d234a54a4914964d28bd234e1c8917f243a469491481a720f122ce1d48baf194e10745f082e9010a315c5a883130616309c1c8835322fe48748d29667034a051c898441d97c20e8c61383ab1a1a0ea45d786e70f8e329c62b8353060a10745a882e90e1e22cc67b83a9175e0ba45a884d519aa58840628f0121723652459c3a9175e0a2426a8fe319aa33a49fc81350f2e22cc44d441d994e5b341d5841c810b329c04296cd0756021420ed6492e626022042cca707522ebc4d38d0d072a1c3c5f082e911a6107461383a3260a1b1cbea8727002a02140808129041910765f08ca7134e34340f88c5716a20d4c20e48d38ea20c2c4208c2706ea556a20ec3a9175e0e5426a828905d21074469889d2b0b4fe466a555b994e315c1a983a9175e269c686839517c20ba4bea921c934f315c65383a9175e0eaca2c92d72a22309c680824707220d4c11391d8810b315c65389a7010a051caad49a7994e083490e816906a635f44d38c26aab735f490e89a706a6309aa2fc419289b41e40d69130a7d30e441ca8c2727cb516468653ab896633529cecd0704c64f92979c28905d24a928f5cd012aca13541d48baf184e091c1cb822723c5407618b84d507522ebc680824723d5135626a8be09c3b1c0c99644d589aa329c1e68c5692ef4e44683481d97c20f9462b44d589aa515c68744d5a7d2315a1d4c4d51a02207468683a925ad249e3878976903b585c6138c57060a38745a8876b09aa340437b829515ae) (q (ReplayFast.packedGroup 6 0x8d41d483070eda54dc11388cb11920b3445586470652111c08c87791dc10ea60428cf7024634342fc8c27077a3faa11ac38307163faa091c08519ee17d4091421f8f1a1fda091c7e316a220740428cf7046a21b400a8c8915ae2b4c37d84b9197e33541d48c270f021cdc5f084bd097e199c1dc86e50f9a0a3406280d90a165074125821f0a7e585401a86010bba07c409181170262073a285cdb10fc2366a1d4c08519ee1bec66a86cd09561b143f18b51103a08d447f801519120ea45d7828b2a6e232cb21889d0c022f84062870b27f2142c172976c8753021467b86fb0d9a1f8c5a8881d07523f8c6748645194e315c00a8c89060e207409a879706a60d3445892b1118d19161d4864517c11bee04289b719ed0ea668783a90df6329a44bd77103311cde5d786e7002a32241c7828b0fc62d440428cf70e6e14c444b4737810a33dc00a8c8915ae2b4c29b8f3d274e179466a86010c3232fc25e84bf1a1e199c1f1979b0e6e18bc6834897810a33dc00a8c8905162d4456b8ad3274e17842f28cbf097a12fc66a86290cce4b9c62b8d07270a18bc38197688fc7021467b8ad715a61f8c3b088971a1a1dac3b48c271a0217d4a9385312ece04bc11f917d0bca159422e930f29aa066244bc7e30ec2021467b85f92dc91f8e0428cf7112e309c3f197011a191f8e5428d0f010a33dc3f1861b19d2335400a8c890752329c5f0820507c25d8c62b898f06124ac446997848fc72f8462b8a851a1e005464483dd010a33dc9578cbf15a62b5c44b8c27268e1e043e9828d12ee341ca0c8ce919aa12b4bb18993131e5dec9588d0126420e0c96b8d0d07520eec3f18ca692ef343c3848791002a3224184808519ee4abc65f8253153a33a44bb8cd4953b094c00a8c89051a1e441ee808519ee5e0c7a48d0d09563354372889e950b021467b8015191218749b38c5719aa2f8468383090e161e5412989772dbe33a24bbc08519ee005464487cd08ce579429294e0912f021467b80151912225c653838512ee343c30e980126ce315c5f08d0706a6269e3ca972692ef021467b801519121fc41e583a91a1a17e4bc194f119d22ebc4358cd4912f021467b801519125c1c686976719d217d4b2198010c3a335468786fb175e21aea9b87d9a5665d8a042c0852ed634322e9c60b0ba51dfe14693f919964a8a2eac5272d1511d605a84f8810b021465383a90baa2d4462b86d519d21e5c2938977197e1bbc3bf87d9002a32241c48be1051a3354c0184750c5a341cbca8d008eff17545a88085194e0ea436a8ad119d1175600a8c89010a329c1d48235104655042ea81770712174496d45d5802a32240bb87cd046a208c3ee8cd50966182c2eb873910d62f821d4c7d72d99021600a8c8907521754613808516a22f841ef88970c8a343a042c3a90baa309c1d98205010a343c44b83c32ded02161f8808487532ebc00a8c8905160e3c4d38c5706120ea41b588cf131225dc65f86e7150a1f94a028769184e34041d785fb0efd2a164d380151912315c18483a905160e3c1b588c911961c3c37387cd046a208c3ec8a9d0ffa5f5c66a860117c22d44259969d02ee1ce42eb49a7802a322468797ff1a1e1b9c00a8c89134e0eec62b49a7802a322414588cf132e335425987070e671cccbb249518e721cb439a873b15dd175600a8c8912a2269c65f84b10dca17ac4bb8d0f0baa05dc5a8820511a5175611a8823002a32242ea87392be22f824a8c01519122f844a88cbf096225dc5428d0f1a025dec4c28674934f00546448389071e0e346538baf12a2309a4bbc015191225dc1c4838f194e269c5d749778bd612c411a8823002a322456a8b5102ee25da56ac5eb0dca00546448d7d0fca2b544be8ad119d2533c5f08cd51a0e18bcb7d4d7d8dca0054644872d0ed61da46138d01150a2ebc145801519121f345f08c571de2232cb4e8cd495ab1b9400a8c89194e0e242f587e512fa4b2c5f08ef118ad2b4611a88232f423352542cad715a608fa4d3c9a716a217ac11a882319aa5e84b608ce8934f12c411a8823002a32240bb97971a1a17ac4bbc5d30c1633524a8cad715a65d2a4a3c6370c6a1aa237dc89719ee1dac00a8c89071a0c1c56b8ad3076624a465f86e5128e1bec9c14947912e33dc00a8c890bd2315c298879117c250ec38488cf132e1fdc30085e0912f315c5f08015191250ec4678997128d191600a8c890ed650ec465938718ae225c16683b30de20be4387963f0e46129c33d825b1a0e5cec68086450442258405e957e912f1b743728cbf05f24d7436788970e46505468349478f225d9466a48d3802a32241c78baf0712329c1c1975e918f50ec5f048978dbe1b9c68087e3aef22eba3d1c9850be70b34a1f43bb871e53e211ac7a31a1a08d465385f3119a005464483bb184e58145f047a3846a329c00a8c89119a0e243d1938118ad1e8e00a8c890df70a345f046758dc21da432ac5eb0fc908d64a388cd002a32243e68ad715a62f841468c57061225441ec86fb175e1bc417c86751a1e1c3c391867b04b6341c3cf973b2fae34045a8817719ee335411a870b0caa32fa33ac01519122f8462b83d9119a0c2437d8baf1de20e0c4ca87090f221fdc30087a319ee19d4674976319a919d617c86f10a6e179c36c86cd0ce91e8e00a8c8918ae0f6446683090df6) (ReplayFast.packedGroup 6 0xf0c369875b06f225fc68d8ede978f142c17c841d0666142c62d8c2f0c6e18ec1318caf2b1e1b4c3608bc6985f142c36486c10cf60be43914be999220f645f44c0987b60f945e64bc787660b0a5bbcbef1781142e2858c5b083a0f0c369875b178d0cce62d841d07861b4c3ad833316ee2f1e1ec83cd070231aa5bbc3330a1710741e18bc6866718dc31d82630da610741e1937718b62ddc19f83411c1a0ccc6048be51da6316c20e83c307b20f9416a8b3b0a163632604c2f92b092dde369841d07864ddc31b863b04c6316c76c962717c90cce3ad8745075e0cca1d8d4db083a316c5bb83b1078a32aa5bbd5d9083a0f0c7968c2f0e8a1b043f4839f19550ec63a286c10fd2576462d841d0c6a18dc31d8c9117162ddc19f840318d60ec41238c09044e098c7524b77abb2316c20e86c116ee50d463583cd17992dde5c58635192218ec1238b77181130be62d841d079a30ba657cf4d067e3bfa64ac6c90d821c9c080951e883b107462d4c419c0606e46c24c35861230c61459382937f4b2c4df4c2f96ca18d45f4863b048e2ef45e04bef97d2089c5b24bb981be031c5c9d3cb144321bc0fa497f9ade3254bc88c34883b2f9431b863b04c610744bf83f71dc6094cafc497f8da61d6c510837f22f62e4c4bf82530c6e18d468b875b0da60dfc1d18bff18622ee45dec35316ef089c756497f97261d6c369837f14420b9431b863b04c61d343a28ed906a60e8c5ff8b77186225fc144870505ba226c99889ad04b52e4e20e86d30eb628841bf917b0c6e18ec1318635195e310475283a317fe2e4a510c41d144218dcb0586d30eb60e041fd8bbd1e060d0c70981d52aed2ef63ad86d3070218dc12982d105d22ee4b0b8c3106a6365c0ec9576944318dc31d82631da6288431b863b04c6105c76c4a219956107620e839d2a5110766468a21061218dc20e83832f0a232c9c3825b1a1510761b38bef0e8a1b043f48a21051a0d9c31b863b04c61d6c31a82e505f256141998c2f0e0a094c20e8bbd1d4930be31a86371a2e2ee4add8c3097df10c42148bb5840a0ff2510c6370c76098c3a686c90d821d1433d87bb0e460be45da8a211db23b8c3d6841f0fd23b7c1c78d1c94431d343a2867b0f761b04364872305f22ed4ac287210eb618d431b8a2104a62fbc68b8af92b265dcc2528c2f272e04b419b562787b2346e64382531799318e3ca870507b258c25f7cd1b18c6094c5f75615ac2a3e5257dcafb1d19588624484871f5d562631a86392b1158567d4865d1ddd2bee738865d1d41298624784951f1128865308afb04a628823f3c7e9031a1f9a987d30f1d41582e6208bd099635e1c6044c4199623102b00cc6b07b231025e3c6d30eb62f1c5e883c507022f32afcc6371a15536e3a294daabe3225415755bba87e5c0ca9b55ab89522eee1428946976b18d431b8bbb1769567636086c90e41561631a863b2039560e7608d43099a3ae2aafcd5f099e3e125decd6f177a30d26b7cd6f072e0e3c604555b9aae3d642668f62aaab36dc68855419a7a39d41528e6aaa531d6c369837ea9e337fc6c081ad1c854eae9d58e7ea9c312a44a354cf84fa0972a2fc75b0e8a0f040c28336a8b3021c045820ca83b02240438946a83305a47f554159d623c1c1528d56a8173c7476482a51ad54fa613882751d514f9631b863b05fa097a9edc1930ab94ede36486c10e4d174e25985d2a757106479553a38e9a1d143de539d875a10c29cdc27501d60bc29a3c4e708c14cde31a863b008a0a049d18242a65b18dc31c858f08f54c7636486c10e4528a61cb8a2897772eec33e8bb895374edc54d530fab3a39aa982c1831b0d346636096bc977b34641138bbca5cf1e4c330484f8eb61d1442752df807a09c419e44758da21b0423a52db83c257e296cc307071a0c8a961c6c10e8a06240c587eea583020c03d874d0eb21d6c3a98745030e363a953c18b09e1487e13f825ca3d71d343ac875b0ea61d140ea8d8ea3b318dc31c97f4a39f560c75051c7824a063c6c3440f881e39fc73c84091ce945ee31a863b056a407614082429fd707541064fbd860e1db41458227146e18ac1914f3d9d9219047c54ee18eb21d1470ec4a10ac136c600595709afb1d34687c7450f7e3436ac880149a0f56ac77f4d01860a0d2a67bd6cd195533a6a4780149867129c4a34c2f986630bc33e8c3099ab1b1c36787229997056c0fa4cbf894a4e6a653c80b10122bf2644c5b90f711a9635286a70121315e29b955494cb149c5324c278e221e7cb4c4bfd8d225a7a5f0c0452c952ebe24d956d0b1e00c423b4011823e00441164b518ea2471a56ad2d901912b464068014953b593c3a8875d17f912d625a85d6950b0d0c12c4a69821a502a335c0590cd525063858309078a1e5c1298235128225249588825116e3bc499b932e92ef4df4b1582e291ff29a411a48d382e2157a413d605104e580a463d67f25b920762fd81a08fc718ec1318ef88e6f1c1420e46fb923e1ce48e546b584a60a3441046b3834e42321b9c6050a4e1acca1e83730c8b263c35a87f68c271bb498e45f9893211ea2eec3070ed64e0a285c1d3085d0ef63c786130fed0ea609a9232846b1e4c70e41238f021f4c36884bf2d4502163e996a50bcd00560428cf7002a32243f18b51103a048c68685f929e24c6c5d78d010dc6)))) (q (q (ReplayFast.packedGroup 6 0x32c4774836525c60c6c75c4c91815e379c021863701da03ac06f8f851e22369ca5a805303ca3e0c9698f752b323e4c1b48ee90cba321a62fce8b1abe0394afb8f3506863244774433b82aa02bc6f3819303223d6419d8d5e96eb05bcb204b73821a4cfa52bc10d25b5230636095728f7f1b443df8f8f1f1639642e487590bbe02bc6f386350c7604bc46082471d7233cc6108227175123060578de7025e39644608d5f1f1e0a7ca7d81851d1606acad781611e6923067c787bf1f1639642e486d10eb2177c0578de70d821d140c78f590fde1f8467c485582aa07da3dfcf8f015e379c3df8f890326061c0c88e591eb23a2c6af81ab02c60cea2fcc6370c7217e23dfc0af0aa2379a19dd5af057b0a7c09dc2a9054e3ae4ac28f10815f02bc79a811904ea09c47888ee31d7102be0578f851e6a057419d8e25020e1efc6af82bd023e214c09d887f11810af679a86350c760c5c18f831d1d723d6415e82468f7f0cec7128107009a02bc7c28f3502ba046401d86350c7603a409d811f062e0c7c75c8ee32b1e091c78895b3053e105c8dd413b820e01347c28f3502ba00ec31b8639109a214c42c9371090256cc2428f8308f615a409d8343243e3ba219dc0af1f0a2dcc3df885310aa3cd40ae803b0c6a18ec62f8f1116ea3ae472c8109023e0c5c18e833b2b1e091c7ac8ee91f260a7c15e8a571abe4f049824b758f7e214c5ba8f3498bf3cd408c8ee31d722dd6ae58e5896e7036c07180e901da369c6af8e8b09f7027427d47bf815e3e1443f87bf118303bc62f8f11299e3ba23dfc0af1f0a215479a815d00761d343a2937100a23e0c460849b093a3e247c987bf14c31ec400a48c1807602bc7c288551e6a05749b880511f0618dc31c847890ab120424884851dfe3e22057cf3502ba046401d875b0c6e1d146588e59021202bc18b8337023e3b8c426885310aa3c449e588a511822dcc6d3804b01c24dc4240841706ca1e949718ee92bbe0b447128caf14c23e4a5b9c1190eb61d1405783371dc63c4479a841701ee39640848f3502ba02bc18b811f10aa230408c875b0e8a0cdc19a8cb10c6e543c9718ee92b6e0d0c7ba8e2516e63a2c210941896e739640848f35015e0c5c08c875b0e8a0cdc0ae811f1d3a21c47718edb1e2102be72c81091e6a0574953811f1d3a21c40578e8b16e63c4420a80eb03ea06ac0d281a71f1e3894a4d8da696e702bc7458f35083239640848f3502ba4a9c08f8855118232c479640af9e6a057431b863b16e602bcaba8ee896e74c4c75c8e5902123cd40ae92a7023e214c41d8f1116e6357c152930496e73c449898eb91cb2042479a815d254e047c42a88c110a621fc65893e516e60a8c68d4b738c6a18dc5b98b7528de4ddc774921f1f254f9698986d30d82062416153779e6a057433e94b2a62739640848f3502ba4a9c08f88551182214c41d8cb1023218d431d8ee32b1e091c7888f93053e4c146af82bd1eb210243d68364a60b025c07380aaa54f396479a8cb102ba046401d86350c6e18ec31c831f063a3ae47ac8ee3048a563c12382bd1e22023c7c9829f1abe039cadf883929a611e47c14cb184f209d465849d180760a9405594b713a20034a5c88289fd718d431d8687075a563a47bc6e111ed366607594769a2f09dca694ca7812a02aa54acca7152932c6788871f1f25317e7c286350c7603bc07180e901da3c446d38d5f1d160624a368d171eb23ae414f95a495271ffc1994a81834a396252bc04f04da20a2522c1d7029902be07f80af06860cfc7128f75140f05a452240af99621d343a280af0f76281a522c4231fd5281e7c986350c6e31841b0c97f18bd08a61b097e1045102be142874d0e8a02bc046807f00ee2a044a340af815e1f9c38f805300b23e146d38a071f0502be52b8a451d720844ada80ff04d6020c253849d09523e147c18f89254e357c05780e3298a369a057c04f105602bc6cc888b15254a9e0279501254e220c0578d991527119c12c47e7850a03fc36087450fce251a52bc28501fe1d3436087450902251c3de871f02e23e142428f8300b21f9e3f3951e948b03fc135804f0c6a18ec022917b2b0a0a04a3695bd1dc63d646af831702da00e41b088bf1526103452b92a72626120404882f914894a9e07480dd1f0a369c02992d294af00e4135804f0e9a1d147c987bb0cba295c7c18091090212649b880e91f092a4e07f874d0c6e1d1420692a70f761a9417c8a92a54f18dc6304d1d821a015468e8c2e9e5b32c41b24a61890229842448effa65a3e0a771c75b0e8a45ec19a95bc996332c43d28bbb09521ebc7c44a578c6e01ec02c8a5717763e0c32e8f929adf04346354d1d83a64e3268dc1891eb1345e36886c1254e51ca658c7ad1f2532be5dd82ef1e21324631b863b04c531ae02a8d8698831fd41994c3381be03ac6c94c2f80864c125f7ca8d287e276a5f4c6c90d824f9490f8722978f010c8e34b7784fe30ca4bfc67d0029142e0d68d80883b31041d8c1a5034e35ea199c63b066618d45e3824718b6107431b82630a163a941d8836707b22fbc658450b8c760ccc31a8bc7048e316c20e833f1d5a2ddc31b8c5b083a0f0c369875b0702589a1d8c3b10c6e18ec13183330c6a2f1c123850b18b61074752839d19622fa41138b8a876318dc31d8263178e0ccc1d88c5b083a) (q (ReplayFast.packedGroup 6 0x564706485d9b7e055c6ec40cf9b4e35cc0678d4d01c2369c0238d39138234d40dc9613108a214442e8e1a938309dc07084890096030402a8d87020a04346988c6902ba3542424c88b1091033e6d38d730182011c69c809909d6033c03280c9108a214442e8e1b1a6a01546c3810d1aa2057469840cf9b4e56246b58101008e033ca678d490cba0b6c6ad84232832108c69c84eb013203043a687590eb61d4c31b87451a6a281c6b681dd13824e340b68d8e940f17242bd9482819f369c06080471a7213ac04c80cf108a214442e8e1b1a6a01546c38105021a047469844eb820206fc0dc8d5b140e34d219cc33901ba03842758da70e3e353219cc6350c72128c23084c3067220e442288f309d6369c38f8d4d1882032c04c8d3898830b4490f8d48867318d431c84a308c2130c66781a329020ce40d1885d10a21d343648da71a72386c69a81d503ae20146ad8c411ad9386e09f810b1a62569c70e4ccf999e025404c84eb1b4e34e2667c0c11c36333c31a863909461184261874d0c6e032c4248843114e4f0405684eb0202369c6a68e47041a022c51186a89c8f0ffc1778be904d2352270ec5551ad113ae31a86390946118419ccd6509d61b44369875b0c6a18ec3a29365258606240c186870671386e31a86390946118436886d30eb618ec3a2871f183624ac9b292c30312060ca36833986fe0ce47b18ded18063b02667c6350c72128c230921f199e3bbc16882db1e2e3de414284231836377636886c109ee03e49b28300999f487c6d3871f199e00e46a482d11a99333e6678101243e21440258ed31db209d463c8ef50aaa05c46e8820d05ae213cac78ea4999f040402582d10e3e3c0c42886390c6a128c23086d30c7609ac63c8f1b0aaa05c46ea820d05ae4d743438ea898f3121c89e4b838c6a18e4747849f1b4e118469e84c30072025406e80ad107220d49e580cb1706487c73882d10e3e39d25c1c04b1d4212245c18e950aaa371c73c815d04f220b25c1c04b227e39e20bac0af02ea2e0c74b854d057a306e31a8639094617ec2304b8382ea2e0c0574ba3871e1f925c1c6d101821444071804b008e1b4c3ad86350c7618e43a28c1b125615340c68187014e0dfc63884610bfa01ec04784a3006a04145b6833529f52db63ad86350c76090ca128b8317463ac4adc8b6c9747300c7b48f7304e658425c1cd311bba37341548b6d17460e345c14c71818217ec4954c1b8da21b4c3ad874503164b0c0c4818306fe3db46f98c1526ca0cd431a863b048e300c76441758da2030428880af0da61d6c31a863b0bd205d4721892b258606240c1837f1caa370c60a9365284a091c7238c0386422db66018c1b071e2db260ac7590c6a18e43a28e1d08c124ae36886350d8218e427b846100f63b84482c125185d240e2c5862282eb0264060848501c605d4481851b2b91240e2f487590c7218d4261874508c212842b0807b008e240c8e38125185e39fa481c5e90eb21b442f286d30eb61b043a2838306fe1fbc4818c7902ee333a481c5eb18e204bc1c68c1482eb17a43ac86d10bca121407186d30eb6145448093cb0cae134c0ba838306fe5c8c639417581c6026428a89012796240c9e080ad2c2624ac48288510a223a140ba8ee91cfe355c70d8f5101f25062774c5e90eb21d147748d3d030a1582774c1891d2a45040c78dc682eb17a436886350d8218e40ba4e858bd2144436886350d8218e474281758aaa128423085ed02ea05dc77f8ee909ed3bfe369875b06fe31ca774c1891b8e04740ae8e789d0b144436486c11dd23bfc742841f0e4d3bfe36486c1084a1c9a774c74d0e8a3da43de8f2b1d731ebc00a4e8b8c6e3d7a72cc74d0d9238963ff86209bcf1b243608bbb0e4d369e31a8639093e4d1a6afc3330e9a1d6431b8f5f0b462972648cfa70a023e6a2b9cfab192215bc2b98e2899233e5c2bd8e32857b3a8474a874d0e8a0af2540c5030a0e3e523dfc49b2659102e2ba8ce2857b1ee409dc7ab002902be0578de70f7e102c2b4813b1f122a042cb8f83090e32440c98187032239647ac8e8b1abe058c15e95c1107232c69e885ac992304ec6484a81827632c2423c74d0eb20cee02a80590b3d04ee09d80571dd201e403d840b0f7e562c7c18637159e16e432e89471f2504ee20587bf0b16389419d8f8b015e379c021812f024a16dc99f8475108e3a2c0c18185185e357ca7d8f59275204ecaaf8b94908f102c3df858b1c4a15a472c88471abe0394671484788161efc2c58e2502aa15a4540833b015e379c0218125267e3964085813910be211c23a85b72b163e0c04e8da70cae55fc7c2440b815e379c20581491c4a0cec74887bf0816188a68dccf5197a17ac6844cb19c4a0cec648c7590e8a157219dc0af1bce061c72c8e8b15020cea205c0af1bce102c62fc167021a052a205c0af1bce18dc31d86391c4a3964205808d011605bc23d8f351f123e0c12f85751dd20d0c625440b8f7e02bc6f380430da61d6c2058183030a076c0ee8f5906fe3dd41b4812514de361a205c1a30f7e02bc6f380430eb21b4c3ad863b0c721d1474581550676317c0c78f5906fe32442058f8503ee04942ae886f2b164f2c7c186571b4e32be0299410881757dc0aa80af1bce18dca5a8f8303ee338c439857526de3e245ba87a51e6a055431b83430816) (ReplayFast.packedGroup 6 0x3a1c31b8f5f0e9a1b2436080532a3e240c0ba87fd1201240e080884f840a035a114c5b1093e3a1c31a863908c2369c08080470da618ec2aa817110ba1c7c481820d26ba2fa442786870452024413280d7138335dc6968d971b26362c0ae82d7063e039ca2989d0845301e402a8053128e35ec6bb8d2d1b2e36346c98d8b0f4a054c1a1831f04e208441528228920716c4023849f1d0e1554080885d02e2068c4e086a500aa014c02b8d7b1aee365c4818d8c938316c424f8e87138121760b881010e9a1b2436087450e46217410687bb13832704ab5485d82e24e5c212885c93831b54199820519d120d63a6875900a64e5c10681db03a6168a2d8c5b10fc75674177c4a11bce1b042a68555182a1b4427b80f902e2011c3a686c905de1a943fe92af00aa014c6af8db48b631d343a285b12b3a1ef46f345b18946567212fc1db01ad05160c184f6819f36ec554813b1b5d032e05780cb028a033a0bac74d0d921d6410681d703ba4e9c12f4145815e03040a289c102e9097e2cf8e2482eb18dc7af8a81192203043ac86350c721d142d885610bf606342fa818b08c24b04044808d011e075c106862707fe097c0ba80dd01c6359212fc74d0d92108c3ff41758c7618d436086d3058e090c31b8f5f04be05d42808e5d1dde3c5c7b18d65013209a415382d1114105d60258d631f2e37ac7758ebf02ea3d7401c849102be0c841548e0e8b6318dc7af8a8105de324228bcfa90a023e82177c7590d8218d431c84a108c21b442a684f70eb617942d8811701f205c4023874d0d9218ecba9803500f20bbc28b820d2fa6210228bc17103ba187cb2f42ef8c6a18dc31086270b7208143548ddd0e51051605795890a2e3a443ac95890e8a15840a2849f02e218dc7af874d05de18046af85a329de1712177c7592b121d142b08145093e18d431c84611b4e18dc7af804705de1f8c41a819e92570f74199483580f218d431d8835048a0ee412148358eb21d142b0810102e208340d18057106a077471c8df71e8e3be4481c3430a9d20d63ad8745066e1d3403c86c90da60e0441a95d914561c7c3dd87ff120333a419948358e8a5b94a2f47e380f21d643a285610d921b4c360883510ba1094bcc89471fd616e41628e590cfe3c8476587e3054a273242ec0790eb618d431d8745066a091441dd5b9146120d636486d30eb618d4360863b0e8a10842119799058e0cd434395b913fe081406289aa85df1d643a280c1008e1d343ad87531b1d051624f81011b4e562402392b504ca01540b886350c72118426186371ebe0304023874d0d921b443ac85e51b0e16c433f80dd11e620f441a88a72796219441d8145041a067c1ff939708422014b678f210fc60bba41dc0dd012a16c406080551b0e04140b885c529de0ccc0a681a323d65ee452e8e631efa0f840be47e38c6e3c8416887e28cff358c2838d6c8b63075c4814517815e369c06080471ade02bc2aa86371ebe145c2b987590e9a167c0608abb1209145e2aa86371ebe1d643a6859f2b121b2436885e50c42188c19cc1dd0ffd033e31b8f5f1d1a140474786350c72127c23084c31b4e34f447988392b1206649e88da71a7a037401c849f008e18d431d8555025e3a5424380cf1c0615d4a4c815904ca16c412287a51cd6251c1398ea0819f04940608c6a819702bc06780cb1d163a32065c0af0c6a18e419c849f1b4e11842618e8b1ac6037404a88f3106a4f2c065883910a252040d181010182145c714805502d224146f58a93041a3ddc2108f371eba057418e81208a2f546c72d4339815e18dc7af80af0672030436886350c72128c23086d30eb618ec3a28c1b13824d944958deb0d0e06249618ebf25ca3d741bf8c02867303044e081750da21d64369875b0c6a18dc7458fa11bd60ce40c58c15098602f40c492c30bca396c7ae837f0cfe145c66e8c87071e2e7a33fccdb173a0e3c63a45178076124c071804b0cfe145c6a9890102a6057c9e58e291f2e14640d181c112063e6a19cc0c11d1637ac0ba80e30096011c31a86391ac602546388461182a01ec04784a11f2e057c0c68d871cb654a408285fd29522db4429829f107602aa0bac6371ebe3e52067c0c1015e05d45c18339019e21744e0c183030e24aa42ec339019e118c6f6875b0c6e18ec3a2885d2aea585479d8ee31d820cdc18f8c1890bb1b243608724819f1b243ac86350c721d1424f95890202118426180cf11e6520441c8835034621449e5948710ba27042b08171041a2a4c61784232f3130be7858de11e5e3b8c16b8eb495271d343648a929383033c31a8639093e118426188f3106a4f2ca4394810e9a1b244e08a9387860fac54949c190ba033c31a8639093e11842619481034604044e0816d1e063cbc211820c93831554b1080cf0c6a18e424f8461098623cc9e0883901ba00e402580470c76270495a825d025e09144ec882918f2055c71949c18096030403c8265105231e40ab8e33021a30ba42ec0cf0c6a18e424f8461098623cc41a93cb290e20e4428948103464f0406e80390096030431b863b05aa0b4442e8d0704be09ec1328f4d1d9e31e416b8faf0aaa37ea42ecda70202562424482771052054442e811902ba08340cf84211e5d21766d380470c6e18ec42e80551b0e04341318dd090bb369c023885d0aaa04946c380571dea))) (q (ReplayFast.packedGroup 6 0x2762285c0af028a15343608555182a1b4411484f70e3e3ed41d88f99019635ac0728df302b600ec41c94d304f23d0a1d8ce8b015d097e072962528a659c212ed3cb04b908a60578da7028a15342aa8c150986032c02387590eb608a407682bd1f4a37b472e8053013a589499f8857022e23440b585ed0b923e9c2c581e1029908a60578da7028a15342aa8c150986032c12f8ded1b8608a46bb81a70762212c9e5890910de07dc03685151d1614046f543b1819602bc0a285550c6e09747af8dea845318ec31a946d015e05142aa825f1b9a369c6f682290942032c02387590eb6014c04e94cf267e37446ec8117009e099c0b0932d1bd61214a83425f81f602bc065804704be014c04e933f020a540ca9d425f8c7618d4a3680af1b4e032c12f83b10a1620f46ff863b0c6a51b405781450aaa03ec02384a11ca2369c72e875b0e8a0cdc31b816b265a0244142827d1c96396c73385012ba120f608481a72a75142e065815b015e05142508d971b0236ac6c58d7b04e24cb46d48051090a10ca1d8c0cb02620ec212fc0cb02b6015402c883d04be0ec6083953b0762142a12fc0af028a15342aa8c150986032c7148d7b1bfe121412f483d81960af46d58e2d035a57820a2c0af028a306c6be48358c6a18ec793946d13b1195e43781f68b6336c40564433821231a212fc1a704bd102e02a8b7285df1db4b84425d834e195a0a2c0cb015e011c3ac86350c721d1412e84a308c215849f0812b0986563c1778da7017616c40a2894725d20154029804900ae1e9442882bd08163e8c7638f971b5e3bd4242803d0a0251c2205c97b1cba3e542058e2c85df09743ac8639015e18d49f0958f0e8a1584092812b0946118406586d10d8213dc177871f120210cc78d8ea902c6487c41a82671da520d6251871f1e36011c31b921f108e3b4caca8e13009e41bc41a8f148ae721c441e443390ba032c12e80af09461b0431a863908c21b4427b871f12021d643a28561024a130c023863b0866015401a8093015a4f0443885730e3e07c441ed57703fd10ce057825d094618d431c84610eb24f84ac786c10da213dc482885d01961c7c48082ef098618dcaca885120de240c76382a5016220f44538432924310549cd49058e3e4fa41378eac9207565c48182a51c1220d475f4903ab2e24842438e292b3e396a42ec25d015e128c36086350c72118436884f70eb24f8442e8d68906b121c41a485d8e3e3534ac78d4304de0bbc0658163015e1c7c6a689010c6e3d7c6b18051090e3544427c4150679097605780470eb21d14ace8da70ac204ac092825d108f01540a3814b1b0e0784912425d815e567424f87590e8a15849f086350c7211846d380470da618ec42380c104ba091c45e91c728f5097606580df0c6e02bc24f959520de217442895971b4e0bbc12e8d731ad234d46b18d430aea09cc417425d815e369c17780cb01be18d431c849f08c2130c479883904ba20b2423d59d0eb21d142b0812502564f8406580af1b4e127c31b959520de217448180470c6a213c42388bd1b0d213e06580e5007218dc057849f2b2a41bcacb86350c7211842618da7008e18ec02980f7006a02440498265109d240e6b48d351ac615d469c80cf834a033a480c0eb01ca3532427c851109d2176b108f97092a3e82428c16302aa38ca427d371105221d49e081f7015a34d40d28d38908f0bbcacb8dbb1b5e362c6968d7b1b5212540b1827301ca20d62ba882e8fc701440278eea8b63023c03c81448ae7058c0b08f4085df00f401c8d4284bb099412e89d8857b03b4aea425f8a023882114c03b007a37320a2c0470eb218d436086390e8a11842b09753024a4cfa067c10b150d032e06580af019e36140a28da72b1208a42aa81988453051415e8da71a7a00e431a8639093e118426195891d2e1d6431b87450e3e39d4073822904be3a542b08e432b7e20e441f88d12c3639fc7af8e8d00a20bbc735826f18f239e2177c32f2b1d097e6d3849f0e3e08a469e8e7501ce18d431c8461098615546e38e7902ba02c441c885102420c5cac79578845318d431d829f0d0e55020a2c0530da218d436086392b3a128c6f3814508c23a1c2e1854d09ee03c4a8f41758f5a00520a2c4a32746379a067c0af008e033c2aa84a11d0e051442e87e2828b0bbc2aa84a10e3e369c080874d0eb21b4c3ad86350d8218dc3a281452ad61aa4a558265066e0b144e08f5f02ea097c2d1417583a6035a0a2c4a102023a1c0b882290d82547c02a805300ae35ec6cb8d8d0686292a067c0af0452033c0a286390c6a128c23087590e8a56242b08eed02da04043a686c90c6e1ef43548b7700f23d7c482884f041a05d40e987fd244a15cc6af8e39188e3d1c1a18ef8828b128c0a240cf819e56720a2c6d10eb218d436086390e8a1184a6c85fb0289033e0578229093e1d643a295890ac205b431a863908c2040455480470d921b0431b87231ebe033c0298835272e56440ba8d1d0ae63322114c0470d921d6431a86c10c6e18e43a28f5f0b62127cac4810108c208a42b0816d108e2aa4067805301221c8c41a9337272e0bd468e959102ea15cc5d38cef189e4f8464f8bbd183d211e2d887592b121d1411485610c6e3d7c4808da90c6e24144238acf08ce2aea480c49f020218d431c84610eb256243a2856102da) (q (ReplayFast.packedGroup 6 0x58540a2c05b01d2039c78b94cf1dde38b405784470da21b0427a86350c6e3cec1a18c5d188a1904ac195bd025e3b8a042c0db015e111c36884a5010a58dc2fd95e8810b016c07380171cea0ec438f94cf1ce22bec7508e030e9a18dc3a28e790f760d0c3d68c6080b7016c6b180171a7a02140a2958b03b634b40718d650bf21264aca414580b6358c3a687590c6e18e40a286370c7211fa0a2c59d0197126c23c408580b6358c02c8d35002e34f403280af088e1d6431b86390e8a021402181871ad634e42ae81252b16126c99f8d6d08f6024c2e481bd2edd021602d8d630c6e18e423f8d311a6a15a40838065027e213442c81391a72036c0dc80d71a59016e69a874d0eb2118c02d8d31020e032c30085a3010a15ec69c81bd168d02162bd8601015e10d423180171a7a1d3436487590eb61d140d182290cfe34b40ec8805010a297419940cb9ada005c69e80cb1a5a076c06d80d68197016c69880af086a34d403480e301c235946a6871f1ae6032c0a281f30c82350c8bd819e83e702bc22788e310ae04fa0a2c0171a7a038c6b280e11a9a34c4032818d1a72355c275948d062e0c84ade8d428197038c6b280e11a9a1c7c6b980171a7a34c408380af086a019403484470eb21d142bc85650bd234e42758099027e542c426885310ca237c0bf844f0c7e23c202dc0af088e1b44360805b09ea35940778d4d299e352400b8d3d1a6a02bc0c38d6b099635441a18c4280b7005c69e8187015e111c36887590d821d1427c96370ab9005e03480db015e03940a280cb2b621c7ca678d731a920ec46b184350cba005c69a8d390216069402d81f308da218cacd41f38762358c05784470da215d46b484a50aa257a202dc0cb01ca005c69a95b1028a533c6a4871f1ae60ec46b1865d0eb618dc3a28d311dc6354419b8d43063e0d0c5fc4017819603940a280df1a5a533c6a495b10e3e35cc1d88d630cba014c057874d0eb21b4c3ad86350c6e34e400b804302ce016c6ab837f190e0da46ad81df2a92526c2cc8d6d197e06ac1408b570c82350a02dc0cb01ca051406f8d2d299e3524ad8871f1ae60ec46b1865d015e18d431b917b1a86190402d81df083e2d5c0f98cac80b734e43a686c90da61d6c31a863700b5005e07280cb1a72051406f8d2d299e3524ad8871f1ae60ec46b1865d01b602bc3a686c90da61d6c31a8637057a45ec6a18641002e095402dcd5b070206a46438b5703c220144958c5c802f032c072814501be34b4a678d491a86084405795b10e3e35cc3208d3102120ec46b1865d086a016c034803f0c6a18dc04984f71ab606a400b881716ae23bc43481e12b5211b40bf86031ad913de057871f1ae6350c3208d310eb618d43a281df293635b46a8833703560c7c59342bd83e2065a065c0cb298e0af2065c63b028a18dcaba80df019613dc6d783b11b5202bc0a2871f1b7618ec31a946d1b1619043a686370e8a363432e850b0f72344a285c71f0f5636ea27bc0df01960ec46d480af028a1c7c6dd863b0c6a51b46c586410c6e13dc6bd94cf1b1a19746cb834318b913de25280af01be032c1d88da9086a051438f8dbb0c7618d4a368d8b0c82010403480db00aa05ac0488d9704fa363432e806711c2113a033c21100d2019c445888112620964af783570d0908a60328069045111a63c8830906e50ec631b863923ed09560ef80d2845308a409c413784aa04da114c85f11d611a20a2c9011866032e06d94c4815f032c27b815b007608a405781450a9a155460a84c30a16369c4808573076216c443888730a2a353468b8d628b63032c27b815b015e142c6d38229120207fc06581f1045255da2b9c0cb015e142c6d38229120213dc0ad81f10b6215cc06580af028a15542a68229120213dc0ad8c1509863a7428a81211aa20c5c18f958f1a8516c606580af028a15542a6850b1b4e08a448084f702b6305426181f11ae6473cb298515a7823a742d8450b84524eda27bc0af0c6e3d7c05781450a9a155460a84c3019608a46ea80eb1bd6142c6f684850a3a242443b86c10da213dc28a81f91b86069ca638d768a2b02bc0a28555019608a420d8dd48a1702bc0a285551b4e032c2a681f1033108a605781450a9a155460a86d10d8208a427b871f0a1637ec1d88deb0a2a09e46ec45158196142c05781450aaa37640b082291a62039401c86c10a9a305436884f70e3e37ec26194d3107259c46e1450b815e0514360854d0aaa3054368822909ee1c7c065875b0c6e1d1428580e51ae63d7ca678d631a923b8c19b8d510cba350c18f8c248a1702bc0a285150196056c9e0887103fe07dc0d1850b0a9a155460a84c3107e23442f685c70bde1d343648809101a0ccc00a97c30ff9145605782290c6e20f428a88471ebe358a423c83d0a2a032c05781450a9a155460a84c304be02bc31b8f5f1cb520f605781450d8215342aa8c150da208a427b871f0986032c6b9825f1ccd145602880cb02b600ec05781450a9a155460a82290986122428a882918d23a740058121015a0c5cade8d4305ae354228ac22904f2354405781450d8215342aa8c150da208a427b871f0986032ca17829f2b0a533c4ec450b815e0514360854d0aaa3054368822909ee1c7c26180cb1be635ac7da83b102b603947cc80510912142c056942f00160a7ca678c692b0a) (ReplayFast.packedGroup 6 0x123c0ae8355002631a2111c36115c61e2c1ab84c7003a1c3c1118a7b1de20f64b9388cb2ee62bd447e89f70f3e558c9b3963f2fae118c3008511138a2adc385973284470d5c040801d262a0c143b686df0036088c1138e7b0cf619f4af596791de2321a111c6df0f160d5c040801d262a0c143b68043008e0bac4eb95fd0d7a3bc42ee89f1119217a4b3c8937260e157a00dc6df0e1e1db431e807d0082007400f8045008e020404186f12c7e0be428887c5058a1aa414386d90f3e4e44ab197d7078611dc7f195e90bd21f942ee8985135e299cbf28a6a8033006451784c700e61afc020804512c20d8400d8223160227dcaa6838b14f5088e1b089d9072e275caa689fa8037131c03986ef008e046c020804512c2007404093151486006c52d8a0113aa294c5238a550f8e0a2401bc7050989006e040801d262a290c023811b008201144b084c70036286c4fb8aed15ea094c3aa401b860a020400e93151486131c03986bf008e046c020804512c20d843e3801b13f6272c46f89ed2a9a094c12791cd0c82482a00dc081003a4c5426380730d7e011c08d836100fe01f402080450106006c57889b5142655341298a711fce473415287368037020400e931514860d840228227239a006c50f825315f1006e0228081003a4c54113807f00361e64beb814711250066020804512c2131c1b0807f00360074040801915fe28ec4fa8afd072e4c5452c865915d6089c449814b2d82051a00cca2f008201144b084c700fe006c00e80810ece0eac98a8659108e5f5cbf38019028e29c453d89d714820e5c113889280330074020804512c2210403f801b2fae051c0409315149a006403e80d3098e0d5c3c5803713ee272c4d1838d289a47ec83c87e705a2108c90e4037860e1f341e18043008200dc0228047071654dc4498ff5247e434c79491fb20f244c44648223054a4f4c0278095020e487421b881108462134ab891a4898f17f43bb84c6912b29345668737851a1cda42ec76d2855209e1fa89588eef1bb42fe97b08d7b0a3414589ca898f1de442e43bf95d629dcadd89f487572b8c1b0c4c706c21af44058ac7141e005437695532dfe0efc1d58a2f13ce209c536450b8dc6142a35ec6bd098f131c56d46bda3422a22275c4cf246d136e26d97f0898f229c26387d709d6196437287d700fe01f4040808300e61bc47ec89e7149a4ec44e8876914da1ddc2f48904898f229c32c86bd098e283a35ec7d700820114378807313660ecc4b044c7945e279c38487c905122b1c262c3970dca18b411384c9255a1314a0289850742131c4aa44c5898a1344af886bc89930e5c3728935127a24b44ab889513060abc2649404898f131c15749df8e1a2ff2453c8a70fae01cc3778aa09367201c4d949dd87c250ea4ecc043008a0e0c19893b893a3010c022878107324b124e0c6ef0de227724dac0470236290c57449b38fae2a52495c30510b124463778072920b0f741c78c34920750146cf92ac92031da445746538086011c32948f18496290a477c79b11c31a443dc48df948627c2453c7d709d5223e3c897de90d3181445748638bd2157a42fc28b070e0daa42ec07f0086011c041855f2a5e159232cc045008e1df4375865890b318b49ea48518a4e24449b6484b854e475a423c07f0086011c04187410e9e1e842e28562907b07040dc9118900b418c0de90228fcf010c02290b3232e0c848d247778086011c3c08f230e331d742b2467f8e821d3c2b246718eba158a31fd16b28b644422fcc341215116c60b090dc8b471b9c618459995fe297c791925b061629fa2b9c7730f71142e3168957111e28da27bd43f07163812275c015100e2b6a1b0c7772d590cce199860d0c2a2ac2199c9b30c1226d2176c8f30a024f0a051c0a30dde028c8ab86eb05da13ac8ad804f22520d8405186eb1e1a447c1998fd3099a277c55382a50c8244bc38d916089d7013c894836101461bac786911f06663f4c8ab84990e3a1c64bc0912f22c24554152864113dd0d8637880a28667012ca63903685db455415ec4972f01028e0259037014603dc07a8087009e44a48ab82610ce219bc39240a3809e44a48ab8e3b009640dc06a802d0056028c05292ff2d2e11e2114d4932b95084616882ec83b306fcaee411f8c324aba042c7952eb5016e00b80af088e1d643a2805b010a380c0c581830ac9021602d8017023e060c0428e8f01c6531c6c24085802e016c08f81830c7618d4042946d031e39fc360874503221fbc74b80af088e1c7c98783b10fc218d431b863b1a2a55d457d408580b6047c00b81831cea03846c281250109047e02d801700ca02bc22387590eb618d431d8117010a07646e38d85020e038c0708e8f1cea51b438f94cf1cd64c3c73881f3032a39fc190811f292657ba0f9c0af088e1d643a2856483b31d6402d80af088e1d140c58564828b02bc22387590e8a158a042c0410c7618e4657405b802e02bc22387590e8a016c0738085028a5f1473a4145828a02143a6871f1a1d0516042805b01d23cec7d1874d0e8a1ef475c40858e9a1d140ec849b00b603a404280e71e2e03746d594cf1dde014c00b8e8f02e238b431a8f3b06861f9c7d481450f761eb41b041d980b6037407480851b56014c00b8e8f02e2039c78b81d909521f9a0ecc05b01ce03a478b94cf1f52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x444c28440138026102a518c013197d22ce00988b28d4b004c35241238026048a517c01329d519ae009866a92e7004c4b9423f802608fa494c013125128ae00992b8943f004caac4a1b8026555a29fc0130a7d285e00992b4942b004c9c946678026199a509c013269d283e00992d2941b004caa74a0b80264dfa504c01326f5281600993449407004cae9453b802614ea500c013267127ee0098d8e85ef004c17b49f780264eea4fac013253d27c6009905a93df004c9cb49ed80264dd24f3c0132685278e009935293c3004c99f49db8026298a4ecc01325d100d600980348123004c04844eb93b213ac91d84cd247113ae26884ea93b33fc47f784cb1fd9275e2668fd093ab1d443de49d180ee08324dac2531369272e15382a31f75271638783fa912754a444949c18ed246e24dfc7d12dcd26d611a93412ec526ce00984a5271502060b0808080fb039403e421181c2084228ac0e50a2924163738904898b1f1c262401b860e006a42ac0e510a926be0288c7886e71e3c1b9477f87be1dfa4d6c75d16a107361ef81cc934f058499e49a38efa5eaa4d0c7cb2fd5267e3b5973685df1b8c17744f7851613da4b0c38b1f79255e3b592d8927b1b9c5d144d58d9a135248bc60726d924461ec89a691bf0424ae7425581ea0952453c0df27c512d629684b4913f0fcc54e489581ba5ee2449c7812455191e297864681470134051464d8f021932431c16f0f81211e3e6961e903f1f2ca0d47e78f1a227a0fdc7cb03f516861d185a08f8b1f2cbfe477b8eda39ea3bbc3eb2ea11d5636295c28e971f2cb4e46bd8ece54f22a1c7470a85197e3c8881e8cb3004c25482852775194eae293cf077d007619797b6800b13340048839015a0014007801c8a6b1bdc3be845f03de088411b83292f3a02de009845f0a6a4d4c9a180b709f117760d39034866714bc2dc8334804f2b9c19996430c5214dc77680271592191c2ee80148c8f016402a85b90f3a167a2eec80726362b7a013c02700f618f423085dd0b720054403861315bd177629b805900aa4d5c3a0859e876b06cc0d790368667189c573833313760ed4404880b15be5ecc56b43b595ce01dc03a802500f201ec5458ab30c8e2b7c1da877b263617744f5824314624ec411391ee8c8f016402b805300aa201c56b8a43133e2b3c5088abb018a4d8a2eec07700ea0164012805300f201ec1da877b263627ac1218a312762089c8f6850120e11756251845f0d510cde3c083368b33162c9f644c989924044243900c89931214248900e803f1bbc4ef8a430c6e026c7ce9443003e5eec9788716898f1a547b2447b854e4c1221bc1a5027110ce21a8483089d101e01c80e910550efe0da81f6875700e406e881a86c3197c2038508866b1dcc2b042eb82c2245a156c0e52ce1093e3ce87731911088e1c5828b060e089c3b686e3130a260c4be82cd074222ac96592ad055a5fb496c832906e2123c13a809f82ba10ca041cce919ed020620a81a7260501fe0ac813880fb027cae040738026024414287ba808f004c96987ba808b06140f34043a356415428091a880831bac34d9444806f1e0419883350502085c121401f8dde1c3428f86930e41007601f84cd09164c7a009c01d15123b0c009401d80260114023801d003e284c37594f4803f00740418a17003e1da43168a010086280c03983ff12b20104a7783f50de2187c30e89cb14161754506401d80fa00743788041006d007603f807307fe010c00e8081010627d44ac94ef262a27541fa861f11be278c4a089e08107203400f407f80fa007c1748395003a020498a80371486225203ec04314d901ce1b08a1f00fa27ec174807280fb004c03982e50772509a039c01f00860d8453f8389143e0ffc009801d01024c542cc8a5f0e6e290c57c404380261e0475d4041898e01ca00dc76b071a5d3a009ca2f00262a2400d8037803e2034569401f898e2b6a00dc013098e011c08d801b14362bb454b876d00e61bc44fb9603044e0e4444888ab28f2296a00dc0470236004c26387730036007c01b80730dde27045528a090f3226b470b4037898e0d844888aac803f131c4888a828037011c02195ed0ee6046c009836100fe01f400e801f0102020c98a8a4308f6006c01b8a5f15e21d2c54c40378102007498a8a430f8e011c08d8013098e1e6403987bb0de219ec01b8a8d1522276c5f7862d044e1c1414484c8806f020400e9315008e046c01b8e17136a3b9452940378102007498a89d51dca237a00dc081003a4c5452180470236131c0228a13140a280450a8c8300e61bc44e54019aa6e089c4df4013802628bc00c8773098e01cc1c1839d0ca62b6c040801d262a290c37786dd008e046c00d8a0f098e29cc144804114a6295401b8a4680832a8414484c714e6088c2628705190e0104562422394e22b0c020c3d90bd6177200dc6f113cd004e00c839d002619645634013949a28bc3b6863d00320e0c263836100fe010c020801d008a011c0408083060a4c540098a1f1436280c50b86df06ae006c73d89cb0de20be43e282c50d520a1c9c894f326ce0f0ca4288632705006e1b08a1f0cf619f4b3c8a14802728bc182876d0c7a00641c184c706c2088c57f89a115fa29dc36f801b051a3bc41ec85dd13ea232c46483bf044e0b341d088ab0c8e0ca409382af2fda) (ReplayFast.packedGroup 6 0x47d4136922297fb09ac13c827523f12fe618e832123b52fd6a6b843297df058496f4bcda7fa00d21a5c35704a60d2a27bd70b09ed2f0e82b91690372443a5ded0ff22d606b48214ba7974e06fc0d481bb20452e9e31f81a7034a40ba005c2d1001520f6402883d034a06ac81b4805974e20f44024ba7a07243d40e391729747025c04a9038973f334c6398bd7122231224e5c9cb20ee3efc15490668ffb0574634433986721ff2002c48b00092e7622a80348a1f094c30884670a1d2e2e3a887490f752e0e3a887490f761a84351809096ff149c98097a0923f05dc48f92cb27ba4a8a5b9c771273111a60bb846896db0fac5e74b6b8a5e16dc2b1450f818a1c2c9be8977116a1aec2874a3180a628c25aec21504812d6e3a4875d0ab92d5e0af816302ca42ca5a8c50109a6544c235401182ba0c7c0084b278c9e527caa14b2181fa127cb32466982c633c2109c2130cd2015c251864f1e1a0ac44f39632962b545caa84b018aea041c48a483d834e20f257fd03d22ca06b487c4ad3805e00a414e4acd8ebe2b4c36d4a8d80562b32544ca8915192bf60988377034a06b48254af9a56653e2575caeb17092bd6913856295e31e443c6878f18992bb65fa830918012b1e1838ac6951b2a345c54aeb96f60f645af4207840e05ca574c0f5012118363068b5519da181c67d4ae38c9e54fa56dc4472a7202bc77d4ad78e3e04042174ad3843a0a74566c02906292b1e1828c36958b015c13f809095870a2cba6460d8c1a5b6c5a5460d8c1a5baa425d00510960a8c1548ff29097212c7f24ab790ba39b495649cb939641ac1528fc092c334144b08bb295632ac455acc5b18122d52558cab107ba0fa45994ab1986e0f8c5974a8d96ba0f9c5bc4a8995122a32556caad191a591c62d4aada82e0f841ee8bc495532f3458a83e917852a9e1ee8b2086971e441a54aa5ab7619ec3e04aa18212041c87f4a7d987e29f254ed0f30c8243a254cd1a723320c7c85a4a97805a5afa54ac0d503d12a4e88381ad20992a365bf83d916c92a261f083dd16b52a1e8f1923d063e438a524c4bd097e00d2513c30d048525c6129870507ca0a341848e2b12e126560439314909f09d44274123897a048a470c55d088e02ba331ca2727c115261e783050f96149c09a89691162512a2a3d0e7063e479a2a0d0e321a60cfc865439fa62a09fc3dd43478bfa0e7cb0640c3a46615ec33140858bfa021468885e90bfa14942a385f5145a021406183470a9223846468d05071218b43b4854113064f4c1848c5a91c332341c4854112fa4b2cb6c8c2b156a2ecc7178c5a8a9323841a380850bf617a46618c5b191a32ac372854912df30ac16c8be48a9315243ae83af25ed238604285fd1a210d1e0428ae7068e32ac1ce8a08868f02142fa8cfb0bfa34441a385470bd223842a0897d123e5e8466c48e187260e546158869ac2e2eca2a0cd111382341408d96cc868f02142978cec8633123422740c3810a14bc0618cec85b30f6400d40c38f1200543c980850a821d3c3a388e11a15021652482d9018617d42fe8a2d0a8214bc3a785250e8e00543dc867b063230743b586911896339c182808517b10c662a0874f0e8e030c00a85f50bfa17ec292854705b229243dc867b145a0d1c3b583190d22314467a8305010a2f6a18cc2d90bea17ec29285470a8217f45168a49018600543a3874f0f720d1c3b5867b06321a446218cbd060a02145e943198c0a0b642fa85fb0a4a151c2a085fd145a292406180150e8e1d3c3dc83470ed61e3c33d86e510d249941c1838d124a248c1668319023632145648a0886330c6442c43478f1e19ec6108c0f0c0a046c348926517ee308c61289251246208c3b487012cf64e1c4ca87f7068e25ba524ca870eba1524061801514920b642fa85fd145a15042a3874f0a4a1d1c2fd88090f72328464b8c3d0cf61a44302811b194a49949d089251246208c3b493872cf626544b78347043d2a1e3ae85490186005452482d90a5e202464e4a49875e4b4216cc0c30bea17f451685410a5e1d3c29287470bf60b62513c3a3141120ce183885885b317a400a8ceb19f233049e684b1150e249441193870f7219ec4ca8a490d22289c6818d090dc21c0410f92e710660b645f140c38bea17f451685470a5e14942fd85e9100e33ac9e68cf919822a1c41189950962523c3c287472afa1fdc1e180c317621ba45468a891a12340c548c68b2de5030e1d980c2951318b45444a8d8c5e1c04544c83305122f8a543ccf9242a3302541d7570ac12a062dc801494ff0a8c204831b16d522861678405114129ee15295c094ef1bb43878720826f5ea41869314801b05642439682801709a4a748845018e002c006813694e3162c536c1d70291033628180cc94d70374b4a889493471d443e989a325561ed49754a6787c25172531c4992751297e39e836c94bb5e54239457d8f36277c34884630f7216942be421f8e02087a52dd623017d2966375872694ab1f2c6064a53817a59ac9b24a4d87de2562525c20b04121a92357c69b0e41173e35785ce91270e8c4494a47860a501a520c76b10d126d61f389b490ef254c43b47ed8fda4ab251dc60118ad05f608581bb02f9229e16a88a69287039c134894326091426211954684c30984131808f006611e2205c79308ce1c0c30184b30a4e)) (q (ReplayFast.packedGroup 6 0x3824633838d181538366458c29070a32a2704c38907263012518ca311915381683181c522312e7661e925b18cd045e08b8b9c99671e146594e03991a496c62d4dff9a0a32141938c529bf75c646f9c807146328c46884ded87da07aa6b2c0af09a2132c6b24deb815e111c05e8d3c9bc323244558de11195379e4c888ab1326378616682271bbb4ab4bcf83289bb320345a94b31966231b26eac70f2c75374687d903f035a459a6e6ccf902ee2d4a6e3cc292a6e2ec26e1c4a9094a1c926dfc80716a936d625293a89abf12846af4d6d815e123c2418fa084bf02bc6b68e9b1bee398c7d384cd04bd28c61938c58935703d45188726934b107453789a5135656ec4de4db18e3e1eea6d7c737159d36ae4048c8a9b532b9c6d3c8091515367e38793509b2f5e141b5828b1609364e17a82fb012127f64fe92210832468a6c7c6c50d9a1c9a6c6c80919410f1e1e397849b174acc53346b58d6a3bc26c3c6df1755006637180188be727745e94223930a088c2f940f580a603d2546ca8d098129262fa8a489b0b05c49c64d7ba0c235ec8af81ad21292d468d8919f067e4702554c1c120b12a9e55383e7155112162428b5097a30c9c5e24ba7abae58045e846538132194a1cfc435090611b210dc21b073d2a4e472846c907b20f482381ad220520f60d381a52065201641e8805152606c45d34437821610da29bc537257d0efe06f83be800b03a4002465381da194a01bc41f006d0bb624282ec9b035944b2d45b182b616c2058c0e7016111a61ee8468954f0f6455340cd81c60332284c0ff0a1110de0aa84368757012c1d5421184d208421d6c2672921073630581cc84730eb411c4b2785062c9a44fc61d113d000e0ac800292ef0f944bb481f8e16207a500c75d14010d86381836085db03a41764d7d879a4bca494c3b31251285636c8a14934f21cc4d34d7b836206d481a46a38ee21a8c3dd42618cde09826bbc341067e449a683c059006a278c21e856499071df4a924c6f98de4a5c80b84cd25191a3e15e868f20dd133e7fb84cf09a2495a637cc6f2016132c8094c6f899e1344945423b8476341a5a1d4cb03d10c561cb838b18dd0876b1e8315043a0b0a58bc281162d292652489b696831464b228fd4930300ec4c04b3198fe17ac6454b2d9a0a2ecc62d8d0b190630aa58bca27049113d658b84f5035606c48824b17a2e2445c0de91c896172c2c5968b1716822cc45a1838f0e6d35be1f8842e9ad349c426690069ac7138c0d04d5f894a13ba67bc32d050652ea190c32119ed2d765ae86da8ca32d7432886da9ab72f8c5ed85eb17a5143e1f2850e9aa70ecc0d04d51989203145e24b2b8972188a583cb2b160e0e3c59143218642433c18d90be93f71d143ad875913f5107620e94f09a9b066c0cc80bd07811afe35f97769a9309ac9094d4397220e5c6054d3995462b7c2f58ac080e703ec0394c9f80f601dc2e245058a0a327c0d381a520612bfe141935495fb2bfc57e81a7034a40a257ed0530372442a2eec0f32d6103d607a807286ef34e457e85dd06ed1a6634c809089eb464c0d2915e86570cac9aa400b82ae002a25dc4f1032213d2053c4bb014d13c636086d109e134f636086d109f1289e51392f6973b279c5ce8444979b5594b968bcc944f289c19846678cce4bda190ccf706420c748e9400b8686002a60fc04d183d34e657e910481871e5412980c29a6b023ca764d31850a2ba2696c6c10da60b2268ec6c527e5315e35f96f4988b311462b4d17a15a0d0487042bf893611f2159c2b3057d345605280d89a1f0a2cad64d078efa54224b6c96d2da232a25c6c393072e2e3267bd1d5243a0c7c8684cf1a26248f41a491fa8ffb12243fe4b1196120e345884cef82b64dca222c03513c61112674cccb2612589215dc1990576066a66ec051009e012c83a4c1f80a2307a62bcc57212e055c859400989a2002266dc03b007a00e47e44ccf8b0e19e263ccc7904e209e48f94cbf86820d249024caf86820d248cd4bbd967e32bc5a5463f977a18fa15bd663056e4ef238cc7490e3132be2f58b52995b18e477d4c9fa08a06b48804ba7836a408231fc63f174e40e40e290f499230cfc88441af834a06bc0d8918e988b056c6224c898172024242ac85711a217ba007c1b110a900260048c89007e20b441c84d12c72003c98f4c41988232a2644c8392a0930ce138831f186531e68ef827324c131d602b827d012131c663890e104e64302638c27104f2431a635c31d063e4472634d07b035e40aa08bc667022d318601d93c88b632d5c2d84c5d812a571262bc15d02b6054c8864c4f8916113a574c05315d1313606d8c4700a602425decba7177a06cc0d79020847308e419845138aca2a0c2898090940f06f45034c47988e313407480e31f7131367ee80dd20b9311e07280ed01be3f0a60ac401182917b62e485ec988b05840aa909c89e7125427948f3898623ca423c797108d2bc657887f69883325c2f58ca0986b10c40b8820b012130ce0ae950d06c930c62739542985f121494940b1854a02c260fc04b2065306eaf184770887110c2b24c1982b604849848eda982b0584adb936f035255a2606c597029d30263d2808297a3575c5e84c0392ca518409f4c0182d6171227ac6c10da213d215bc2b72cc52ff65fe8c0104ee09a49034c0197fa) (q (ReplayFast.packedGroup 6 0x1a62552c16315491a668d6815d02c242ea2dfc5bf0b7a024234bc6970d31324600a8c2b17ee0c9c602421d99224432088c11104392fe65fc90c30636435275fc28304813aee1ab8c3c905f12444174eb5892216ca756c3f312b12d7629885608deb057c84f4571aa7e0a0c37a8b5c8ad715ac2b842af844e1b8c1574ea9860a0d4c11a4ea580820ad4a5f4e9b85161f34b404de78eda379a74ac357249139ee73d95ba8d5f1bac3574e8d93de10a252ac62f0e0a2952380c25307ce1c0431783050f1e3a1c4b495e5116215ec1a8492b8f2e24aa745c3cd0e0a5022743c70907ce0c14a0197249d0b1b9c85b4e7b878613da175c86f05d539e63a785629ceb0b6ca114e6dafa225f2733c09113de131a731d7a104a623fa05bc6fd016d397667a8c5104b62f6a72dc77d2de539661f988409c97149c3c4860308ce472c5bf8925270e1eac4bc46b98dea392a11ac79704a60f349c482348a5318c429493d28baf1ae42eb4e5189664c94bd04e4b88be1df4ab0436188ce0d8235cc7cd0d71391e3d587ad249d390e48884170e6d238622c88e09c071dac3b48c2298772034633480b9c06202c5ce4ba7974e30ea71dcd5f02de17122d7c353060a0f342d74e398f2e0c249e94ba7974e5b24b6b4d8b87c2362c4b34e339012319a2a3c5472491282e3ae8a0a801703840054e2f8d8a1b343904d699ad249e2716c78125ee1d443dd4e2b8e8e1d3c3dd4c3b97ca30ec6554443af9241bc2214e29acae53524bdd169037a443a402c97b100a46fa712cb1122d6072487a4e21a0ae07048b44b07842a1932581c2f92e89282e5058380941b28342f249d1887a550a34fc07513a111ee23d8e1d037640da153c0e704ea0a9a34ec69f0d3a024241bcb0320a90f2e1e591bd079645bc0df905e88f706fc70e42a7854e20dc23d437386e62c1a4bdc80512f53876846918f0372453a70dc55f093e4f7a707d28522ba06ec8c84dedabc64bc4af34dcd89462b12228c451005a59f26c3d231210a0b4490846b39b0e06a43594d87a31e06cc8264805900a06bc88381b721fd33de62b8fce8def0b0437b8cf6962306f40e191109607459c0df91a6900b06a40d2914e87c7069c0d2902c87970f2c8c681a721150f2e0d481b320910dce588838b072e2ce20d0d60d079606841b983e3142618340cd8c5f1bd90f8e1b983cb0342284c516819b033a317c6f6947f100a2d4c5aa8b4716962c64597878f0a4e1c241f387f71322263c9a49265167e02f43318b53164a0f8c3b583051ede4f4a54acc17183a26d4612456da11a453c0d691be89eb0a54be343e396a62c341cb8b2486e70f2c1b9964314f90dce95e83cb07c649ec1b981a1033606741ff9189236e13d462f96ca89eb058c7b78149228e06940858b5316aa2d1c5998b0d164a07e43b5856d051621bc44795a287c7383c1b9c19d03360f2c05e80b30172590c95e8373231249fc8db83e302922ef40d2914686e7067405c80b303360f2c1b983e3029213d458143738796590c0ce80b9016602f40cd837307c7317c54a41ed81aa07b21b9cb311b0e0e346e68b032aaa2cc46c3830707c60e341b94e13aaf633b45aa861119b1383e95e8b169b8f2f944038be29b571b7cb5a4da3864e31421e5c621034226dc25f86cd0d8a3bb40ce975f07950dce67c837319d5361e6148c210bd6303a58bcd87162e0e5c6d14d87985230141c78b70962f2ec41c58c8a96072ccc5a9838d16490ac61588b16954b05640b2910c933705840aa913492f745cc0dd911883eb05540fa495f8e9e157210ec21d0ebd2386363956090c712249474859a48a483c1a191429067055c88a47cf936a321a3bbc7750ea24b423acc6e71b0d1c9638f84308a7f54e4ac387248343068426ec7450eb223820d0d60d03410fe618383852d750a1e3e68832834306844f682870342067477689b70d8a1b3425f83cb89ba598c39342878796068414380828797383c3e781a10c5214fc01583f901b20f2c6468c7316661ddc5e443cb90b22d541e5957b24d521661e491b28f9f0684b2181a10f9e326c5c88cab18ce3274a938c0b160621aa3e7c629195632a43e787db900e00523e7c2870341178635287b88b9f148428f809088fb0234a4544138a6218a42f042878a620cd43e9812b033a26dc05c86cd0de21dcc352855d16421c946e48c5f07ee079a0d0c1a10b9e28b453e862123923ec493f8413193632746508cab19525e8425987070f1e149c3ef87db124a248c964895527a60f0c14393f48343266c0d09555101231020d0c5cf14fa2164310927b236e020c3d286ef098625ec93b851f12be327464d81a12a8a329423e846724e5068628f87cf017a364c38f88630341266e6888ceb19f2181465488590c42257e8db8419249121663f08ceb195234449e68413081a18848d745cfa57a21647078f6b0b9e46d420c92468b9f28b464e8ca118ce32ac6548c0b13361e3c29383070ed6257c0fd88230b9e1f9242cce0f010621645528dab19192a967098d11079606740cd80a9185204ac70d8cc11c3a2ec46e3828b154a1ba44658d0307425c840204e1d81721a943e04e1b817a54d45d88aa51a05384e4048c2b2aaa54d49d096c7154a5b145d94859945a32746508c67195632a46058c410a4e1e3c18395352742216446489dd179d383e95e8e0d9c1a) (ReplayFast.packedGroup 6 0x46ec97c940b298e097a1d8c073015e120c2458f9907623e9224ec04729c1107603984dc85db014c02c8073015e111c27880471e223ea46dd84cb0a2e2a7a133c0470d921b04ad5872683cb011ca0e4145aed6020a039c1e500e6040c0a285fb129d051602381e500e61c7c686407383ca1b243608073030e099c39040738d821d1417687e903ca0bb4a94841d2b3a0ffc02386c90eb656ac5dd963f17d212740a295850fc60644bd48b1700e51076176952903ca5674023875b2b5605140c8841d284a56f220ec75b2f5234b470693ab083901ce73f801700e50bb60f281932b3a099e02395ab028907960f281931a3207940c381e50aa207941339529263a1b4c3608191058e011c3ad86350c761a1c9db8b770e4a5ea44b68e5484cf064c0f2d31d028a011c2548947010e17ec78a40739e4202bc223955b1e4e01cc13381ff10ea241c28e8ec080e702bc01f8071067a242428e8e8e808f079402380af088e1b4436097b100e613e47488d3900e60bb425d812f29f618d402388bd0da61d6c1bf8a6f03ca1b04bd88f6d1ad63b2453a82a913f112ee0f281f280e701cc0f2818303e507960398047030e17a4369875b0c6a1b043a281e50fd2062c1bf8a6f25ee22f4a7d95b9146a289451e89d313fe0c241ec8769081f0e3c2d1404780e6103c3a68745274605c4023807305da4e8c0b8874d0d821d143f48c950f75103e9d18073276e1964ace44099eda3d0c2048f1c85db01cc0f2818503e50b1636986350d820b14a058baa84bf3c7477b82d11b6507960c6807281eb02bc75886411ee501ce07a875b284a07943a687450f761c7c0398059134a4e8c02a805b009202bc22395bd04be15442dc84bb12020164057863715762b3c5598aa308ce132c7ca425f83ca56f403980f5107501ce0f2874d0e8a1eec142871f274612a407a86c10fd21b24207825f03e605bc4d58d9313de01cc8ec952912da0bb2207c75b25ee5ea40b7933684bf4e8c2e181e50e9a1d143dd93a3095203d40398551032d079607a874d0eb61d140f2840f04be5ea43dd86350c7637aa12fc0f504bd103e07a840f0da61b040f293b709d20b1c3a6875b0c6a18ec3a287e90f7610c434397a90839097e207874d0da61b043a287e90f7610c4ac782c30839079636486c10e46097c07a86c10e8a1fa49d19577086215442dc81e51d2231020f2c1e52745107631a8c0b1952328c5148b9083cb3a5c0f28f1c84bf1b04364872301ea1d6cabb843125ee563cadc8c0a81eb02bc22380f5083a17f412f93a3136212949d749b18e9a1d143dd86370c724e8c2dc97c9134a03d412f841d031e05bc3f1917b09520a146988c4d120235945518bc692033a5c7648f4312022fba4d2c0af0906122c7ca490188323d0a3a9c4a5015e111c36895e91b6a01d45e3425f8d921b0439180f5015e111c20e825f0bfb063c69e425f883a4e8c0b780f50d825ec49db84a50e9a1b243a286a71356097c2fe8d39178d17f607a8e90883b03d40f9425f81ea3c749d185b91d2e1b2436095810e46079605786370c725f247cc848300a2005c3d2803f1e8605848f4827526e6487c0d18ef727da0d0c71b40f583261d343a280f51b624e8c07a85b90e9a1b24369875b0ea618d436087450f7655dc33d825f259a1ffc1e18f23032a0cdc16281e50bfa10741ce97d727da26944fd441d832a1d3436487ff0ea60f041f993ed13f610744d841e59b6a0794bee425faaee1d343a287bb274616e43d28f230bea188453e825e81eb1d343a280f50f75097e7a38ecb186637da07ad76b015e111c36886c12fe606549d193b70b7212a41c1874d0d921d4c31a874504be4b343ff86010b8617d407a862303c624044fd425f832a4e8c2dc85f50c4229f412f4ac98eda22ba480cabb15be2b24560890115451f8ea6787e29cab02bc01f8f691caa3c9c6ab8eb11e0e3b7c24682a5009e250a6f5cdeb0d0d39ae31183f30c4105362cb814c9b3b078c1fe42ed815e111caad8f631aae36741768f5c84cf39ac1338e709e4f39fc0b18f689e4718d431d958f07721a1a790c0af091612347d14eef85065ea2760ceef04ce3b0278dd6570b893c5e00a8ac90cfa2b3a78ac6c90d821c8cb8e87269e2301ec03c89469dc71c3c7714ec789723b1a5aec53127662d72781c70f0dde4e5478147158e2a5f62786c3e507be30da52cc70f14b13c2e3638219098d20f6282848d090620f48e245378c4e14dc3144f039a2a1b6a6e8cdd11e0641540dc910c9e07069c0d2902a9df73bec8d34eff8f5a462a77dc3432339376659e8dd900293be677a87af24953bd63d687ab24893baea2691a49dd343f40d690409dcb1eac3d792549dc71ca4a7b87269dc31c9c394870d0d5130be9ef84a30abd2a962498491185d266e2dd817290672a944cd883323593b6638786269cf31d0473c429385820a4c1634ed39a12201c6854dc79b8e00526bbc9a1119533c66bb8cf122760d0c904421184d20b441088257110e228a263c4c7262934fe3638d3e9d9f5ce400a4ec79b1e3b0eb8e82b89d77141c28c44c7898e098a6a4c2791a9135de6788341067e448a26fc4df2cb132fe65f8d77226d2d5e2dd82068e8f0054ad08ebb18150d2684e90c9069243522cec52f0b3d16363a087470b39000e02680028b0b16342c24699854a08aa2d8c5b116ae)))) (q (q (ReplayFast.packedGroup 6 0x1b4e3c986d28a6f4abc2fb85368c3f4b2c0bb83c914be247a2a4cef117c9088e11184f7935200521b8c7cd2645088ebb5880b0a921bcc30d861f0f9a2b9466c8d1119f630ac183838d1812081436b8d0b14ba341431686df10a22ecc1458223044e5c1449e95eb07860dc427b85cb0f4e1eb49f546d7840a34443c386d710a22eca36bc7030c5e12cc3e686e70516343c74d893b12fa172c49e46cb8d161d0cab3846e8a931e9430f880b0106316c1848d11101a336430d8cfb09662b9c18b86f303460d9c0978205075e2ab46e3828d0e161b2c2a4840f0e9a2eca2a4c7810a5e186c30f85e91b6e4f84baa80730a911b2e3658bb3071e1b9c6ef8e811a524c2cad646cb8dae1b2c58182f926ba5bc4ba0963e9017187c6f946f38c3e0d9c3b18a310eca1d9c30f86f32576308a379c76506ce37fc379943506ce202a0bfc1a310ce05fa424c3e926324b52423c14f0226211a052d395014a03623f5c79d0ee614bc10346d388ce18bc3e68527096625a4af2893b11f239d435646138c261fac9b386d30c450ea6146879304a60ea2369c61327ce1e84297870f0fa21de49369441076e1bb41038cad151a1b4a09bcfe1026d20164248894858f364c3788295074e583c1638283191113960da8e20883b139426c8516835f201420e81ae80b7119c02d485187665d7a423ca6925ed20fe378851c90774074bd448358c5a1db40f2483185121312407c62f10611fbe1d98c568fc71e2ca2440a5814a145a3dfc52d245d1d7e57c821e8eb733541bf47538f260d823a6c2f927391d1613a880f06c51cf6b1982b28e2f18bc146906c8e2b05dc96e401380261c5236dc0131e051b4e0098acc81a3004c0684571802615c22c2c0130b09044600981108563004c158465180261942368c0132a310ace00982b28d93004c58a42138026084a360c01314b51ace00989be8d0f004cbda465d802648a231dc01325d918e600994a08c6f004c6e446358026588a09ec013027917f600987168bdf004c97a45e38026545a2dac0132bb5138600984e08b47004ca8e4583802624e22a4c0130b05147600992ee8a2f004c36d420780261d7a096c143025a081a27ac357148d13c63c88e8689d310d423641fb83f61f9226fc4910b6a3b5409f44598d8e1b3c390424388b2090a011c933004513761cc97a281971cf406544db836644ca263c28d05122c2225dce6d280912767728e47250d11d677a8ef924f9112e578821f0e122c721cdc2f9073610c221bc12d02e50b164bd81ab036243f20d7c805058a38940d790fe883b06dc7124409881210740e181b7039640e220ec4090d6645cc0df90628813102420e8aa922d510760d581b52085102635991be87631d244ea434ba61a131a18ac14316ad0c3e50685e283e70c140f940738bf601ca176d7bb1e150b160d58b108143028426f42a7873613d2150c79710a1099e01c894284bf1b1426d41f387ce0d2a0f2c7970a9103d613488a081971e4c48740af87b6211a039c30f1401016e3018b7e80931dcc57a401184e20042023c4871601004e3a286c10da202bc22380730026032c0f98047030a060c3f78e9109f234e2023c073008e032c20e8c9f0ad23c4402c8d6d00aa016c02b8049015e00fc71b8ef71f323ed413684350cba11b4472881b02ae3d0a065c0731d22079400980f5015e111c36886c103e604bc0c2818329f654a427c80ca83cb004c07a8073015e1b043a281f3025e06140c194fb0fde54a40f284d1162e355a0f2c073015e111c36886c1008e107400981f3030613e40c295290e8a1fbc09794fb093a0a0cad58c0f172a0c54a0a40f5883a01cc07a801302e2011c3a686c90d8223043908723094a27bc04183392a5503d60098073008e56ac78e81f31e8606140c18f6d081239841538d6a8027011c31b801300ae016478880f515f62b3a07ac013008e18d431b8f17008e004c78880591ada015402d807500ae0124029807b00e602bc01f84470da23ed471f8dbb05da05540d695e9106a12ba00bca931035004e03980af088e004c23a89e1024a07ca009c0f503ca004c00b807303e604bc748867b083a097ca9494fb0195097e039875303e5079600b867b2b3903d631d863900e6004c00b81f3024a00d40978e910cf6063c0599529019718ec31a82470e8a01cc36087ef162e03d4b1440178026107403980af0c7618e40f980cb1d42005c092812f006a024c0f28d7309a202b441c883f27822374468887104be005c02380150bde20340ff425f815e01b40aa844b1c7e10d43df8fa083cb18ec31c825f0069032e06581e52e39032e20e807303e602bc22386370c7618e413395b31f52049409780350126097c6b982a1086a032c7d0425f80e61b043a2818f01661fbc25d8f72802710740398047015e00fc2238e97002e07cc0b7825f1f6a123c16284c309e234f42528b7501fa15a40488e6104ca004c71b804d02aa4b3c21b40138ad201cc057858b0f7e004c7d98f99013a58242838db2858b107403981f3076205bc12f8fb50c7618e4092812f006a13741628087129d0b1603980af088e18d431d824513663cf416244dd80e61b043a2818f01661fbc7b684bbaa522c5a1d8c073083a07cc0b7959d04bf01cc74b8017008e02bc01f95ab03ca12a424e8f1d158a09941418f432b023bdc0b0804f0762) (q (ReplayFast.packedGroup 6 0x1d2400987b886e716943d787c1002905f61b4817c85c312a4bc9809085bf0b6458c42dd8e0a094c99940c1898e0b7c060841f07e20fbc16e82e105f24d9c1728fcb0e850b8616e841f0acd0b763e887fb0d26107c7e5835105f21fec26382df01820fc41f7842305ca0dcc16e84d505ca0be417f82e10cc25eec3e885170c462cac2ed86c103390b867e583730fa21354bac8e6702560b840cd42dd87de0be426383f1083e3f2c1b987f906a2219c16f80c108460b941e1871b0dd611fc39b82dd09821354bac89ef0256266a260c5972d5e2d3a16ec0c1098e0be41f882df07860fbc3fd841f08461f4426082f90dd60b7423fcb1f160a2c4cbb98b1a85bb0c241b98d9711962274172828d0e6e11fc12582dd0e162d1223fc66108fe0c243e68b4916b22c3c594879706ae1d9ca9b838b22623ca492088c90af24f4a23fc66105ca41bc23f94b529be0afc0168a7726d20dccb318b0b10b21cdc6b487ab16b11d0e1b984d596321cdc5a744c786a2131c26a46f985f22c5a272c62329dd13568d084e50786030416f84d517c60b9467c828d061250cc465889d27f2335a2bfc34d0f5215fa26ac4e505be030420f86f90ff2186426a4577826a1f8a26ac3090aee2f8c66b8ceb051a1c2c06289770a1e092c68484d52cc11be637c83f121711be620f8fe90e82406c3a883ef05f2108c3a194250df11d0e20f83f107de5b7c17c870f08461f44260ca6909811be658b8d8089cb107c1f884230df21d0c2fa84e48e8729a40cd46f989ca107c1f884230df242e46c087e10bea35ea37cc6f909ca0b7c060841f07e20fbc21183c30c3242e417282f90fae374458b877f026a1d0cb398bd88eff43f41f1910e8e87304c1ab8cc88df3108c20f84e50bea4af233cd29b0f9a0e3c3ef8b9717422d84b8d8bb689cb03042728679071a0e3c3e8870f05f21a4c5b7467989ca0b7c06082e507863334b398bda89cb1f5c1f787d10e1e19e406081770e1e107c1f884230fa2005437c916922fe410427287af035a46248c2859921f91be632e917f0e363bfa33cc2f90d262c5a16fc2df0cf203041f882e505f231445978bc516f60e3c3bf8c488ddb178c4cc42df85be53bc16f83f12dbe4d9c85c8c55165e2f1400a8c4b18923544308907d0f5e1bb22b3cfe909c31d44a1242df87e242e433c87d706a2107c1f782f905fe0bf416f97cb09c247745978b7b1aa2314c5fb8b1728c90b7e17c83f12172186433c80c1083e108c17283c3165e2f1400a8b7b18923544385838f05be415c83c88990f5e4ac4841856727da0f8a376c0c508ce42e484882bf211d1a4e17f82f9083e108c097803703361bac170c5fb05c119e620f8fcb18b103061f780c1186d1386be5879909c1184e9b38711199d13863c0940d144e1eec0b786a481830d4406084c78f32219a260c14f032e066c01780292cc60a7427040c1883e0fc41f784230fa20f0c060870f05f20bfc17e84c7190e1e7c85c86ed098259e433c868b0d26276430992f100261be43a18ad3029d1d0e3a180148df304a4513461385fa0bfc3cf870f0cf259e44ec936721720be417296df0b2e161c0b981290e86184a260c79f0e1e4d9c85c82f90fa20b9412597612f7604dc019802b0df25b7c309874314d2165c2c98013032e066c27084c08c272f2c5c38c770c26301c06283971b351be601790b905f2053c37c47438fae1d0a37cc7d70df21d0e6028b1706ae3baa37ccbcb170e31f463b8c0705121c2c062830512ed1bb61f783f1166519863cf870f0fa259e433c84d50d2611dc54b8012898f18bc17c80c1083e0fc41f7842305ca0f0c59984c72dbe1982309cbcb170e31dc3098c808cc32f245c28c7318fe184e14486e7103d131e3ca801517922e142638c7a826f09f409b44c78512094c38281350e86226c9eb9331069e1eb433040c1883e0fc41f78423018229a417c82ff19161c3c3e886ed0df20b86360819681830fbc0608c870c260fbc64540c187de2f2432d92e1083e0fc41f7842304a6131c6498b3725ae323c06082f9076e0b845c391dd180e089c8ca42e1991e0be41db8b8723ba301c113911b035a4192060c2e5078603044bf82e0898f1c14129841f07e20fbc21188a116724b5c59a95fb129220943a182f9098d2286129865b25c2107c1f7842305ca0f0c45080c105c223743d69121034a45e246ec7ad23352286382825305ca23041ab87ad04b622844a488250e860a2417c871b171250d45b448c1a33641cc0d691209143094c450435187de0d4453748a185c2467c0d6912a86a3107c1f883ef08460f0c4508a51184e23041a8838d071e237400a82e505f20a344f98c6304a61c143a1889b0f5a5a3a1a8c8f906a23f2c50e48f99f962bda1a8c28d06121e5412987050e86226c44c93d726624ac41a8916d11f2271c4e192d72bf626f247cc05700a623e2460c309184e015c029876f11822bdc4e38a1d0f2a094c382828d0e86226c44c93d725620d448b688f9af1a06e482848c1871a0e3c46088dd93fe1d344e648c1871e1e6414688c10f2a094c382874311364cc479c86609183309c51c874d13e5228661382e514a236bc508486794464c444f7480b94961eea3d3c7c71d091e1e1cb885c8e8710ac21883c323a118ae2f1814e87230e44b01862b10b91bce1fd90248daf5e4c14181830581) (ReplayFast.packedGroup 6 0x27ac37382890dda29bc528825310420eea376c8091516173404f946914a1009eb1f86cf0de25f3c17c83b32f8e0b0c45e874d040a062c01346d3aed62b7a35ec28914a919d600a880d1515178ebb58ece8bbf0814b9545cd80a6015410283ed03cd0cee297833a8b5316a419e459b901a2f3a2c8c68b2cf116364068c3c877b1c241de45358bea1874b2144d7857e537c3dc446f851a1b4a225cb67071e2fea224c59b0b1a14bc4b1932887c305841aac0eb109d0b7e8c09133037241ea16cd147034a46da100d3c728ce1e842f140c38dda16449f640b5aed62d4c05a82d9169a030c59282010891030e16c8b4d0dd6027c59980b516aa2c641f08709051a2d4c1c689dd1196233ca60889d270e265c51f91ff165e2d1c22580c3169d0b6604f8b33016a2d5458c83e10e120a345a987cd0c5a1b7c3b48809167a0804592838d003627742f488cb12aa2cbc255828d0f22223c6c585250b9a18042ef8b4a84032d5404f8b33137604bc1d78b2f07fa0c9c00a87770b82170c74640b596a602d45a6844916a62cbc1008b25016a2d3416c89bb2f9600543b1809f166608fc586812f06120ebc58c83d9081e17a45de845f2542234c0cd42d9af96005409787810bea14c4a938a83101a2cf41d7864b29aa066a05ac201164a18f405a82d90bea04bc298878115061594b1989b685b302d459f8b530ed21b7c1008b25025e1e04597870f013e2ccc3e68b4b177a12c416c838307120e3c59e8b0d0de20be4b1f8b0326f2144433d88f716320d2c22382df169e1c1438b42df8f3e4d9c311861313390b665a5809f166619d44be92cb05b102d61008b25025e1e045978b53137617ec776835505be2d1c29783330d660054039880d016a2cf41d7819e86ab027c59989bb07120e3c59e8a2b16190b7e316809f16661f343cb83090ed22d2c293873f119e0b667788b1884032cbc16c8eed165e2d4c04f8b3304020e3416f8b4d0efa5f2c00a8357163224440938b4f04421a2c23742df965e0b642fa853116a608043b5809f16660e34184870f05be0d5458695372ee637843b9801486ab58fc191cb032e3a082c42842df813e209c6ec42d996a6027c599830904020c8c16c8bbd05bd0b6616c8b3d013e2ccc1aa88a92596581458c4355813e2ccc5a9830905b217ec59e83530ed60e3419281191bb20ccc27243238ed6027c599838d13761ac437286e70dbe0dac59f8b0d169a23242fd88ab0a690b665a982010ed6027c599838d061226ec58c8ef1119222ac16c86e50dce1b7c59f8b0d169a17ec29a42d996a60e3458c8ef111924f5c465938716960c2438782d9177a0c8c06097990cf62d1412d89a1169e18b4bca8b4c864725649c880152e3e2d3a100c09f16660f6458c409faf4e027cbd68b52813f2c943bf8b4b13761f5c04f83a7052a13548128bff167e2ef41e18303165e0804b0796f1168a0884054832307262cf44938b550f224b24a60852713522d1a191c4b10dca1dac3f29489130a260c5a388f51156135c1948323088e04641ab95ed0029027e592877f161a027c59e8355169a112659e87d71bb22024be58b5486ab2c6411383970dce1dac5a58355115a51e4597409f964a2c341cb86e70ed61dfc5a587cb073a54445978b19060a0a2435e80150ef22d34123862d044e45d404f85e90b960d54456895b06521e5c08c8333168d0d5631682890e962d1204fc227060a0e5c373876b13725014481899f23ca26144c183550bf60e844558b3f2fda0ca4224809e8ef31dfc1ce86bd002a2c3458c82892a221b9c3eb8b250ef22d2c35c8b3f177a50144c28a55169e1e6c36546bd961a2c641448b2f2a221b9c3eb8b25169626ec35e8b4d0d722cfc5de9405130a29545a787a911651af61ab8305072e1f2c316863d044e267c3c38247115245d42e586bc8ef31d243b98779002a2d4c4068b3d073a0dec3d4c3ef1b7d1dfe4dd84c70bea3bb4298897313da2cfc5a983a70dca179425586c5165e2c6459e8b53161a1f1c6be8b4f2a8a376231cc7730b82489c541432d865a18e23a1c32f2acd1c0e3a0895e8d3f2fd408e469383ba1a7a330d2f12bd11466a8a85188ca7025c50345ff82c612542574563894e2b122acc52f1c35114e0ad8652887f00cc8a442f5887a528a164c1a30ad20522163c7c124c60052100c2fb05f21bc42ac84d50ace0e9c8128bff2a2228243a48a49040227141648563129e0bd4311872116d616ec16342f58ea20be47f483fa85931bc481282f90402271428e83a72a22159c52482950ab2135422980a1087e0b240cf954304bd08062b383a72a22292417a86f1052a2ffc2ac87d52d5217fc2298d93145e08042a682ba88a70e9ca88856708a6117401a847f816651f2100c75105f25e5c1008197014211fc04145ffad520e9ca88856714922ffc3a48a090ab25e5c2b185ff040205ac2dd81970c425b2a2ffc2f91b26170404145598bfe0bec17a85588bff04ac1d38a092a222ffc2b386f105f6364c2ff8035016651f434e845d1cb517fe6c9845316b617fc2548e2f12d515663788bff0e920e9ca88812b052a15640c882c928fa1a74ab745ff85ea26ca2bcc45312d62d6a26ac3a72a225cbc26a456786262ffa26ac0bd074e0a54a3d85ff142a4cec5ff87510e1e2dcc04144c78bea284a260c70314c90b763ca82dc88ff))) (q (ReplayFast.packedGroup 6 0x3b740d4804f04d633ba24bcc5f080e5a32142c8110cad03ee2038e7d1e523d8403286330c6205ac25084971ee20a1469884fd1b3603ec0258d550072025427d814b18be041440b8dda89f718c42b4858b0b1e3dbc7ad8c5d2a264fda24bc16b01da0194319863104f2124c24b8eaf0502024457480fb1b36355402580392a0202540c08811020a052a24bc279007a060462f8e531bb608a61148908880f3ca4317862d080e3d9c2508659083223d47b88d4905023b74757806727da317c0ea81d31bb63d3c6cd831f05b6530a033c03d0c5e18b446e818100ce23b2203c0ff02d23ca47b080650922125c63a80911dba09941428281009e3dc47578901007a254c4988071080e038c6aa84fb1b35125e24881690c6218bc25184971ee23d6c480894b11ca11b4a4e8569148a3dba490cf671ec203b40d181e11ede15bc334491f8aaa376a487c1a30cd106ce0d982db14d52426319862d063e08b2483c6310c5a0c62480c62f0c5a1ec413c84950d0923e6318862d089d23d613e84188303163c7ad805100ca2374244818091c7238c42b88f491ef3a7447ad6251ca52376318862f0ad2163c7ad848908d914660b586310c5a113c62784330902123c7b08f5b1ee204042c7869329a901960328e7d02c23ca2032c06500da18c47298f2902ca05740ab8f671bb638645388a6918be3dbc0d181d30ad2163c6cd8f5b0a0f141c28c48d38c5e18b434148c18306355245ec6230bca1b34aff862891673874456c8ad038206f481748ada086071c87f48a1906e06a40d9903e91370f5c1e9c3d317c922665b68caa8a1f1e743c08c64852f248414b8eda8197143c09a861108ce032a2ced3291ebe167239cd09d0636426239ac3df0966182c0bb97f90e721cb439a873b2cdd219e9ae82f910a2216635c8cd4902f205cae3483b8c0e5fea412c3a72c1d1e8e3d19404903f18ac9f68a6929b9202e11391e68a8715842a1855e8fcb30ec00a47e19352188a3efc3a304391ea6248849525211e3617f86928f0f05ac35742e18716362a010c02105c1135601084d48eff008440544c78042131a34bc0210d2d16fe01085be8ef3008473347558042282a34ec0210d390c3e010830e822f008408b45e1804217820d0c0210341173e01085ce8e2b00846c946678042199a381c0211799111601084448ddb00845c146d3804230d2331c0210cc51ae60108a4a816f008405b46af804226ca352c0212d0d196601086588d27008435241238042048a33cc021145d19d60108a1e847f008411f4647804224a22f1c0211435177e0108754841f008410742cb80420b2a2eac021142517360108a0e8ae70084504453b8042281227ec021269501ce010807285ef008417b4419804227da205c02113e90d8601089f0869700844f7421d804227b20d8c02113cd04a601089e2813f00844ed4035804200d2048c021012101ee03d8caf1df501ee10e911080eb2dd433f405987460084185878100ea01643d0853a80eb1c3c37787230e4e008418592f72f520a0c09485ce80b30084a0083f300b21e64a7788931406139202cc02128020304185870f0dde5444b0b837f0696599c41d86d90b225ea414083010b9e5574a55872080af0714883405583624162029d0f7035a40ea012c70f0a2d0086010836100b2102c04f80250fe2015c02a8abb159e2b043028a5100a629bc2e680b50c4a04d489482531421014e528840b157600940108ac1013e1fc4029805508d202d4102862103d10086010966100ea01ec25c85228817191c1b0c361004a1fc47674361a342027ebb5809e80b301644ef433ba0a206e48b1409f804a369c56f40778bd65cfa012c02515ce169419d809f00ed0cee3d0833a813f008455d8c27159e1e4c288807500f6148c55984b30c060d8433d809e804b009403b4079871a2bba03bc02100ea01ec2918eed15810096205802109fa1064551807700ea01e403d93b10bf601dc012845f023619d4950812f0d724d7405e86d92bcd106620c85de881700842b985d508161b4a2efd76b1555102e31e80210816177c3238aba8bbf309c03a807900f61aa433a870f157648b406097990a45102e0108511184e2acc2058ace8bab144402c8aaf24da3b3c32389df159e2ae42058abc8ae7008427ec4c300ea01ec29144198dde4e3c56f409f984e4aac78b87990ae5009e10280b480432acc369809f004e008420c8a9b1b4e10662ef80b4804f027c0108da90fae3b3c010805913be009c5678a11018a1f1c02c805315ce27ac30a83eb043e1b9c14490872112264c27e96888043178c9b48021108225649168c2700ee01ec55d85c5002a01e420c85e90baa1c0a2f1c02112b248b46138abb0fae34e400a8419959e392c5604021984e01e403d89591dc60b94401870f0042009430e86752c7e2944a2b829d016a18ec3e384190ec61bb44f58a6f0fba5cfa20ccaf314f2286433c8736813f01e403d86d30bc6309c04f8ee3018219d21a8c5eb0e29027e2f194ef184e1b4c559805700a601541a88693159e2a2c50886af14de0fcc04f8a51018a094c828841911811abe1c48e4314a10d4638786af184e1f1c1a883ef07e258fc39387590dde1bb238bc62d06e11bb65678a1114de294405a8aa3051a5c6a2f1c6d30f8e2acc1e180590bc6277c573880915162b3c3c68a11004e) (q (ReplayFast.packedGroup 6 0x47ab88db018f241c28c8f6680cf001c0b480011eae18bc0eb814d28ce16647ad85691ece121c274960711f1001e72980011eae019c7b3848d1cfa001c6ed88f929ae5892003c0011eae019c7b3848d00ca18bc62f8569018e317c73e800701d603b47828f6109320952003cc5f0ad200047ab80671ece1234003890f1cf9031e2d68f5b12262394274406782d6019c62f8ddb029604140008f57018e2ebc7ad40c780ca18b434f4067800e068c73e80011eae18c4317862d0ad2162c2c78f6f1eb6120c27488e711aa236c422892f089a130c72980671b36077c7a780c70fea185a063cf5b09fe36d47b0406781be3aea003ce7d000e3d9c2cc8e531ede06ac05a400794d2376c0008f57091a238c47c4001800e29a40008f6100ce3c14317862d018e4f1c064893310fe03347b8827709261a0a066c029005e00c46ed8f290cce09d448491491d5d032600380c7278e00a401780311ca629a46ed885301923dc479486672292572c75740c99232001c06394670ad229a46ed803b00ce3c140008f6101de019413b81811ece1eac75a40c780ce3c140328e7d018e21d46cc40c7800e00047b0863111d6031c9f685990ad2163c7b793f71eb5031e0038a691bb639f401d80671e0a01947b380c71eb60b3c79440c780023d847b38491000e29a407d8f671bb657d472940078346019c78280011ec203bc0328e53000e3dbc0eb81e103c639f46cd8f4f080a2e4c453400780023d840038f670922068c0338f0501de031c0ea81d31e9e366c16a85030a360332063ce53018e3d6c0008f61000e3d9c24881a300ce3c1407780651cfa05040ef8d9b08a6140c04c8ddb0192317c4228569196105067b0849103463c1407780651e9e10140fe887327a216b407dc5692bc5031e0008f61000e3d9c24880650c6252742b788e5122616b2003ce53123e04240038e7d0346019c78280011ec203bca9d4007834600047b080671e0a18cc318862f03aa075c0e98e531e9e3dbc6cd848505aa012c04c8f5b019a55b44218105021a204c01d8dda8003019c7828d29093e00047b380071cfa285c1328e5301f6068c0ea81d31e9e366c16a80e10132031c42288d510fa221c1428edd04f609fc7948eaf1ee2242446e8c5f1bb5001e0008f671a52001c07dc5530185001e0008f67123e019c78280eb00ca068c0fb88f710e1000624f80671e0a019407d8e7d01d605040a1800114d2376c7948275082a0ac427382cf1eb60aac0038eaf092a27447b842cf81d60144243884e8563355424f80fb0282050c0008a692d19005e318862f090e005a0a1c03b0072376c6aa816701fa0242000c0011ee212540338f0504ee068c0a080fb1cfa03ac24f82d71eb610f4b3e8143012203dc6cd804b0bfd000607d8e7d00ce3c1469482b100023b7410c8f5b059e0b5c13a8f28859f34a4317803b007a2b2c1678ddb1d5e19b4019832d22910b5e02881a301d60194318862f26e2206c43a88e508da15a42b78c5f1ede376c0f18f4f080a332a167c03d00723abc6188d54843310f4a7e94ff0431000613480008563068c0338f0501f639f407580651a5201bc2438f5b087a53f4a7f82191dba0a1444186568433548433782190d86145a142c6330c5e0ac20a0c0671e0a03ec73e80eb00ca18cc3178087011609940a081a3050a3dc42b18f291dba10540fe886f11060ac612b82cf05a23d3c0ef8d9a850b068c07580651e52105448088e92ad100060d180eb00ca18cc31780011b36077c7a782cf080a095c114c88903f9000602786330c5e0b4412b8883110e206c4228001018d0506045808700ce3c140a0814683b3026440840fb893e019c7828169142e040407d93c7028329a47948ddb005218bc31681411ee20a0c2b18eaf1dba0c7ca6182d101a6366a0a0cddb1ca624044a68e9d228103ee729826502d2019c78286330c5e07540e98f4f1b36038416a81d9108a221c47482571dba373479489011ee1019e319862f01f6127c0818f29028239f40b48a170b9a31d413282811ee23b7475780671ece24044a5894d110621ec12c8909067e376c7a781d514d1019e50b82811d5e019c9f68c5f2ad607546ed87a51e9e100c619414181f63ca40a08c5f1bb60a147b3878704ca0a0472982291d5d0a1614280fa855709c4484949305ad0a162d28f290e3e3dc43e08a60828303ec794849f00ce05047b34067820605ac3c385cd18ea09941408f711dba019c757414181f6127c12a8569050a0ac424a8f710b9a050c0a082aa856301942d642ab9bb603ec0328d2900de121c7ad8c0d087a53f47b794ff05563abc484887b10e20efc32e8d9a855710f4a7e864f2a861364158428581f6246c49889010e3e3dc212ac569020601940b385cd012231d47948f7104ca0a0476e8eaf00ce3d9c011c7b1092a008c4804213920252f415540fb9e52101c07d82130ad239f47b08f67092203b47b38e7d00ca16b49e889a68427101c73e8f6101da0194319863118be376c01d82551b36012c10981051ca602640d38284842709546cd804b18be376c01d84071cfa3d8407d8f67092203b47948065029e068c9e280651a5244fc4168f7104e209ac75782131db9095624b8d5518be376c2038e7d1ec203ec7b3849101da3ca404e82551e9e10040a7892109f7578c7ad4401880200ec017930d1ca6) (ReplayFast.packedGroup 6 0x18e031829f00be37e413b80e70016127c291808706560194019824280cb127c29180f71aea012c0808dc500723484317862d2b0e1df40328de909121a0c4a9807102c2375a032cc1b0b0a1562031c05f1bf2127c030c0612c6a3712030c27701ce18bc31680610d0625349e095c11b8101860368495091237bc6f4843d2c5e298c6fa835f1ae9017e073805f1bae09d424f8d210c6618b4389841705e2228c43e822b1b962c9c327873c8017002c0c68dc4801715346f784e30c5e18b40b18dc10016374c38f8df9092a1eac27994bd0d01002e0b180e5007201846fc8277001637a45318d750096069c2ff4061893e017c03093a91ae901860b181a72b5d017e14f82a5164e372a005c051092a18bc3168066800f00040038b21031e3792003c0011642001c72b800b1b4a027407e80d48017042401d86330c62012c04c8816800f056c0c48e88800709bc115400180be376c0018f6701da00040788e7d019a394a000c0011c32017c6ed810700063d9c076807f10b6000470c805f1bb63a7409f400380be001c03080031b36018c0058f571ac636d2030c0031b3601847ad80631aaa002c7ab8007000238640329637253a138c72981db1ed6194c7b740038c6218cc0008e1900be376c0838003009a018c6aa80951026216c421881100c23d6c032806900de2594ae6889508ca0eac1268edd1fc23abc1388f2880df001c0008e190006017c6ed810700c6355402686310c66025440a883901e239f4479963680d318c431980011c32017c6ed8107000601340318d55012a204c47380dd00c23d6c003800b1eae18bc077847100d203c42b48f711cfa083c353956a80c3018c6aa80011c32017c6ed81070006001c0058f57009a18cc318843d2c5e3dbcb2a856900c2366c04a81c727690186037800b1eae10f40318d55000e58bc7b796550ad2000470c80f72532130c03081bd1ca501be0318d55000e002c7ab8d2901b6039c06e92991e0a366c26c93bf0bf9018602f8ddb000238644b2885b27820182034c6310c5e12242354063800e002c5908f5680bf002c7ab855500bd018605680971ca5017e7b3805f1aaa394c0768003000e000470c804d0c6618c408580971026216c03f81a303724a746cd405f81da000470c8e5300be060c73e405f99c601a4067400380163d5c0008e19007600e4030806300be376c6aa81831cfa03c42aa8f6700de000a003c00701923d9c0058f57017e17a432440bf80163d5c0648f670a9a3daa003c00b1eae03247b384a11ec2000470c804d00ca18cc31881711ca6042c0038d550072025c408884d01c6366c0798091017e52a46ed40e38002386408581b901c502fe318863300023864729810b000e355401c804d012e204c4428f6101d2002c7ab80c91ece1284032808704ca20a40a084931ee1001e00381831bb5001e0058f5701923d9c0c58f6b09421a9407c80011c32394c085804d00ca18cc318803b023a205c4268857012602644688d9b019a15a40038f6f0af617b47ad84c3057a02fc347823a800f03e400380d2819b000470c804d00ca18cc085803b0c62205c04c8d9b0126300c0d196e88193033473e8f6101da394c0648ddb092257d2064c13909220194064891308763ca209cc03b007223046ed40e381c6002c7ab80011c32013403286330c62204c077885b0a0204e407d8f5a81df18cc3188ad4819b000470c80ef019903b60058f57000201bc70c40cd819a3d8206fc6310c5e15d423640cd81da12440058f5700023864334806f8ad215d427d400b80163d9c316863101be0c62005c0df0c6218b4227806f1ec212940a18e7d02e2040404882650016376c2478483019a3dc47ad888517c221ec79489091d5d050e0788f290016376c06f80011c3218c4316844f0866153c601848f1eb60d0c2b48f710b2a3b72037c0df0c6218b4627400b80163ca2033c07112a61a0a005c0671cfa18c431680df00163dc4247844d02de00fc0008e190c5e09e40a18f0500de3d8425281030d5e31d41408edd1d5e1eb41d6868512a62232033c62d0c62037c0058f71091e11340c18d5509a2019a005c0df0c6218b4005844e8287000470c804d00ca0d52037c4cd099635540c88f6a801705bc319862d00de01a424584831ec23d6c2e68f05001639f40668101110a2f8443d8eaf04560a94460400b8002386407784a90016366c07b8f290282220c175400b82de173478284a9000238640a18ac51e52002c76e41438c6618bc07e8d5504c23b74168880504ad05060008e190c6618bc0b78ac51e522a1476e40f180023864077c1a51ca5037e01f88d91ca6000470c804d0c6618c408588110126026404b8d9b1aaa03c406a40cd80023864317848d0916123c2418f671ec23dc47ad81710202158c5f08edd1e520eb475740c98002386402686330c62060c6aa8e53018f025c0858810800f000470c804d0c6618c40ed8e531b36042c0ec400180ca18c431680011eae031c6ed810d18be15a40038f5b2ada3d9c24692a9089d019e0c38f6a800f001c0638ddb14d2074c6cd8c5f0ad2068c0338f6f1ca600047ab86310906141c06e88c0818f001c72980011eae00fc3198631021203240e98d9b0096026440888d9018d03260038e53021200047ab80650c5e519c2b480c911ce0e7c7ad858f1ece539448340c9800e))))) (q (q (q (ReplayFast.packedGroup 6 0x19c724405f809a129c6a3827f00be34ec080816d0121017e037804d1a8e01b46a08271007a017c38f8d4a80bf347c0ab80eb00be08646b0406d865e5df2026c15704d60d0c0368883117201fc02681851a7610541b185550f5e359a026c06d111602b402680b0818f1a6472240b1830a3902026c039009a18cc318809702162062056c06d110621bc20a81571db501fe38f83431a9602b403f8039094e040404882831d4e031c72640ad82da01fe73980e52bee3932011cd5d00461c7c787406d84d602b2011c07f1e66008c7118e5701aa01b2056c6330c5e2a12011c1671cae3ccc036886f10e2220c9e0802280db058420a8081260636940d1929c80473ccc13a80e7094e18cc3178a7b2b7e3adc14f832f0506559c0488ee701ee095c1688da4801f0004003800b001e008c6ae8f0f00da3e1c7c88f0f030a3a2479980ad1c46395c086816104ee039c01c80b110e6534cab68f808163058420a8081260636940d58a571f1902b678781851d123ccc0b0841501ce395c03381a5144101b6036807f830a3a22036cf911e66058c24a85a51aba039c01c8901015a01b4058894d009e012c7c0816727823b9c6d2849901ee024413d8e5714f63ada011c001000e003c005802301ba352c0c28d371ae209dc69d816301d6037c69987ab00fd037e67185690aea578c6b040dd8002001c005806f8aaa359a011c001000e003c005802300de155479f406f830a3c047a58e7701ce01ba03fc4950c5e18b434288e9126621cc48c81f7059216ca037c5a500fe09dc24a862f0c5a1eac20d806f0d090356033886e8193019c727406380ce069432b40238002001c007800b004600041b980650aaa039478c8e311cbe105403381a510de07d2011c02300c601960c285551d25018e03181670072127c0b281851c823a7c739890101ce253403293c1009656fc6c182a501ee39a413d809080a3014424383e08047018c2aa8023082a058407281ff10e221cc9e088e901aa24047328a7b00fa032476640d59cbe29ec03e8ec501930a7c3a1402382c2039401c8f191e4a0194028802301f63c4a031c0631da23bf407381851cde105406480cd8aaa3bca064c161120201be43b81fe80c72ff401c804f030a15540378e7301ce018a037c04f02ce043401c86330c5e03940b080cd00de01940648f19082a033c7bd833f035208a412c40cf83be29a2066c1610c6618bc792841503fe21bc441825904ae0cfc16881471efe077c6dc40c982c2013c01c806f00ca025c78c8dad082a0b440d38bb880c73a7c749816500c90076319862f1e323b146d68415054a0842007c00b003a003c2aa8f90801f002c00e818500c6003c06440c7812e0332007c0c7003a05bc3578281094a040c63a862f0aaa3ccc7c08eb71dce15440678e23075a220c437800f1f1a161c33040cf821a55b2066c04f0c6618c431783ad02165a42031c00b018e00740c2816f0d5e018c2aa8f3280c7018c064c5551d11018e01c826501ca058403140c7803a15546ae401d803a031c3e0813a818f3cfc3e0817481633ccc711804d00c901be7278e5f00cb1254056401d803a35c47c88fad1e963e7c0b280b1030a3a7c03281671c7a01bc0fb886f00ce3992037c1a51cc9019e02680390c6618c406340659f5a3a7c0b2849f020602441408e6500ce1a34261806480cf06ac0d28fb705ea38f200ec0671ae23eb47a5803902ca007403780b181ca061474f401d84e209ac766801d1df901be028801700be15a462f8e3c80cf18c4317848900de019c6a78d671202252c472846d01be15a462f8d3280cf01fc24480510072039403380ad016209b41398ed7003a3aaa058c051091202b400b805f0ad2317c70a406781ca00e4033807f82c2058c79f406f80de027401c80b100fe059405fc1851ced02c6058806780ce3cfa058c48900a2061473b80ad84f25634480406f80de02760c28d3a80df0374037807f830a3a4a037c4890c6218bc0c28e771b0624044a588e508da037c2b4856f1c0205240f08e9880db122402886310c5e35747998f87007209e40b289011296254c472807108da037c07285690ade388c7448a6d1f19002e0058de480cf09e4031c0510c5e18b4244806c80bf01342ba8016801734bc02f80631bd201fc005806f26c237bc22a845f1be234846eb809d1ba6084c6fc94fd083a02b46fa92af00cd02b669086330c5e18b4a51813d275a36f45838dcf0686372c12c82a5292902766eb871f042637e2037cdd704f209d40378df880ff017c0318de908aa117c697800b2c5e4abc6fa8df100cf18b467985c91b81018e02f8d2f007218bc316805100c637140728dd702c2019c6fc848904f201b603889530f5a1a12033c45f09b2375c2618d210c5a1c7c6e98275082a019c6e5871319460acc1d7857080d30b4412b40678c6618b4033406380be34bc6eb805108be127c0318df900d237bc2438165013a01fc472806c813b09d4037407f8072206c073806f8e3e374a036c487020218bc31680df1b7a05a450b86930d2a1ebc6894069898618cc3168659041e374c13282831b96019e152822b10fa20e4058406384f2122423186310c5e18b467f82131bde05c4469894b11ca11b42b489df2c81017e697849f00be4ebc6e940618502106202fc05f1bf2127c0318dcb054a0182032c4ed0579) (ReplayFast.packedGroup 6 0x2f045f8839716c9019e036806719e101b698692e12aca4e445538ab480cf03fc9e3917f0052034c033907880bf1094211802300be33c2034c3b10e921d4432c87ba80cf06fc05a4051867e0d0400684250846014418b831d063e019c6358fe119e1019e21293c7005e4c348e6806585f25332028c06309ba01445df406380c60f6c05a4063979201461f280b4801b1094211800d00a215040318205278e008c089837b00ca42bc864806706d20a0485e8bc906360f945914065884600342128205278e044c1bd802900c601442a080ff067e42c41b480d300ca2f22033c423001a109410293c702260dec08a802f0046519c03180510a8242bc864836917920f941f38b2316760d5c18d86b3166e42f43b8824480cb0cfc16d901e80c7108c86a8051219a09ac03184250a8200341028015084610949e3811306f600bca338569004643540318de302d20ffc343806521de1f040b2864d0b9a43b475a891d00722182032c76f01fe16fc1798b1680a3003410293c7005e4c32006c423009a003421280511fc201a403787a500ca17e486e4065809a09f420c81710d5e1964250849b090201946388d1700ce426439c90a3214a190421a8689129a21ec46d822f089a0aa42658fc7031642aa033c0ff0682019c86090d721b21904036868921be252c9e588652162134c0be901f01264bea037c06900de427485480150cb21eb4856406f884601340068067004d01b63fa853909fe15ec46a96a680d31694211804d00be3f84006842500a25eec10280b507b6019c84e90991d720c6c1d883791809019e1a081bb2161019686d8341214d003613e842501fe108c1ff90d52142055c7f08039218609c40318365002a22fc4618933123a019487787c1001a08244ec90ea80cb106432c84a1090243cc54e868880c71eb43d790f30cb243ba02fc425026d014686990e30682427a026c349009a43341a190a0809b0d0419f909a801732fc005404b8e9219c201ec37b06264f1a01ccbf9150d008e5349685278d007635087c0802f1e5c919400f817a0b0452996b3093e0bda005d219197e45341a19250800f3b4c00a4003800e0004005800f0046005c01e81670b9a3c0401e8d4f017e059c0018d9501ee13f4141801d1d55000e02580e70c6618bc04a80ab107221f444380031d5601b401c8ed6800718cc316800280970a7c152806f1d5500f670a803d009618cc3168d4f1cee04040b684fd04ca0a0c75582a50456032443c404b9e0239dc0b685cc807b00f470a401d803a393a01ecd4f02aa018c727403984d201a200ec6330c5a09bc15294b114f5005e011804d002e00740c28e00803b059c2e6801d030a39ca00ec1670c6618b413a809d003a0c5c0c280650162059401e8039054a08aca579304807b129c319862f0506193c8a4806d15c602440198e6f053e03dca9c804f04ce360c26194a6803b129c317862d003a00e419782830c9e452410b8215142e30b4019855b0a963494a9c82070cca107201cc1851cd10076073827502ce043425386330c5a0a94116887910fa220c41c801d007209fc6e68a1701ee329c6c14039ab7e392200ec2750c6618bc12c8257067e0b440a3801d03aa077c6c1401d9d06074c6d0401782c2005c699810d02ce17346a5827501d6105401c801d1a8e01b46e68d4101ee00f4695804b00a221cc41685551ace121c1308d6080a3059c2e68d4b02c2105476d4039910621bc76d401d84ea18cc317825904ae0cfc16881471ab2077c695401782c218cc317862d0072039400e805f00a2059c2e680671da209ac00b8f1305ea3c7c72681ab03ee56bc346886f10e221cc14f84c3110621ec9e88b2704b23a9c1168c5f06ae15a42d5406782c2105476d886f10e2220c9e0887b00ce392403e8a7b055a0a7c75184c3164d019e13a8167021a18cc317862d04b2095c19f82d1028e01fca17822b0986019caa1832f087d01fe14f82a500ce01be1978ae280cf3acc0ef8d88802f013c00b856918bd014600e8e0b0e3e384402881931c69014620a826b1a46169401c81610c6618bc2f48edb00a221bc7138883087a53f412c825729fe0cfc1688e1f1af203dcb3e85b50891017e00e806d00be019c037871f1c2101be0368e0700be18cc31682a5045621f441c95c11bf9019e072803902c218cc31681670b9a373407b806700de0a94115887d107257046538d7e80df36440258e4d034e12bc2438f13087a4eb2033c1671b9a03dc2e6806d1d4e36247228d2701ca00e40408873135e086475e405f84e201bc70381670b99007600e826504e209ac063806d00de381c3c38ec4803b0074066806d0aaa0394319862d1c623b140b385cd1b9a3c6407b82a51b5a08ac04a94ac803b18cc31785551c62059c2e68f19082a397c04b805f003a0a0c57184fd053e03dc1088dac803b3c6400e8ec5019e0a9407a8f7a80bf397c0728317065e305400e80cf1ef50136011804d00be019c03f80ac818f09c413a8ea31da20cbc15a8ae2815b055c0318e4880ff008c02f806702ae01b438f806f00c6393420a8edb10e221ec319862d018e3932031c0e500c501be13882751d4d019e026805f00de39bc0368e6904e2019c38f8e7280cf01b473486330c5a0a94115887900ce02c2037c6330c5a04040b685cd1b9a13f4768826505063a8c152822b10f2)) (q (ReplayFast.packedGroup 6 0x3d4633807f00b20fcc5e78b9118164e4438582890dce0c144078ca481eb5dac65487630a6a32843e586d5193a1e242938c3d19360c2407a8ca32f2a4aac652867b0c5e53244bc40f58ec61f2c3c485270c5a1b7c4ad89a1179d03c600a8ca90ec614d465086030a4e310464b8e4b239652243728ca5124a208c9c8898707e62f3c3f28e0d134224f43168b91047e328a077d76b291d03b638a963a81d314bc35940e581ca1ebc3d5900081cb3ff43d6901481bf22b40e481cb03864082041c0df052a0394a35837f01de0fcc0769797104a03a45c5808281df037c07c80e5052a0dfc0c1818b041a05c49b040e581ca03b606f82950316060c9b0837e81cb037c07282950ace4b1c059818b030654441bf875d0e922a0c68389ad29a903a614182ca81cb0a541bf87490ea21dfa071d07f0f5e424a06fc2952de100963e8802481bb16ec2db834a81ab030440140d3801a10ba067c3dd0ebd0326a9a85f0817f5ebc321409f8bb2027a024c92d115650fc3d6885c806712b43a9402d801a0ebc218807d005600b41fe830b10b20dfa016c3af001a19da015c02b0d72539a015c02d019e2f4c00680d30056032401680492dbe033c65b8033188602fc65e40cf8066032402496df005603540678cc717ae334c05f8c4881ab003406980d50dc218b4256803301920124b6f87991fd218044ac83c3001a037433d85830606037c146828b17b22f7c5af87530a22375206fc7cd06d6232cb4489550e162f7a06ec049001a0ae4b30403380925b7c016870f001a1a44b4f8a430e52126423b85230066265206ac0c900925b7c01597cb001a033c06a8bab0de23e746298ce517ba02fc67f40d5819e03243e680492dbe00ac4ac83c32f960a2c3748c5319ca2f74b8d8135002e23c467f40d3870610c2064ca4d17920124b6f8799005625641e18583060603245218c87171619ec61b9523026a31ea068c67b0d2250fc6438935127e096a067c383001a10c2066c6e509620d42024c7991fd25efc3f040318f321f847f4402d801a1c3c37787272f321e643538a230b9d00aebdf80b4801b00342fd802a80270e7403e400d85fe0bf4006878d00721f02006c08d001a26a400382ff05fa0be404d803900921f041d881730d361184b19802d006200cc009829d2f12053a006c2ff05fa00e400640c98e92086a063c7cd1c7102fe1f283a881631fc46fd40298efa00a2056c7a10c2502ae2dd812c813b12dca984099890e1ea204bc70f1605024e0038d848103001c9c6407fac2e135203ec429000e10aa037c129022d01b63e582a080cf1f2438040658f963942031c6510491017e366825e801b04ac006402b85fe0bf401580398b82170c048402b85fe1f04349922702560cd2011c1af0169001e17e803900d2108c3b782f900be001c2128209040a1ae41a580230f8211642508379023600ac8ee8c53178a02d47868f30807300e421291a100c6108ca2a4063800e014201cc4251f96001c0138bc503460be402f8007084a108c01594631aa23c34840402b805600e202fc2050412001c212842305fa0d2c02f806712b2008c28786b91c56060c0c38e2f0f8222f42f284a11abe18346378c4280bf0edc02884e11081014662c87db18b5013e61b838f16f500ae3eb802b072e0e345bc403d96f60e5c5fb403996fa30e41c58bfa8057112c5f9402988ba1a74b79400d8f1a1f02003c00d000e05b42128423030e00a4ab2837d06f61b6414d875d021e00d42bc834a8053081405a84251f96108c102800714d21094014802b0df233c2015c42301fe0814003816d084a31d4534806d25c24c3401580d311665d643144029825e001a006c007025e108c0038187040a29a4a2b800d084a33c4af986f88047173435787c0801b108c9c892e0800f0814003842508460ffc00680510052008c1be87510e9200f43ea86c70d9e5eec06887e90ffe530416f801519e21eb4037834300fa4542014c0690047108c212837b000f018c02884250846008c91e800705f221043a892f7162d001e02884230046109491e806500524b848fe825305f2001c0338b1680530144211802301fe0bf401494c10072519c8998015026a37ec676403985fa03fcbac8209012100a667e89df02e219aa011c06500a20034212842307fe0b94011805f00fe0c24bc288cb11922274027802904963f8499780390e1230aa014c0ff19e205a4a3393c7230615a4014810501a6420404092690b1649ac0e080b481031ebc619891523c612041408090809f3d4c7aa800102ba00ec9c892e119e248240b49467278e0804027834504a2460caa58029020a1d84b74814d27a6420493380990872205a03fc0ff180a00e41408fe119e248240b4946704a60244bac8c868047008c37c407d84d60c740ae865922961ebc1b288bb1d3a237c87f402380a20034212842307fe04dc011806700fa05d48a886591d72452a03ec31d02ba041c1a1806f00fa486c13c836511763a74ae7407d8cb23ae490b406f8f5a1ebc90d8659242d0196006807d23420194037831d177d019602884250846017c5df80391fc233c49e3802f00c901f68d08bc900a2108c212923d00de2efc1c68be280df109421192f70ea2019c4208dc680cf109471686590eed018e2128fca80a3108c212805100ce018c26e80b507d20f941a382f928aa) (q (ReplayFast.packedGroup 6 0x5f0400a405b80b60e245e48e090bd620343c0801511de1b5461b8c73190e398c63d42bd857a267202dc80d0712382416585eb0b4a1e0436a801518e630dc63d97a10a4e180c02d87971246321c486857c859714d463f4299802a0d5c1828aad022a1dec27a80b11bfe5294685427f85020052131c35700a1095e3168769018d080e1ee87d9264108063cd86970f7507f67548c8683f71df436540898d160222049c0931c51076e47f97a083a71c140e2c38d0ed60c1c2374099954a074c04c9294836309cc6a1824482b71b9c3e2413998be158407fca8318010166a2b80ff0f3e1e6400a81bb02b6227c02c96ab101a08ac121822d027208420adc799002a06ec0ad879f03620e9413141bb8b1a08ba0d8c799036200543cf81bb101a08ac129821083771e7cb878ca4836302d43cc815b1006005407f81b1187a04d40dd83e5179d06ee8928599242e1ebc8fe41b1816a20341178359079e47f20adc799002a056c07f879f0f060f0c1f980b5036220340fa822b045e08441ac813504a63a2cb15834e836306c405a415b8f3203fc3cf80152d5202d40ad81b1979e30f465280871935056e406822b045e0844043821282af203464e4101ae2a4b8415c40ff8ea203fc1f796ee81ff1e8464e879915a21e8410c40f9836213e207ac00d297d032e4ef879b0ee616e42e08c1b2caa04bc65640898e1a1bac3be96f32f7a3f84b34975c810f094c38280ca810b04bc104820b004204bc104808504165e4c27e4061860a5a6a002c005011205b42e28005020203cc10582030136052409781850f4a154407c855509de151407f80db010e04646c787291a7e5f344db85a3038a52ec18180f509d6056c20b827f016a01840ab89cb0372461c53f917682af055c5c781350e8903d6394867b2f9a06ec07a8c0f19760bbc5ca41bb84ae07f40fd82011c2e076a07acb8d181d01868ac89d722a500160b680612cee15542ab80f5037606140c381830b8a38ec09796f32ad603bc71784592cc20df40a2932b1006009453686f1059e0a6400280150e8e0aa4138867d2495001663c914524de49d4801924702ae001212fc25f04510b1664b8cc310120852030c5c102da06ec092812f0306061c0c280f50aaa256408d869302960b1403088f50e2a01a41bd8299174e33c47988c52858b03bc15c95e8838f087414241bb830a01f407ac185058a06ec0e3855505965b0c0a28a43024a0fdc15f80f500d20dfa167c6590aaa396c8ee42cb82da1c542e08144858b06ec32c81c72d62077438794ef1a6a55acbf78300837705b40c381830aaa06ec35f894f01dd06ee0b680ef2ad606ecb1b41c7800e0b140e382c9800e1ae45c5875a858b2ed4003816d00563c6a0e3c16d1e3503be0778f1a80ab071c02a42c18e1e030439342b59856201c11642b38daa0512158c59f0c450ab630e861b03410aae16282d92311070e1c481c285535dac68d42a5aed6371a150d76b29810146bb58050853b5dac5184299aed625b2142d76b1c190a0ebb58b3085035dacb8c40b1aed602c213fd76b188109f6bb58d5a84f75dacaaa4279aed6353213bd76b279909cebb596d084e35dacb14426faed628ca136d76b14e5099ebb587c284c35dac516425faed6273a12dd76b27b10966bb58d0284af5dac64c4255aed62faa122d76b1951090ebb58cf8847b5dac56e423baed62b62117d76b18b108b6bb58c2884575dac6844229aed6344210dd76b19150866bb58cea842f5dac5f64215aed63302109d76b19ad0846bb58be2841f5dac1e04201aed62f520fed76b182107eebb58b9883ef5dac5b141f5aed62ec20efd76b17cd076ebb58cc483b3102c1d2830f070212f425f81d7862600d20eac7d30a7a32b20acc1592286054c872415982b21bd20e9c493092a218a0e2c16d03060204b7841c3aed62ec41c38ca8835f25740d740658a4e1c2c30180650e5a1cec0fd41c1896650144c2897d0df61e9a0dfc3992f4906f6bb58b1683771a4cbcc41ad870a0d4c9b59380835735dc1e341a9844e1db43f6418f8dd2321c35e8bc8830318b43cb876d0e5505f644d889882eb05ac3684173843a2ffc2ed853a8287040439240978e1e58fc04b874d04121b5c0a1416f89520ebc03e80c10da604bcbc94169ab76089c371876d05160e2c18388cb11920b341d088ab255a28dcbf6885d0652123c13a898082cb0104a5f8ea5042a53320aec227125a22ac6ee4137826e443482a81c5234d04f63e5813c82ab1c1c0aa415b899e3ffc92c405b8f26016a0aac28b09661f24a9b96e1119e263c399414f951e50b20a6c2f72cc5021609793ff010a157a0a1c4a7020202420a0c0bd103904f618483db0a4e5c4c41d85272871015e23d88b300ae413209dc837114246040d3907a82731d9c3e585270b5d04de63481ad09b504b6a9f91dd0e4504a6080971c823b0f6c2bb4117a3ba10c208acbb3002a2dec1938b8482272f245e88be4821f3b1c2f3410d87120332085c23d00520242084ceef0121027e18593590f021f541bd837f2a22178c36c809f0ff2081a083c28905b903f618587810faa15cc10340fb987a32ac5e78ca5193626d464e40f78c4239ac4ac40f58db20a6c14c844481e30a045c040ef8d261ca203fc0b500b300540778cab0daa14d4bb58c9d193630f46508ca90a4e12cc3e5876301e2) (ReplayFast.packedGroup 6 0x3fc00a80e5800e0f0c20f800d01a60be4072878503ea0b8410d40e5842e2f2407281f708ea5c14a9b872503be233ca528997043e095207fc0c101bb131c31340d3801a005400680c1054a02d420f83c305ca0ad406980dd01de131c16f80510c4a3a52077c28112ce0a3446588cf113a265c9fc80ef100e3362077c229077a0862069c0c1001a0be40de8051083e0ad41ab80b501ba131c06982df27da1894b3a40e597920e2c0fb40e3818208a206ac30b2f51034e10c8c1d072e2e92031c06301a60f5c05a40d381a60f4c05a40d392b20ffc0a2884100b20352031c06312b2034a031c3ff028a018c4ac80d587fe00540dd880d078a086a069c3d117ca0f3462d40998bc6108433a4095840a0fb4006842c80eb01d403dc3ed002501d60a2806380b23962014c5270301002e003841f01a6018c014800b00f60ebc15283df051a0b941c18c2b12ce232c44e93f919b1018e03a806280f70e7413f402980c600a403ac00d001603543008383002a1e141d782b51b160a92031c39d001a002c13f402985f2003400580d5083e001c17282a1073a0ebc646804d044618843e986eb05fe0be400380c90bea598436686370d82079c0cc816700520d2a026c01502260ad2008c39d1919002e00580b50022002c20f8007245a0bfc02693ed01ae18fa026c0d702761ebc1e54043970a086c602883119090046006801480175b04a2b83af083e4e4400392e105fa5f5c00680d50c3a0ecc0d1860107fe00540b7800b0bd2064c0ca85fb002201ec622804d03f221c474e8121027e58941ab90fa802318049c8861d02de005413687830e1e068c1c181e100220afc0b594cb0f0e59dc0828c470e421b740218357177e301460b8c2501c61ad2021cb9f008607e4a9d886f2162407c86c825d21b5004600a939125c21c3c3e882e5070603bc2d895e300ea018c02284a30e3e1aa43278c470c7a00448e184c903f221bc9e5809901c60d5c04a901f19d240fa071cbbf07b2301204cc09906ae2efc5b881071849026692784912499004666d8c4719ba004404c833d06b6460467490d481332a643ab8c168023336c6238cdd15d602649b9882d26e220ac42288531102038c827901900224152071c0e31746311c5a09619118a010c8ca95cb22c5038e7ea8fb91fb6134c7ee409986b62e7c02181f910de21c49e5887b013202547fc85011ff502668349073044a57ba04ac1b3012a4804ae4920280c733742d886c50e3a1c6c0318099188e12745a880e301ca336c19e81b306b6481a03ac4470cf6127457580450dd601d433e8cd119e6392c6724075845630944818cfe808b1c8424f97f080170034beb874f0e825b0409c80d50c02107c9c896c10c3a001ca2b83af02de003497097d70e9e1d0438781a30fa20b941ff8383001606443778637008a158403a80fe82df3154628822f17ee312c6248bc503a630da03ac67b002a4e44005807b032207e43d684c326d221c45ba80751d3a0134590813f0a2a3f3207fd6c1001a5f5c3a0874f01fe169420f9391000e4b84a2b870f01aa18743e8860105ca0e0c0b7800b03221bbc31b81e68323064415440ff98be03fa0c8c27d0e6e0a0a0b7cc5518a2312c2608c4881df1d3c3a093db1cf1035606a841f01de003417c82ff06960e740b7411385aa1eb44b040ef81de05ac20f800703d6001c01140ef883e0e0c077801505f20e741d782b5155a005424e867b0e3e00540288299022505c610d822907ba08ba0b7c3af1922045400a8029155a01448ee8dff06ae5ca2077c41f000e034a073c615002a201c10940a381620052002c20502de05c407782f103b618340c694d50ee600141058201088618a40c4809104ca064400393ed01461a4c0e1925321e248d4804928915424a0407387fc838708141ce8ab081df05c4003820b094a03ba0b7c1c303220814105800502e2535404894130f32539c351862302de131c0ea42f1832201f20e1c4a10322001403e8205031a19fc0e142ef80020dc20eac7730b0607542fa8eed2a721c620c8c19100560bae1758bb4807b00f411742eb840a1084164809285bf18042f1860c838720043ff86cd2cc10646a6a80072cad044602d83ff0386086a025c7730aba081c025819303221bdc08842dd8f2e256a16dc68b0b223f842764203aeea264c53341a58516080a029c2db0676069402942dba21243dc0d3902685b30ad400a42d797860f8c77442d59766341473d8c8c84e72024406808700b62ecc00a82730a6a53bcbe586d517362dec07b875917562d7c5c2862d061206aa0edc5f50825021e04388091765021e04381db101a139400a41db901a13da043c1db16be02d45cd809f16e217d42058b7b0e1e18ec5ca80870c962e92043c4ad0e160314308944f010e203445a8bad002a23f4a0789de813f1f7c1d1809e84e714d45d4405b95a20b54139805b072a202443442d584e60e4c168c80918550b3e17d939e84e709cc02d82cb80b23fa44d480f684e7016c1c983950706087440482732c2e027c5d94273870608742f185db04e630ac81287fb107d016e404805b0712323202dc05b03b70ffc4138ad080b70e541c48b85101a0e2402d8c6d07062f2405e96b70e1e31fc00a8c730f321b5419c801f186e31ec643819d04a617a40ed419f817a17ec097819e80b7203402d838918fe)))) (q (q (ReplayFast.packedGroup 6 0x116636830715d900fe02a805e801318ec23e4003800600243fc94e28013002400187a10f321d4407294248013002400185350f421d043e885f5103e1e64387803f016a598468a863e807f14c404980712f89002600189a30dd614d405a87a10e821f442fa881f0f321c3c0528009007e0ecc3a38081026d00fe37580590e1e083c00581130e46129c56b85228013000c29a87a10e821f442fa881f0f3201f405a81950e8e0722001c7d10a6200243be82070bea000c10e837503b1000e059884100120114375870f00060e0c142800b02261c8c25381430a45000e3e885351fd214c4004877d040e1bac38796611a2a12acb6f85f505b65d241e18601016a011418197cb011a0ffc00581130e460404288847d094e148cabf81290cf6014cb2080db0332374457e826b16b620cc08c84470006022c01f803303fe041c3e6887505161ba4452836b292e232c1698954807f00fc88a905f037245ba045c08b0029023605a87471ba20724040c18516b9011608f80c8801300247f48045010100ce6368c7318f600cc643408b98860d5c60740818bea1864298870f1dda598436284bf097a020429f85650abe1dcc6e1917d1a6a148c770408183320aecb3140459fd21874004870f0a6217d402287730aca01c677696610d8a12f4a9980710a7d011600485f51fd2186430e870f0126157c2988eed2cc21b1425e8c2f008901c60468080807f1ebca148014801314d405a85f501be02cc776966129c612fc25e8619029200240ca80711a2a0b5c0458583007d022e1ba83f480e302d406c863e807f052405a8d150e8e3742004c1490d8a02d4387800b108200ac04582c10a7e0ae457e850506ee2dd4b3e84a72e3a00fc419883d183e3744abf80db04ea0024038891d01e63f7c7eb81a71f8903ce3d78cde81bf05b477685352cc2020436280df1082082c76182c081bf0204a958d8e816714c40919660812f002c04b405780160512011c0b50046015c4018145016a037ca9680f3100602cc70787a513921144106817d02da453c8788047250102cea9680b281bf177440180b502fa200c0a280df100603cc3d289c9041a0544709816d250a4a0c26f90f081bf200c05a80df02fa453a06fc80301e65ac4059c1451392384a050c38108420dfa045d29d058101560db8055205e06d4888405781be015a02fc1df0ad90096b0b8025052a0e9c0a2800b2f8e4b1c06083a702c6062c10e8626804b01647f49457052a0e9c3a386f1059e5aa406b80b5004a048438784d50ace2ffca8887490c46079c6e8814714d2165c046808b08fa066c0cb956300be375405980a1056e1aa20f3c121074e1bc414a862317fe1d74a8882cf0ace4f1c10696b105620234220847902e65bf423f41e18422031410941df876a381207cc22f04362b0c0fa404d8bf602f437e804d03de117c092823701f1075e1308219048a07d41178243005209620e1c1c3045907565d987db03e9074e14e838d0501072e005842c836f01540db81cb20450726898917f037241e20e3cc55027230f20e1c2d1181506ce37e80bd0bf60a4c68e84f8835b14c4a9394e32cc2076c2c48122833b0ebca9385f5025e00140cd4195870617d40e341918dca195203cc30500f101d60c88075179e064e1ce8094832301d47568211030320245f241738622075a0b5cc4318a217ac11741678e924d7c3d14165848608bc10c81650459021e0fa80871721059641a825882c70e9c041410b82ee042a0b0c3070359053e3678164821b0f240864107882a041a007c3b3001d013e027822e829b04e4aa2413b8efa4bf202ac1c900a9027e04f85a08273002c7ce4121874e05ca078c00701e1044e0058a58813b14cc04e410b8ba20dbc35888c6807700ec40b410782c20a5a082c7730a8503fe3e886da81df1f24278406d8c0e01b2073c30905b90306060807c806b5cd42fa94e32cc20ab4bbf819d2cda1b1436c84bd0b86170409280b9029a0b0c01a8231007103962fa89b70a621e040979527077215945ae889681c70ebc2fa812f2efd03060038430806f1e743b8807d0f7a1a8c003803680f30f7403c40b7875e01f2026c1ef046e02dc64140378b7a1b4a006c7cd0a4e053a005c00b0019008e0f58022801b01f4003c0c1001a0a94026841f2f4a0be43c083c305ca04bc01b8051000e396c548867b0146045400a8807020e342a003c04d083e0304097833105fe0be401b810b01ca17d407180072f4a193c2a684371b3a29f416340e5809a107c00392bc81c70be417f804d0182107c0978331006e034c18a810a81a713741fe406b8c5e33fa026c06b07da0304026800d0147028c114404d80d60fb4060800705ca003417c82a50fb606f46468051009a1cdc0448d0a80d7038c17c800d01821f6c5d98c2b072e107c00680c1054a039406980b507860b9400a8ae115ca01ac07782df24921ebc93d40e581c6034c00680c101ca30ac00a82f90182107c0038ae115ca2ecc1cb806b034217d4312406b883e11d4003872505fe0ffc2b480e7234a491492180d702c601acb0e882e81cf030413140e581c600343ed40e3845a0b94003841f018202d400680d305f203fc0718105002a039c072410587860a94028801506ae08ec11e81f5098e0a241378cb31092498c92f91af049a1c94a3a925c81ff03041148601001a) (q (ReplayFast.packedGroup 6 0xb0433d8511008a3334624810b02ee1e2c1ab87e3096a0c943d98b9f02a61f749178a5d0c863342022c28d00061c2c062805505c6143472e824b00890186001824304321e8407480310dde084c0309457245a5f5c160821b158e084405a851100a901863d280bb042203a40188245045e0c141ae82130006068c030821b00d2021c04e839104b101861e7800301aa090c3b3838528a205dc30f88c9119a22a49eb882300c21f8c2e98855027d03a63d0800304860c5c10980e9048a515c91697d70436096c10880b500df0154037873481d308bc108835d07fe1e843d280e903ea009415983f5108103a61828003048612c43e58317053e1ba46be8391045607ec12c401f9352007a072c6e50dbe1b9c0188c53009a2dea06fc3b9033d032e1ab878b04a6340205dc2b30169027629785fb0efa4aac0f78c8301d204bc57f40658bf604bc00180cb012653740324093875e002c69a809281331c3c0059798812f1a2c54895e30b25020e1d7809680df1b7428882c080cb188c7f4405f98e60e3460b403fae8e2f2200fc01f12b100e60458aac803f53bc30097cb0e1e000c1e1803f1d5a02640f18039050a007c018806f00e61b74378805f18f631fc10d8bc9186e31cc14180db0f2e0192039c69113be510c24c97f080df00c4142826d02de01bc02f807500e6046404180b90bd20272041c30900625a84778808317b22efc56482108173233446788231312485439785270322086204ec1050c7206642e1957f01d9007e142826d003e05bc03785fb04f20464039c309017201cc04e8c9a81732f645df8bcf17b608445ee87970ed6149c31688d71152018204ec70b00e632841228c9d181607146524073851a390c612822b0ed60582037cc6718f62f2460281fd18e500e60018ead04da0264a7786012f9600e46338c7b18fe086c6428bc9186e31cc259805b0ed21b7c4578031003e04bc2fd8c87033635f41dc8b8480731e0404c8ead29de1e64be5870f00061f4405c80310dde007c26b812f0bf602740cc8635017601cc0378775066e08cc01c40b98c02130c02f83b9025e065c05c87750b8617044a780ec810709646688bdd194636ac0d5405f8986004c03a805f010609646688bdd194609c46d589510355017e398830900be08ba041c6e10c5a020c122821303560842041c5eb0ed2103c4578ba480eb130c666824319e631445ed84ad0e1636ac38b403fa9de000c311402f81ee53bc1fd80f7016a00bc0d7803e805f02d44ae8408804700bc07b802329de0fea011c0f7005e4fb4011402f9d5a01d45b98751010601a4bd380750dd62dcc020869b029a03eca9a80f714fa037ca6680f10a1200bc5a140df8e5258dc4fe407580d25e9c0d8807501ca03bc07080df003e00c2077c8090053098467d8d0518b633b45d980291855020e03497a700ea1f541c0837b0d8e1b3c176814f029a04b43b987550b46020c0c2818d0886037c07288091659039603481d70459037e6558245193a302c61e8ca51942380c302852701dd020e041845902060a6c06f40e19956091464e8c0b1482328206fc0f703d9020e3ea8cd52cae1a9c3da87b70cf205d407b81ea80d3009416586f317fe409401283a701be0774034808281bf1bcc3788bff0ea200945b9947d298e1d2406f81e901ee0ec42dc802481bf0a541d382cf004a159c4a2814b0b72178206ec0751791036e5e482891709036639a8bce81af1f1c2938797262e5f6a06ac60b048500c60188214808b1c449a64031808a0ffc162803115a20112018cc432f96000c022805b00623ab46368309197236ac65d8cb517a618b40d5407b874603f2022cc97008a01ec05a80d3840a002c6b740cb840a0fc41d781ca80f701ec022c045198501ee03d80cb18da32d46218bd3018a1cd44b88dab05b632f2065c003197101ee64b804528ae330a022c7f1058a01ec05a80450167001c050c39d018101ee022807b014101e63be839d258e0fb4a88870311c20df2022cc6d0fe202cc02280cb181e310c1628cb50016034c5ca86f1076604e465e8079196e26d45e94079996a034c5ca870707ba1e4410a876b071a035403c94310a4a263cbb292d50fee32e405a86011e92043c36c82ce81ab08541ee85e901aa263c95885f281ab1e44bb292d519725b8c05a40d387ba08543b5838d0dce53e4482886b02aa233c2f48cb71972265cb7192d50169032e3ed821481931dcc2fa85310fa61e6c34880cb0f7102ce10a80a1005a1f6a053c0e1039d02863f882c481331c3c3cc8338811f368c67d408d89721bf41b0401382222e44122838f18cd001e0098421011e02cc0468025000e068ca2b80a10132060c0ea96cf109502860098421011e0354059808d004a001ca2b809905b2075406496d50a8e0a8c8f0831d2189023e0df80130842034ca88808d004a09040478ebf048e061c10581a30306001c39482b919aa035c29195e90142029c22b817281a7004c04680250842001c0d1945701a654441238ebf0482082c1048729011e4a8429140c986420b62059c1a328ae0372049d6570da5023600984210591022e1e180128103202462d407d87fe01c601881bb002900c6001803080bf310c62588af18a101569f886732865014e30381770a4e1e24184813d026a0f6ca1e88b1121615fa007c5fb017a08146a9812b001d) (ReplayFast.packedGroup 6 0xc4a9a8d050c5a2f940ad8cd8803f005427b801f00422024001801509ee005c03480870ee606c4017945900461f54312860d1816038401885fb2a6a328c124822723ce47c499a81850312116c86294dd1bda1b248f68047223d0086bd38016803f000c00b802f0c4a1834bd3822d048a086405a822f28ce04d41a99138802f02d400b801f0486086410d8469045d007e00b80b51b1a38cc4048c9d08d230f200bc0030c1a02d41148cfb195633b4646805b021a00c4a9a8d050c5a1da40578080801b202410d400380060054015801e8007000c010803b016a005c0279457008a00340298c2118fe0e3408e88b125625c345ed4053801a013ca2b800b007602d4010805300aa18b43178c852e76321a02ac00d002e013ca2b803b016a00840298c05060a0d5c29380450ec6000c13687890ad21cfc45b94470c460f0c401400d809e01143b19457002e00ec05a80210f12000c61b8c5117ee05dc1c683070a4e181c2eb86bb0d6e0032027c03b00e2000c02780bb0485013e01d80b50042014c0278c3b009e1d8c010803b016a181c29387cb002e1e943a3878900b22034605830500aa1cfc45b88410786511a02ac0170f4a1d1c01d80210ad2000c3118f44809f00ec05a802100a6005c3d28747026a15a400187d1045a091410d876703ca059402c8e150efa18aa00bc03b016a0084001801704860114122807d00a6086c02c807a808b000c121803b016a0084a2b821b00a608ba00bc12f062e00ec05a80210ad21e9400187c70ec620340228abf194231440059457075e020c049813518fe211c5d4830907b60e3c9fd828b002e427c000805d02b244b48a188c9119a09a460c8c610ad621b405340458ec600ec05a80210f1215a43d285270c0e0114a2b808300ca00c44579265009e24944919439026a4f5c4868b851792245c2c0818f1e1a1ebc231879f283e5082022c80d0ec600ec05a80210f1201c409e97a718cd00ee3d281a301a601fc40682110076016410d8245045e0c241ac879f0456008411a82128077091401080030486149c2b4803b03ea084402a87812d56011410d801300c209643b2968b045d0186b55821b0ad21e0412282e9012e08ac39b822e80ab00ec0fa824504220ba414482130e16000c12184b30f96008411681b10a1609640fd822b1d5208ba022c62d0c5e096404b822a8077008400182430a4e1f2c3d280250436084c01d80df047e00c412c862d0dc21d9411780e71342084201dc7a5004a09141168285045e000c12187a5004a086c18387670966008430187890a4e175c0bc817b06ba08f41e283f90d5a22c46a2834d0266084418393a503560944318803a804301843d087a500425f5c159402180aa084c03087d1008a08b43d0852f112617bc18180210006090c10d80b502ee08bc1ed821301aa1c3c3e8821107ea078414681cd0e6a07440f886dd0262029431f40218006090c3d0852f1126086c05a8177045e0f6c0418021042207d407c85fb0e161cd446580310d565c5a02ac0610f421e94001880d00ee02d404e945700aa314461b8bc501ca1cd4624405580c21e8404e922d28ae1e944068077016a011400180551842301460b8bbf061201ba02ac7a128ae002c05a87630f8e1f443c0812f0bde020c181830d004217a42fd80310dca015406d8c73017e2f2408987292e364c9c64397f7015a0af205fc0210bf60ebc09780990a4655fc105819680ab5cfc02a4099825e1e0424f8b6a80430ebc097800b0a5e4f840cd85bb0416008404c894f0e5101560018b9b16be2ea402a87350a22044c3ac409d8f4a01843d0880d00ee02d429780450006302c650889318ce326c04e8b91018a036204ec7a10a5e224c633800319421b9c06c407783465f5c03f4061808a1e9410c8c1d0ec6055c0018ce10432515c069808300ca31ec62580b5174a01dc018404580061d9c030804519c2203464e945701a631ec6258ac7016a0e343c5835707b605dc9f788cb1192233c16688ab27ae24dc4c48957064a1f8c0c8822102a600c404c81ef0cf633943d986df050e1efc321404580c2011405f809c818b1b9436f8031009a328a05fc38d0f421e9400182b3101a02fc42080b51942182c1e1810b0fba036204ec04500c2166c02280610006027405dc80d194102760228061062e1e943878003017600c437780cd06ae0acc40680bf01fe02d463380c500d20274043812d1946089c83440cd986e367c03840bb808a018405d80bf901a326a05dc0610bd601143d087a50daa3fa430081c1010e009461d40458f420184387800328ae3fa4300804518e631fc5e480bb050607045c283232f1d02ee3d094571792000c63f8c3718e65f5c05a922d07861d9c37785fb01320b0433d85110a42147c27a93f1190e23ec52e8779125a32142dd812b0dbe02fa022c7a12fae02d47f48601245a0f0ca2b8ac700c21d9c001838d008a2f6c5e28bd7021605dc06684b30f160d5c13e93ef0bae026446588c90a5a19ec16688ab126e1ecc19287dd0b4a057c917813b0c862f72022c061071a1e84beb80b51fd2180491683c328ae2b1c001943b119623249c393d7008a130c0668c5100ea5c7c2398cf4808b48b41e180612876233441188c9126e4f5c45588cb270e23f444e82cd071a1e84beb80b51fd21804a2b8ac70ece000c01886ef0132))) (q (ReplayFast.packedGroup 6 0x2c00a876307fe0e740128079098e02d416f8625000e00840009231236e03ac3ed8ae515c2316c6158ced17ca2ecc67d830500da0b9c2d385a8804300943ed801f80065be2008c01d0042004400f402384f62ab4207401180061f1c004800b0dd603d4020869b02363e7436686ff1fc21ca47af803916421fbc51f80290bd200bc0028c2b17662f946858cd919da0e5c373828904a61e542338821241a50ec00840058012002c7ce802300561b9c3c8800900163e743e3876b000a339c5ec8cc70512094c41087e7287612cc63d85d519c10016004800b1f3a00145eb8cd300ce149cb308ccc800b21ac3e0800501820e743e78bc8805f000c004803900162f1462d8b7b007a31246258bf710d6183c61b839d0baa025494e8ed91b0d00a60018009007200a462d8b7b1892312c25d8bf68053000c0148c2b00572a545df4029800600243b58305005233b45d98be51a1633642338397081e094c008920c8053000c011940512fa262cbf1860114fa38ac2f34023975a2e6c5af89b51749007e0018021003a380c6118d0518a61e4400f8023005233cc66892c90a4e26a467240298006007c682801d001200a45d58905280a32144be839d0bc602544c58bdd0c024d6c05a4029801200743238dab17ba006c64285d50142062c1534023800600240108c53003e3414611801d004632141c687dd005200ac5d583b30c8e33440188707095a0bbc5ee402b800600740108c2318a600ac0188d05004632141dd88cb0516007c3ee80290f8e3344064870700d65972015c003003e008c00e8d05190a1f74014838d0bd2002400586ef1f3a334467f886b019e28ec672402980060074642838d00123414679827119a2219c0aa8baa8047000c2f48009001634141ce85d517ba025413880b50dde5cbc7ce8bab19a251a467f4021805a002200fc0031a0a002404583dd1909007612c80030012007c1d78021016e030401b820904160bac00e4021800600240df80a2803b1bb43e0801d0211007e001801f045a002401186cd01ea005414e80250041008e001822904221c240048039045e007c116802300521c34133821304565f8c4da899104324f5c51f80cb002900a600186eb001203d428e80a28047007c116802183ea000c11482110e12002401c822f0f22099c10997e305c2264410d93d700420224115402180120e740f99469002a025405a401f8dd60024005822f002603d409c811b0d9a08acbe6821316421fbc0fa8211000608a44da82191e9251a405a40138006002400a84c705390036121822f045a096c12c8219001a1e44316876d0a4e5aec322888e801b000c12f40098006002400f8003001202d40098bcf19560034010809f18ce30f41468023131a326a011c003001a008404f8013173a005461e8bcf0496094c5218ca48043000c0098cab179e002405a83eb048a302c0108c6713ba233c4cb8807002a008c3788c9b0c2a4b5410f81c68047000c0098245179e32ac605802118ce27744658307050a00243b580b507d600345c8820f0dce103c00097750bd212ac78440218006004c605800d19562f3c0048709048a1bcc29b8b9100620a2440384c5002a28fc6514009801a5d9c001801301f6004c0d1807f001a1c3401086f10011008600981a300fe00a40064017898a00c2009c003001a004c00b80210e1a00ac378802300e60512015c003001a004c00b8021028a00a60a686c52cc1008e2fb808c8043000c4048d0a802f000c0098181001a005cbb3800d002e196c01185f50041008e001814480431e742dc83330ee629a42ce401f83b6003200bc0030026003400b8809191a33b466c894118b5005e00b85f50fbd005e00182d10006005c4048cec802f000c4048cd91d52316a009c003001a08440a28013003e1bccb0b81211e92084c117801703860864754822a803f000c0098145001a086c0018211051a08a41ea8709045e1e4418480170456390c129840d082258b200bc6f10e1a00264ef8a4328863e74176849900121c52009c003042207d4174814504520f540068003051208a43e48eed2cc200c411786c509561b3403986e9254a08aa006c003028a26a43d28017002600840068c6700d22e42006c7a5002e007c0098021001a01a440481f48027007c00980231012086413b82110f1e299c146898f25624e0411740238026016c10c8277042208bc32f824b0045004e0018367174e091464e8ca1179e1e3c29386050e121fdc4c8898f26924ac493289dd0062302c0148013256e328c12b8c3c80534ac47788c3c80430a7c0108c6700520e0cbd281b08053000cbd380e100621bbc0a680fa8047290c129822a8043037400f8021043209dc3c7980512ea264c125889d148608ac745822e8043202400fc00319f633b429382291956016c00f8069191a316c3cb8309078a008413d8aef000608a43b58769185608fc682402180060c24114805b2a6a341466c862d0dbe06ac5f2401f800633ec61f8003045232ac1398cfb19da149c00f8c8d004254d4682862d0ed25a2c62d4021800633ec676822900b600c413d88af01721cc442f83c300c5007e0018cfb19da08a4655805b003e00c4457876b2f4e30aa00fc003004632ac2fd95350cc600a200bc003002a02d427b860d002e01a400f822919f632ac676827300b65e9c615876b115e) (q (ReplayFast.packedGroup 6 0x1fac1278adb0096059c5c24019800600340048017186e323400288670dde2e1409c8c73003a321a00bc0090166001600480b50032064c0018009003200b4013800d000218f46468bc90e1200140188017008500160018009155a00345e48c37005a301464680130016000443385fb0dde2e1406882b9049e001200cc003002a00341408009004e02d4005839d0031004e004800b001a086c1ce8013016a009c00cc3ed084d004e004800d0166086a007c003001e004467d8009001a31fc5ed8c51073a090c377972f1752201c00a8095027202d467a94691999003e0048011001a31fc00792c7016a001c1cd400f800600c40088cfb001a31fc5ed87090002090c5d48289098a5e9c610400d801e00c40088367001a008c00a8243000218f4004802d18420e3403a400f80220034004800f040a004c5d4801790a20022009c0030022005c1b3800d0046005400082430dbe1da467d826100120a2c1c78905077617a446586ef005a04e416683a1184233d466692ad055e5a4cb44400f8006004400b8367001a008c00a824319f600245ed800f005a3082007c0030f220e34b678d8a801b000c000800d04521b7c5f2800f016a1cd466c400f8006003400c800900262f941b38017155a219c00a83b3045208140078141044204bc6158357024d004e0018001001a08a436f8017002209ec4b78003001a004c676852f001200641d980010c7a1e04097800b0472006c104820b010a02442898099031633da00dc0090e9a0062009c00300120064000800d04521da400b87970a4e04f400980270e9a30aa00cc003001a2ecc00480390006003466c8229071e0a2c00086df002e0c24316836b11961d2c5f2400d8006005c184836700220984000862d00120c9c1ee8791002a00b40068769003606f40109765001200b41b381bd00021da43b980170612305c5cd8019081e54dc3a785e91bc100864c8898f27a64ac4a1885cb06d9006e00680010dbe1da400b8327002a1e441ee83090c5a002443380310bd612c4b69801b28620dc44c7976517ad006e0048017064e00541b388670002003401884b10dbe00b43c8862d00be00fc3048202801b002400b8327002a1e4400880010c5a0034433803109621b84133802e801b002400b8327002a00b4116877307ba0d9c00880010c7a07d40de80190f3a003200bc22f0036005c00487db005a2fda00dc00300021b7c1b3801100120ffc00b8a4f155a2f144ee801b00a202c40b5816910ce2dea00bc00318b5004e001800907660e3418b800100220a1c4c189c104f6219c05e80572f8e06cc66a40118006000400883670042004c01483170eda0c1c0de802b051600cc1178c5b0a6217d43b9815d119254dc3f98eed002d00ce001801100560a2c010836700520c5c0de830700021db400980090a6217d43b9815d112223244c182af2a6e4e140548171004e066477689c1023200c426881a88057000c010801106ce00ac5d98a89174a00ccbb18b9a8067000c010802b174a2ecc3c7801106ce2a244f489e516f600a418b81bd060e00043b687cd0b8e26444c7892b0a524ac4295836b27de0a44147881502fe076a014c00300260084015801106ce002401681bd17ee30ac60e8b71034a305a009c003005600441b380090026067464840138006004c0088367004204541c78001002a0c1c0248003060e0e3c145889113060abc4e080511dda0d5c01884d1156d008637880090766008401481a3006900861d98033004100d6001802b03b500a600185f50056002405a802700520682019c205006900aebb389a9005500be10182108057000c00a801106ce00040048ab100261b7c0158c5b19b200bc6489773071a2ecc1d98eed006212b45f2870b05dd00be00181ac80571f6c0094011800600240088015098e0a02014c00b0bea5984bbf86cd0256370c2e240118012131c7768010803b51a45e44011800630dc0088305062e32340008009003a02d43b985310bea00840de8b851bce4b5463940218006002c1d984310d72093c0ed401d8012002cb3094e32ece0ae46c78601019219ec2888032802300240168c048003000c00e8011002a00044038d04800300740088009004206fc3ed80008047000c0478c7e8003000c11f8bb318b600241d780150ec632341c780010056038c047802319da149c06380288047000c00a8c8d001200ac071823f1766316c184812f0ec602ac95080228057000c004823f1766323462d8309002a002c05a8ab127f6232c464973b270e4f5c685971f17c9008600e8011004100a646485488043000c3ed8c2b0052323400a802100060e3462d83570006002462d8a5d1a1624445f2402980061f6c01080150ec600241ce802500f2131c5f28bb3003e02d467d82890dce00040038029006206444c2874b19b100a600180b50faa1df409d862701860aaa010c003002a008464881d30fb6000c0108009001600543b18ced00522ecc1d9804d006200ac66c948919f617d4b30977f29a204942ef402b800633b462d8797191a02d409e81db19f500a600180150042324462d8c8d158e1f1c373828b0056000c6768a7d0c4200a2015c0032cc2336425585490006002400588cb2d125cf2014c0030ec61f1ca71808f0056149c45788c9286e00a2015c0030a92316a014c0312f2a342a010c0030012) (ReplayFast.packedGroup 2 0x600140d18011000218f40068009073a001cb67862700160094bd380150026201c0ea82d9022e007c405400d8006002c00a800d0501002e002800100261da4004800b001e0034008863d0c5a1e9401687730136005c6028c37158e0064018828301ae31ec297879d1502)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39191 : (runProg 6 (evenMask 217) (s39191,get4 s39191 0) p39191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h92 h103 h106 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3260 u128 128),(R Z6837 u92 92),(R u1 Z4 1)⟩,⟨(R u78 Z785 78),(R (R Z4194 u87 87) u91 91),(R Z7581 u92 92),(R u78 Z785 78)⟩,⟨Z1612,Z5328,Z1612,Z1612⟩,⟨Z2401,Z6173,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z166 68),Z3495,Z6992,(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),Z4420,Z7779,(R u68 Z1008 68)⟩,⟨Z1818,Z5563,Z1818,Z1818⟩,⟨(R Z2687 u56 56),Z6312,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u68 Z378 68),Z3689,(R Z7180 u77 77),(R u68 Z378 68)⟩,⟨(R Z1229 u87 87),Z4730,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1984,(R (R Z5840 u48 48) u112 112),Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R Z6449 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z624 u14 14),Z3875,(R (R Z7344 u77 77) u92 92),(R Z624 u14 14)⟩,⟨(R Z1499 u77 77),Z5102,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2215,(R Z6038 u77 77),Z2215,Z2215⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6601,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3335,(R Z6901 u77 77),(R u65 Z24 65)⟩,⟨Z864,(R Z4252 u87 87),(R Z7640 u92 92),Z864⟩,⟨Z1635,(R (R Z5390 u48 48) u112 112),Z1635,Z1635⟩,⟨(R (R Z2448 u103 103) u112 112),Z6200,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3546,Z7044,(R u65 Z208 65)⟩,⟨Z1082,(R (R Z4486 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u68 Z1859 68),(R (R Z5625 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,Z6342,Z2706,Z2706⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3735,(R Z7216 u92 92),(R (R Z466 u14 14) u42 42)⟩,⟨Z1305,(R Z4936 u87 87),Z1305,Z1305⟩,⟨(R u120 Z2072 120),Z5882,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6482,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u78 Z704 78),Z3963,Z7424,(R u78 Z704 78)⟩,⟨Z1531,(R Z5145 u103 103),Z1531,Z1531⟩,⟨Z2240,Z6065,Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z6646,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3382,(R Z6922 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,(R Z4314 u91 91),(R Z7690 u92 92),Z911⟩,⟨(R u65 Z1698 65),(R Z5442 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z6233 u77 77),Z2576,Z2576⟩⟩,⟨⟨Z281,Z3586,(R Z7084 u92 92),Z281⟩,⟨Z1123,(R (R Z4624 u48 48) u112 112),Z1123,Z1123⟩,⟨(R Z1919 u103 103),(R (R Z5691 u48 48) u112 112),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2738 117),Z6378,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z523,Z3786,Z7251,Z523⟩,⟨Z1347,Z4997,Z1347,Z1347⟩,⟨(R u106 Z2163 106),Z5973,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2930 121),(R Z6514 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z720,Z4104,Z7459,Z720⟩,⟨Z1548,(R Z5207 u87 87),Z1548,Z1548⟩,⟨(R u106 Z2282 106),(R Z6105 u77 77),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6721,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3428,Z6942,(R u4 Z150 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4368 u91 91),(R Z7728 u92 92),(R (R Z968 u87 87) u91 91)⟩,⟨Z1761,(R Z5500 u91 91),Z1761,Z1761⟩,⟨Z2635,(R Z6278 u77 77),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3639,(R Z7126 u92 92),(R u4 Z340 4)⟩,⟨Z1154,(R (R Z4669 u48 48) u112 112),Z1154,Z1154⟩,⟨Z1959,(R (R Z5789 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u53 Z2759 53),Z6412,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3809,Z7290,(R u4 Z563 4)⟩,⟨Z1418,(R Z5070 u87 87),Z1418,Z1418⟩,⟨(R u106 Z2185 106),Z6001,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2946,Z6545,Z2946,Z2946⟩⟩,⟨⟨Z749,(R Z4146 u103 103),(R Z7519 u92 92),Z749⟩,⟨Z1568,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1568,Z1568⟩,⟨(R Z2344 u77 77),Z6134,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u64 Z3174 64),Z6793,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3268 64),Z6853,(R u1 Z11 1)⟩,⟨(R u78 Z796 78),(R Z4206 u87 87),Z7588,(R u78 Z796 78)⟩,⟨Z1617,Z5339,Z1617,Z1617⟩,⟨Z2415,Z6178,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z170 68),Z3503,Z7003,(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),(R (R Z4442 u48 48) u112 112),Z7794,(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),(R (R Z5569 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2692 u56 56),Z6317,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z3696,Z7189,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z4907,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1998,(R (R Z5845 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z6456,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3879,(R Z7359 u77 77),(R u78 Z692 78)⟩,⟨Z1504,Z5113,Z1504,Z1504⟩,⟨Z2221,Z6045,Z2221,Z2221⟩,⟨(R u57 Z3002 57),Z6610,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z6905,(R u65 Z28 65)⟩,⟨Z885,Z4260,Z7645,Z885⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5401 u48 48) u112 112),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6206,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩⟩,⟨⟨Z228,Z3563,Z7048,Z228⟩,⟨Z1093,Z4494,Z1093,Z1093⟩,⟨(R u68 Z1864 68),(R (R Z5636 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,Z6354,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z478 78),Z3741,Z7224,(R u78 Z478 78)⟩,⟨Z1313,Z4947,Z1313,Z1313⟩,⟨(R u57 Z2097 57),Z5914,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z6493 u92 92),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨Z708,Z4058,(R Z7437 u92 92),Z708⟩,⟨Z1535,(R (R Z5165 u48 48) u112 112),Z1535,Z1535⟩,⟨Z2252,Z6074,Z2252,Z2252⟩,⟨Z3068,Z6666,Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z88,Z3388,(R Z6927 u77 77),Z88⟩,⟨Z916,(R (R Z4326 u91 91) u103 103),(R Z7694 u92 92),Z916⟩,⟨Z1724,(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),Z1724,Z1724⟩,⟨Z2598,(R Z6241 u77 77),Z2598,Z2598⟩⟩,⟨⟨Z303,Z3593,(R Z7096 u92 92),Z303⟩,⟨Z1127,(R (R Z4652 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1933,(R Z5722 u103 103),Z1933,Z1933⟩,⟨(R u117 Z2742 117),Z6386,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z541,Z3792,Z7255,Z541⟩,⟨Z1358,Z5024,Z1358,Z1358⟩,⟨(R u106 Z2169 106),Z5978,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2934 121),(R Z6524 u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,Z4118,Z7483,Z724⟩,⟨Z1556,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1556,Z1556⟩,⟨Z2299,Z6112,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6734,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3446,(R Z6948 u92 92),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R Z4380 u103 103),Z7736,(R u4 Z976 4)⟩,⟨Z1787,Z5519,Z1787,Z1787⟩,⟨Z2646,Z6293,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z347 4),Z3645,Z7137,(R u4 Z347 4)⟩,⟨Z1184,Z4674,Z1184,Z1184⟩,⟨Z1965,(R (R Z5799 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6418,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3835,(R Z7297 u77 77),(R u68 Z577 68)⟩,⟨Z1450,Z5074,Z1450,Z1450⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z6550,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z753 u77 77),(R (R Z4163 u48 48) u112 112),Z7531,(R Z753 u77 77)⟩,⟨Z1572,(R Z5302 u87 87),Z1572,Z1572⟩,⟨Z2348,Z6141,Z2348,Z2348⟩,⟨(R Z3206 u128 128),Z6809,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z6869,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4228 u48 48) u87 87) u112 112),Z7594,(R u1 Z814 1)⟩,⟨(R u64 Z1621 64),Z5361,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2419,Z6185,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z174 68),Z3530,Z7028,(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),Z4450,Z7821,(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2697 120),Z6328,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3722,Z7193,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z4919,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,(R (R Z5852 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6462,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3883,(R Z7389 u77 77),(R u78 Z696 78)⟩,⟨Z1511,(R (R Z5120 u48 48) u112 112),Z1511,Z1511⟩,⟨Z2225,Z6053,Z2225,Z2225⟩,⟨(R u57 Z3012 57),Z6621,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z6909,(R u65 Z32 65)⟩,⟨Z891,(R (R Z4288 u48 48) u112 112),Z7649,Z891⟩,⟨(R (R Z1658 u92 92) u128 128),Z5411,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6213,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3574,(R (R Z7057 u77 77) u92 92),(R Z254 u14 14)⟩,⟨Z1103,(R Z4524 u103 103),Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z5646,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6362,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z493,Z3756,(R Z7238 u92 92),Z493⟩,⟨(R Z1335 u92 92),Z4967,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5958,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),(R Z6500 u92 92),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z712,Z4072,(R Z7442 u92 92),Z712⟩,⟨Z1539,(R (R Z5176 u48 48) u112 112),Z1539,Z1539⟩,⟨(R Z2266 u42 42),Z6085,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3072,Z6689,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3415,Z6933,(R u4 (R u1 Z92 1) 4)⟩,⟨Z928,(R (R (R Z4344 u48 48) u91 91) u112 112),(R Z7701 u92 92),Z928⟩,⟨(R Z1738 u42 42),(R (R (R Z5481 u48 48) u91 91) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2605,(R (R Z6250 u77 77) u92 92),Z2605,Z2605⟩⟩,⟨⟨(R Z328 u87 87),Z3613,Z7108,(R Z328 u87 87)⟩,⟨Z1135,(R (R Z4661 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1942,(R (R (R Z5732 u48 48) u103 103) u112 112),Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z6401,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,Z3797,Z7263,Z546⟩,⟨Z1367,(R (R Z5039 u48 48) u112 112),Z1367,Z1367⟩,⟨(R u106 Z2175 106),(R Z5986 u92 92),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2938 121),Z6534,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z731,Z4127,Z7494,Z731⟩,⟨Z1560,(R Z5246 u87 87),Z1560,Z1560⟩,⟨Z2318,Z6118,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6760,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3470,Z6956,(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z4398,Z7746,(R u4 Z984 4)⟩,⟨Z1791,(R Z5534 u103 103),Z1791,Z1791⟩,⟨Z2658,Z6298,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z361 68),Z3671,Z7142,(R u68 Z361 68)⟩,⟨(R Z1208 u56 56),Z4692,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6428,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3841,(R Z7303 u77 77),(R u68 Z590 68)⟩,⟨Z1472,(R (R Z5081 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2195,Z6021,Z2195,Z2195⟩,⟨(R u121 Z2974 121),Z6561,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,Z4170,Z7558,Z758⟩,⟨Z1589,(R Z5312 u87 87),Z1589,Z1589⟩,⟨(R u106 Z2379 106),Z6153,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3211,Z6825,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z6886,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4244 u87 87),Z7601,(R u65 Z849 65)⟩,⟨(R u64 Z1625 64),(R Z5368 u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2439,Z6193,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z186 1),Z3538,Z7039,(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4466,Z7846,(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5596,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2701,Z6337,Z2701,Z2701⟩⟩,⟨⟨Z440,Z3729,Z7199,Z440⟩,⟨Z1293,(R (R (R Z4930 u48 48) u87 87) u112 112),Z1293,Z1293⟩,⟨(R (R Z2054 u48 48) u56 56),Z5862,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u120 Z2897 120),Z6473,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z3887,Z7402,(R u78 (R Z700 u77 77) 78)⟩,⟨Z1527,Z5136,Z1527,Z1527⟩,⟨Z2236,(R Z6060 u92 92),Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z6638,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3375,(R Z6917 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,Z4296,Z7663,Z901⟩,⟨(R u1 Z1674 1),(R Z5429 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6222,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3581,Z7076,(R u78 Z268 78)⟩,⟨Z1115,(R Z4552 u103 103),Z1115,Z1115⟩,⟨(R u117 Z1905 117),(R (R Z5680 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2732 53),Z6370,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z515,Z3780,(R Z7245 u92 92),Z515⟩,⟨Z1339,Z4977,Z1339,Z1339⟩,⟨(R u121 Z2123 121),(R Z5966 u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z6508 u92 92),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z716,(R (R Z4095 u48 48) u112 112),Z7454,Z716⟩,⟨(R u78 Z1543 78),Z5186,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u106 Z2271 106),Z6093,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3099 u128 128),Z6716,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3422,Z6937,(R u68 (R u65 Z118 65) 68)⟩,⟨Z941,(R Z4358 u91 91),(R Z7708 u92 92),Z941⟩,⟨(R u106 Z1746 106),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2611,(R Z6262 u77 77),Z2611,Z2611⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z3632,(R Z7121 u92 92),(R (R Z333 u87 87) u103 103)⟩,⟨Z1140,(R (R Z4665 u48 48) u112 112),Z1140,Z1140⟩,⟨Z1951,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2751 117),(R Z6406 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3803,Z7279,(R u4 Z555 4)⟩,⟨Z1401,Z5048,Z1401,Z1401⟩,⟨(R u106 Z2180 106),Z5993,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2942 121),Z6538,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4136,(R Z7512 u92 92),Z739⟩,⟨Z1564,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1564,Z1564⟩,⟨Z2322,(R Z6126 u92 92),Z2322,Z2322⟩,⟨(R u64 Z3170 64),Z6779,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3488,(R Z6982 u92 92),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),Z4412,Z7757,(R u4 Z990 4)⟩,⟨(R Z1814 u103 103),(R Z5540 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,(R Z6306 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z371 68),Z3682,(R Z7176 u77 77),(R u68 Z371 68)⟩,⟨(R u120 Z1223 120),Z4706,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1975,(R (R Z5821 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u117 Z2787 117),Z6438,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z618,Z3866,(R (R Z7321 u77 77) u92 92),Z618⟩,⟨Z1495,(R Z5088 u91 91),Z1495,Z1495⟩,⟨Z2204,Z6033,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6578,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4184,Z7576,(R (R Z781 u14 14) u48 48)⟩,⟨(R Z1603 u87 87),(R Z5322 u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u78 Z2384 78),Z6161,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3256,(R Z6832 u92 92),Z3256,Z3256⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3261 u128 128),Z6844,(R u1 Z5 1)⟩,⟨(R u78 Z786 78),(R Z4198 u87 87),(R Z7582 u92 92),(R u78 Z786 78)⟩,⟨(R u64 Z1613 64),(R Z5329 u103 103),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2412,Z6174,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z167 68),Z3498,Z6996,(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),Z4422,Z7784,(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),Z5564,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2689 u56 56),Z6313,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z379 68),Z3690,(R Z7181 u77 77),(R u68 Z379 68)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨Z1986,(R (R Z5841 u48 48) u112 112),Z1986,Z1986⟩,⟨(R u53 Z2818 53),(R Z6450 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3876,(R Z7353 u77 77),(R u78 Z689 78)⟩,⟨Z1500,(R Z5104 u103 103),Z1500,Z1500⟩,⟨Z2216,Z6041,Z2216,Z2216⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3337,Z6902,(R u65 Z25 65)⟩,⟨Z869,(R Z4254 u91 91),(R Z7641 u92 92),Z869⟩,⟨Z1640,(R (R Z5397 u48 48) u112 112),Z1640,Z1640⟩,⟨(R (R Z2449 u103 103) u112 112),Z6201,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3547,Z7045,(R u65 Z213 65)⟩,⟨Z1087,(R (R Z4488 u48 48) u112 112),Z1087,Z1087⟩,⟨(R u68 Z1860 68),(R (R Z5632 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,Z6349,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z472 78),Z3737,Z7217,(R u78 Z472 78)⟩,⟨Z1310,Z4938,Z1310,Z1310⟩,⟨(R (R Z2078 u103 103) u112 112),Z5886,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6484,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z705,Z4050,Z7431,Z705⟩,⟨(R u78 Z1532 78),(R Z5146 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨(R u121 Z3039 121),Z6654,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3384,(R Z6923 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,(R Z4318 u91 91),(R Z7691 u92 92),Z913⟩,⟨(R u65 Z1700 65),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z6234 u77 77),Z2581,Z2581⟩⟩,⟨⟨Z289,Z3587,Z7086,Z289⟩,⟨Z1124,Z4626,Z1124,Z1124⟩,⟨Z1924,(R (R Z5692 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z6380,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z526,Z3787,Z7252,Z526⟩,⟨Z1349,Z5000,Z1349,Z1349⟩,⟨(R u106 Z2164 106),Z5974,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2931 121),(R Z6518 u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z721,Z4112,Z7468,Z721⟩,⟨Z1553,(R (R Z5208 u87 87) u91 91),Z1553,Z1553⟩,⟨(R u106 Z2284 106),(R Z6106 u77 77),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6725,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3430,Z6943,(R u4 Z151 4)⟩,⟨(R (R Z969 u87 87) u91 91),Z4370,(R Z7730 u92 92),(R (R Z969 u87 87) u91 91)⟩,⟨Z1765,(R Z5507 u91 91),Z1765,Z1765⟩,⟨Z2639,(R Z6282 u77 77),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3641,Z7128,(R u4 Z341 4)⟩,⟨Z1155,(R (R Z4670 u48 48) u112 112),Z1155,Z1155⟩,⟨Z1961,Z5794,Z1961,Z1961⟩,⟨(R u53 Z2760 53),Z6414,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3823,(R Z7294 u77 77),(R u4 Z564 4)⟩,⟨Z1419,(R Z5071 u87 87),Z1419,Z1419⟩,⟨(R u106 Z2186 106),Z6002,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2947 57),Z6546,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z750,Z4154,Z7522,Z750⟩,⟨Z1569,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1569,Z1569⟩,⟨(R Z2345 u77 77),Z6136,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3175,Z6797,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3271 64),Z6860,(R u1 Z12 1)⟩,⟨(R u78 Z798 78),(R Z4218 u87 87),Z7589,(R u78 Z798 78)⟩,⟨Z1618,(R (R Z5345 u48 48) u112 112),Z1618,Z1618⟩,⟨Z2416,Z6181,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z171 68),Z3505,Z7004,(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R (R Z4444 u48 48) u112 112),Z7805,(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),(R (R Z5570 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2693 120),Z6318,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3718,Z7190,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z4909,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2001,(R (R Z5846 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u53 Z2822 53),Z6458,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3880,(R Z7360 u77 77),(R u78 Z693 78)⟩,⟨Z1505,Z5114,Z1505,Z1505⟩,⟨Z2222,Z6046,Z2222,Z2222⟩,⟨(R u57 Z3003 57),Z6614,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R Z6906 u92 92),(R u65 Z29 65)⟩,⟨Z887,Z4262,Z7646,Z887⟩,⟨(R (R Z1655 u92 92) u128 128),(R (R Z5402 u48 48) u112 112),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2507,Z6208,Z2507,Z2507⟩⟩,⟨⟨(R Z249 u14 14),Z3566,Z7049,(R Z249 u14 14)⟩,⟨Z1095,Z4508,Z1095,Z1095⟩,⟨Z1871,(R (R Z5637 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R Z6357 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3743,Z7225,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1319,Z4950,Z1319,Z1319⟩,⟨(R u57 Z2099 57),Z5953,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u120 Z2911 120) u128 128),(R Z6494 u92 92),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z709,Z4060,(R Z7438 u92 92),Z709⟩,⟨(R u78 Z1536 78),(R (R Z5172 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6078,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u64 Z3069 64),Z6678,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3390,(R Z6928 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R (R Z4328 u91 91) u103 103),(R Z7695 u92 92),Z917⟩,⟨(R Z1734 u42 42),(R (R (R Z5474 u48 48) u91 91) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2600,(R Z6242 u77 77),Z2600,Z2600⟩⟩,⟨⟨Z304,Z3594,Z7097,Z304⟩,⟨Z1128,(R (R Z4653 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1935,(R Z5723 u103 103),Z1935,Z1935⟩,⟨(R u117 Z2743 117),Z6390,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3793,Z7260,(R Z543 u91 91)⟩,⟨Z1363,(R (R Z5029 u48 48) u112 112),Z1363,Z1363⟩,⟨(R u106 Z2171 106),Z5981,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2935 121),(R Z6525 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z725,(R Z4122 u87 87),(R Z7490 u92 92),Z725⟩,⟨Z1557,(R Z5232 u87 87),Z1557,Z1557⟩,⟨Z2302,Z6113,Z2302,Z2302⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6751,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3462,Z6949,(R u4 Z155 4)⟩,⟨(R u4 Z978 4),Z4390,Z7738,(R u4 Z978 4)⟩,⟨Z1788,Z5520,Z1788,Z1788⟩,⟨Z2647,Z6294,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z351 4),Z3647,Z7138,(R u4 Z351 4)⟩,⟨Z1185,Z4682,Z1185,Z1185⟩,⟨Z1968,(R (R Z5800 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6422,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3837,(R Z7298 u77 77),(R u68 Z581 68)⟩,⟨Z1469,Z5075,Z1469,Z1469⟩,⟨Z2190,Z6014,Z2190,Z2190⟩,⟨(R u57 Z2953 57),Z6553,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4164 u48 48) u112 112),Z7536,(R Z754 u77 77)⟩,⟨Z1573,(R Z5305 u87 87),Z1573,Z1573⟩,⟨Z2356,Z6142,Z2356,Z2356⟩,⟨(R Z3207 u128 128),Z6819,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,Z6871,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4230 u87 87),Z7595,(R u65 Z840 65)⟩,⟨(R u64 Z1622 64),(R Z5364 u103 103),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2420,Z6186,Z2420,Z2420⟩⟩,⟨⟨Z175,Z3531,Z7029,Z175⟩,⟨(R u117 Z1056 117),Z4452,Z7825,(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z5584,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2698 120),Z6329,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3725,Z7194,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z4921 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2051 u48 48) u56 56),Z5854,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 Z2891 120),Z6465,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z697 78),Z3884,(R Z7392 u77 77),(R u78 Z697 78)⟩,⟨Z1513,Z5126,Z1513,Z1513⟩,⟨Z2226,Z6054,Z2226,Z2226⟩,⟨(R u57 Z3013 57),Z6622,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z6910,(R u65 Z33 65)⟩,⟨Z892,Z4290,Z7650,Z892⟩,⟨Z1659,Z5416,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6214,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3575,(R Z7071 u92 92),(R u78 Z262 78)⟩,⟨Z1107,(R (R (R Z4528 u48 48) u103 103) u112 112),Z1107,Z1107⟩,⟨(R u53 Z1885 53),Z5652,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),Z6365,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z503,Z3763,(R Z7239 u92 92),Z503⟩,⟨(R Z1336 u92 92),(R (R Z4972 u48 48) u112 112),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5961,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2919 57),(R Z6501 u92 92),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z713,(R Z4080 u103 103),Z7444,Z713⟩,⟨(R u78 Z1540 78),(R (R Z5177 u48 48) u112 112),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2267 u48 48),Z6086,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3076,Z6690,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3417,Z6934,(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,(R Z4346 u91 91),(R Z7702 u92 92),Z935⟩,⟨(R u106 Z1740 106),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2607,(R Z6253 u77 77),Z2607,Z2607⟩⟩,⟨⟨(R Z329 u103 103),Z3617,(R Z7118 u92 92),(R Z329 u103 103)⟩,⟨Z1136,(R (R Z4662 u48 48) u112 112),Z1136,Z1136⟩,⟨Z1945,(R (R (R Z5733 u48 48) u103 103) u112 112),Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z6402,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3799,Z7268,(R u4 Z548 4)⟩,⟨Z1395,(R (R Z5040 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u106 Z2176 106),(R Z5988 u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2939 121),Z6535,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z736,Z4128,(R Z7501 u92 92),Z736⟩,⟨Z1561,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1561,Z1561⟩,⟨Z2319,Z6121,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6761,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3471,(R Z6960 u92 92),(R u68 Z159 68)⟩,⟨(R u4 Z986 4),Z4402,Z7751,(R u4 Z986 4)⟩,⟨Z1799,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1799,Z1799⟩,⟨Z2660,Z6301,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z365 68),Z3674,Z7143,(R u68 Z365 68)⟩,⟨Z1219,Z4700,Z1219,Z1219⟩,⟨Z1972,(R (R Z5817 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u117 Z2784 117),Z6429,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z595 u92 92),Z3854,(R Z7304 u77 77),(R Z595 u92 92)⟩,⟨Z1473,Z5082,Z1473,Z1473⟩,⟨Z2196,Z6022,Z2196,Z2196⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6562,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z766,Z4172,Z7562,Z766⟩,⟨Z1595,(R Z5313 u91 91),Z1595,Z1595⟩,⟨(R u106 Z2380 106),Z6154,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3220 64),Z6826,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6887,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4246 u87 87),Z7603,(R u65 Z851 65)⟩,⟨(R u64 Z1626 64),(R Z5371 u103 103),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2440,Z6194,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z188 1),Z3539,Z7040,(R u1 Z188 1)⟩,⟨(R u117 Z1069 117),Z4468,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R (R (R Z5601 u48 48) u103 103) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2703 120),Z6338,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z461 u14 14),Z3730,Z7202,(R Z461 u14 14)⟩,⟨Z1299,(R Z4931 u87 87),Z1299,Z1299⟩,⟨(R (R Z2055 u48 48) u56 56),Z5867,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 Z2898 120),Z6474,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z3890,(R Z7412 u92 92),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1528,(R (R (R Z5141 u48 48) u103 103) u112 112),Z1528,Z1528⟩,⟨Z2237,Z6061,Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z6642,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3376,(R Z6919 u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨Z903,Z4302,Z7674,Z903⟩,⟨Z1680,(R Z5430 u91 91),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6224,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3582,Z7077,(R u78 Z269 78)⟩,⟨Z1116,(R (R Z4596 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u117 Z1907 117),(R (R Z5687 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),Z6372,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z517,Z3782,Z7248,Z517⟩,⟨(R Z1340 u92 92),Z4978,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2125 121),Z5969,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z6510 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z717,(R (R Z4096 u48 48) u112 112),Z7455,Z717⟩,⟨Z1544,Z5191,Z1544,Z1544⟩,⟨(R u106 Z2272 106),Z6094,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6717,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3424,Z6938,(R u4 Z144 4)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4362 u91 91),(R Z7719 u92 92),(R (R Z964 u87 87) u91 91)⟩,⟨(R u106 Z1749 106),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2613,(R Z6266 u77 77),Z2613,Z2613⟩⟩,⟨⟨Z334,Z3633,(R Z7122 u92 92),Z334⟩,⟨Z1146,(R (R Z4666 u48 48) u112 112),Z1146,Z1146⟩,⟨Z1952,(R Z5741 u103 103),Z1952,Z1952⟩,⟨(R u117 Z2752 117),(R Z6408 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3805,Z7280,(R u4 Z557 4)⟩,⟨Z1403,(R (R Z5058 u87 87) u91 91),Z1403,Z1403⟩,⟨(R u106 Z2182 106),Z5994,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2943 121),Z6541,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z740,Z4138,(R Z7513 u92 92),Z740⟩,⟨Z1565,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1565,Z1565⟩,⟨Z2323,Z6129,Z2323,Z2323⟩,⟨(R u64 Z3171 64),Z6786,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3489,(R Z6983 u92 92),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),Z4414,Z7760,(R u68 Z999 68)⟩,⟨Z1815,(R (R Z5552 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2666,(R Z6308 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3683,(R (R Z7177 u77 77) u92 92),(R u68 Z372 68)⟩,⟨(R u120 Z1224 120),Z4708,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1976,(R (R Z5822 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u117 Z2788 117),Z6440,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z619,Z3868,(R Z7322 u77 77),Z619⟩,⟨(R Z1496 u77 77),(R (R (R Z5095 u48 48) u91 91) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2207,Z6034,Z2207,Z2207⟩,⟨(R u121 Z2979 121),Z6581,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4186,(R Z7578 u92 92),(R (R Z782 u14 14) u48 48)⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5325 u91 91),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6162,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3257,(R Z6833 u92 92),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z6845,(R u1 Z8 1)⟩,⟨(R u78 Z787 78),(R Z4202 u87 87),(R Z7584 u92 92),(R u78 Z787 78)⟩,⟨Z1614,(R (R Z5333 u48 48) u112 112),Z1614,Z1614⟩,⟨Z2413,Z6176,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z168 68),Z3500,Z6998,(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R Z4426 u103 103),Z7788,(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R (R Z5566 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z6314,Z2690,Z2690⟩⟩,⟨⟨Z387,Z3691,(R Z7184 u77 77),Z387⟩,⟨(R u57 Z1239 57),(R Z4904 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1990,(R (R Z5842 u48 48) u112 112),Z1990,Z1990⟩,⟨(R u53 Z2819 53),Z6453,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3877,(R Z7357 u77 77),(R u78 Z690 78)⟩,⟨Z1501,(R (R Z5108 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2217,Z6042,Z2217,Z2217⟩,⟨(R u57 Z3000 57),Z6606,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3339,Z6903,(R u65 Z26 65)⟩,⟨Z875,(R Z4256 u91 91),Z7643,Z875⟩,⟨Z1646,(R (R Z5398 u48 48) u112 112),Z1646,Z1646⟩,⟨(R Z2450 u112 112),Z6202,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3548,Z7046,(R u65 Z214 65)⟩,⟨Z1088,Z4490,Z1088,Z1088⟩,⟨(R u68 Z1862 68),(R (R Z5633 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2709 120),Z6350,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3738,Z7218,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1311,(R (R Z4945 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2083,Z5894,Z2083,Z2083⟩,⟨(R u120 Z2908 120),Z6485,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z706,Z4052,(R Z7434 u92 92),Z706⟩,⟨Z1533,(R (R Z5158 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2242,Z6069,Z2242,Z2242⟩,⟨Z3052,Z6658,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3385,(R Z6924 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z4320 u91 91),(R Z7692 u92 92),Z914⟩,⟨Z1706,(R Z5449 u91 91),Z1706,Z1706⟩,⟨Z2582,(R Z6237 u77 77),Z2582,Z2582⟩⟩,⟨⟨Z301,Z3589,Z7092,Z301⟩,⟨Z1125,Z4630,Z1125,Z1125⟩,⟨Z1929,Z5696,Z1929,Z1929⟩,⟨(R u117 Z2740 117),Z6381,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z532,Z3789,Z7253,Z532⟩,⟨Z1350,(R (R (R Z5005 u48 48) u103 103) u112 112),Z1350,Z1350⟩,⟨(R u106 Z2166 106),Z5976,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2932 121),(R Z6521 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z722,Z4114,Z7469,Z722⟩,⟨Z1554,(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),Z1554,Z1554⟩,⟨(R Z2293 u112 112),Z6109,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3105,Z6726,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3441,Z6946,(R u4 Z152 4)⟩,⟨Z970,Z4372,Z7733,Z970⟩,⟨Z1770,(R Z5508 u91 91),Z1770,Z1770⟩,⟨Z2644,(R Z6285 u77 77),Z2644,Z2644⟩⟩,⟨⟨(R u4 Z345 4),Z3642,Z7132,(R u4 Z345 4)⟩,⟨Z1182,(R (R Z4671 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1962,(R (R Z5796 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u53 Z2761 53),Z6416,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3830,(R Z7295 u77 77),(R u4 Z566 4)⟩,⟨Z1420,(R Z5072 u87 87),Z1420,Z1420⟩,⟨(R u106 Z2187 106),Z6006,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2948 57),Z6548,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z751,(R (R Z4161 u48 48) u112 112),Z7527,Z751⟩,⟨Z1570,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1570,Z1570⟩,⟨(R Z2346 u77 77),Z6137,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3183,Z6803,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3277 64),Z6863,(R u1 Z13 1)⟩,⟨(R Z809 u112 112),(R Z4222 u87 87),Z7590,(R Z809 u112 112)⟩,⟨(R u64 Z1619 64),Z5351,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2417,Z6182,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z172 68),Z3506,Z7006,(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),Z4446,Z7812,(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R (R Z5571 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z6322,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),Z3719,(R Z7191 u92 92),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z4914 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2002,(R (R Z5850 u48 48) u112 112),Z2002,Z2002⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6460,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z694 78),Z3881,(R Z7365 u77 77),(R u78 Z694 78)⟩,⟨Z1507,Z5115,Z1507,Z1507⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z6617,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z6907,(R u65 Z30 65)⟩,⟨Z888,(R Z4270 u103 103),Z7647,Z888⟩,⟨(R Z1656 u128 128),Z5403,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6210,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3568,Z7051,(R Z250 u14 14)⟩,⟨Z1098,Z4510,Z1098,Z1098⟩,⟨(R u53 Z1874 53),Z5638,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2723 53),(R Z6358 u92 92),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3749,Z7228,(R u106 Z482 106)⟩,⟨Z1322,(R Z4954 u91 91),Z1322,Z1322⟩,⟨(R u57 Z2100 57),Z5954,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2916 57),(R Z6496 u92 92),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z710,(R Z4062 u91 91),(R Z7439 u92 92),Z710⟩,⟨Z1537,(R (R Z5173 u48 48) u112 112),Z1537,Z1537⟩,⟨(R (R Z2264 u42 42) u48 48),Z6081,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u64 Z3070 64),Z6681,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3412,(R Z6929 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨Z922,(R (R (R Z4342 u48 48) u91 91) u112 112),(R Z7699 u92 92),Z922⟩,⟨Z1735,(R Z5476 u91 91),Z1735,Z1735⟩,⟨Z2601,(R Z6245 u77 77),Z2601,Z2601⟩⟩,⟨⟨Z306,Z3595,Z7098,Z306⟩,⟨Z1132,(R (R Z4654 u48 48) u112 112),Z1132,Z1132⟩,⟨Z1937,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6393,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3794,Z7261,(R Z544 u91 91)⟩,⟨Z1364,(R (R Z5036 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u106 Z2173 106),Z5982,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),(R Z6526 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z729,(R Z4124 u87 87),Z7491,Z729⟩,⟨Z1558,(R Z5234 u87 87),Z1558,Z1558⟩,⟨Z2306,Z6114,Z2306,Z2306⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6753 u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3465,Z6951,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R (R Z4394 u48 48) u112 112),Z7739,(R u4 Z980 4)⟩,⟨Z1789,(R (R Z5525 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2648,Z6296,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z352 4),Z3649,Z7139,(R u4 Z352 4)⟩,⟨Z1203,Z4686,Z1203,Z1203⟩,⟨Z1969,(R (R Z5801 u48 48) u112 112),Z1969,Z1969⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6424,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3839,(R Z7299 u77 77),(R u68 Z583 68)⟩,⟨Z1470,(R Z5077 u103 103),Z1470,Z1470⟩,⟨Z2193,Z6018,Z2193,Z2193⟩,⟨(R u57 Z2955 57),Z6554,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z755 u77 77),Z4166,Z7549,(R Z755 u77 77)⟩,⟨Z1582,(R Z5310 u87 87),Z1582,Z1582⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6146,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3208 u128 128),Z6821,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3321,Z6876,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4234 u87 87),Z7597,(R u65 Z843 65)⟩,⟨Z1623,(R Z5365 u103 103),Z1623,Z1623⟩,⟨Z2421,(R Z6189 u92 92),Z2421,Z2421⟩⟩,⟨⟨(R u1 Z176 1),Z3534,Z7031,(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),Z4458,Z7835,(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),Z5586,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2699 120),Z6330,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3726,Z7197,(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R Z4923 u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2052 u48 48),Z5855,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 Z2892 120),Z6466,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u78 Z698 78),Z3885,Z7398,(R u78 Z698 78)⟩,⟨Z1515,(R (R Z5131 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2232,(R Z6057 u92 92),Z2232,Z2232⟩,⟨(R u57 Z3014 57),Z6630,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,Z6913,(R u65 Z34 65)⟩,⟨Z895,Z4292,Z7657,Z895⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6217,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3577,Z7073,(R u78 Z263 78)⟩,⟨Z1113,(R Z4530 u103 103),Z1113,Z1113⟩,⟨(R u53 Z1888 53),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z6366,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z512,Z3775,(R Z7243 u92 92),Z512⟩,⟨(R Z1337 u92 92),Z4973,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5962,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2920 57),(R Z6502 u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z714,Z4092,Z7449,Z714⟩,⟨Z1541,Z5182,Z1541,Z1541⟩,⟨(R (R Z2268 u42 42) u48 48),Z6090,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3086,Z6694,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3418,(R Z6935 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z938,(R Z4350 u91 91),(R Z7703 u92 92),Z938⟩,⟨(R u106 Z1743 106),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2608,(R Z6254 u77 77),Z2608,Z2608⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3620,(R Z7119 u92 92),(R (R Z330 u87 87) u103 103)⟩,⟨Z1137,(R (R Z4663 u48 48) u112 112),Z1137,Z1137⟩,⟨Z1948,(R (R (R Z5735 u48 48) u103 103) u112 112),Z1948,Z1948⟩,⟨(R u117 Z2749 117),Z6404,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3800,Z7269,(R u4 Z551 4)⟩,⟨Z1396,(R (R Z5041 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u106 Z2177 106),Z5989,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2940 121),Z6536,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z737,(R Z4130 u91 91),Z7502,Z737⟩,⟨Z1562,(R Z5256 u87 87),Z1562,Z1562⟩,⟨Z2320,Z6122,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6764 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3472,Z6964,(R u68 Z160 68)⟩,⟨(R u4 Z987 4),Z4404,Z7755,(R u4 Z987 4)⟩,⟨Z1805,(R Z5536 u103 103),Z1805,Z1805⟩,⟨Z2661,Z6302,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z366 68),Z3675,(R Z7173 u77 77),(R u68 Z366 68)⟩,⟨(R u120 Z1221 120),Z4702,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1973,(R (R Z5818 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u117 Z2785 117),Z6430,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z612,Z3860,(R Z7310 u77 77),Z612⟩,⟨Z1474,Z5083,Z1474,Z1474⟩,⟨Z2198,Z6029,Z2198,Z2198⟩,⟨(R u121 Z2976 121),Z6570,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z779 u14 14),Z4178,(R Z7567 u92 92),(R Z779 u14 14)⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5315 u91 91),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6157,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u64 Z3221 64),(R Z6829 u92 92),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,Z6888,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4248 u87 87),(R Z7633 u92 92),(R u65 Z854 65)⟩,⟨Z1627,(R (R Z5383 u48 48) u112 112),Z1627,Z1627⟩,⟨Z2443,Z6196,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z202 65),Z3540,(R Z7042 u92 92),(R u65 Z202 65)⟩,⟨(R Z1070 u87 87),(R Z4470 u103 103),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1854 68),(R (R Z5618 u48 48) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2704 120),Z6340,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3732,Z7205,(R (R Z462 u14 14) u42 42)⟩,⟨Z1300,(R Z4932 u87 87),Z1300,Z1300⟩,⟨(R (R Z2056 u48 48) u56 56),Z5872,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 Z2901 120),Z6478,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R Z3915 u91 91),Z7414,(R u78 (R Z702 u77 77) 78)⟩,⟨(R u78 Z1529 78),(R Z5142 u103 103),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z6644,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3378,(R Z6920 u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨Z905,Z4308,(R Z7688 u92 92),Z905⟩,⟨(R u65 Z1689 65),(R (R (R Z5436 u48 48) u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6225,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z274 78),Z3583,Z7082,(R u78 Z274 78)⟩,⟨Z1119,Z4620,Z1119,Z1119⟩,⟨(R u117 Z1914 117),(R (R Z5688 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),Z6373,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z519,Z3783,Z7249,Z519⟩,⟨Z1344,(R (R Z4984 u48 48) u112 112),Z1344,Z1344⟩,⟨(R u121 Z2126 121),Z5970,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z6512 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z718,Z4100,Z7456,Z718⟩,⟨(R u78 Z1545 78),Z5192,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2276,Z6101,Z2276,Z2276⟩,⟨(R (R Z3101 u92 92) u128 128),Z6718,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3425,Z6940,(R u4 Z147 4)⟩,⟨(R Z966 u87 87),(R Z4364 u91 91),(R Z7720 u92 92),(R Z966 u87 87)⟩,⟨(R u106 Z1752 106),(R Z5494 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2623,(R Z6270 u77 77),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3635,(R Z7123 u92 92),(R u4 Z335 4)⟩,⟨Z1151,(R (R Z4667 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1954,(R Z5745 u103 103),Z1954,Z1954⟩,⟨Z2753,Z6409,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),Z3806,Z7284,(R u4 Z560 4)⟩,⟨Z1407,(R Z5059 u87 87),Z1407,Z1407⟩,⟨(R u106 Z2183 106),Z5997,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2944 121),Z6542,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z741,Z4142,(R Z7515 u92 92),Z741⟩,⟨Z1566,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1566,Z1566⟩,⟨Z2332,Z6130,Z2332,Z2332⟩,⟨(R u64 Z3172 64),Z6787,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3491,(R Z6989 u92 92),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),Z4416,Z7761,(R u68 Z1002 68)⟩,⟨(R Z1816 u103 103),Z5556,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2668,Z6309,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z373 68),Z3684,(R Z7178 u77 77),(R u68 Z373 68)⟩,⟨(R u120 Z1226 120),Z4722,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1978,Z5837,Z1978,Z1978⟩,⟨(R u117 Z2789 117),Z6441,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3873,(R Z7333 u77 77),(R Z620 u14 14)⟩,⟨(R Z1497 u77 77),(R Z5100 u91 91),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2210,Z6036,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6590,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z783 u48 48),(R Z4190 u87 87),(R Z7579 u92 92),(R Z783 u48 48)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5326 u91 91),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6169 u77 77),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3258 u128 128),(R Z6834 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3265 64),Z6846,(R u1 Z9 1)⟩,⟨Z790,(R Z4204 u87 87),(R Z7586 u92 92),Z790⟩,⟨(R u64 Z1616 64),Z5337,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2414,Z6177,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z169 68),Z3501,Z7002,(R u68 Z169 68)⟩,⟨Z1023,(R Z4428 u103 103),Z7789,Z1023⟩,⟨(R u4 Z1827 4),(R (R Z5567 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2691 u56 56),Z6316,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3692,(R Z7185 u77 77),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z4905,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1995,(R (R Z5844 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z6454,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3878,(R Z7358 u77 77),(R u78 Z691 78)⟩,⟨Z1502,Z5112,Z1502,Z1502⟩,⟨Z2220,Z6044,Z2220,Z2220⟩,⟨(R u57 Z3001 57),Z6609,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,Z6904,(R u65 Z27 65)⟩,⟨Z882,Z4258,Z7644,Z882⟩,⟨(R Z1653 u92 92),(R (R Z5400 u48 48) u112 112),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6205,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩⟩,⟨⟨(R Z225 u77 77),Z3550,Z7047,(R Z225 u77 77)⟩,⟨Z1090,Z4491,Z1090,Z1090⟩,⟨(R u68 Z1863 68),(R (R Z5635 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2710 120),Z6353,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u106 Z476 106),Z3739,Z7223,(R u106 Z476 106)⟩,⟨Z1312,Z4946,Z1312,Z1312⟩,⟨(R u57 Z2095 57),Z5898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6486,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z707,(R Z4054 u87 87),(R Z7435 u92 92),Z707⟩,⟨(R u78 Z1534 78),Z5162,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2250,Z6070,Z2250,Z2250⟩,⟨(R u64 Z3057 64),Z6662,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3386,(R Z6925 u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,(R Z4322 u91 91),(R Z7693 u92 92),Z915⟩,⟨Z1712,(R (R Z5455 u91 91) u103 103),Z1712,Z1712⟩,⟨Z2585,(R Z6238 u77 77),Z2585,Z2585⟩⟩,⟨⟨Z302,Z3591,Z7093,Z302⟩,⟨Z1126,(R (R Z4650 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1931,(R (R (R Z5718 u48 48) u103 103) u112 112),Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z6382,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3791,Z7254,(R Z540 u91 91)⟩,⟨Z1352,(R (R Z5022 u48 48) u112 112),Z1352,Z1352⟩,⟨(R u106 Z2167 106),Z5977,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2933 121),(R Z6522 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z723,Z4116,Z7474,Z723⟩,⟨Z1555,(R (R Z5221 u87 87) u91 91),Z1555,Z1555⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6731,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3445,Z6947,(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R Z4378 u103 103),Z7734,(R u4 Z973 4)⟩,⟨Z1782,(R (R Z5514 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2645,(R Z6286 u77 77),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z346 4),Z3644,Z7134,(R u4 Z346 4)⟩,⟨Z1183,(R (R Z4672 u48 48) u112 112),Z1183,Z1183⟩,⟨Z1963,(R (R Z5797 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2762 53),Z6417,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3833,(R (R Z7296 u77 77) u92 92),(R u68 Z574 68)⟩,⟨Z1447,(R Z5073 u91 91),Z1447,Z1447⟩,⟨(R u106 Z2188 106),Z6009,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2950 57),Z6549,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4162 u48 48) u112 112),Z7528,(R Z752 u77 77)⟩,⟨Z1571,(R Z5301 u87 87),Z1571,Z1571⟩,⟨(R Z2347 u77 77),Z6138,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3205 u128 128),Z6808,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R (R Z3290 u48 48) u56 56) 64),Z6864,(R u1 Z14 1)⟩,⟨Z811,(R (R (R Z4226 u48 48) u87 87) u112 112),Z7592,Z811⟩,⟨Z1620,(R (R Z5356 u48 48) u112 112),Z1620,Z1620⟩,⟨Z2418,Z6184,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z173 68),Z3527,Z7019,(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),Z4448,Z7818,(R u53 Z1041 53)⟩,⟨(R u4 Z1834 4),Z5574,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,Z6326,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z421 65),Z3721,Z7192,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z4916,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2003,(R (R Z5851 u48 48) u112 112),Z2003,Z2003⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6461,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 Z695 78),Z3882,(R Z7367 u77 77),(R u78 Z695 78)⟩,⟨Z1509,Z5118,Z1509,Z1509⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6618,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,Z6908,(R u65 Z31 65)⟩,⟨Z890,(R (R Z4286 u48 48) u112 112),Z7648,Z890⟩,⟨(R (R Z1657 u92 92) u128 128),Z5407,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6212,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3570,(R Z7055 u77 77),Z251⟩,⟨Z1101,Z4512,Z1101,Z1101⟩,⟨(R u53 Z1877 53),Z5642,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2724 53),Z6361,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3753,Z7235,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1331,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1331,Z1331⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5957,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),(R Z6498 u92 92),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z711,Z4066,(R Z7441 u92 92),Z711⟩,⟨(R u78 Z1538 78),(R (R Z5175 u48 48) u112 112),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6082,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u64 Z3071 64),Z6682,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3413,Z6932,(R u4 (R u1 Z91 1) 4)⟩,⟨Z924,(R (R (R Z4343 u48 48) u91 91) u112 112),(R Z7700 u92 92),Z924⟩,⟨(R Z1736 u42 42),(R Z5478 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,(R (R Z6249 u77 77) u92 92),Z2602,Z2602⟩⟩,⟨⟨Z307,Z3596,(R Z7107 u92 92),Z307⟩,⟨Z1134,(R (R Z4656 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1939,(R Z5730 u103 103),Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z6394,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3795,Z7262,(R Z545 u91 91)⟩,⟨Z1366,(R (R Z5037 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u106 Z2174 106),(R Z5985 u92 92),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2937 121),Z6533,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z730,Z4126,Z7492,Z730⟩,⟨Z1559,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1559,Z1559⟩,⟨Z2316,Z6117,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6754,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3469,Z6952,(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R (R Z4396 u48 48) u112 112),Z7744,(R u4 Z982 4)⟩,⟨Z1790,Z5530,Z1790,Z1790⟩,⟨Z2649,Z6297,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z353 4),Z3651,Z7140,(R u4 Z353 4)⟩,⟨(R Z1207 u56 56),Z4690,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1970,Z5804,Z1970,Z1970⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6426,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3840,(R Z7302 u77 77),(R u68 Z587 68)⟩,⟨Z1471,Z5080,Z1471,Z1471⟩,⟨Z2194,Z6020,Z2194,Z2194⟩,⟨(R u121 Z2973 121),Z6557,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z757 u77 77),Z4167,Z7554,(R Z757 u77 77)⟩,⟨Z1583,(R Z5311 u87 87),Z1583,Z1583⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6149,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3209,Z6823,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z6878,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4242 u87 87),Z7600,(R u65 Z845 65)⟩,⟨(R u64 Z1624 64),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2426 u48 48),(R Z6192 u92 92),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3536,Z7038,(R u1 Z180 1)⟩,⟨(R u117 Z1059 117),Z4462,Z7837,(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R (R Z5591 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z6334,Z2700,Z2700⟩⟩,⟨⟨(R Z436 u77 77),Z3727,Z7198,(R Z436 u77 77)⟩,⟨Z1288,(R Z4925 u87 87),Z1288,Z1288⟩,⟨(R Z2053 u56 56),Z5856,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2895 120),Z6470,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z3886,(R Z7400 u92 92),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1518,Z5135,Z1518,Z1518⟩,⟨Z2233,(R Z6058 u92 92),Z2233,Z2233⟩,⟨(R u57 Z3015 57),Z6634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z6914,Z35⟩,⟨Z897,Z4294,Z7661,Z897⟩,⟨(R u1 Z1668 1),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6218,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z264,Z3579,Z7075,Z264⟩,⟨Z1114,(R Z4546 u103 103),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R (R Z5673 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),Z6369,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z514,Z3778,(R Z7244 u92 92),Z514⟩,⟨(R Z1338 u92 92),Z4976,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2121 121),(R Z5965 u77 77),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),(R Z6506 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z715,(R (R Z4094 u48 48) u112 112),Z7450,Z715⟩,⟨(R u78 Z1542 78),Z5184,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u106 Z2270 106),Z6092,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3092,Z6701,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3420,Z6936,(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,(R Z4352 u91 91),(R Z7706 u92 92),Z940⟩,⟨Z1744,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1744,Z1744⟩,⟨Z2610,(R Z6261 u77 77),Z2610,Z2610⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z3625,(R Z7120 u92 92),(R (R Z332 u87 87) u103 103)⟩,⟨Z1139,(R (R Z4664 u48 48) u112 112),Z1139,Z1139⟩,⟨Z1949,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1949,Z1949⟩,⟨(R u117 Z2750 117),(R Z6405 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3801,Z7275,(R u4 Z554 4)⟩,⟨Z1398,Z5042,Z1398,Z1398⟩,⟨(R u106 Z2178 106),Z5990,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2941 121),Z6537,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z738,Z4134,Z7509,Z738⟩,⟨Z1563,(R (R (R (R Z5261 u48 48) u87 87) u103 103) u112 112),Z1563,Z1563⟩,⟨Z2321,(R Z6125 u92 92),Z2321,Z2321⟩,⟨Z3158,(R Z6774 u77 77),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3475,Z6972,(R u68 Z161 68)⟩,⟨(R u4 Z989 4),Z4410,Z7756,(R u4 Z989 4)⟩,⟨(R Z1813 u103 103),(R Z5539 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,(R Z6305 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z367 68),Z3677,(R Z7175 u77 77),(R u68 Z367 68)⟩,⟨Z1222,Z4704,Z1222,Z1222⟩,⟨Z1974,(R (R Z5820 u48 48) u112 112),Z1974,Z1974⟩,⟨(R u117 Z2786 117),Z6434,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z615,Z3861,(R Z7316 u77 77),Z615⟩,⟨Z1475,Z5087,Z1475,Z1475⟩,⟨Z2202,Z6030,Z2202,Z2202⟩,⟨(R u121 Z2977 121),Z6574,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4182,Z7568,(R (R Z780 u14 14) u48 48)⟩,⟨(R (R Z1601 u87 87) u91 91),(R (R (R Z5320 u48 48) u91 91) u112 112),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u78 Z2383 78),Z6158,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3237,(R Z6831 u92 92),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R Z6890 u92 92),(R u65 Z23 65)⟩,⟨Z859,(R Z4250 u87 87),(R Z7634 u92 92),Z859⟩,⟨Z1634,Z5387,Z1634,Z1634⟩,⟨Z2446,Z6197,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z207 65),Z3543,Z7043,(R u65 Z207 65)⟩,⟨Z1076,(R Z4472 u103 103),Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z5622,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2705 120),Z6341,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z464 u42 42),Z3733,Z7212,(R Z464 u42 42)⟩,⟨Z1302,(R Z4934 u87 87),Z1302,Z1302⟩,⟨(R u120 Z2068 120),Z5874,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2904 120),Z6481,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z3927,Z7421,(R u78 (R Z703 u77 77) 78)⟩,⟨Z1530,(R Z5143 u103 103),Z1530,Z1530⟩,⟨Z2239,Z6064,Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z6645,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3380,(R (R Z6921 u77 77) u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,Z4310,(R Z7689 u92 92),Z908⟩,⟨(R u65 Z1692 65),(R Z5441 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2572,Z6226,Z2572,Z2572⟩⟩,⟨⟨Z277,Z3585,Z7083,Z277⟩,⟨Z1120,(R (R Z4623 u48 48) u112 112),Z1120,Z1120⟩,⟨(R u117 Z1917 117),(R (R Z5690 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z6374,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z520,Z3784,Z7250,Z520⟩,⟨Z1346,(R (R Z4995 u48 48) u112 112),Z1346,Z1346⟩,⟨(R u121 Z2128 121),Z5972,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),(R Z6513 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z719,Z4102,Z7458,Z719⟩,⟨(R u78 Z1546 78),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2278,Z6102,Z2278,Z2278⟩,⟨(R Z3102 u92 92),Z6719,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3427,Z6941,(R u4 Z148 4)⟩,⟨(R Z967 u91 91),(R Z4366 u91 91),(R Z7724 u92 92),(R Z967 u91 91)⟩,⟨(R u106 Z1755 106),(R Z5496 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2634,(R Z6273 u77 77),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3637,(R Z7125 u92 92),(R u4 Z339 4)⟩,⟨Z1153,(R (R Z4668 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1957,(R Z5752 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z6410,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3808,Z7287,(R u4 Z561 4)⟩,⟨Z1415,(R (R (R Z5066 u48 48) u87 87) u112 112),Z1415,Z1415⟩,⟨(R u106 Z2184 106),Z5998,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2945 121),Z6544,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z748,Z4143,(R Z7518 u92 92),Z748⟩,⟨Z1567,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1567,Z1567⟩,⟨Z2342,Z6132,Z2342,Z2342⟩,⟨(R u64 Z3173 64),Z6788,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3493,(R Z6990 u92 92),(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),Z4418,Z7763,(R u68 Z1006 68)⟩,⟨(R Z1817 u103 103),(R (R Z5559 u48 48) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2670,Z6310,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z377 68),Z3686,(R Z7179 u77 77),(R u68 Z377 68)⟩,⟨(R u120 Z1228 120),Z4726,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1982,(R (R Z5838 u48 48) u112 112),Z1982,Z1982⟩,⟨Z2806,Z6442,Z2806,Z2806⟩⟩,⟨⟨(R Z621 u14 14),Z3874,(R (R Z7343 u77 77) u92 92),(R Z621 u14 14)⟩,⟨(R Z1498 u77 77),(R Z5101 u91 91),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2212,(R Z6037 u77 77),Z2212,Z2212⟩,⟨(R u121 Z2981 121),Z6593,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4192 u87 87),(R Z7580 u92 92),(R (R Z784 u14 14) u48 48)⟩,⟨Z1606,Z5327,Z1606,Z1606⟩,⟨(R u78 Z2394 78),(R Z6170 u77 77),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3259 u128 128),(R Z6835 u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39191 ok39191)

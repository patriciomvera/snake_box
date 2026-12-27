import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26817 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 94566925910060) (lf 155655) (lf 155655)) (node (lf 1026913085091496068) (lf 7822257243650597011486) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 8456634464) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 999889287162134548) (lf 974947) (lf 974947))) (node (node (lf 1812062219) (lf 102263507779642) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 8412679162496524402732) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 124805308432410) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902529086) (lf 972865490777735194) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 963864884028997660) (lf 10403111059) (lf 10403111059)) (node (lf 1405154423445192728) (lf 981886979388424244) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610245066907) (lf 1022435875822960708) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 990896382632509476) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868939) (lf 6443089948) (lf 120409073868939) (lf 120409073868939)) (node (lf 97926681079912863791333380) (lf 963872580610670650) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 990893082486964236) (lf 15638257833) (lf 15638257833)) (lf 3375485))) (node (node (node (lf 1335443) (lf 95666437537838) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 963857189998084126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629957) (lf 1022408384273760268) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859795) (lf 990906277163565076) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098436) (lf 126452763508814) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 95662746533934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834291348) (lf 124808529707088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293453) (lf 792723705108496420) (lf 3293453) (lf 3293453))) (node (node (lf 116558434312324) (lf 95665967710236) (lf 116558434312324) (lf 116558434312324)) (node (lf 8389091381) (lf 6443089972) (lf 8389091381) (lf 8389091381)) (node (lf 14967062686) (lf 122059750334544) (lf 14967062686) (lf 14967062686)) (node (lf 3457359) (lf 122060555993126) (lf 3457359) (lf 3457359))) (node (node (lf 1288063580369010702) (lf 1035945568885194780) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8412670172896167501956) (lf 102263038115898) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941675) (lf 7674539167076483022862) (lf 1941675) (lf 1941675)) (lf 94567060045852))) (node (node (node (lf 581639) (lf 116557158711348) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 6862972516317008347180) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 1022421578547707918) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 972865490509299734) (lf 8523800663) (lf 8523800663))) (node (node (lf 96217938911371) (lf 9060614240) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 837765195719196718) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1022418281623388198) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 882809991307231294) (lf 3277079) (lf 3277079))) (node (node (lf 963857191810515078) (lf 5234933788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307647519) (lf 119854284357684) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 999877191997177868) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490139) (lf 122060556140600) (lf 3490139) (lf 3490139))) (node (node (lf 122606218076303) (lf 125352647884828) (lf 122606218076303) (lf 122606218076303)) (node (lf 1035945575395639430) (lf 117655261069390) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501029) (lf 990888684574605326) (lf 8389501029) (lf 8389501029)) (lf 119855827861532))) (node (node (node (lf 1646727) (lf 116557158711350) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 94563234922540) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 124809334915092) (lf 6107619411) (lf 6107619411)) (node (lf 1908953) (lf 990896381692985366) (lf 1908953) (lf 1908953))) (node (node (lf 14026940559) (lf 8926511216) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 1035923580263383086) (lf 3959857203) (lf 3959857203)) (node (lf 14564384969) (lf 138003474677808) (lf 14564384969) (lf 14564384969)) (node (lf 3260711) (lf 1044949473497514064) (lf 3260711) (lf 3260711))) (node (node (lf 14563942553) (lf 1026922976333217820) (lf 14563942553) (lf 14563942553)) (node (lf 1515697) (lf 102263037575222) (lf 1515697) (lf 1515697)) (node (lf 128108608413863) (lf 828750301762093068) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342697) (lf 8560262135479863541828) (lf 3342697) (lf 3342697))) (node (node (lf 11476967587) (lf 86865042898974) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 116556689277012) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 990876590349172756) (lf 7449927759) (lf 7449927759)) (lf 918821194462494750)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857687928700972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 837756400565698590) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124497688531386380) (lf 125352782200932) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 990888684977258516) (lf 2023669) (lf 2023669))) (node (node (lf 13624254603) (lf 102263642095674) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907620) (lf 94565516967980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134705007239381) (lf 1022431474957811738) (lf 134705007239381) (lf 134705007239381)) (node (lf 3416479) (lf 7010510430214329516058) (lf 3416479) (lf 3416479))) (node (node (lf 14161240211) (lf 1035922479140667420) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 102262098051124) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1044959921273897028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3342661) (lf 990888686185218086) (lf 3342661) (lf 3342661))) (node (node (lf 981886983952621706) (lf 8322138140) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117111478853827) (lf 102262903521338) (lf 117111478853827) (lf 117111478853827)) (node (lf 909421) (lf 6124985643284297842702) (lf 909421) (lf 909421)) (lf 3473789))) (node (node (node (lf 106501) (lf 963865986695086126) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 981871588641816606) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1022424876948422668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 1044957169273602068) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 9060712526) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524477583) (lf 1026916379263402030) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 16846143648) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244303) (lf 828753601639153702) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 5234917404) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557138461) (lf 981901273039798324) (lf 3557138461) (lf 3557138461)) (node (lf 23623114832) (lf 124809469689944) (lf 23623114832) (lf 23623114832)) (node (lf 3424597) (lf 990896383437815856) (lf 3424597) (lf 3424597))) (node (node (lf 88521357615247) (lf 119853210615836) (lf 88521357615247) (lf 88521357615247)) (node (lf 98530627489893313900199942) (lf 954875279644983372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 792721504877281294) (lf 1958059) (lf 1958059)) (lf 3489890311))) (node (node (node (lf 1630343) (lf 126450682724357) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 94561624293420) (lf 12416589993) (lf 12416589993)) (node (lf 53331750412305) (lf 124809334865934) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 990882088041611286) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206245908614) (lf 125353251962980) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11215841098488869093392) (lf 918829987938271278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 1022431475763118118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277083) (lf 120959031050302) (lf 3277083) (lf 3277083))) (node (node (lf 5972893719) (lf 6442893340) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 8322285620) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 7674512144379207122956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408225) (lf 999907981678657598) (lf 3408225) (lf 3408225))) (node (node (lf 122608365592719) (lf 126452293746716) (lf 122608365592719) (lf 122608365592719)) (node (lf 5973286983) (lf 8322285646) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 7674701296663068655630) (lf 8389500973) (lf 8389500973)) (lf 126450682527749))) (node (node (node (lf 1646725) (lf 9060483126) (lf 1646725) (lf 1646725)) (node (lf 6862972516324592599178) (lf 94566456148012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 1022401787874983958) (lf 14295916691) (lf 14295916691)) (node (lf 1108019664322756792) (lf 999907978994302998) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 11879587985) (lf 86865042718748) (lf 11879587985) (lf 11879587985)) (node (lf 102266595197074) (lf 102258474139700) (lf 102266595197074) (lf 102266595197074)) (node (lf 977398781112287384) (lf 1022424879901212728) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244337) (lf 14899970208) (lf 3244337) (lf 3244337))) (node (node (lf 17044376608779) (lf 102263037575196) (lf 17044376608779) (lf 17044376608779)) (node (lf 1597507) (lf 1035945568885194806) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 972865489838211084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3285391) (lf 122060556255302) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 954849988058710046) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 8486529212276024311894) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 855771900063236116) (lf 7449731119) (lf 7449731119)) (lf 963857187447488519)))) (node (node (node (node (lf 1597573) (lf 1026915281966759980) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 918821192918990878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 126452293927014) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 990893083023835156) (lf 2007219) (lf 2007219))) (node (node (lf 11476885643) (lf 112159112429644) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693858444) (lf 1035922480617537580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134704738771093) (lf 1044959918455324698) (lf 134704738771093) (lf 134704738771093)) (node (lf 3211529) (lf 990893083426488346) (lf 3211529) (lf 3211529))) (node (node (lf 83417800140907063963435012) (lf 95661001654300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 954875276826345524) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832845012) (lf 138003609075782) (lf 14832845012) (lf 14832845012)) (node (lf 3342663) (lf 990893084231794726) (lf 3342663) (lf 3342663))) (node (node (lf 1946378253) (lf 116554675683356) (lf 1946378253) (lf 1946378253)) (node (lf 117111747322053) (lf 981886981670387770) (lf 117111747322053) (lf 117111747322053)) (node (lf 909387) (lf 720658413281001486) (lf 909387) (lf 909387)) (lf 3408255))) (node (node (node (lf 1155205) (lf 95666572230702) (lf 1155205) (lf 1155205)) (node (lf 3825541157) (lf 1026907584915603486) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 124809334849548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564565) (lf 999883789738131478) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 1026937272199315540) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 837765192095285294) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 1022418281489170468) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 936845490254381104) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279848181766) (lf 6442876956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1423169371576303644) (lf 116556688949300) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1892579) (lf 127558584336488) (lf 1892579) (lf 1892579)) (node (lf 3473751) (lf 122060556075056) (lf 3473751) (lf 3473751))) (node (node (lf 105014166282391) (lf 119855223881756) (lf 105014166282391) (lf 105014166282391)) (node (lf 118210990497987) (lf 112158508318796) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056363) (lf 891800696679612430) (lf 2056363) (lf 2056363)) (lf 9060139036))) (node (node (node (lf 204817) (lf 8926494772) (lf 204817) (lf 204817)) (node (lf 3154485291) (lf 963864884029063212) (lf 3154485291) (lf 3154485291)) (node (lf 114912656949392) (lf 124805308383252) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023657) (lf 990883187553255446) (lf 2023657) (lf 2023657))) (node (node (lf 3288473615) (lf 126452897808486) (lf 3288473615) (lf 3288473615)) (node (lf 11879702701) (lf 95665028448302) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061472918) (lf 1044959919260631078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195173) (lf 120959433703492) (lf 3195173) (lf 3195173))) (node (node (lf 10268893333) (lf 8321941532) (lf 10268893333) (lf 10268893333)) (node (lf 105015844126878) (lf 126451354222644) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074083391570215076) (lf 6051207673089068548108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 1044957172092174398) (lf 3391845) (lf 3391845))) (node (node (lf 8191210140627843104910) (lf 774706000816341022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047028805) (lf 8456634446) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 990906276760911886) (lf 15906480301) (lf 15906480301)) (lf 7516422151))) (node (node (node (lf 1384601) (lf 8321941509) (lf 1384601) (lf 1384601)) (node (lf 3288703013) (lf 837764097147093036) (lf 3288703013) (lf 3288703013)) (node (lf 14698569923) (lf 1022424877619511318) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 1044957169407819798) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 86869740339228) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 6442893364) (lf 3557072917) (lf 3557072917)) (node (lf 1558312547387064346) (lf 1044959920468590648) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3178809) (lf 6789194542823244169252) (lf 3178809) (lf 3178809))) (node (node (lf 50031738740763) (lf 981896874993221660) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 126452293746742) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 7010501415318493364236) (lf 62129454243941) (lf 62129454243941)) (node (lf 3482023) (lf 122060556337232) (lf 3482023) (lf 3482023))) (node (node (lf 55528894341157) (lf 1035914782559338526) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214723) (lf 119854284406874) (lf 5302214723) (lf 5302214723)) (node (lf 13577312605488510992464) (lf 122056529313812) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1035914784774340638)))) (node (node (node (node (lf 1597575) (lf 94565516541959) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 86869740732446) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 1022399588180606988) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 116557158711374) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 94566456721452) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117540287063797563540) (lf 124806919094328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326217) (lf 990906277566218266) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235091) (lf 95663954444316) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126002723126591642) (lf 112158508154932) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245099679) (lf 124809335406672) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490125) (lf 999903582021468198) (lf 3490125) (lf 3490125))) (node (node (lf 34636696870935) (lf 116556554731548) (lf 34636696870935) (lf 34636696870935)) (node (lf 7822338331541218279556) (lf 1026922978078392378) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958125) (lf 999881590177972238) (lf 1958125) (lf 1958125)) (lf 3539327))) (node (node (node (lf 1105927) (lf 8925921332) (lf 1105927) (lf 1105927)) (node (lf 7046897705) (lf 86869875228702) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551566) (lf 124805308334094) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007253) (lf 855771900197453846) (lf 2007253) (lf 2007253))) (node (node (lf 81605370651179753903570950) (lf 117656804884566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781442908838841073806) (lf 95665028251694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415303) (lf 124809335046180) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326229) (lf 936849888300892216) (lf 3326229) (lf 3326229))) (node (node (lf 711652314142883974) (lf 8321925148) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705591) (lf 117656066375732) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930430971973) (lf 6124958620587021942796) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359067) (lf 999907981276004408) (lf 3359067) (lf 3359067))) (node (node (lf 87421577519247) (lf 8322285596) (lf 87421577519247) (lf 87421577519247)) (node (lf 963880284776317062) (lf 112158642765900) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194661) (lf 1044923084010487822) (lf 7584194661) (lf 7584194661)) (lf 116557158711324))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337270) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 94565516607532) (lf 11611234467) (lf 11611234467)) (node (lf 114912656949392) (lf 1022418280415428628) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007273) (lf 7674674279463350894614) (lf 2007273) (lf 2007273))) (node (node (lf 5436219409) (lf 126452897923174) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 1035923578652721198) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348761) (lf 1022425978875985968) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326245) (lf 1044943975939375174) (lf 3326245) (lf 3326245))) (node (node (lf 10805780629) (lf 954865381221548060) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 8456732724) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563847118798886) (lf 990876589812301836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 7969930296323065118788) (lf 3408231) (lf 3408231))) (node (node (lf 10805829777) (lf 783713200205316126) (lf 10805829777) (lf 10805829777)) (node (lf 13490512069) (lf 116556554829908) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 990874391325884436) (lf 8523751535) (lf 8523751535)) (lf 8926511132))) (node (node (node (lf 1006739467) (lf 954865384510095418) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 918828890305691692) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 138003474464790) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884832141422) (lf 855771900465889306) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10134659219) (lf 837764092583575580) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 918836583665713204) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 138003474792510) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309881) (lf 7010591500505180471332) (lf 3309881) (lf 3309881))) (node (node (lf 102815008776331) (lf 112158642372636) (lf 102815008776331) (lf 102815008776331)) (node (lf 8338874188302428700867) (lf 918836583800078394) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960348811304) (lf 7010510422517748121612) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3252619)) (node (node (lf 125905424130211) (lf 837756396002263070) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758980235) (lf 119855089844314) (lf 13758980235) (lf 13758980235)) (node (lf 1007733) (lf 7231862348601457147924) (lf 1007733) (lf 1007733)) (lf 86870345105438))))) (node (node (node (node (node (lf 155659) (lf 918828890909671468) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 7896044219945569435678) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531386436) (lf 8456732768) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974931) (lf 7010510426915794632724) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 102262098051079) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 963864886579478572) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 1022413882771505178) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 120957017735194) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 981879282806915100) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 102261024309300) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245001371) (lf 124809335308356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 999903581887250468) (lf 3195205) (lf 3195205))) (node (node (lf 837756402512576650) (lf 125351037091868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 102261024473146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 990896381021896716) (lf 15638241481) (lf 15638241481)) (lf 3391869))) (node (node (node (lf 1597587) (lf 837765197128482862) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 963857190132301854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 1022413881831981068) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 999913476418306068) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835723) (lf 8926396494) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 954858784151732270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 124809066578008) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 828752502127525924) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 3624304668) (lf 1237015) (lf 1237015)) (node (lf 3959791645) (lf 7516831796) (lf 3959791645) (lf 3959791645)) (node (lf 14967029918) (lf 138003609157712) (lf 14967029918) (lf 14967029918)) (node (lf 3490127) (lf 990893084902883376) (lf 3490127) (lf 3490127))) (node (node (lf 1288063580368977934) (lf 117655261069340) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1630279) (lf 112158508171340) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 990876589946519566) (lf 1958115) (lf 1958115)) (lf 95666437472284))) (node (node (node (lf 1171591) (lf 8926265396) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 783720900679024684) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412361) (lf 1022424877082640398) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 120957017702422) (lf 8523800631) (lf 8523800631))) (node (node (lf 6420178585566483398790) (lf 8926494816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 837765196524503086) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068487) (lf 1022421580158320678) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293463) (lf 891817190561988670) (lf 3293463) (lf 3293463))) (node (node (lf 1253401) (lf 116553870131228) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 119855089664052) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132933) (lf 720657313635139596) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539291) (lf 1044956072177893432) (lf 3539291) (lf 3539291))) (node (node (lf 122608365592731) (lf 125352782102556) (lf 122608365592731) (lf 122608365592731)) (node (lf 1646665) (lf 117656066375758) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 999895883829346318) (lf 7315693645) (lf 7315693645)) (lf 8926265372))) (node (node (node (lf 1187973) (lf 117656670355510) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 94564442882092) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 138003474448404) (lf 14430150867) (lf 14430150867)) (node (lf 1908921) (lf 999903580947726358) (lf 1908921) (lf 1908921))) (node (node (lf 10805715085) (lf 8456634375) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 95665834033198) (lf 3959873587) (lf 3959873587)) (node (lf 14564384921) (lf 124809469362224) (lf 14564384921) (lf 14564384921)) (node (lf 3309863) (lf 120960775880792) (lf 3309863) (lf 3309863))) (node (node (lf 14564139161) (lf 1035930175722176540) (lf 14564139161) (lf 14564139161)) (node (lf 1515681) (lf 954875276826345526) (lf 1515681) (lf 1515681)) (node (lf 131407143297191) (lf 855771899526365196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 122060556238916) (lf 3359083) (lf 3359083))) (node (node (lf 12013838499) (lf 837756396002246686) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 981902374833176662) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 738678309751390228) (lf 7449927727) (lf 7449927727)) (lf 86870478929950)))) (node (node (node (node (lf 1138821) (lf 963864887183458348) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 918821190637289502) (lf 30239724199971) (lf 30239724199971)) (node (lf 12249124496039062568972) (lf 125352782299236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056437) (lf 999895884231999508) (lf 2056437) (lf 2056437))) (node (node (lf 10403045515) (lf 102263642112058) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 94566322274348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237781) (lf 1022435873004388378) (lf 121510599237781) (lf 121510599237781)) (node (lf 3514795) (lf 7010555466210603302938) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 94565516541980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341787) (lf 102262903357492) (lf 4228341787) (lf 4228341787)) (node (lf 9224362949183415074970) (lf 1022431477910601798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211591) (lf 999895885439959078) (lf 3211591) (lf 3211591))) (node (node (lf 981886983751221386) (lf 8456355868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747289283) (lf 954865383100809274) (lf 117111747289283) (lf 117111747289283)) (node (lf 893003) (lf 7010429358823966933006) (lf 893003) (lf 893003)) (lf 3506557))) (node (node (node (lf 172037) (lf 95666437881902) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 86868935573534) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1022425976460066828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566565) (lf 720660612841160726) (lf 8389566565) (lf 8389566565))) (node (node (lf 7527046280383705464964) (lf 8926511182) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155279) (lf 95665028235310) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419557713788950) (lf 127558583844968) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260687) (lf 855775199403425830) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 116553870114844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8389042221) (lf 116554675683380) (lf 8389042221) (lf 8389042221)) (node (lf 827491) (lf 138003609223256) (lf 827491) (lf 827491)) (node (lf 3359063) (lf 999903582692556848) (lf 3359063) (lf 3359063))) (node (node (lf 105014166282395) (lf 1026940568519524380) (lf 105014166282395) (lf 105014166282395)) (node (lf 98531217785703672605851654) (lf 963882478765523020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 828750301896310798) (lf 1859787) (lf 1859787)) (lf 9060122652))) (node (node (node (lf 139271) (lf 126452897726516) (lf 139271) (lf 139271)) (node (lf 15637815465) (lf 837764092583641132) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 138003474399246) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 999889287296352278) (lf 2023655) (lf 2023655))) (node (node (lf 783713206178758790) (lf 125351842578439) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91882494582086001678942224) (lf 95663954706478) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 1022435873809694758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490079) (lf 122058542678078) (lf 3490079) (lf 3490079))) (node (node (lf 3825410069) (lf 125351036895260) (lf 3825410069) (lf 3825410069)) (node (lf 12819325087) (lf 8456503348) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 990873291277369356) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473761) (lf 990906279982137406) (lf 3473761) (lf 3473761))) (node (node (lf 7010483411371519295630) (lf 8322416668) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047028807) (lf 126452159529038) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 990896381156114446) (lf 7315497005) (lf 7315497005)) (lf 126452897726492))) (node (node (node (lf 1253521) (lf 125353251864630) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 837764093925867564) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 124805308399638) (lf 14698602707) (lf 14698602707)) (node (lf 1024123) (lf 990906277297782806) (lf 1024123) (lf 1024123))) (node (node (lf 14027071633) (lf 86866653331484) (lf 14027071633) (lf 14027071633)) (node (lf 3825639461) (lf 5234933812) (lf 3825639461) (lf 3825639461)) (node (lf 1794139) (lf 138003474743352) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 127558114082920) (lf 3309873) (lf 3309873))) (node (node (lf 32437673631771) (lf 112155421147164) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 117656066375734) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 120957017620492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375473) (lf 990910679236673616) (lf 3375473) (lf 3375473))) (node (node (lf 8338730055520019054755) (lf 981871586225586206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 117656066588758) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 936836693356052500) (lf 16040911023) (lf 16040911023)) (lf 963857190736281630)))) (node (node (node (node (lf 1138823) (lf 1026915279751708679) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 918821193724297246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849485) (lf 8456732784) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 999900282278576148) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 112157702848519) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 1035922480751755308) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 124805576917028) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 7674701303260138422298) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 95661135872028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004372998078634) (lf 963882476215304244) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832845004) (lf 1044959921408114758) (lf 14832845004) (lf 14832845004)) (node (lf 3375437) (lf 8560118003799113007142) (lf 3375437) (lf 3375437))) (node (node (lf 1946329101) (lf 1026937269984591900) (lf 1946329101) (lf 1946329101)) (node (lf 125907840344261) (lf 102262098362426) (lf 125907840344261) (lf 125907840344261)) (node (lf 811083) (lf 6124994650483552600078) (lf 811083) (lf 811083)) (lf 3441023))) (node (node (node (lf 1220741) (lf 95666438111278) (lf 1220741) (lf 1220741)) (node (lf 7046766629) (lf 1035914784036143134) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 124809469067276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852564533) (lf 747685509140365334) (lf 7852564533) (lf 7852564533))) (node (node (lf 43433863553039) (lf 116557159039060) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 954858784151748654) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 1022424878559035428) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227925) (lf 120958091526192) (lf 3227925) (lf 3227925))) (node (node (lf 118207768879251) (lf 125351036878876) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 981902372551442484) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 127558584352872) (lf 1859779) (lf 1859779)) (node (lf 3227993) (lf 7674701319752812838968) (lf 3227993) (lf 3227993))) (node (node (lf 122606352326807) (lf 125351037239324) (lf 122606352326807) (lf 122606352326807)) (node (lf 127007083520195) (lf 1026932873548824652) (lf 127007083520195) (lf 127007083520195)) (node (lf 1663147) (lf 936836692953399310) (lf 1663147) (lf 1663147)) (lf 102263641554972))) (node (node (node (lf 335889) (lf 8926511156) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 981879282806980652) (lf 3959791659) (lf 3959791659)) (node (lf 114912656949392) (lf 1022407285298987028) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023641) (lf 999890386807996438) (lf 2023641) (lf 2023641))) (node (node (lf 5435957263) (lf 126452159528965) (lf 5435957263) (lf 5435957263)) (node (lf 11879702697) (lf 95665967972398) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 1022418282294476848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227941) (lf 1044942876427747396) (lf 3227941) (lf 3227941))) (node (node (lf 10805780631) (lf 8456159260) (lf 10805780631) (lf 10805780631)) (node (lf 12819308721) (lf 126452293746740) (lf 12819308721) (lf 12819308721)) (node (lf 1892455) (lf 990874390789013516) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 7674737355146901635140) (lf 3424613) (lf 3424613))) (node (node (lf 8191210140627843072142) (lf 774706005648179230) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5973352521) (lf 8456732750) (lf 5973352521) (lf 5973352521)) (node (lf 130307430383788) (lf 999917874062229518) (lf 130307430383788) (lf 130307430383788)) (lf 9060614172))) (node (node (node (lf 1646745) (lf 8926494774) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 918828887218683948) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 747685509408800794) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 86869874556956) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 7516635188) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558312547386998810) (lf 1022424880303865918) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3211577) (lf 7010555471708161441828) (lf 3211577) (lf 3211577))) (node (node (lf 85232590831888008332066826) (lf 112156629106716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 8322416694) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 7231862344203410636812) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506545) (lf 1044956073788506192) (lf 3506545) (lf 3506545))) (node (node (lf 88253503491431971867082756) (lf 86868935213086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 119855089713242) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 1044923084413141012) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 86868935032839)))) (node (node (node (node (lf 1204363) (lf 94566926483500) (lf 1204363) (lf 1204363)) (node (lf 783718705347707014) (lf 86869874950174) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960662733) (lf 1022401787203895308) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056419) (lf 990899680093700116) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 117656804573262) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 95661135921198) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002018649834406036) (lf 124807321747518) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 999913476820959258) (lf 3178765) (lf 3178765))) (node (node (lf 83572884127876) (lf 1035923578652311580) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 112158642372660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967062742) (lf 138003474939984) (lf 14967062742) (lf 14967062742)) (node (lf 3359055) (lf 999907980068044838) (lf 3359055) (lf 3359055))) (node (node (lf 34636696870927) (lf 116556688949276) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412634141899923931268) (lf 1035930177198932026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 720660612304289806) (lf 1941731) (lf 1941731)) (lf 8926396423))) (node (node (node (lf 122887) (lf 9060139060) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 86869875327006) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 1022408384407977998) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16443547861) (lf 882793497961725974) (lf 16443547861) (lf 16443547861))) (node (node (lf 81605370723237347941498886) (lf 119855693922394) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 95665833558062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 124809469263908) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 972878685319921720) (lf 3162391) (lf 3162391))) (node (node (lf 7895918115861830975622) (lf 8456142876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576082975) (lf 117656200593460) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 7010402336126691033100) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391835) (lf 990906279579484216) (lf 3391835) (lf 3391835))) (node (node (lf 105014032031895) (lf 8456503324) (lf 105014032031895) (lf 105014032031895)) (node (lf 1035937878814244998) (lf 116555749425230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389533805) (lf 990883187016384526) (lf 8389533805) (lf 8389533805)) (lf 116557292929052))) (node (node (node (lf 1187975) (lf 112159112134710) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 94566321913900) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (node (lf 2007257) (lf 990893083158052886) (lf 2007257) (lf 2007257))) (node (node (lf 9731956877) (lf 8926494832) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 95665028595758) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691760790363645214744) (lf 1022431476434206768) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162407) (lf 972891879459455056) (lf 3162407) (lf 3162407))) (node (node (lf 12416393365) (lf 963872580610506780) (lf 12416393365) (lf 12416393365)) (node (lf 1564849) (lf 963872580610506806) (lf 1564849) (lf 1564849)) (node (lf 108203214782563297027211302) (lf 738678309214519308) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 990906280384790596) (lf 3424615) (lf 3424615))) (node (node (lf 88521290481808) (lf 6862972508620426952734) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399367) (lf 1026937270790029396) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 999881590580625428) (lf 7584211023) (lf 7584211023)) (lf 9060728860))) (node (node (node (lf 1812045835) (lf 954865384644313146) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 94564443078700) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 124809469149206) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529086) (lf 882793498230161434) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 918828887084204060) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 102259816349748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350171) (lf 138003609010238) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391803) (lf 7674674287159932289060) (lf 3391803) (lf 3391803))) (node (node (lf 120407194820747) (lf 116553870327836) (lf 120407194820747) (lf 120407194820747)) (node (lf 1613893) (lf 918836585008037946) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 7010555458514021908492) (lf 15638257893) (lf 15638257893)) (lf 3449251)) (node (node (lf 125905692565667) (lf 86866653528094) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 119855224062042) (lf 14698504387) (lf 14698504387)) (node (lf 958563) (lf 7674584206371291693076) (lf 958563) (lf 958563)) (lf 86870479323166))))) (node (node (node (node (node (lf 286731) (lf 918828887084204039) (lf 286731) (lf 286731)) (node (lf 1026915284316102788) (lf 837756399626174494) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12248998395249496195084) (lf 1035953266943115364) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811091) (lf 990883187419037716) (lf 811091) (lf 811091))) (node (node (lf 10403029131) (lf 102263641997370) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 981879285088993324) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 1022424877887946778) (lf 121510330785941) (lf 121510330785941)) (node (lf 3195139) (lf 122056529362970) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 94564442800156) (lf 14161207443) (lf 14161207443)) (node (lf 1515689) (lf 1026922976333217844) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029675210) (lf 124809469526084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260741) (lf 1044956070835716132) (lf 3260741) (lf 3260741))) (node (node (lf 981871590588432522) (lf 126450682937372) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115943860034904068) (lf 1026922976333381690) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638241449) (lf 999903580276637708) (lf 15638241449) (lf 15638241449)) (lf 3416479))) (node (node (node (lf 1597603) (lf 918829990421299246) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 8412697169198452523038) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1022418279878557708) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 122060555845652) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 7516831751) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 981880382318608430) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 15235514528) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 855774099891798052) (lf 3162383) (lf 3162383))) (node (node (lf 30238650343447) (lf 102258474123292) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389091373) (lf 8322138164) (lf 8389091373) (lf 8389091373)) (node (lf 193520556769360) (lf 1044959922079203408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244369) (lf 999900284157624368) (lf 3244369) (lf 3244369))) (node (node (lf 10551816850382935736334) (lf 117656066375708) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 47834058006599) (lf 954875278705459276) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056431) (lf 999883789201260558) (lf 2056431) (lf 2056431)) (lf 95666571690012))) (node (node (node (lf 1237127) (lf 125353251864628) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 783720901484331052) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 1022425976594284558) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798679) (lf 122056529330198) (lf 7986798679) (lf 7986798679))) (node (node (lf 711647915559436422) (lf 9060712544) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695672361) (lf 837765196658720814) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 1022424878693253158) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 936853186835775550) (lf 3162395) (lf 3162395))) (node (node (lf 1677910037) (lf 117653515976732) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672799) (lf 119855223881780) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307766132901) (lf 6051198665889813790732) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 1044957171689521208) (lf 3318163) (lf 3318163))) (node (node (lf 122606218043535) (lf 126451354222620) (lf 122606218043535) (lf 122606218043535)) (node (lf 4899528773) (lf 119855089664078) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 990893082621181966) (lf 7315693613) (lf 7315693613)) (lf 9060483100))) (node (node (node (lf 1253509) (lf 119855693643830) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 94565516623916) (lf 12550758563) (lf 12550758563)) (node (lf 14698586323) (lf 124809469132820) (lf 14698586323) (lf 14698586323)) (node (lf 1777849) (lf 999906879482658838) (lf 1777849) (lf 1777849))) (node (node (lf 11879456909) (lf 8926511228) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 95665968250926) (lf 12550824099) (lf 12550824099)) (node (lf 14564368585) (lf 138003608895536) (lf 14564368585) (lf 14564368585)) (node (lf 3457327) (lf 122060287508568) (lf 3457327) (lf 3457327))) (node (node (lf 7969822190145161576596) (lf 102262098051100) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450145) (lf 7516831798) (lf 1450145) (lf 1450145)) (node (lf 135805189808295) (lf 891800696545394700) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 999913479773749318) (lf 3391851) (lf 3391851))) (node (node (lf 11476983971) (lf 918821190502875166) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 117655261151318) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 792721505279934484) (lf 8523735119) (lf 8523735119)) (lf 954849991481524254)))) (node (node (node (node (lf 1204357) (lf 981879285692973100) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 7822338308443889827870) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531337228) (lf 126452159610982) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007267) (lf 7010591491709087449108) (lf 2007267) (lf 2007267))) (node (node (lf 11476787339) (lf 112159246368844) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907596) (lf 1026915280557473836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134704738771141) (lf 124809334964250) (lf 134704738771141) (lf 134704738771141)) (node (lf 3383707) (lf 990888685379911706) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 94566321848348) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 102263037575220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 124809335324742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227975) (lf 8560081975002093977638) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 963886874261880860) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 954865383906115642) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 990873291411587086) (lf 892971) (lf 892971)) (lf 3359103))) (node (node (node (lf 303109) (lf 1026916381478387758) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 86869740879902) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1022431474018287628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566549) (lf 7674539171474529533974) (lf 8389566549) (lf 8389566549))) (node (node (lf 918828891447050372) (lf 9060728910) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221903) (lf 95665833541678) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419007622332438) (lf 1022408385884373028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 120957420437542) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 117653515960348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389042205) (lf 1026937269984591924) (lf 8389042205) (lf 8389042205)) (node (lf 843875) (lf 15235530972) (lf 843875) (lf 843875)) (node (lf 3408215) (lf 990906279042613296) (lf 3408215) (lf 3408215))) (node (node (lf 122606352326811) (lf 119854284357660) (lf 122606352326811) (lf 122606352326811)) (node (lf 98531217821732469624815622) (lf 981896877275037772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 855771899660582926) (lf 1859755) (lf 1859755)) (lf 3624108037))) (node (node (node (lf 335879) (lf 8926396468) (lf 335879) (lf 335879)) (node (lf 15637881001) (lf 94563234906156) (lf 15637881001) (lf 15637881001)) (node (lf 101553901283135817486237712) (lf 138003608616974) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023639) (lf 7305658333195195957270) (lf 2023639) (lf 2023639))) (node (node (lf 1187857) (lf 125353252061284) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 1026916379263615022) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571222) (lf 138003474595878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522847) (lf 1044939577892864062) (lf 3522847) (lf 3522847))) (node (node (lf 5972893717) (lf 126450682740764) (lf 5972893717) (lf 5972893717)) (node (lf 12819226783) (lf 125351842578484) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 8559955859918876213260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490145) (lf 999913479236878398) (lf 3490145) (lf 3490145))) (node (node (lf 8191075032088930599054) (lf 8456634396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5436416069) (lf 126452293746766) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 999903580410855438) (lf 15906676941) (lf 15906676941)) (lf 7516422149))) (node (node (node (lf 1384593) (lf 8926396470) (lf 1384593) (lf 1384593)) (node (lf 3288703019) (lf 837764096207568940) (lf 3288703019) (lf 3288703019)) (node (lf 14430134467) (lf 1022408384944848918) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 999913476552523798) (lf 1040507) (lf 1040507))) (node (node (lf 14027202705) (lf 86867861291036) (lf 14027202705) (lf 14027202705)) (node (lf 3825639445) (lf 116553870131252) (lf 3825639445) (lf 3825639445)) (node (lf 50033349713947) (lf 124809469427768) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408183) (lf 127558248300648) (lf 3408183) (lf 3408183))) (node (node (lf 50029859676187) (lf 954875276826345500) (lf 50029859676187) (lf 50029859676187)) (node (lf 13356277955) (lf 125352647884854) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 122056529248268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 999917878491414608) (lf 3408241) (lf 3408241))) (node (node (lf 1351717) (lf 86867861471262) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 117656200806486) (lf 5302231115) (lf 5302231115)) (node (lf 16040902830) (lf 972865490375082004) (lf 16040902830) (lf 16040902830)) (lf 86870479077406)))) (node (node (node (node (lf 1204359) (lf 1035922479140667399) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 86867861684254) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301381) (lf 1022395190134030348) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 990896381558767636) (lf 2023651) (lf 2023651))) (node (node (lf 7453250302387237781643) (lf 112159112527948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 94566322405420) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007206549) (lf 124805711134758) (lf 134705007206549) (lf 134705007206549)) (node (lf 3260681) (lf 990896381961420826) (lf 3260681) (lf 3260681))) (node (node (lf 83418980840614172431630340) (lf 95662746484764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126004372998078618) (lf 112156629106740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510666338508) (lf 1022435876628267088) (lf 121510666338508) (lf 121510666338508)) (node (lf 3391821) (lf 7674701309857208188966) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 1035944469373550620) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 102262903668794) (lf 125908377215173) (lf 125908377215173)) (node (lf 614443) (lf 7674521152677973508110) (lf 614443) (lf 614443)) (lf 3473791))) (node (node (node (lf 1351813) (lf 95666438127662) (lf 1351813) (lf 1351813)) (node (lf 3825606697) (lf 1035914784170360862) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 138003608600588) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 792721505414152214) (lf 7852433461) (lf 7852433461))) (node (node (lf 43433863667727) (lf 117656670568534) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 95663954509870) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804653084887) (lf 1022425978070679588) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277077) (lf 122057603153968) (lf 3277077) (lf 3277077))) (node (node (lf 118208171548823) (lf 126450682724380) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576148527) (lf 117654187327540) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 138004280361064) (lf 1859747) (lf 1859747)) (node (lf 3277145) (lf 990896383974686776) (lf 3277145) (lf 3277145))) (node (node (lf 122606352326799) (lf 126450683084828) (lf 122606352326799) (lf 122606352326799)) (node (lf 127008023060679) (lf 112158508449868) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 120957017636878) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 112159246352412))) (node (node (node (lf 598033) (lf 9060728884) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 94564442865708) (lf 3959808043) (lf 3959808043)) (node (lf 14027423888) (lf 1022408384810631188) (lf 14027423888) (lf 14027423888)) (node (lf 2023609) (lf 990888685111476246) (lf 2023609) (lf 2023609))) (node (node (lf 3288473613) (lf 126452897906790) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 981880384600621102) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 1022421580829409328) (lf 1777753) (lf 1777753)) (node (lf 3260709) (lf 120959567921222) (lf 3260709) (lf 3260709))) (node (node (lf 12416393367) (lf 918836583665713180) (lf 12416393367) (lf 12416393367)) (node (lf 12819308705) (lf 8322416692) (lf 12819308705) (lf 12819308705)) (node (lf 57731273252903) (lf 999881590043754508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457381) (lf 999907982081310788) (lf 3457381) (lf 3457381))) (node (node (lf 8191210140077751713934) (lf 774706005782396958) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047094345) (lf 981901275321548884) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 122060555796494) (lf 1957999) (lf 1957999)) (lf 8926494748))) (node (node (node (lf 1646761) (lf 9060728886) (lf 1646761) (lf 1646761)) (node (lf 3288702989) (lf 918828888426643500) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 1022431474689376278) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 792721505682587674) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 94561490010140) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 8321941556) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388194831515674) (lf 1022425979815510078) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227961) (lf 999895885305741348) (lf 3227961) (lf 3227961))) (node (node (lf 102815008776339) (lf 112157702848540) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 8456634422) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 7305649320498383061004) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391859) (lf 122060556402776) (lf 3391859) (lf 3391859))) (node (node (lf 88255274378863047984037892) (lf 86869740519454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 1026940570130219098) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510795824) (lf 6493992585651732906004) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 86870479208478)))) (node (node (node (node (lf 1335435) (lf 94566926499884) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 954849990743326750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 124805308317708) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056403) (lf 999906879348441108) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 9060483150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 837765192095268910) (lf 34637770711055) (lf 34637770711055)) (node (lf 9002984002601856041108) (lf 124807724400708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 122060555894810) (lf 3195149) (lf 3195149))) (node (node (lf 954846693886673028) (lf 95665028186140) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959857197) (lf 117653516173364) (lf 3959857197) (lf 3959857197)) (node (lf 122610177982622) (lf 122059750137936) (lf 122610177982622) (lf 122610177982622)) (node (lf 3408207) (lf 990906278371524646) (lf 3408207) (lf 3408207))) (node (node (lf 34636696838159) (lf 117654187327516) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670170696942895236) (lf 102262903799866) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056429) (lf 6125012664882062114830) (lf 2056429) (lf 2056429)) (lf 86870478536732))) (node (node (node (lf 188423) (lf 112159112134708) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 783720896652492844) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 891800697216483350) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590043142) (lf 119855828140122) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959783715618958) (lf 95665967775790) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415255) (lf 1044959919126413348) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 120958628397112) (lf 3211543) (lf 3211543))) (node (node (lf 963853893275631750) (lf 102258474139676) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 119853210615860) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 7674485122781442850828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440987) (lf 999913478834225208) (lf 3440987) (lf 3440987))) (node (node (lf 122606218076311) (lf 1035953265466703900) (lf 122606218076311) (lf 122606218076311)) (node (lf 8486466154191170060422) (lf 1026938369496236110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 999890386271125518) (lf 7584194637) (lf 7584194637)) (lf 117656670355484))) (node (node (node (lf 1253511) (lf 8926117942) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 94566456131628) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 1022425976996937748) (lf 5839167571) (lf 5839167571)) (node (lf 2007225) (lf 999900282412793878) (lf 2007225) (lf 2007225))) (node (node (lf 10805715087) (lf 9060712560) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 1026916381008625710) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 1022435874480783408) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211559) (lf 120960239009872) (lf 3211559) (lf 3211559))) (node (node (lf 14563877013) (lf 981886979388424220) (lf 14563877013) (lf 14563877013)) (node (lf 1564833) (lf 102262098051126) (lf 1564833) (lf 1564833)) (node (lf 131407277777095) (lf 747685508469276684) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457383) (lf 999913479639531588) (lf 3457383) (lf 3457383))) (node (node (lf 2617548835) (lf 783713204902936606) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 116556554960980) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 720660612706942996) (lf 7584210991) (lf 7584210991)) (lf 86870478716958))) (node (node (node (lf 2885787659) (lf 963872583899070522) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 94565516820524) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 138003608682518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832141374) (lf 891800697484918810) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013707411) (lf 94563234840604) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 954865381221548084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439131) (lf 1022425980218163268) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309885) (lf 990893084097576996) (lf 3309885) (lf 3309885))) (node (node (lf 120409073901723) (lf 117653516173340) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 918836586081779770) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608659625) (lf 990888684440387596) (lf 128108608659625) (lf 128108608659625)) (lf 3187075)) (node (node (lf 774711505958748292) (lf 86869740535838) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698504331) (lf 119855224160346) (lf 14698504331) (lf 14698504331)) (node (lf 958547) (lf 7969732111551181389844) (lf 958547) (lf 958547)) (lf 94566925893676))))) (node (node (node (node (node (lf 286739) (lf 94566926106668) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 837756400431480862) (lf 1368103) (lf 1368103)) (node (lf 100344827885064449117683724) (lf 125352647983204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 111830139851395718072385586) (lf 6789194534027151147028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476770955) (lf 102263507877946) (lf 11476770955) (lf 11476770955)) (node (lf 792728653582860428) (lf 1035922479141093420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1022425977399590938) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326211) (lf 1044923084815794202) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 1026915279751708700) (lf 12013756563) (lf 12013756563)) (node (lf 1515673) (lf 1035930175722176564) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029675162) (lf 138003609059396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293509) (lf 6789194543922755797030) (lf 3293509) (lf 3293509))) (node (node (lf 981886983952621714) (lf 7516831772) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 112713432342723) (lf 102262098214970) (lf 112713432342723) (lf 112713432342723)) (node (lf 1049465172316979368) (lf 122060555780108) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 954858787440328750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 981871588507598878) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1022421578413490188) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056518695862450) (lf 1044956069761974292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774698310208405636) (lf 8926494798) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155303) (lf 95663954493486) (lf 105015240155303) (lf 105015240155303)) (node (lf 47834326425623) (lf 15235530912) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 120957286219812) (lf 3211535) (lf 3211535))) (node (node (lf 30238650327059) (lf 112155286732828) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389091357) (lf 8456355892) (lf 8389091357) (lf 8389091357)) (node (lf 23623114840) (lf 124809335472216) (lf 23623114840) (lf 23623114840)) (node (lf 3391829) (lf 8560118009296671146032) (lf 3391829) (lf 3391829))) (node (node (lf 88521357615255) (lf 117656200593436) (lf 88521357615255) (lf 88521357615255)) (node (lf 56630687948871) (lf 954875279510765644) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 747685508603494414) (lf 1958091) (lf 1958091)) (lf 8925904924))) (node (node (node (lf 1368199) (lf 125353386082356) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 783720901618548780) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192783) (lf 1022431474152505358) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 1044923084547358742) (lf 7986798647) (lf 7986798647))) (node (node (lf 783705509597364358) (lf 8926511200) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672337) (lf 918829986730311726) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068439) (lf 1022425978204897318) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244315) (lf 972881983854805054) (lf 3244315) (lf 3244315))) (node (node (lf 3825410071) (lf 119852807667740) (lf 3825410071) (lf 3825410071)) (node (lf 69823216607263) (lf 7516979252) (lf 69823216607263) (lf 69823216607263)) (node (lf 134705812644005) (lf 6493920523659648335884) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375457) (lf 990900782423916606) (lf 3375457) (lf 3375457))) (node (node (lf 122608365592727) (lf 126452159528988) (lf 122608365592727) (lf 122608365592727)) (node (lf 5436416071) (lf 7516979278) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 999900281875922958) (lf 8389501005) (lf 8389501005)) (lf 125353386082332))) (node (node (node (lf 1384581) (lf 8926265398) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 94566321930284) (lf 12550758539) (lf 12550758539)) (node (lf 14295916739) (lf 138003608666132) (lf 14295916739) (lf 14295916739)) (node (lf 15638143161) (lf 990900779739562006) (lf 15638143161) (lf 15638143161))) (node (node (lf 14026940557) (lf 86864908501020) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 95665968349230) (lf 12550824083) (lf 12550824083)) (node (lf 14564368537) (lf 1044959919931719728) (lf 14564368537) (lf 14564368537)) (node (lf 3211569) (lf 1044953871544025176) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 102262903357468) (lf 1269787) (lf 1269787)) (node (lf 104465954111648) (lf 116555749425206) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076870068535266394310) (lf 936836692819181580) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457387) (lf 8560226107782356140102) (lf 3457387) (lf 3457387))) (node (node (lf 12013854883) (lf 86866653511710) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 117656066457686) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 828750302298963988) (lf 8523735087) (lf 8523735087)) (lf 963857187447488517)))) (node (node (node (node (lf 1335429) (lf 94566926254124) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 918821191845249054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 126452293828710) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 7674674278363839266836) (lf 2007251) (lf 2007251))) (node (node (lf 13624270987) (lf 954875280114745420) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 1026915281362780204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 138003608715290) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 999895884634652698) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 94566456066076) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 112155421147188) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733455565) (lf 124809469542470) (lf 121510733455565) (lf 121510733455565)) (node (lf 3260743) (lf 7674674288259443916838) (lf 3260743) (lf 3260743))) (node (node (lf 1946378261) (lf 981901273039798300) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182403) (lf 963872583160873018) (lf 125908377182403) (lf 125908377182403)) (node (lf 909411) (lf 999880490666328078) (lf 909411) (lf 909411)) (lf 3383707))) (node (node (node (lf 565253) (lf 95666438012974) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 1026907584781385758) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1022435872064864268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566517) (lf 990876590483390486) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891648401540) (lf 116557293027412) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96218744414351) (lf 95665967759406) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110882003) (lf 1022413883442593828) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178773) (lf 855780696961564720) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546404981246148614) (lf 119852807651356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8388976669) (lf 116555749425204) (lf 8388976669) (lf 8388976669)) (node (lf 1876195) (lf 16846143708) (lf 1876195) (lf 1876195)) (node (lf 3424599) (lf 999913478297354288) (lf 3424599) (lf 3424599))) (node (node (lf 88521357582479) (lf 119855089664028) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217821735768226848774) (lf 112157703012428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056395) (lf 882793497424855054) (lf 2056395) (lf 2056395)) (lf 8925921308))) (node (node (node (lf 598023) (lf 9060614196) (lf 598023) (lf 598023)) (node (lf 8560118009301034123428) (lf 954857684640104492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027423944) (lf 1022401787740766228) (lf 14027423944) (lf 14027423944)) (node (lf 16577781975) (lf 7674593214670058078230) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 126451354222599) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 1035923578652573742) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076770979996205891734) (lf 124809469280294) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178789) (lf 891820489096872004) (lf 3178789) (lf 3178789))) (node (node (lf 5973155865) (lf 7516635164) (lf 5973155865) (lf 5973155865)) (node (lf 105015911243935) (lf 125352782102580) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003056068993060733092) (lf 720658413146783756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3514795) (lf 122060556189758) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 8456732700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973286981) (lf 8322416718) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 999906878945787918) (lf 15906676909) (lf 15906676909)) (lf 8926396444))) (node (node (node (lf 1646737) (lf 7516635143) (lf 1646737) (lf 1646737)) (node (lf 26941055131661) (lf 837764097012875308) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1022413882503069718) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 122060555862038) (lf 1007707) (lf 1007707))) (node (node (lf 7674638256168252850316) (lf 86868935032860) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 119852807667764) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558312547387064394) (lf 138003608961080) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 963882476215304220) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 125352782102582) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1044923083876270092) (lf 1908841) (lf 1908841)) (node (lf 3457393) (lf 8560262142076933308496) (lf 3457393) (lf 3457393))) (node (node (lf 55528357437477) (lf 1026907583170379806) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107537483) (lf 117656200904790) (lf 6107537483) (lf 6107537483)) (node (lf 62129454063665) (lf 120957017686036) (lf 62129454063665) (lf 62129454063665)) (lf 1026907585519583262)))) (node (node (node (node (lf 1335431) (lf 94566926385196) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 86868935426078) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306155323589) (lf 1022398488668962828) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 999903580813508628) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 112159112544332) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 94566456623148) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002018649834406084) (lf 124806382223408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 999903581216161818) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840616371656237060) (lf 963865983540641820) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126004372998013082) (lf 112157702848564) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832795852) (lf 120960238510160) (lf 14832795852) (lf 14832795852)) (node (lf 3457357) (lf 990896382766727206) (lf 3457357) (lf 3457357))) (node (node (lf 17044242358287) (lf 116555749425180) (lf 17044242358287) (lf 17044242358287)) (node (lf 125908377247941) (lf 1026922977944174650) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133264657432618) (lf 990874390923231246) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506559))) (node (node (node (lf 1613957) (lf 95666572345390) (lf 1613957) (lf 1613957)) (node (lf 7046832169) (lf 86869741010974) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551622) (lf 1044959917515800588) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007269) (lf 828750302433181718) (lf 2007269) (lf 2007269))) (node (node (lf 81604190059559036492267526) (lf 117656670666838) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 1026916379263418414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 1022435873675477028) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293461) (lf 855785095008075832) (lf 3293461) (lf 3293461))) (node (node (lf 118208171532435) (lf 7516618780) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576148511) (lf 117655261069364) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 720654015100207116) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 999903583229427768) (lf 3342681) (lf 3342681))) (node (node (lf 122608365609119) (lf 7516979228) (lf 122608365609119) (lf 122608365609119)) (node (lf 127008023044291) (lf 112158642667596) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 122056529264654) (lf 1941613) (lf 1941613)) (lf 9060335644))) (node (node (node (lf 598057) (lf 102258474139653) (lf 598057) (lf 598057)) (node (lf 11745468587) (lf 1026915279751774252) (lf 11745468587) (lf 11745468587)) (node (lf 14027391120) (lf 1022413882368851988) (lf 14027391120) (lf 14027391120)) (node (lf 16577798361) (lf 999895884366217238) (lf 16577798361) (lf 16577798361))) (node (node (lf 5435957261) (lf 126452763705446) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 1026916379263762478) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348821) (lf 1022424879364341808) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309861) (lf 122059079548998) (lf 3309861) (lf 3309861))) (node (node (lf 14563877015) (lf 102259816349724) (lf 14563877015) (lf 14563877015)) (node (lf 1564857) (lf 8456634420) (lf 1564857) (lf 1564857)) (node (lf 108203214782563847118798918) (lf 720660612170072076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506533) (lf 8560181070686570725444) (lf 3506533) (lf 3506533))) (node (node (lf 10805829785) (lf 783713200071098398) (lf 10805829785) (lf 10805829785)) (node (lf 7047159881) (lf 116555749523540) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 720658413683654676) (lf 7584211047) (lf 7584211047)) (lf 9060712476))) (node (node (node (lf 7379454317793767374980) (lf 102263641718842) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3020201997) (lf 918828889500385324) (lf 3020201997) (lf 3020201997)) (node (lf 48933972369477) (lf 124809334931478) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711436586065756268) (lf 828750302701617178) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1812127763) (lf 94561624227868) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 8456159284) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350227) (lf 1022431477373730878) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277113) (lf 8560081973902582349860) (lf 3277113) (lf 3277113))) (node (node (lf 120407194820755) (lf 112158508154908) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 8456732726) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 999889286625263628) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424627) (lf 127558248792168) (lf 3424627) (lf 3424627))) (node (node (lf 95119098552483) (lf 86869874737182) (lf 95119098552483) (lf 95119098552483)) (node (lf 14698520779) (lf 1035947769384976474) (lf 14698520779) (lf 14698520779)) (node (lf 974965) (lf 7010501419716539875348) (lf 974965) (lf 974965)) (lf 86870479306782)))) (node (node (node (node (lf 1597579) (lf 94566456066055) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 8043744273325080887326) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 1022407284762116108) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 999907978860085268) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 125353386082382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 918829986595897390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002017000365523092) (lf 124807858618438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 1044956070164627482) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 95665833492508) (lf 116558232961156) (lf 116558232961156)) (node (lf 3959857181) (lf 119852807864372) (lf 3959857181) (lf 3959857181)) (node (lf 122610177982622) (lf 124809469624400) (lf 122610177982622) (lf 122610177982622)) (node (lf 3440975) (lf 999913477626265638) (lf 3440975) (lf 3440975))) (node (node (lf 1288063580369010710) (lf 1026938369496236060) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8412670172895966150788) (lf 102263038017594) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941707) (lf 7010456380421731205134) (lf 1941707) (lf 1941707)) (lf 94566925828124))) (node (node (node (lf 319495) (lf 9060335668) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 783720896786710572) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 1022418280012775438) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 936836693490270230) (lf 8523800679) (lf 8523800679))) (node (node (lf 96217938927759) (lf 126452897726560) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 7896044228741662457902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631495) (lf 1022413883576811558) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 122058140024888) (lf 3227927) (lf 3227927))) (node (node (lf 963857191877664902) (lf 112155286749212) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823216705567) (lf 1026940568519524404) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280612) (lf 990869992742436876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473755) (lf 990910677626060856) (lf 3473755) (lf 3473755))) (node (node (lf 105014032031887) (lf 125351842578460) (lf 105014032031887) (lf 105014032031887)) (node (lf 1035945575462789254) (lf 1035945568885194830) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194605) (lf 7674638246268285353998) (lf 7584194605) (lf 7584194605)) (lf 117656804573212))) (node (node (node (lf 1384583) (lf 9060335670) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 837764092583657516) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 1022431474555158548) (lf 6107603027) (lf 6107603027)) (node (lf 16443580633) (lf 7674701301061115166742) (lf 16443580633) (lf 16443580633))) (node (node (lf 11879456911) (lf 8456634373) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 1035923579323858990) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 124809335144496) (lf 14564384981) (lf 14564384981)) (node (lf 3227943) (lf 122059750637648) (lf 3227943) (lf 3227943))) (node (node (lf 12416458905) (lf 102261024309276) (lf 12416458905) (lf 12416458905)) (node (lf 12416589985) (lf 102262903357494) (lf 12416589985) (lf 12416589985)) (node (lf 131407277777063) (lf 792721504743063564) (lf 131407277777063) (lf 131407277777063)) (node (lf 3228009) (lf 8560226106682844512324) (lf 3228009) (lf 3228009))) (node (node (lf 11208532131) (lf 783713205037154334) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 116556689178708) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 6051225691885624573972) (lf 8523735143) (lf 8523735143)) (lf 86870344515614))) (node (node (node (lf 5033271307) (lf 102263641866298) (lf 5033271307) (lf 5033271307)) (node (lf 97318390243469) (lf 94566322126892) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237843) (lf 1044959918186889238) (lf 121510599237843) (lf 121510599237843)) (node (lf 1720444884832075838) (lf 936836693758705690) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14161191059) (lf 954857684640038940) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423445291032) (lf 963872580610506804) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 121510733373595) (lf 1022431477776384068) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 8560118002699601379364) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 119852807864348) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 918836586887086138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 999895883695128588) (lf 15638257865) (lf 15638257865)) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 86869874753566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 8322416736) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 990882087907393556) (lf 958515) (lf 958515)) (lf 94561624227845))))))
set_option maxRecDepth 524288 in
private def p26817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189a73dc05f002e080270fce231b1e10d470f4e3b9b9a3d3421a8f489b5f36bc71d81971cf542a66d28d8f031a350283fce831c86065c6da45e3802600540c245598a5a178c32385588f0741fc3c14559841a1562853c14b1ff142961f98f88a147063464050a188c213c2390c7710e41427e2588626a13b0ba4313509580b24254050475b806600dc24e84d50a491c7e3ad877b0e3d426e26f84c88eab1dc43aa45578bbe155a349c7790d26016233bc67700b11b4e02c86d303e51dd63a9877b0f0d0a9e153821c8d771df435d469d8ce61a72303c7850eea181a84cc4351137129444d46b18efe1ac234ec51b1a21130e34e84c3059d425e52e832114e142568478690a12703cc096509182ae04e2845cb5f21162dda377c77b0ddd1dde31987338ef61ddc30347318ef21cca352c77d0d4912a632284a90e62155a847c77f0d39423617b8ff8a1170cf455d472581d601da369c6d10d2119de34987790e4906263bc86d282c7058c03b41878312006c0c344a19f1218b42c586768933126430784a0a11341dc28585b508e611c412e8259004d421e1ba836d092d421617382e52075420e33883390e9941d632490748e5f1dec39750818e9e1c8a3aec7710eb941fe3c28748a0fb1e0438dc78f0e3540562969014a0f718fc2ef8678a0f3037c06250778b561884285507582520bea839c3a70aad40de39d9036a0e3184417284970716009a837c44b0a5141b62e580991f5541ae1f28076a0830fdc232850f0a153e0633a8f7f06323e0417282e720811b163be86c48d2b1a5402c4f7f8cea16cc13282671efd1bd63bc86f48df31d1437c50698bb21a323b3c5d90cf1165e3b38596a07b19d431282e505ce40f428650678cea141c312831a8d131a243c15065888217d2810c66f07de171c81050638cea09841a48316a01709842da4739872e10a2346c66f0e7640dc39c86790d1a17dc80550618f1e1ce281bc66f09e613c42c890369f4f19d40c083fd1f4e417a33fc66d0cfd417e33a826703020c6282ec06f00e6076a82dc35d1e9d41662f2867e9f5b3eb438d478d8252398a3a6c6430cf91cee335878d0f221a3434487810e764162345c68b0e993fde02c8ff70605416627984f10b1617f433b50578202050282ac5d90c8619e2255c4d70955414e2338469004d40ce33a903289a319d40be90308997134430b84ca8cf7179c3368643068619ea828c66d0cee4014827c66d0c7e177c33d455b8a5a156a826c24104761532825c5310a6a08723b2c7650cf11d8e34687630b2d1d063458740a093171c823c66d208a19dc3c0868d0e721e347cd504587e6179433685f70bfa19e422a84eea0871e1439d504187fa40f281fc09302fe40f61fd8026a0770fe41fa802688ab115439d5039804606121bbc09306ee04240135017a02e1e4a81bc6030cf140d62998535004d40ce1a5831aa06311ac28c850ca05f190433c502d8f121c5e3b88716a05717cc814c7830f0a1db2813cf850ed540962e88fdea0470fbc33690218f221a2439d878d0d1a1e0433b85fd09dd407e336867aa03b079c111501b84c20aea80cc52f0b9e3f7a802d0050f19405e3bd875a853f0944161829ea02b0e9c2ad47318eba1dc439850138b2e1cfc3b88766a02316342ca85f5052a10e2807c5bb201b19ac33b46798cda19e2805c7810ced402627784090e271ce43c78712a00f1ce4802c78f0f011b963b886e4a0071b943b88794a003032c064801b00d604ea7ffc21b0bd6087a7fec047043617ac7e34ffb80623fbc08d4ff9860201647fbc6f70d2b1da434a4ff586da0eea7f9c0350476077c1004ff188d6141a7f7c0ff01fa189a7f6c0330c720482773c3db08a53b8630c8625099112d625784b50c4d3b6e7708ee707aa3b6a770c3d707a63b827f5c03302b601da7f4c5310ac616d27f3c1df03fd3f860248fe09fcb3b0c1e58ecc9fc708f411d82889db317342c34ed3993e0f1c6504ecf9d9e3b641e28ed29d9f0f2c1e88ece9fc30dcc1dc4fdf8cea096c2da4ea1846e08cc7504fdd808e08fc03b4fdb846a0bf27ecc5030b693f5e07d815b02353f5612b85d107ee16d2261c77f0dcd12fe26184bf0c4d3f4e1ed84569fa301241ef80769f9f00c47e54fcd88ca06127e5c0fb02353f2605380a90ba20a22053c031014d1b463bf86d0801f011c0074fc78476011c0ef821e801f087c00780769f8b0c1418380769f8719b432183450d013f061f480769f7f05f47dec34b1f453eee07c811e9f7301ac2744fb788ba135c2544fb582ee05ec0134fb388d619cc28683fb07753ec633682e30c860c347c9867a9f5f3e642924fad8f1e1d1a22ac6890f21113e227806f08a93eae21f8fa987da10227d3c6250a193df67be850c9f4b10fc2944fa38cea096c18b4f959f2a30327c8c52b0c6617147c84fa189ae14922a5c52f0a953e7e35f87790d513e7633983f70a153e6e33685e507e619e430184ee9f333e143a3419f8252067a7cbc52f072e15427cacb51065a27127c9c7910df71e1437d4f9183e215027c7c43f0a493e3633687390e761a3434487810f2219dc2c486788ecb165c3c887850ec93e2e172821e9f1319bc22f84ee9f0f0db41ec86370c720e727c2c78f0f193e0e34587969f03142c31283189eff142c7bec47108e6009a7bdc37307813de61f683a7086d) (q (ReplayFast.packedGroup 6 0x14b43238732a29b0cb45ab514b866e2e7a8a4c16d0e7619f28a3c267062d0a8605a85e9054145160a0905702060c528a1c0b50bd242d28a0c1290c9212ae22e84aaa27f16cc146513d87e602d42f48438a277055c09f513981c610b289bd13716aa0c7c5ce5137865a0c9c584513580da01c40ed5133a2660cb41948a94a2672d541978a58a26301bc1cd512f88c6126a896c38b092d44ae0b39062a253054c09c51278b9e1542892c5cd073919de33b8b72a2473e64293500188ca410428781812001442612d83128cef44244a7444d8cee1132890c5c10c56403288fc08d019544761339052a237021c053511588be4452826c64b20994466316864109ae444c29350cb8af6432a1b8c3710731445e1a490e0a20f3e34277858b0b22441a88ac62d09423e342778791221d444e3a487470d123e14888d00d0b1219e2887c5910cf1443600e82e8a21715bc1d18566a09b15ec8265109865a2bca883c67921fb1e44344900ca09b159c2b585990bd6413487e821aa20b119424b51038bd6159a880c1e303f943fe2e985b4a1fb077c2a650fb86da0ee2857d0cf087e42bc3c550f988c6125a87bc699070143d6120821aa1e7410c27750f18c5a433a02cc37f0dfe0162877c6890e590e4e2e683930a9543b604580c2a1d70404874c1550271439e1268586a1cb1b8c34850e382b6046a870c2610625437e04580caa197173486550dd9fde046a86dc4650a1e0e5c24b44a1a0861a2425050d9825e435e35d86868e73173439c50d5811641e2869c08b01890b5616a82d300ed434628784650a09433e2e3900ca19b173431d90cb872e152a3b7c43f0edd4326803900ca18b038406450b781d6076a857c68b0a4942ae23090a187de13ba84ac2351ff1424e1258586a1130fcc277507385b20b5c03b5071820204e2167c6910dc60b3a811c46b0a09404612a830ca013037c064500386da0ef2341c6830d0d3e261f78f88a0030b9c8384ffb805242527e4c67321113ece2f490109f6319bc8044f7d808643127bcc52f216d12a629684a8894319ac2504f4982b23fea3c7c6731ef91e160188fc88eff0d04801477d8c8a41ca3bdc5bb20451de60248fb28ee30ce47d8476f8bc23de23b4c133215d1d863398f488ebf00f484945578a5a155a153c047054d1d4e33690a08ea31934855429f8bba0a7a3a7c04520011d36336874c8a7b14ac29e4111805604420fac02d03e907ce01681f2870300bc1c0437f805e0dfa1c1c02f0705027e014809e813700a404d409d80520272050c029014104be01e812e825b00f40964131807a04c2095c03d025504560158114816f00ec05b40bb807602ea05cc03b017102f601d80bc842300fc1084213807e084a107c03f041d045e0158116870b00bc1c241138056044a1d5c04107550eb602083ac875301041d443af80820eba33ec66d0cf91c563c287148e4f1e1439347458f0a1d42395c78f0e551c163b487048dc31da437046d58ed21b52355c7690d551c3e3b4870e8e1b1de43af46df8ef21b7a35fc7790d7d1ace3bc86b28e031de438646cd8e021b3238cc74f0e311b2e3a786ca8b2f1dc42cb47378ee21dba394c77b0e511c263bd87528dff1bfc38447118dfe1d82381c6ff0e6d1bf637f87108dd71d1437e46e38e8a1baa36dc7450dc51b5e3a286d68d0b1dfc34246998efe1c0a341c77d0d051a5e3be86da80b31a6402c46918d2e0162347c69100b11a1e347805880131a1c00446858d0a002282cc66d20b10c36338830c89e719bc27944ef8cde13ba278c66f09e113d633784f48a7f14ac29f45418a56150285dc049217542b629990aca12301148485079808641e280ec04720393ff611d8ffc9fff011c7ff504d8a5e41327fac0491fe9415e0229056a18f179481750318ce640c27f8c6731fe13f9e11d8fe69faf00cc7eb4fcb80663f2a7e7c15b1f9d086e023821a843b011c10e421f808e087a111c04704450ef602483bc878301241e043bb80920eea1dcc04907710efe02483be9ef701247bd4221808e08820ffc03503fd3e2e0238f8a8a1319cc28445078ce6141a18dc67506351436339850c8a0b19cc282450b8ce6142a056c031015902a601880a883d714d40f543798a660de208fc033023d046e019811a818f010c06340cb8086032a2b6c5310ad93eee0198fba8277011409d413d808a04f20a0c045028104fe022813e8193010c06440c38086030a062c043018902ae01880aa815f00c4057411d8066047209cc0450271048601981208a9b14bc2a6454f8a5e153a2b5c5310ad515a629885688acf14c42b341fd806a07f2102c0350409080601a8200840700d4101439b806e0e6a1ccc03707310e7e01b839e873b00dc1ce43a1806e0e82189c67506250c5633a8314862f19d418b43198cea0c622a8c52f0aa1410633990409cf700d473d50778ce641da825c04720953e1e01b8f868d071a0c00450c581860234861c08f0b69430627d8186a17f189c0858722a17b16b413382650c4e3e0e236846f004d1c8e2d685ab012a40d2340c66d0bca10e43408f830e4542ee1b983baa173010c02382b8a007179c05a8fc320060a8a859d0b30092132a85bc5350b5a080414550b587da10fc21c50b38c9a132c2668375077542c6231849ca15f11bc85550ad87ba0f8c1bc50ab89c6133a7a4c63908ca) (ReplayFast.packedGroup 6 0x4002910c5cd071a154290fc5d1051d48760c09146a0030044312861120020e2c24f921b82ba3f2a8b9c64b22e6189a90cc6550cba189a89cc0eb2271485e6db8e45033a3b2a90ac0dd21d9484e022804303a91dee3bd891ca42305f481e920ca41f482c18c520d82fa482c18d503d8c4a40f2905c5b304ca099c3c75209825239ba38cc37d0e31481e321901ea40b1274211849aa20f19042309106a40713d43a08797218d480623091fc8efb14b43be51ff8c4a13dc2808f7f063547f68069007211147ee22385bb201a2aa6554878a8ef71dec49051f982aa04fa81ec50d07fa40f28fbc46b099147d62e7828c8ef71dec48c51df89a205f42d9831a8ef7477c2ec86790f221a243bd891ea3e7111c1f98436a3e30fdc8184f978c763e5a3abc0d50592026c84786e68e3314f420187190ead47be1f2839aa3db15ec33451eb874e431c3ca8721086d47a61bd8402a3cf17642de844b0be147962b782c10be5478e2b790cca3c30a2414782d90151447631291c1223a0c628edc38b06f12a9e32585ec833f0d140cf4aa3865a2a9a488c7450ed91dee55190cf0bee1dec317844b12220c9c54e832f154a28f47df89d7153605a43a64aa98d1614a23bdc5d90ef619e22c2c5cd085210c42a580e70b0a160c03b4aa3a3b616ec5518639201a18ac3178aa9153e436c55290471541477e3218912a3bb185c3344aa38b762a8a8edc4d50b76176480685f7224619e28ecc17d2081475e8138678a3ab16ec317900ca3a70c9c54e51d1872e127a551c65f201a18bc55151cfa04e17c232fc62d2019195e32f86570c4d04ce010801b026613e28e6c13d239704140818626a393097c10c85eb056d471e24587068d0f1a5c34351c58b32169c2165159a2b2161a219c4330b3e10aa8e1c427082616d28e0c2e504ca0c628dfc6f90d6d46ae1e2836b022646ac1bf470782b2047236bc6d70e0d46f6159916ea377155410851b98b9e153234bc6bb0d2e04ac10781950526030a8dbc5a10b6610ba8d0c3df234146d6020803d1cd10b2e34886e305951bfe1bf86a38dfe1a8a8d9c41d08b146c60738456a35f04ac003820ea1a30fdc86851ad8b32169c217516f8ba245ba8d5c6ff0d7146a603a806d08ad460e245916aa05716ec8154fe587961a4a20fc40f083e16d2246c4e90c72192c3134481890212343134ea581ce10642284dad878636b47528ecd1fca0f541e891831d8945362a4839c9d8f041c3134dad9b5a3b1c752914ca34f03cc08951a583c608022a3c5470401468e11d821aa34315841dd519f8222000c04d519d897604f28cdc6370a9946562b085869d8303ec08e4ea59b5a19847634dad879e3b041e98ec507863b2420a8ea51b5a3b0e07084529d4b0f3c76083d31d8a3b2420a83d71d9a0f3c76083c91d860db41e1839b0a923a9429b83d31d8a015c1dd84530aa6158407380ed1d56358c75781dd053246528ccc0f5031a044a8cac273042246540fa5197810a02a28cac6970d9d084e17b81dd0425460e760836d23060e628c9c079017202748c8d08f0d4d453676683d1229a3b028c7c06b08ad463608886bd0259460e20a8ec8a2f7122c08e514d890e3b22835c08301b60312826c243040140ae815900ca00700dc8354baf88d6133246fc0d11d611dfe04080b88e57034c6d44683805600bc0168df889f33e0c26644498216009a221c3d920050fc60ee81f2854709fc0ff42a1873a10a2105c62b20a108261a2864322c9068e33f81699f3214a2091c1230cee05a45ff8c01175e0d1432185c722ca18bc5a34169a2f613ec33b90630246049c3a6879504121c843bf832d0e55049e8a68c12824706542918123024b2ffc4db832d168d048e326917b0a1e13dc27c84fb20c619dc091874d0f2e0824345852709aa44cc831825b1f46174418c835706b6184431182e50cd20a247ef82470bda15748268200824719dc831864d1826237c47189cd17be2f4457291830c5a0d042f480b50d96420434581a3034214a42938123024a049c0b484490886135426783a3087616542c583f1201a1e2437282a1054608a41058682a2d70574090515582c213a403781da8f9b0b9c18c472b8e562f3a3bfd16b155508268aa87970d161b2c3ca87210dca190c1a289cb0f9a1f444c3891d228602d4293852912ea068c1e984490a1e04944cb862d22ca16342e4877f05420824167518b89ae043c23dc45d08f51af635886bca31302140c25187832e36b2323c2df0c8d461618d82e702811cae5da914315c512ae26b872b0955460e33b87970e9a45368a689cca2d3170c8b447358d2a1cd426d50bda17a0c4a8c0c10102751cae293872b0e8d45fe301859109dd2e1e12882a08b131e5c3c5867f0cfa16242fb900c96fb2e1c21f8b7ca2fb01ac08e517b832a14828bcc1f10c6614fa3a6c3450e9945de1a3867ca2eb0d1c2f3867ea2e719642b3517184ae0aea8b7c2570b6945462e39150951b17042e48a8ca2db05b422f84f0a2d72c5c8a18b22a2d30df42a05167841a41d237ac6e90dea0c0a8b2d00d200a19f2393c7270f21458e85e8318a2c318dc826515f8b2613ba8aec7270e59456e0418026a2b3192c2b651578bbe191c3c98fc295bf179c56f51559f8645542f38ad0a2ab17947e14f8d8c5e3e3481b515382a204e28a8c5c914ed453e80b85588c8f))) (q (q (ReplayFast.packedGroup 6 0x4a662cd92988efb17843be42a384860a8a46fc0d311bd1cae06c872aa2a316ec8a850cb8c6e432a546c5bb1519436e31d90da8ed319343b4475f828a1d7a2abc63f0aad0a9e11e82a6a587020c96142a581be0a9291ac3d924694a1e06d92869ef30f8c7bc4ffd83be3ff27fac3d91fe93f9e01a8fe6a1fb43f490341638492058a9b9c24303f94dc68e0831904c2086a9b7c399264a0e7236bc0e7015d0e1631d854e87030f4429d80a9014e0ffc13583850dae0e02861c64f0ad51a8e01e81490d250e06116853b03ba07d2050c0df018e0a94861405780ae014c05086a307014db613182b321854dae8208520a6d303840e090d2a6cf08e49b2c14f0d254d8e0729334a6c3037c876411785de045a9afc0e7083a465a9aec085232e029c812818aa6b716642d48288a6b31934269535781c2031a7e0c24b1f814d5604980910b69468e0ef91a2a6a71e3c9a8c17f004d1c960a98724a69f0fb4201534d87b60eea15ecfcb09310ad615e85a905694d2e29685d70ec54d26284850b08d6148a3ccc19f0d9a1e647e15331a66210a20f5c1fb03d54496892842e885710ac21785cd24694d1e81a8f8706da189c1728026a68b1e243aa8540a68714cc297839ca6734ce40d0534182a641c299fcfaf0ecd4cf606e90d2a6771d340cf93398d961e5a99bc0e3266b0214053520d8c4a47fc90653338146097404a425584aa1dc2998c5d1014e10ca997c6170c1e4cb61b1866889530e9c2b884a8a657142c0d68504a047146481146bd81e61af28d3c145234d4c6e011931aa6531b0c0954ec782123b1a993c079264d3e5e2e68f96a64f033c04e53258b9a1532991c27d0b694c8601783cd0d294c7e04080b88d7306cc0ed41138d72044a949c0e725254c7632d865323950a4635b86f906050a1e14385a105214c6e25d83b8a6331aec09753178a920802381c16125811ae635c870309b54c560d4906aa62741ac8b853118036029a987c561043d4c361ed83b8a61713ec28852f7831a4bda984c3e507394c1e1ef83bca60b07f491c8200a607108c054530181c602a297fc0dd01894bf607180a6a5f70db41ec8398a5f3035c200809ca5ef01ec04e43a9878e0ea2126c24d00ed4bd6232850aa5e7051c11c92f182564a9e18086c38df21b0a35ec1450d7a4a9a8c0c1a723014bbe1ee83b8a5db070483552eb820204f2974c08301b602a2973c2471fa14b9607c813c8ff31fec3fc8076a5c702143c252e181f645ea7f2c0411fc94b7e006801500ed4b760f182e88017002c0098076a5af4b5c08e52db9fde0472962c1bd2589467e847919ea37f46fc08b445187ce03ac228436f86de0e6a96cc11b25af3fb47f752d58c9a192c1de52d380820dac02c52d187d21162043c087011216d2962c4b725894b3e2a4839aa29b0f948a65231847648c205cc43501714b360cb877ea54700ac95152cb805605341e992a2a5932584499832113810eae1b5855507554b1e0df90eca58b055c8c052c381b6029a960c03101c601da385c3e708b10dfe1bf86990e154afe252812ca57b03d41778110a57709cc04f52a584564a9295cc3df0ac242ea95bc6f905f945ee0ae917a9f7301bc7dc52b588c6137c31c849c8d7b1af408942a5811a0a9406350fb87b243ea7e0c0ed1f814a7624a92648eb316b42978535253202a403680e525391d1629f87450eb14ace0459034a4974a2492552998b5a4aca62cd29919620bc462c52b3851e4a6c14652b18bde3282957c6210c1a0dec23c849d13254ab620080d701414aae176814b02214aa60a292a781e604aa952c2f305f94a3e9478d09079a34921f8c2f107e14a8e34a86b502254a8606d808301854a7e01a8031051d4a761008288a53714bc29a904c988f03640688c4695db0bdc576529985da0bac629529780e2048294acc9905da3142949c41d01514a46017802d19654a3e1ea83d119fd1b4e0ee86d2a33f1ac48cf528d8926108c1cf528b883a113a944c01300b602a2943c083018d0b2e2f782caa50b4a14673822919a14a1611b822d197d4a0e68c85ef19bd49160319244a5030564090527f81f6047a926cfcb00ba493291bc151246d49f6297853524a549ee29d8c9ca4f3010401e8c72a4ef02a493ac01b023549ce30a86210a6214cc1dd84cea4e314c429a821ea4df14bc29a926d848e0802935cc9d08f2328a7bcc52f0a66121c1ce47a780c601b407380ed1ef10b2e14c82ca8f4b1e9c3d580768f471e8c3d28076a4d310541f0839aa4cf0bdc635524d80664932932c15b0241264e2978531132e26542b88992a4c714bc2988937126a15c44995261a4a224aa752c3e11d49497e297853100c2017c2c3525d80ba3f2a92dd2490cd146ce07391b2a1cb439416452599fe60ada92bc0e708a149560bd81772069494e1228200a4a3326464982ef18a1493e6878d29094a31ea926c0fb2497021481a52498a5e14c4923c07300e2161a922c06d01d2038c7bc44f387e613ca921c3e9248303b422b523f8b32168415d523d83ce0ba291dcff3246248e62e7854aa33b055c8ce523781f2046a91ac36d073908fe11f821ea46703e40a8813ca463077c0fe522f81ca029a916c2011fe6091c2b4522b85ca0994189522982b2046a913c56d21ea159a912c551048e152a911c13909a204f2563c44b088e2b1a800d0410a1e) (ReplayFast.packedGroup 6 0x465aa4ac79522e940b62dc837d205a43c2a49c641222952462ec867ea91f15c43be4fa1888e197c3c18fa0a05b40b49e853cfa79e1cfaa46c343281d401e0b39006a91716ec32f53af87ee1432803d3af200e43c2a44c0dd0185521e4ee82c313a52b4e2ed85dd15a5409e813901ea90b0f741de54838116060aa40c64d0cd1473e2ec91cf0ecd51fe1bd8496a143171c30185f7219242822c4d0210b1219f43a08603214109361f4824ca8fb10fc7d04b9b888e16ec292878320192c1e1f985e521e5258e5cd8b0712c551ee31d854ca8f30b7c31a8606894319fc2508790a8ef144c7b84b07865a2c1aa3ac46309be13322fec5fd201946be00e802103151b4e11386d28dbf1afc36f91aea8e701e405b54718c4e3b1c27e818aa8df04fc09c864d2395058e1f180370086037c0b1546d82b23f2aa35c01b00d6046aa34c4612111519e29f94658eea4482a31c0f3254551861f78596a79317349e4539184ca4e42800c019200104ce02e8132a8671904a1951698c6245a22adc63f0ab52ece2dd8bb2a2f317148bc545f83c6494a343c03f0d0d4d1e0249346a7eb4fd406f81d2a8af170ca2b49df866e277aa2ec337066a277aa2dc56f28a5515e1be9456a8b34e3405683fd2061515e21f934ea8ab1cdca29c5db088e17c2a28c335155d0bee10382faa31b03cc8c650658b7a4192a27c36d0735513631d9238a897111c2fa54498bb217c253cc5bd14f13f5633985310bd63f52a23c4471769511619c940ea887077c98b53db8b8e4f6a276c60509da19c412985bf0b2d29f621f8a7ca883112c587543f87c6127a9fbd3f7286550f60948a82a8770dec24f4a59a876296418f890aa8770c7419189369f53095c14445cb8132172c7d45439869a0adaa1ac5d9286950de2238524a86b179459154338bca407a140c31f155909e613c82810b6909562f38254a8033e0c81d9401004d2e1e1618b86a86316c415d542d8b9a40eca168026a3eb096c8fa542f816a3732a16c38d085150ae2208980a8531e44a13c689224105060818140a84b16648d6843107c2115aa11d06b050d508603582daa83f44d41b3541d85ce05fc18a4bc78bb217945e3541b82be076aa0cc0450086072aa0bc021030550562208b82a2170fb42f8910b086d504e8e581409fe311ac28694131fe1479612f91e4a8270fdc28b541182aa04f2a07c5d921f9503693f811f05ce0c52a05c2410441477e0be8519207a477aa04c5e50cf11d4e3a9902f88aa40baa03c5d9205d1cce33786790f261ccc3c85405810a4c029aad355030517a61f985e8a80716a41465401a73a4ffe1c683788ab7177c2ad53fd850e173c10053fb8b72165a5d8c23d05b52c865d88bc908822ffa58acb2116292d1e2d983fb07fa4a7c0134b21968e1104590515f815a4e34044850a82a314647f8413b82a204ea399c7332086457a9f9c5e727e54fe64dc912113654fde22a9088a7eb074c0e7808b018d4fce2f28acaa7874d549e14d578326355a913d39d244d4fc639b874aa7df00dc01a8550a7db16ac313452d88ba14b27a8c5ef1ea1479610c91e4a7d718dc91251dd8c1e47729f4c18d1ad54f9e0878e14a7cb0df49a753e382fa0c5a9f0c261069e0c5a9efc64b0acd4f7630886190cd14f6e1f68596a7b3065c6ea45e98bd2165a9ebc047009215b2370c5b30515083e10786e10d81087603a821c853f083414f53bf81ea0442296c52d277d4f567f7811ea7a7008c012909ca7a311049a753cf8eba1df2771c4791dc54f3629685e10b2d4f2e2358626a79300941c69224a783176c9e053c7810a062a9e2c4011c414f0e763818aa78311042f853bf8c8a1cca9dbc45f276d4ef62cf85b3051d4eee01a8031050d05c60b58171135d4ee600f802303052ece2de85b9176502ae07280aaa76f0fcc27a50658bb641929dac261062d4ece905903d063135f67048e8d031a35f2208c411084a16d29d7c45f275d4ec632684cca75f0fbc27a53ad810e02a29d5c9110be54ea62b493a78b32169c21453a58af64e8e3258568a073007c81c53a19cea06446af47118e2215da9cfce111d2206346c0539d80920edc013539b81ce4cd29ccc57118214e5e86982b4a7034e042825395808a010c0e95067a0ce16cc2845079856e41e415f53939dc24244269539185ca4dec18d52258aa248940fe538f84c20d3c18d50f3a05e11848798790a71b021405651e58bd60adc8f28568a71715bc2f9520f82fa483a9c4c08d063104ee07c813a8a7f1704315853ea70f141c284847307fa009a9c2c47107f614129c1c3f720494e0631085b4a6ff096c144537da6f6470299cc5e7016a4ce480f504d8ba2487c826828ca6f7007401081848e8b16e42b8874526f315c42ac52af89aa4aba2c2c6370b091236298848ca2c719d48b150bd8cea42f287ec5bb21f94ade11892b68227053408952d3878a4b4a8b9c53122e5455e33691569f630fbc7d8536787ae4d9a3acc59b0eb104ce0328132a2a703e48a951eb8bca47aa9bbc5d9240d045e0a581168e4b011439252bd82964af298fc0d3263d4aee06a92ba8173034c05c43ab87a20eaa95fc149257d4dd60d681da87e3089c1f8524b8062492a8c9c0cf232546ee11691baa62f091c98b4547848e151a999c3f926654b3e1f292cea61f090498752458b3649123d3c59b0f4d)) (q (ReplayFast.packedGroup 6 0xc0a5b8d35f1a052dbe03281b902712b7615592c6946b06fc86f41f199fe14bc29a80d901a6035c66b8c4318520a8c0f88cb304d60fc24eac3631939235e26283c0906f0d9464e453f85ee31c407c853f19391d1625d8cfc8a7f0bdc1798c7119e6054c0d8813883e3020c91741c5838a0a4c63f41c58a6a14bc0e2820316de535c29882230a7e32b40f88309066a53e4a28453f8a6a14bc0e2820316de535c60582f31962333c298883713aa2dbca6b83330b5a188ca7a820d0636235c81a41f18a6214d4111852f038a080c4ea8b6f29ae0ccc60585ad0c46330465682f518da01140f8831b246e40d462a82ef10a507c6a288a3503e229c20e2cb6f29ae0ccc60586230a6214d488487450446514456e8ac529e2330417a8c6d038a14fc1758cac95bb535c5b78745066a0ccc311910928a20c845734a3597320cd456e4745a9ae0ccc2d6859b0e8a0b4414449d58a5e535c5b78ce729620ccc6058531181e27dc51a8a0928ba1d1498989d503e22dc42b88a38a627535c1998b6f19ce303c504945d0e8a168c2d6859b2625303ea6b8b6f19ce0ccc2d185ad0b360cdc1a08ac50e8a303c989c2d126260a2a607d4d70666339c5b78341066e2b143a2853112c62c3429794b1181629c40f88c0f16e152c65cc83371461339ea6b83330b5a188c1894ccfa9f22aba65ec5a30b5a010c02382be8e8b168c2d685311f8e4a6c15b41c5997e2dbca6b833506820a6c5048c3b038a333a29fc1ed16de535c2978531299a14fc19a8ba112c62e645cf862b0e892dc66588cbd05e653dc6564b6f96de53bca734b6f96ea2ddc2988b710a5e2dbc2b88ce71f8e5402673d4b119ce535c19985a30b5a0adc6688297157952c65bb856f2961535e29894d716e22dd42978b6f0ae22ddca58835b06ca326aa58d4b12a0316b42cd9500a96314bca588b6eaa030a24534832b15ed53fe2988535047a087a933d267193153f66358197187153ee01985350a66022c07d8026a9f32b740f88a46a9ef14c429a94d98482087aa6bd4d718ff188c63f911728734eac5ac8b0d064e24ea9d5d3ab065a0c7c5d053ab939e0c844b44c7f95ce2abc196892098e731b463f855518e52b862d185ad287114fe297853105820b4456e8ae715ca2b842e094d90a7d499e9338c948a7f4eac29f54f389be45aaa6bc5310a6a0a4c11194d70a6230444e4832d16a553be2d6862306b60c4aa6bc20d19860d7464a4c0ba9d60d5ca7b94d729e60cd46058cc2a9af53bc31185ad06ae0c4c29785311732258c607c571173d302ea7994f7041a14c42d183610b5a53ac1ab82b70c460c4ca7894ef181e302c19094d6a9ef53bc297853116de2dc42b88b74a9eb0cd4a7854f3a9de168c1b085ad29d60d5c15b8ae0a9e3258c1068ac4a9df0d8c3318caaa9cb53944874ae18a5e14c45708ae50ae22b72685d4ef1a1553b6a768c9ea4d314bc2999268a9df34942aa8cc8a9db32542aa8caaa68b17043159345224153ae2988535047d32d629885330775314e67e853b1969236629d8cb708f2314a43acc29185e11e460b483790ea23641068836981714bc2988c0aa4d749ac62854e9a4f632aa81ac17502f240d2a6ad4d519b95146a288b0ca9cf2ddc57b832116c1425ea72909715315396a728ba1065e25a2a72c3250646273aa71c00b014d5336297853529995386902839aa9bf307464b82731925537664982eb1931428e8518c50995f08c411a8caea9b70dec24e441988320e6a25dc5310a6612ec1de5399995a14ec662448f891e533a93dd27b1925302e9cc8c0aa9af14bc29894d6a9b317742eb8ae0a9af2d3c2b88b52979b175c2ed8bcca9ab315c23c8cd6a9a7090482554d18a5e14c4037806d0b0d52be2988533295d40ae315902aa99f0f8c9a154cd848607fa941d2831a614ac665592b1192d532e65c853b1a0553262d586210a5e166c299860d07c20f8c217849b073d4ace08092b2a7f70f9c22b535996b2273c0878be097374fec3c848518b76411a2add07b202e156a3eac7d506522142445c32b065e1e92444c5cf0af6466a442c267018e072a43fcf711baa10d47b4487d88d64d6243dc87710fe13544448b9b0c5a21ec26f888510fa14943a38f85218e222aa63c3ed23d522162238884973721fc26a8b9b110951562e0907b0ae251543ca54c587e643ca76aced5086a3b729c3d3851f6a4e1a98dd081086d4b9e01a92e6a33b0f7498d919ca987011402484d2a1ef43dc34753938c324e4a99cc347267153066c181931c2952fe0838184a97b059c3a953fba08613ca9f6c0c321da451a80ac3db077919163229014a5a319cc9f6850c8b1714ac9fd440d81ce4b42202c40d0b1610123bad0f10eea45a2a5dc33926ed52e612381fea96f0b94132831aa96b0e3c24f50158bc24052912c38f24491f3608f927f0f994f2e042802684171704105471f8ce64f2a21dc55b0e3e10eaa59c1cf0116074a255c12909553f8e7f18220a84f509c3b654b183da519aa57c3df077551962e094650a7952b62d984288f071e0c294533d83524cf23c1c783224152ae19e89dca9533e1433d54a787ee3ed48184455a14a1154a0443ef87de43caa52c34713f9528e1a3834311d152861918a66a93f1744214549d865e0c944ac549b8bd62b8a32fc5c10cbd11ee26b847aa9330cf433f549781ca) (ReplayFast.packedGroup 6 0xf240cb814921ae4afa205c52f0a6601cc038806b02c24d0c638839a880b00042988ff500020f045e083c118ba000461480e3012e185431085ad0c4614bc299877f1ef2108c1cd807320ba1ae40db84cf063607145c0840517060c9c5e444058c82102c5d18531179641ec3ca8717080a112c5e7440b8a5e102c1938b788817171c5c287890f021c5c7c2910f08152e16193912117092e065e1832717011dfe2d58c2901c6188429785330a16317c24783e302c20e6c35c81db18860654069851b09461d7e6468c6118ee1dfc7cf875e98db05640ed4c5f98be310c6468d2718da038c89a8c7120ba4d0a638c6210c1a0e4424d815925be046a636c19503664c7c63b86a901ee1afc95f4c5f8c42038c29785330c1a0e7c1cd80a9093601cc93a4c5d8002188c30686150c424b446968c5b8846144a614c4190a5e14cc6148c89031e317c9468d18988710642118d18985314c47fa84351783321c297853317824a346864bc1831e31725b7c2f525e51066297853307c210621e0c3c116de34b4000853124d23fd45e08c0b9a3e10d46874bc180023de42988ff50c4218542648b71249e14bc5de8bbf181615c45e04c0b80023de431086150a623fd4264852f177a2f0c5ccc62b28c92dc60a9918096df0f046534ab5808a04045b746bba4d232921e0c6bb0002188430683c107c249a49a1849b194a06b407586f982c2076a1e0c6bb00020f0437c8ab387b232d24eac5ad0c4623ae1ae83128df306b482e9343268214760d686150c4214bc299860d0df20e6c47584cf093613ec28e48eb8b56166c7bc8161085e235e07181da8e8b14bc2989092878300041e08f7919490f066508ca30d760f0400086150c4214c43068ff5193e10d43a28b6f0202133c63584a5177e20dca7694eb0cd120de310852f0a6618341f294e126111d1635d857598a2064c60e444d8ae215d422646bb800203ec35d849328da32921e0cca11946011402483c118d6426464f46f9835a4172378d153099d1b560ac81ad216d1b261f086c781d6115a35dd34300e60472355c1a703b514fe8c8809a8783185431080450092133a097c04322b50006682800118b614c4299853f09d61aec68184fb190a32740ac812f0daa06540da81b30782310c6388cfd010203dc0b986c70d921afc35592bf263e340467f848b07ce13a236ac12f0002316c64e81591a0a14fc68184fb190a1aec0ed905d027603ac06e8cb50da904be0008c5b193a0564682853f1a0613ec64286bb0a32076c82e80e301d6037465a812f0dab33fc6218cfd18e210d40cb88ea8d77340c0008c5b0d7648a464e46bb9a0a14fc27d8c850d76006c94986d48d7714fc682800118b614c42998cff193a056468184fb190a1bc407181db0d7206540da851918e20f0462180f719fa4c7c35486bf257e1aea378cd050a7e340c27d8c850dab064461446d18916145a35dd1831a0115ce20e85168a7f14fc4ea86150c1a19a40008c5b000e340a29fcd050002316c30a86210a5e14c433086631a0233a40a7844919fe0f4c29f8cd721260f7c28d9237099d14fe67f8d050a6214cc11a80d90ae614fc020803d19fa235c6384573a4de4a4229fc00118b63fe4a7b853f19891126a6883c387d2115a165c41d0a2507ce02194fa83e307b49a241ab8a6214cc80a412f82b200cc02280f90e4606bc06e81da800f122c2884001993a000461480e316e220dc66b89d519d2052c08685a30c4216b4306835d19e6001c89a81db24e2054c0b08cc5056e31c4680849d052e0bcc95280f315662ad437884d72631001e1ae8001185200c441b810d0b4618842d686230a6214d42998007008e04bc11182bb010606bc2244007906e335c4ea8ce906ba33cc5b88cc515c20a5c1798a9a8003001c0c98000825f168c2d685310a6a49c489a81ab03520aec111400793aa33a411a823119ae4a6c65940018ae633fc4ea8ce90296000463880f316e2044435a80070daa07c2003c0f3007a33fc4ea8ce9029600ac29885330d5e1ad435d869507864a3c1e38cfd077a128c09782f729ee3312000c57319fe2754674814b0056011437c87450d6a302c0008c4300761a3c36882cb19660bbc95e8111190a03c400381f316de30a41398b9896df14d4299803127950b2e2b98cff18161be40008c4313aa4a6c66b803b19d2052c015852f0a6a3fcc9378203198a342413582ca80031d1435a804513aa33a40a58001196600d49598c8501ea0bb408840018e8a1ad45b78cd70ae633fc60586f9008a2754674814b00560bbc95e8111190a000400392b30d1e00c43688c2904e607ca5b7c04513aa33a40a5929b19660bbc95e8111190a03c45b792b2981703645ccc83719ad1d162b98cff0daa1d140f8c0d901a607c466b8c43198a1ea611e82a920951d16015857319fe1be44ea8ce902961a5401f8cc513aa33a42978ff319660bbc3d446f987860f4c1e387451a0115ce2b98c8501ea2754674814b16e2044435b86f9181627545cc8ce8981f01ec06a809a96e327541768ce88ae7275467482ed0ae62dc441b8cb3185216b42cd8cd7051609cc47a4573993a2dc46148c0f13aa33a4605814b005614bc298853524de080c7f98d0904d633148cf803f0d1e24d42b9893298ab054c0ed4c0f81aa0d9466b4c0b8a5e14c411282391a120fa42c34b998296)))) (q (q (ReplayFast.packedGroup 6 0x31442d6862318d60be434b83130d5e1b3c17883f102220c8c5744117822e4ba21d7cca524fa18543068f790cd10afe297853504d652e4a6f41f18a6a14cc0218083004e07be3108623035e06a408540bb81ba18543108531088613340d78c54813b00041e0809d017600040f785330a5e4c24a678b8283df14c40008ff50c2a16ac310852f0b3614cc0f78c0b03e2123c0ac8493057e0e6c21780e303b61ae499584cf0a350afe0f8848f07ca2e0a0f8c5311fea302c310860d03e2126c2978533057e41741cd850f0a410d66114827505321d5a15fc5311fea302c05880370c2a1884311861b0c1a06cc0d683af057e0d6402e90be875f185431086230c36183402d80e3217d0d662d686230a623fd460581ad036e0c6c0f886210c2a06cc26780b1006e186c30682bf217e018402f87cb0f6632f43df87a30f620e9c19a8cf4857f18340f88615106e4cb20f8c5311fea302c2d586210a5e166c29983e31ef20e6c21781f10a16137c28d41f18a623fd455a851c83df1b2400040bb8a623fd401b852f0a66327c21a8ca1194e0f84934841926860e6c60e847507fe4c9c34f86b30e6202ec2478ca3079207bc63584a50292136a0f7c0b1008a03e439181bd22a502ee23a86210c1a314424d91a718d64b1464091990296199464c409d8782027405d41178846329205dc0010a623fd4297800101760f9429885870162168c2d6824b0482336466382b90532245205dcab31a2614bc2988985170a260a04ec3c1000207bc0f8809d01760e8c2d180b10b5a14c41ae8cf7022e53fc6858cc9057e0a74567411799ee349405885a30b5a14bc2988cdb05760a6c5668acf0ae22b4205dc0bb0a5e14cc1f0839b07fe464c0ca83ae81771064075803b186e0f2c1b28c2301a208dc05d811702a61aaa08bc3e1268611d420c8c19022e305c0ffc14528c5045e20c8c1907c2123c6179273094a25f205dc0d107c24d0c23a8419006e306c05d8c19032e4b3435486b30d7e07fa05dcc1b010208dc06883cb01d600ec05880450e4a054c39180f101f2305c951814b184a3f741228c21183e0a640ee80bb23761b6c35640bd83360d64613409d87ca027406780d1022e10643a28c22813b14bc29983e507360ffc04e869f0d524c9c08b926901d610643a28c23080a02f40ca8692880b0a4c14c94d31841045e297853307ca0e6c0588404813b14bc29983e507360ffc01d80b1013a06548c98117080b30b4211840b0f6e4b041258241080a336c14c8cc883ff469c07b8c17257e1a6a04ec0b103fe113404e8079080a0ebe93480eb0d250276058844d03fe14bc29983e507360ffc01d80bb0d4e423c04e8405022f106435985330a5e4c2423a83e50a62161c8738225048e309460f802d022e0ebc60b869b891e30ba349c40b03b51016297853307ca0e6c2d185ad185a108c3db840b122a1014960444d87ca1d120ffc3e50526534c0ff8cc905321d1466d41ff8526534c1f284190e8a07fc0148c210532308a0ffc1ff01d60a4ca69803b197e0a6c6618355198208d41d786f9199507fe14c829d03fd0ebe1e4936483ff14bc1f2853121260d7466a41f18a5e14c42998ca107c249a420c9343073630741ff802900f2033c04e91930d3e1a6c0ca86a501760a4c0f894d3192a0a648498c9683e31acc3808475007632ac1e581f11946123c62891a718d607fc64c814b04721a4a0ffd4eb19560f2c1d194ed075e128c8fc41f1879600ec310860d09aa4d9c24d8c9924fa324c11986a322a631aa0f7c3c103de14bc4c181f10ade2e644c441f18a6226142978983170a32aa0f7c3a301a60f0400081ef03e234b42268d2d0b5618840ff932b0a35113630a8621094607fc0ca81ad0366133c247875e83ff102c46b41f1884625ac4c0844b130d07be00083c1074610f40f781f11ef207fc0d689d5218107fe30a862109922dc4927897c83e314c44c2852f130616ac2cd8533085e0e6c1f28b851a6107be2d580b1087a00043db80370b361c8c5de81ef085e11320f7c001074602c43db80370e462ef45df86150c421834311861b217e07c447e80f101a600ec7bc81ef185e34a40a9852f0a6a06cc35c913501d207fc66e8273196d07be000847502a614bc29981ef03661ae4037936b073507be47e852f130614d463292cb044a07bc0ff8cba977f185405886210c1a1edc31180370c3642fc0a99343299e25ec03786b9099225f469484d713012ef61d186150c4214bc299848f01f2133c4be8bbd09264d0c1cf897b130241741ff84d7032a464c6174bbd9a4e129463b4b858ae2261a0f8c9890a5e260c2d6859b03e20a3a226c6210a5e14cc306839f07360f8c24d440584820ae21e0c00107821014640844d194a14bc299928d0eff063c628444d8c2a14bc299860d183a428c2478ca5092649949848668880b0f04000852f0a6610143bf8f79089a124c9848b838c2a1834996444d80022acc2268b81831e064460b444d9836033c01480010efe49a4644803b190e10d42268193189d1136643926919123de464583d30c2a188429785310a66124c1cf93091f760ffc64884cf18d205242528bbd089a2efa3bfc0b1006e14c47fa8b8100c20f941f194c90e4603c407c807506ca49c4942877f19192e062d5852f0b3614cc1cd86c7085d1dfe01d8d0d1862349c63b8029019e) (q (ReplayFast.packedGroup 6 0x6c0548429014e122c1b286150b5a166c306828924de19a2028c00900aa0144096835f00a7311c61e80d319b5014693e800900aa03342d6801b06be1e12004c055019a00041bd86150b5618842d686230a5e166c29a812f00a232040048ca101a6036461c8c970086020c3d4812d25d20a8c64a810b0852324c18c91831946014c12492651fd611d41c08cab05560f7c64d8c9f099e0c2c17c84a516b5014ea6e926715d20c9c491400980a2320407b80550356320402a852f0a6a04b461c80d10102325c1518163192653fc0f78001193e0dac655804b00a600bc64a94ed03ba002434286fd0dba0eac059821080a30154028815f1941014602a805100a603342978535022104be02a805100a603342978535025e0a9c650811181a6036461c8c97025a07cc1518add02210a9e02a812f02bf4d7c652412f80aa00041bd852f0a6a057c153812d1872034464b82a302c653a40b181ef025d0a9e0af80550357006c9498ca482bf320402a85ad0c46328406980d91872325c3d48c9506320aac64d82f906162d7a097cc8129fa14bc2988535145e30140e582a729d904b601885350a6604ba02ac05501aa057c09680bd03560e7c66c8c6f01aa337425280cf187a325c06683f102b2076c0da8ce287e303540678c3d192e0334000837b0c42183424e8c5729aa26340c68c830352434a1cfc12d02be02f40d5800106f614bc2988163073e53fc1af8c6b194632aca768c9f094a2fa493e927a878311e435e439f825a058c0af82be817b185431080bd099d05ce66882f719e104b6096805482bf0154060812d81ae328406a836519b503061f380cd08ad02f61ed927280ab01546158c1d03de04b202ac0c1183a30cc02a8c15036a02f461680d918461ea46108173182e3064000837b0c4218340af81612536309443a849d183e0bbc5764173983a03340ed40bd9866307402a8c15036a030402880cd26d2306c05e83ff0df2306460b80f300020dec43a8b81235502f60da905d1d85015661980c11832307406980d1185a308c02a80bd02c61854306815f02c219a205ecc1d01a2308c60b8051019a4dd460d8b81017a4634178929b183d01560698c2d01a2308c0b18c371866307460b80f300020dac0288055019a128c25284a7185e05841f384e908ea4dd460d8b81017a02048d391ab0d5e1ad4362870502e60e0c29c8fb0818330640608c1d019a0e7c096cc2d01b20d9461140c1818230b406c8c2306ca3072060cc1d00020dac60c805100aa0f0460a80d11846058c61b8c330daa306c07b80bd025a1b0438783ad0aaa03021e0cc1d019a30cc0ac81b503b50e7e0f78c2b094a4fec61742ab85564a1a107c00106f6314c2aa939883df14c4299934c82c70fa43a24117841e04aa060d4ff184102ee4c68995074e25ea04ec041007e331a000c001022e02ec04e816301ba010c01b85310a6a14cc2058b83091e0f8c1b280770d260d8c0f7802704260304111824e857f183430a866882c7045c05d81630001084e2d6852f0b3614d41008203226a07c4146409d8176045c04e80011892058e7bc8b828177000404e811701760f943a28c3d0cc630fc297856f0b4616b41ae8c410576534c61d829705e62aec5cc8ab6817700041f287450a5e14cc1cd8117006e168c2d585ad0b36010c06e82bf073e02ec7bc8161085e400c0f880830482084c06140bb8002045c15f839f07ca1d14297856f0c2a188429a8837078252e41f89135035e06d426680bb02c50fc6297800107ca14c42c34163a49e30cc0b18ce304e632ea1e0c3e5073e20dc3a283af8b5a166c146439f81ba010c1f287450a5e14cc1cd93090b5616b42cd81590926400c21792c3048e0a2215fc11701ba00041f2845684270d7415b416395022e645414117813a000461c811707ca1d1433186bb0002027461c81630a5e045c1f285310b0e326464b823519420364628814b005614cc297930908ea0f941cd8043006e16ac2cd85350482091c64a8c9324a200fc1098ca31ef210bc041802701e2045435a86b70d2a4adc76982f7097631aa109c03f192e0364628802b09aa0f4c41b82bf0da5058e299852f022e058c98441178d7632ac1d78c93046600b465083d5022e123c6518213192e03641cf86a3246e31aa1cfc1f319021a7c652852f0a66124c946839f183a0ffc03d92ba8427045c650852f0a66084c06b8c1d251a3292109c3af19261ea464a81dd01be045c2478ca3195632841ea8233005a010c01b85350a66084c60e8083004e03c407c8c6b02921a1c17c82f719360d5c64c4213992a00fc6558ca107aa324c119802d0a5e14cc1f886910db60d8464c83c1012e325465582330b5614bc2cd842f092648d47dd94ed042631aa1f8c48f1946053c0a48c9918d609247f583f107223eea1f8c52f0a660f061cf81638926329208bccab19420f546288117183a035c1e083f10296053464c816319450fc61d78c930f5232540ee803f195608cc01680370a5e14cc347908f0d62101464092f707e24662202c7a9192a037c02185350a66022c959802718d603c434382f915ba326a1e0cca1022e307406b8c5119560f541d78c93046600b402180370b5a166c64b92b129be0a2c40c83c1256631ac0a282ce87e311d41ff839e87833074851890a8223326c64987a9192a0774078808301b6) (ReplayFast.packedGroup 6 0x343168475052600cc0188037201e1e243c0873700fa305c6a5851707ee01fc04f8d4d2892196421e81f3238a45bc408409f806200cc1c0806300d217bc22b8d4880ff0aa41c085bb03ba17640198031006a00dc6a385f305a215bc40886370a9d01f67c285d90cda06242f985f507aa08cc06b807d013e1a7c386907b0aed01f6119800500fa01fc0fa934b0e221b620c4c22f01aa0b2437486e70312423c0fa8005013d0e0621d863711910b1e006847500c601a41ff851708b20e02162c3ab05510196006847500ca00cc01a8069058a0b1c1de851909d237f43de84d70f850ef60328063006600d40ed8de2858b00cc01a8dff058a377c27d82c7806600d470042c5806600d401881911a890aa602787d5103507fe3ca8737289107ce01a80370b9a1542008c84d021e1f3a007c035006e07ca006c3f10816003431c803700664ad40ee803510d621cc43183851f2e15bc42d886d05521764a0387950e6e17c42258866801b019400680370066102c95a813d0c720fc40ee8063002200d40338069058e23341c285510ade15ec46d85990b4216dc2e7800f077a176440d81ff110e0d2415b82c1058907fe2ec94bb0f2a0c8c39b81ff0be50b1e205863907e20b1c21d8405009e2042202c1dd0bb218e401b8033256a00d41c28f970aa215ec2e7880b10060fbc4068465080a203c3cb844b0d161d6a21dc035006e23242a885cf102d0b1e21d85c900ca003401b803308164ad409e83f103ba004401a80690bb20cac1978845070a15ec2b783bd03fe0b162f9876b1f0a10120ffc033006200d401b82c5058e09c413a8d731aa235146ba83c5007a07fa205c3f1006a00dc4588637116615442e78809065621021f8c3f10816110c89088728887110c89088c28887110c3c887970d16448431c8033006e113445d8465093e127428784d5112a3e3c453444d806e00cc95a88b7208651a4453444383ba190c33c87670bca228a21dc8db08330cac42644178c56433a205c3f1224222ca1f8c1dd0f023e141f888610c8619e42f2889887e307741f88643006e00cc95a87811f0a1d9c0ee87811f0a22d486388a2880b0774321867920f6179445043f1806e00cc95a87811f0a077443190c710b90eae032806300ce01a4445439f865a1e7a1c0c033006200dc6a593c51c350d7e15d8fff05690b3624e84650a250ace01e90d8856314ac3bb42ab84ea3bd2154c5b70b8216ec9f788c8854f065c722427385e23a8a124ce79230e38e210ec5bb1f41084e6f793e91d0508467688ee31bdd07760ee87d883e718dc89341dd91ca0cb4429412f8ade153c458409980f2033c29f9472811b0eec269404f85a24eea025c03f007646d47298d99011a012c0ee8d5503e6013c2e68fe70356392c73880991cae09cc40c8813025e14ec73684171cc9026606f8bb0809f00ec6cc91b5009e39b40708ee6809f013c738812f0131013e02781f303ba3554025808d0076366401f8e530482150c2a28e651c96100440282731cae037c16d409983e607746aa8819112602643e8404f83e607746aa803f1ca646d47f381ab1c9639c409788cb112614ec027944f1cc907ce0ee8d55011a00fc72991b50ba2173c0d58e7103e60f6c0278e6d025e224a0f9c08d0b9e174401d8d99236a513c73281f31d8639b20f9d1b5007e394c04685cf035639c42e881dd1aaa04bc200889283bb012c01d92871b3106ae12083df2329013e1ed83d91cda1004732404b8076366401f8e53055202342d0804b1f8e013c14380db01061e12027c03f1ca6012c7e38e4b007636641548e57009e09cc9618d54809f012c40a881f007e01042ad404d87b2513a025d1b5007e394c2b08e71007636642a982a91cae023402585ef1cda03841ed8453083639ba025c2930096013c02682cd0dd21c342bc408d8076366401f8e53236a31f463d808d01c239b40d582af05620acc05f8e630b6a4ae4738812f0cee238c1a287f2835700ec6cc808d01c239b406d8d5501be395c036803f1ca646d410d8221234607942b08e4b051639c4139812f1031023601d8d99007e394c8da8c7d03560232097c12f0bde395a046c0c7003e0074046808f1fd208741dd41ab8076366401f8e53236a31f463d82af05520ac4159936d1cae398c2da80c5257239c40d591b506e60fac01c879b114a07740f98f7b043221bc01388e30672220c0ba82e7271d07ce01d803f00820ed446788e30bc210ea0eec79b06e600e485d83b90aca085c10c807709f24e7443788e302c20ce40e78175110506ae8da85ef1fa639b2097c3651c8904b67ff91710435044624184910c4d03060608956821709ec88d40c192d2179431c863712ce25644b0865f0f023e1433c80b38c8624f202ac5c30e31014e28b93af0a2101467ae84351ea900260048c6b00a231d406c836518dd014602a928b18ee002602a805100121b5c20e92c300a602ca004c0510182042c02886150c1a00240b1866880130024088800106f61834310849700aa0334059859b0b5a0a24018821302b24a5c0ed927115c24a1a088c0510012015420e845100aa014420e8517019a02a400d860d0c420024000837b24521272085c363001102ce66f80d118910146028805386ca0022028c05100120154018805303e241aa028c00900aa0144940859b0b5600041bd80cd2452))) (q (q (ReplayFast.packedGroup 6 0x347bf46c1801a3f2235fc00d1f011af6006903e8d77003481d46b9801a414a35ac00d0f1d1ace0068fd0804f00340134077801a01da322c6750ce6061a106c20d0c891abe5358a7f064e23f2356c28d04ba096c0c146ab8c4250ec00046458c8a405ca1946078a5618cc16f86068d4f188430b861d0c1e504a352c5e50c8219e47cc947c8257051c09546a38682459a34dc8d900011a5e31293928b87170c9f2410d821a0002132c09104c90b1622082c48887054c35c40f581ea110a34ac5d915a51476231851c809700f4025469383524852343c5a728491a16071935c821b0434957465f8cd64f6a2f4c347285d17862cf8b468b6f19bc2f445798ce64e022a9c02f25a515162de93d08a7f09fc9b144a7865e114e195893a854318d48c5406588c6137c1c04019803222b42a287fa803314fc03284a7003201842a985790fde0a843f0839b087e16dc3f2846508a6147429145b786fa3d6a150c53f0af21fbc2a98065094e1fdc2e087f528aa1fc415085230fd643447d087e485430fdc02480470032017c030846b218645642cc851d054115e62a985458aee010c2a2457780ba016c0ed45458a8a36d22b2c19d1c7d156e304860f099d154e29f87e3113e22a4a14855a8a7f14fc2a9883f065a1eda2adc74d10bd154e2a980650a7e010c2ad85451ba1156e223884f065a111c3e945538aa60194253805d002a1f841fb8739023a1f942ad84470fe9156e3ee8e21021e1e722a9c0650a7e129c021843f08a6374429185450fba18bc85784d50a7115160248ed50092010c0228553086a151473345538092010c0228e6b0a8b06741ae839e8a7f019445484a711ba111c29f933f0092011c320863f117223542bd90c28a7f012402284d50a72148c45c8e6d094a3d9229cc049008a11ac26d4065894e2274229852308d60194457851d8092011426f84db8c9a133a032c8c5118218b43f6806510d1131e024804510f9129e29084a6897739a421a8e6c894f114c02180450fc63754737819d20b63ba2247c04900863b7c6db84351dad114e024804310fd1136a459005280d0996006826526a1110e0c792aa8877197432a91ca8837055409c813f098e472a20cd0810ee5102e13a8191181d10160068fc4849b00341264111822245aa1f8c5b90b762db21c1c36b078a0e0a1dec08509f606121d5c4630c9a426a1cfcf471b9610d47a543858caa197476343818c72126a180c3cd07aa3d5a163c5db0e6e1c84220910a858b0fb42ed843682630c04361813085530a6c14c8f1683e737046dd82971b9501f62348fcc80d30b448b882b51ffa4d6a033c00d0c3e42148054063803e008c0c540378292051c79f403588965052019c287051a0784100403186ae4422007c2f525510036033800f001a018c034883511ca238445585dd0c5e16ec4638457088e00c444b90cf0f121cdc03e85f48063003c47285bb001a20d42ee8031006a00dc80787890e6e17d416082c3103a174401941dd8b6610b203ec00f001a20d416082c327762072033c00f10a50146a2b87132149013e0288dce80230fcc80990a4801f00340318031006a019c0ee82c105b64ef400888db009e179c0188037001e230c466807d0b721dac2fa843d089622542e8842c83bb004446d804f03ba0b0c9dd881a83bb004446d804f0bce01f43b581dd119a18dc01a803727de153c2db938a80fb004403e804e83bb16e446185f5088e229a03ed4a910e5013e008800d106500ce370842c802301f4019804f03ba004400681f31046511441041f380fa0aa20eec6290c5a18ac0f988b080fb013c03e83ab073e1ff203ec031006a096c90f404f806601f402781dd06660d0c1a3886110b61f7c16288011f7e3e8c8038864858b0cac41c41dd83ba18bc008940f065a1eba027c00d009e20aa03ec033002200341548825104e208c87887811f0a01f2154c03300220aa443c88590c5a5232154c33d064e00cc3dc80110bb218b487e87ae83bb00cc0088839108204be316940e80fb52ec410404f80221764019804f0b7600d401b87950f221cdc344948b111e112c86784170be218a4097404f8022003402790551041013e00880330bb219ec2dd8031006a216c430807d21e21e2439b85f505820b0c1438800806700cc0ee87811f0a00440278766806707743c08f850022501c33d8863006600dc95a41dd83ba004401a900f224218bc41e8f97108907d680785f70ecd07760fa80110bb20aa4a03800d006600dc95a81dc8553112c2dd800d006a00dc3ca87910e6e1a242f885f5082e15bc1608385277620b4161881083eb1f0c196884283bb20a433d8862802321343178011219e1e047c2800d105e19ec436404f801a00cc01b8641256a20a2008c4191122213440b85d10642220412d929e801b0044154800d03ba0b1402781f5222a20320fac04f058a0774321880083130b7c158409f8ece01fe802900e80cb17641a290fc80230aa4006862d03ba004480787811f0a019482a87af021e20e203ec8670896216a008c06500220032032c2c5009e205c162804f00c600c401b8069058e200c1fb806508ae10b2032c2c500ca013c163880300fa00cc01b809f0a76386c20d880f00fe386204fc2a9001a18b40ee82c5201e1e2439b804f0b765124407807f888e201a03ec2a9070216ec0ee80650ce6) (ReplayFast.packedGroup 6 0x34da1b4d0fb07720dd424f42fd829a05147204017802e01da148c3d71fed03e614b829b1b1103d68d98ea507ce1272069c66909ce137c09e40b98b9e020631b854a80b332a469180f50d52020402c84750ce61874305836506c602e41ef83e50d3a125c2898d2b19ca33bc68383ff01b208d40a785528173184c305866880b302043548d230ce61874305836506ba0d8c6958ce519de0f4c06c8235029e34bc28980b91a2201640eb81590c8a481417e40b987fe11d402085531a0e124c2118c67186a064c13a8ffa80b319cc69180811a5634bc07a836506ba0d8c28983ff19de053c672823501b20f4c354847501a6076c05c8c4d077243ec01d83691a0e00bc02c40d38b5e167487d9138817333bc0a78cfb0cea06a40d78c8f009631f418582f510ae3fe2040c6a91a4602041b284e50cc234d40b08ce50bde0d7467d80d3226a02e2069c5b10b4a19d443d90b9067620c205cccfb19ca16c42d2859d258201dc61a828d01ba09d462682bb0536290a040c66519de198469a819502c203d4691885d16e206bc6478c4d0102034c09e919d01f2344463382910171217663e835d19f6217407880f318ce471c697485d8cca33bc3308b6f1a691aa633985111a5d0a4642e86a881eb228407a81a70c8903d6451836506c633946778c8f18ce0bb411a80f502960a4217ecc3519ca33bc6478c6719f609d4176814b05f9228e91b88a19a5e184c33994750a21227e15587fe913b166c2d5842c913335a40c88e80912f35b40c88e84912b09fc055422d912a08b411b82291e2508b644a8f07045a3c9a44ac22b047208d4786489385da0bc477c46c3837a132211ec23d04351ade06d92c304b21e1217ec18f277e0c2c35b86eb0661003e0a282f5001e1b0c17e4891a28e009a447cf251e7a17bc7a2469785ce1a5a445d22b06964df2443c18f0322350a441c249033606646c840038532000a153ce85054e36da2acc9850ab22452440c38b004d20fe09a883e90fb259443cc62d013d21d62e4904712ad21ce22385db07e610dc83e900e90df254419a891e90db411c4a0486b866e254a434c7b3064a1f5a433c6bb2049219612b88638a5e173c2da40678c46019a430d14f0cf5137623184dd093909f613e81e183c207f242fc6110c4a125a42ec2390056052c7f2485b890a1442048c08b01220aea42cc423232d044e25280f30225214e0b084e8909f17ac9d2472780e2508223dd4070e4e11ea426c4d71f5e501a416cf011e6a0bbc70a4801803a20b23ffc7ff1001087e0f3821e909324fc4bc833912a9211619a89528fcb01cc08d87e49087190c31f864116d120662258818900320045384841831a37a241fc1d702c920f606f8076907303540688d67036a34f241bcd871d3a0634712483589be118c326923725b220cea5784ce905f0dec8f7800127a509a60f48269105b006c174473385be190c399482b87464582120c047048201da414cec70c4e44340c54827832637c23efce171b0a064c3ef4825a56a01341d548158c6218d45a742ab855609c413b8d7e85570aac6bb47df9c2e3c0c3ef88148d0302d434048239ac6064c6f4482195b61104565481f889610fc4c3481d936e50ac4b9481b86861dea40cc44114f5205e52e834513a1205617888f490270c74191893b0672248a29dc2770a761fca408c4471251203e3269474806b00d45be8b92806b00d45bd844716f120364068a9b068e2782406c343068a275a400ca410686297a3ffc7ff100100b6017802d005235ca405c33b16c20d1c4fc4809958a276c1a28ab0900f0ce44ef433b867a0cd419d89fe900b008c01282e88017002c96f818a80eb01d403884e890072a741a389e2900329a419a8a468fff0cf419c8a3e8ffb112c0b447fba00a52423f9ca8f14ae0cb448347f18c4e125c1bd80008fdf15c48bc47ed85ce05d418a43898712139424e407f80fe501a170c2e105611f96a1f849a8fab177c2ec8ade83d709640f546ffa8a20ce41a18a9c8827176c22387d4810f167c2d38413010e4c0236fc961064a27022c9d2f908021bfa08bc52f0c6e189a05bc7e10cfa19fc3a0917e800b173c8cd400384521b7c35480b70006001408b459184c20d2415d44ef8c861f843a0866d08be13bc2c88593203e51e43c847e18f2e19f43cb867f0bca190c3cb949116c912ce259851a8fbf361413b8f028fb3192c26f83b7099e06f41d547d58a4a4fc42f847d183b2075c03b47cf8cde51823e4c0ed24860e4c22b47c387ea0de23dec0ad015e006c8be47b98b9a19d42da902504ce4f2401347af805200b4017802b1bfe35142118df88f5b1eb419787fe8f470e5c9f5479f810a060a203c029005e0fb42de8441080d1df63be9017218d0b6e07282da841b0d0c106478f8f1e234a3cdc6330a811e3e424832d0f911dde110822300ea00941dd400d801a40d20f8c00d03e11dce00693868ebf0034a53475b801a50023abc00d244d1ce6006942c8e6300349084725801a4eca391c00d1f691c6600691de8e2700349ce4711801a483a387c00d26a51c3600693468e0b003490646fd801a482a374c00d1f811b9e00692548dc300348ff46dd801a44722c2c00d0b091b6e006903c8db300348b144f9801a13e236ac00d21791b4e0068f8285ab003416a46cf801a41ca1bbc00d06ed1b2600690848d8b)) (q (ReplayFast.packedGroup 6 0x317e2ec902f09e931760be86be85c319c41704c578bb21d4a62ad04103864342629c639220900de01b8e4298a3096401345078a46141a627c0fb26a931368229106801b16b4311800d2065312e74b8e17031a3612624c0a30795311e70a8e95031a360a001cceb19c23334625800318f1207e40f8974982f3cbc78f82971e9903e607c8c16988708dc11782291ddd305e60b8297053634e260bcc171a7503e607c818d18860a5c14d8d9c9887367c14c8e8881f303e470182991b15310673793d91d390c060cd819d1c5d0a56180829495b30f8c56c4b538b561b9c8184a9398222a4c1958b52987f3e147cd445388a6243a61ec01d282d30ee3219115135930e670a81231c2d30de508843f142d30d65ce833916e502362b4808c855b0ab48044c338b4e166421791c5090e1442617c5bb20d10cd619a8343101116be2ce85af085930b66c882991c6530ae6d88e3d032e39f2614cff10a21309e961933503a908ce1198239045a3fcc7784c25820246225b2c46b1f3920e60ba8b64900f036441c4335866a201a1c4c4670711308e2dd9452846308d41184c2182b2235a043c5af010d1d5e1fa93fe8c9f193c3ab470d8cea1c3260fc9630ae22e5a60dc347067e2022464c5211dd11dde3218922896f072c25b81d08ac315843bb48c5918a232260cc2f505e6394260bc2991af1305602480270d720db424f4c0f8c764742605cf711b0e10047b14c059e9a3d447954bbd977a3a625f4c5990b420ada46fceed11be3ad25e6ceb501b23b7a5e5ce090bde389a50aca151bdd2f267058e290bde388a5e0c27104ea356a5dfd2dd05d207a41444bbd9d1a17bc74f4bb1861e0d425ccc24304092e569b18a5693b738441758dfe93b3276c40389d8972700ac8534b858bb2210c5c1d1d70be9093e2dc85bf0fe5005e96e82e9049e005a5c0c7ed02352b5e6c68d3f031a368a543cad705862a1a0f2c01d03ca1e125becfa322360c5a5bdc0fb03152de607593fa96df1b3c9174b6d88ca14325b4cb95063e2d222acc55912810dd65e583f317ed033e1ba80ce95b30f9c2194a918fe615c45484a878fe615c45434a818b9e2a0256bcad90ae22b5a5b2c17916c30b940134b5b83ca086a472c8e51c0e0bac6fa40ef81de10125a7c5d1147e121c2164b478ba20a32145c5d104b20a2a58ac42901ce10c2576cf2d15da03446e84489891238b46d0819d1d25122658a84891b292c560cd81971cbd2bb65698f2c95c309148804adf9cea36a40cb8e34959f38fc6d981971cfd12260cc8dc88553160403b41f3855207cc5678f2889031204244847f090e227431344818d56120256ece43033a36d256dcd5f03263792569ce6b1e763c746e88ad1828e000a0eec5a103b90fe6219801f07f24492562c2bb247e077204ac3f90129230656288c09103166c2d5842887971aec44083ca912348ac3f68890902320444984acf853a3c22566c4fb0a2521a643487a0942b063c74148e585e20bb47784441914e23942208a1495970a646e8400385ee000a465c4fd0a210a5614a8f72919323244658ef104663c9a564cfdf27852b1e6f58ac58326359a443c8871aae377255ec31f065a2d7a4b9cecf193225cc6284ab7a1463072559cd6b03223a0a54ec93113720c844af4a8f9c863b240cc8e8285530aa40f9407d810a01f2540c01d04010a3e2cd85ad051d29ee6b381911cfd29e62d68288850709ec14185b494e34cc40544a6b8b3e44fa534c599280527fe35c89fe94af37bc0c98d6a948737cc0c98d6e903b3acc77585ef1db90f7640e881f088e25aa1dfc3dd077d120624084329483057486e4a3f8ba210ba507d2eb03a5282e2ec8bcc93ff18eca5a802693bf111c5784285850a4c8a4eac8010c4d0f2e01386b906f10a561e883cb1ea502661378295013109ce1398de305d6379a4cac15725d525ee367836692e7052c9514907920e0bb41758dfa922b16ec2df8a78920f3bec1788e0e918f4c148d288c6915f22bc6eb81471bcd23964538a0e91c72c54223944086df0dec000836f21fd232646588c891c300fc01e8e32915722ac06c80d51acd237e2f78ede91bb53a4a6f87f2916f36e4723819d1d990c061e38300916b22d445b46ab8c1a1aaa46dc8db1e66397c17b8f1491b7236c72c82f31c9d236e17a82f91e1d236617a82f91e21235617a82f91d51234e46683ba919f1684a5648cd8a664f4a45dd231289a3fca45cc03d1171220e01e88ba849309244418d9b033a38aa460c8c11bd51cae1798e328d3b1cac06c869c919708dc1178235118a3bfa464c8c50461231e29a8626918b089491d822c846308c411c8ef6918709c43f948c19bca17bc6f94821846a0bb441048bb808200fc72648b9807e00ec6c948b79dfa08cc7a148b5846208e478244a98bae12a2139c2ed04e522ce01e814905212236225844711191b0e36184ce852308e414848b190ae0b52457c14b028a38da41ec043107922b64038abc9157357c06b8eb0819f36a40678d5e914f112c2238a0a8acb36cc2b28ec4914b010c06d80768e57237c3958dbe91471764a248843204d22861f2836d009a15ec1dd487b8e260de242ec59d0b5e10ba37ac23502961bd242bc5eb27ad20c62a185d29043052c8df83028deb1bd416446a9958e2084564469d81a236ca305c04907b201da1bac0d101aa) (ReplayFast.packedGroup 6 0xd4ea7285d9122a065477493dd22e620443528b851d92153440381c924622b4a0ffc0350ce6096497a850b0c1e185c0ff85d5142907fe01a82590a1611c430b845b0c1e4bd405086bf0ce6113c0ff9349060e4734648843d06ae198c0e580e125864c3420286870726159c50586a51316269c4cd89c31526135c25441ff84b2142c30b860f087a1afc334856f07d249041b383331922157c1f840ff867e07fa050c0a1006a0d4c50a867301fe0e667ce860f0c2e4f5207fc03506a628540508673023e04840118021003603fc07e807300e201ac2858c9d073202a49de80b90401028601a8353142a1b0477486bf0a464bd48208c530142167c2d983fd07f6478444a92cf08611b06339825925ea142c30786170bab4b6c214c073231d0d4e01a86bf06a610a41b0866308632074648442986a600d421883f71f3a41042e884290d8211c48ee9309229a22249ad850985a217b2239c3dd103d10c601a83530d7e32441ee8edc814319cc23292f50702167c2d3923714d60d6c16880a103950f8633f87950e6e479c4bb89550642249a1a9c0350d7e10f412c850b0c2e11cc28483e1089e174436085a90baa0d4c1448a691d4a039c33180811fa63fcc2b584310d4a319a3e4c9cf064224ea352cc8b0f2a1cdc96485b9289215c44b189c7064224d2218c82f08610d4e227835301da0b4434392872822072a284c2590a16113c2e886c123ba0fa492191b114d10f8612c85230a110f06317807e85f30d1419f893c806b00d417c8ee906c20d5c33183051fae0f0452b881d25da324489980692456086c0f98ae3065a2aaa1e0cee9006a0d5c76483c118f620421e0c2f91dd21404339803518f6198c77586550cba189c1c2835706c23ba44378c9125ba0ba44ea81c126b600140f3923f25922b2c2b4857112350be601a82f927360f841e08c5d02fe06041ab86a487c33f5c52b43c185f200d41e0835729ca1f247a743c1806a0be47eb8c8f26d2140421e867306c20d5c32a865d10de2334313872303ce0ad4a728c9118de31a442681f3122d0be601a825905f231ec282862500610be601a867305f23f5c52b8c8d0ba20e144ea85011dd10be612c80350ce60d5c18392eb1fae22b40ca8a0500d2113c0e080e1237a3d3c20283e11eea39bc7128f631e420be41e04a05806a0d5c456817b060e4bac502935703a5281601a8357115a05dc3398501089e17444eac361124b195432e8911977e189a456c673115a0af4034808b070a060a456c6731e9e1404437c3850caa19744ea8182909329644b2481394b229b41948b088d4b48ac0138523270900d67748c7b00690af63bd94a318f900d601a8c71057a3b2435288111dba111c3578323065e2e22408d4e50f931f2440989250656259a3e4c8f9067223da352cab1105e30d4197832714d90af601a825918e20d9c3528abf18ba0d9c07682c12736096421e86730a023f4c22783c308ae1a1c9ee807307c245cc15e85851d822e5440887c9105f253c4b283391399204621887c9915a5392352cc7106ce09642918abe8b1b2814644455f8b7616fc486453d88a6273a218cf95137e272c10589cc87e3425c0ff8c9084b30fdc22740358ce631c41b382d11dd2140c28080350a463efc0bb83f10af632742f6886304b20ba21f8c6370f92001201acc7108623ba42818ec906ce0b4416c82c10ce631d47df81bd006a15bc32c865107e2174451f842904f60dec1f28411212617542af8c910a7a163446d86ff088e1a561968629863e2e222c6d4e7157a32cc19e8a9a8a7b4b242dc85f3122214f21f8cee90a02465c2b78673192220bc34a8bb318a617cc93f876d14ae1a249648849082e1a9201acee90a063b2416081670ce64f7464880350ba228fc214827b04fe10442f6864b0cd21d84314927f07e21634a7393ab0dfd0fc634a80c107e221bc1908810806b465c01a47c98cd22a9c13c40359dd6324434a87c90cd2192c01a8bb325920f742b88b8513911f260b3863924fe295c1ee83f0866b321419a93aa806b3b7401a831f11c514f6964853d0c6618ac49c443198e20d9c21886370f92113a218cc7106ce113c1fb8431157f141492191dc886331c41b3844f0ba20fdc21e82d105b20b040b386730a463efc1e1845700e60f842188c5304f609fc76085b50baa17b432586690c5232441f8858d105b4eac586832716b116362c68281064e01fc55f458d8b1a32cc3218343013e20b45854cb3957a2ba22c6c327063e095457a43f181820fc44c5899b139e08744d343f199661e5439b85f50b1a1dc41f84cb3a97632b6a03894498e331c47744acb9d6617bc5658f1c993b19643288626992344dc49b89cb06422592647c465070107fe0ff9490991b039c8cb4c8b908619e2558cc13152e0c945cf4335923e0cd41908ab0991319dc8a58a38940b19dc19c8a04990f50f45334ab190162ac2502c345140922b61278b84901322b44044c85901a1bfc57b4c838aaa3592148c14f052131fe0a38e408cfb210c33e4b2d8c5a18ac3178b2c98fb23cc1a0895298f731742914c778a46434263ac5231dd131c60e1852298df259c486831d127131a6a4e88fe98cf4eac49d46a5939e26944c489990d4a25da525c32f14952b0e192832b1249247e48f8a07068e2b0a48fc33f29550a0648f828115851d663ac80852531))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c39482a1171a1f944b1877d298e15bc60f90cd16fd1f9623286390e6e00d433985310c96189c51f8b7f2082143c86581770fca2e5c45e85b928b528fe32587370e2e16f416390651f5641b42cc85a90582025c1468a6e8d2b043c34a49958ffa501a48bc10f105922f646682e90772079c2b54563a1f64582087c34b14b2043c196837517862fac5f189951f462dac0b38b9b20a90dd67df8994821f00d419685631532146c54e88bd0bca043c48b8375147e53145fc4a3f888e1df48f5856f0ae20fcc544437597ee0dd487949178bca53145ea48bd806a1d4e551847b887e511a087c6410c6a043c549847b074e30322b1c32d1532146c54e8035218e1e4c39482a10ac6431c3c8904328d22a122b1d0c70f22410c3ca87370bca14c41a58fa32212222c3f6816702f21d4c27988bd17f220e422389170bea0b045518867147e0f2c534856315aa0ecc8d88c169547113ca3b4a9d95320cb45e28bcf18ae059c7de8a0a95332a647df832d006a431c3ca87930f2e1c5c394868b054205f401a8a9d20822a6c54a906d17692a7654d8bdc95330cb47df8a0a94b329641968bd3006a2a645fe946920c21d1c6098a9b888e14a254ccfbf094d2a4e150915d1f6d292e1938a4a951744843f94a8586522a12544d0cd17e91d4e3a98bd495070a04528c32d23a52256a458894941f222c100499594a2265248dc58312362c2a2c1c329063e0cb453744a7941e129c1968a5c872718dc2c1839294ff0d2c0824a758c6e160c05c83e30cd10e562c18395017129b65cf8c1306422d5a52ccbef065a2cea057c46118bd02b6056946b015d0626324818894a30cb41978a5087df441c3178b0f286a0fba033c5eb00cd1c460be86db0e2129562b78a418bd64f7a51fc64b0bd647944334a0f96b20ca454c4a0b964a0ca453f4a05865e0cb42dd8a5d208e29324eac32f065a294a4cacb3906522a0a4afd20524ba116a48dc31f0646296a10bc2170b024e8a0aac1552399246619e83391571245e2de85b9175a432c5fa4895864e2bf23d1c32d064e2bea20fc32d064e2c0218ec5cd0f4500d601a8895083d00d601a899d083e05f44d4846102ce26ec18e8980883f2a7401ac035083d1cc6233912c806b265421880350d0e1cc45ff8bd729263efc5f847318d0e17647df8895297a246a01ac035086104160be92130e6100d63438675020a0d2c88486190c46189401a86870696442431286111f7a059c48b825b020a144c48c891b12be26565f3832d1669257e9f9875292372fcc1968b3c923317441688069051a06a49028fcf06cd00d61c092d900ba075c01a49179f7e1a1a02ac63100a9245632585eb058f16f416347f18c2a1fc2470c64b0c6e47b2456ce87031e37ca453c6751481227613f842c820b041434388959f7a10c2082c1050a3605f4343441f883e300a420c3a3079516161cb858481433e4c05048279cf221046b144a98c42185444a4213904e35b2044c0e501110416082834b0d0d075650781d0820b22740ea9395114e073c0e88157027a48cc06f82a500360414081831b018e0b4416a92c30952014c10942d589ce139416a488f9e6e223c73148a7913a07544ca93f505a210c244ec66506ce07561b181d4811343448cb80a901122db244ac6230dce4b420eac35d03a9223e17b8f1883ab2de40ea46c19b9a3cdc7958e631e320a760688ad084670a6c14e8f0a831b3a3c6bf818d1c15075633081d50d0e05f40d4823302ce0d9444a921b111e30145e4843105da01a43608b48912b30045f28bf1178e1d4a0eac1d90466058434393e10fda0c5c09e8267018e0752119c51b0d0e3efc2184231846208cc77f822f1e4d2226339859f0b4e0fdc9d6439987323b2a1acc07906b121be17e8dec90cb183431094db000108ce11b8232905f00041bd889c8dc31b8428542ef9d7a37bc1778ea68fe3183431186210fe10c0612281fc833306646e58e61032e3a520ccc3011b4606646cb481f9c420bb479d4819a76a4fb2408c8a7186d130e261880703323662405c86504ae4962205c0d5046a102a261c19b100d102e13a84c30815201e6e68e97032e398a3c7ce9d1cde06647a7424187ca090236bc341101500fe01f803b1b791ae64708d631b5a38e475b8ec51d561ae401480d721191ae6755822b1d6d07fe01481ff0f1d04ae17a812a8af300d42bc851b1a5915e601a85ad0b56166c2d185790a6614d483b87230a4500d601a8ee888b71ae48968026886310c436b845a8f7b02145bd46d788620cb41978a54806b148c01a8c5d0a351b0636086d70686107c4dd46d795462462360c949065a2bc201ac0350d0d1a9656e8ec88d0f2a745b485d5953a0c9c1968b028acf29d440c8a88895326e4482832512bd116e498832b120910c654589b906522d2220fc32d16950fc6898919687d305241f443e181ce0f8436b43e9829e38da1f0d11b083d0e6674281991c8900d601a8ee886a729a45644035806a146a18ec3f3240507fe6ae8c831add028619e9010806b028401a867303fe2854559831d07321ef218ec4652082457a0ffc0a1006a1afca72884903fe31bc634862d00fe256c480831d125907fe0ff80350d7e0284774867308ca148c97a90410702314c31c859f0b4e457c23990fb192248dc1f0835310220d5c76443e1a9ca17642b7881107c1) (q (ReplayFast.packedGroup 6 0x6f4330866506ce0d2c17741bd821e193404181bd278e00540f781c306ce198c17741bd8106043c35c864d010a0d2c44587ed06ce0c1418386630cba1b24135910904b6189436180490e1a1c4c013828b260a08fc1d892e30d0622940668ee91d6636d40de881d188600ec17e82ce8d93020c1a583670cc6207489942b385ea0aca35ccfd70f7a0d2c1b344b98972427a177c81d226d003e72182ef1d7a37bc0078ec885fb0bf443781491bad16be0e981d1026e4f1a1cac34b272a074ca5992c32212222c30c84f885170e541458f6f07a23d622c1d133140a27522c0ca931ce90e561e983948a132d7448c8b74897f246c2c18a4a87ab3f4c26541ab8a6220a2069d1c51589020e041810f0c9a144c288846309be18e445e920511261054069810f09be219440781370c72118c3268887147e016441440d38a22144c08780830c9a118c45e8893072e0e2c26f8639240a0eac4078135026e14740ec836306ca0d740d381af01a622440d592e7056a0a1c62587ff065e246a0f7c08503dd0e561e683d51ec10e4608593a28553468c7fe901a85170f3c1eb8f5e84e700ac0178e1c831702140c5801503df46bc27c81370315059627184e100ed04662bd8080821715fc15440838a26043c28884df08c6020c32686c30c7206b40e18119010a48147eb80fb249a2a9c1b3867511164d8c08587130a110466087851109be118c041864d0d86147431c81ad038607bc08c8fd71f9603ec2498aa70cd210a48e2888b02f21b5436487b90e26491a08cc10f0a22137c23180830c9a1b0c28e81bd038206b40e181191126208c1c884151fea03bc1b0816511621b3c0e386ff0ffe2ba41928af4838f05d448b40838a2609cc087842301060ccc1a581c71126460c08c810f0c9a144423184cf07461a1c145882d083e2134a1a83f326361f82145c84d088e44da041c273083a043c54c9237106a50640e592c301b6020c94382d104ae0d9c3c2926521c6056c122802100ee0e5410042738a26043c1398365110e48dc1ad81cb01be22148c1941906c20464288864d08c618e42498669099e092c92183a303de0f7c03b85af153a050c64e92dd1f2e06ac14588db15ee2bac5778af315ea1604578428b93be1ae446a872b1c6d09ce08c810f0a22193423184df0c7209cc1ae834b038e133c1d1828b0b3a16c414688728517043c0f783a3110e19347f784bf05d24b741458873905a1a1c20f884d226e246c2c0d04510e509ce08785110c72137c231864d04e60d9c0d981d703b2133c2c08fd3106909ce087846306c6221c91b849321c6072c2678a9d01c23f4a08cc513023206b40e1810f0c9a144423184df0c721474361827311161fb40bc86d510721b2451f87130762224c7eb8fcb06ce19a4038842921263b647cb889d063909ce087851109be193408c8463038206b40e191af04e62a9e28886391fae3f2c07d849306ce19a4039842903161d1404285af105109ce288851d0c72137c231864d112648141c8841501de0d84334931704e503be0778366823304641a593ab0d0e44dc18f832d17220fbc5c449119fde244208cc10f153248dc8c18119085246a408d801508de193426783db1fa61f4407081ca82332a6491b810f106a072c8c1864d0a2212542498aa706ce0464558d2c305a24a1a08cd23703960d9c06f810f0c9a118c267866904961acc08c8885295e0a942d78c9d25ba487c2c14aa78926125418283610cc6438c866802104022a7421392c31f524a1a54ec82f0b5e3fba41ad183246e4a04914815903b20d8c1b28463092a124c00d864d0cd2133c41a92e70b621e142d74a99821e2a642118893a56a1442175c8931bee0bac7064a99821e221c0d981d703b20d8c2c0c5110c9a18e423184df256a133c334860b0b023fd2549c18f1bc9277e57589df15e507960ef81e495134994090916b24b64f52542c64d0cc2491c35984ce83df07bc4174a6f8aba17b252cce7f031e37aa442d3e1110a0c5a51fc4df08c61934361891782f21c32469c0850626062a45ed23723061332099c121023e45ac09948958cb20f7c4694855a45646ba426c7a31649107e20f8b429083132c85984cd07be477224dc4650935042e072810b23851f960ac90dc80671744019469582b24b621f7c4470a521d243a39043187d0dd6223884c821f043c1f7837516720c9c57f4375821e0fbc59b810f07de2c7459d8b390b76411c1ba8b3287df043c1f78b55021e0fbc5928035088e2d640b490c687df043c01a83ef0d2a1f946268841083e44dc86387910d1244843cb868b286e0c9c44a84d521b62c12420cc4d10822d047df91329083431c3c8868922421e5439b8c4d043a308c197856f108247648668b3e90832ca47df8a4e8fcb043c1f780350d2a2d5c2ed8447043a2cc44168855069647645a2946907e61cfc25387211f461fb4915843702f2210234acb271646501c3c8832f0f46410c526834b1f463efc0b39037163d0fbe087803507de1f9486387970d163e946268695117a0c9c57c48bd9f7e2a6c89946959682111c34a47e596360fbc01a843f094e1a547df882c8d2b146c55143ef964e0fbc58f832f0f463efc526410f821e1a54196831f171d1df62b78c228d2b245c087832d0d2a18a418f85e5298a2e4234ac10f122e0cb434a831f173a00d4a0384470f2a) (ReplayFast.packedGroup 6 0x8565368509068629b448c8ac083f34ad445083aa83df316c44941bf8c9a06fa0f4c491114d05d60ba8a3f2569077e12d911a83a7006c214811a8393111c01b41c3828e0aca0dfc80f11961332041c083117906ee267804d092d06de6a781911c550546090811f00d64c42099c8d91832396a098ce250326361a087c36314ad03961b583c506fe0eb2046c64d246e203c09940899d2206446c0408388c604ca007c00f1ac1005e3218f8c801f064473b400b88c6133a001c003021e002c0a88017034e075c0ec83632046169c28c938508d61934263800f09a61dcc33084e102ca42ec10a808c802f000c087800b0a323ba2005c003021e005c28c800b09be3fc2005c003021e005c818800b06c614642d591f10ce63fc432686950c720eac95a88a10cd1005e005836500160d8c0ec81d7034e000c0be8177021e146423586730c9a131c26684d316a6196c2708661097248f400b4063828e04c2005c0030016043c28c846b0c9a22f408780030a32084a005c003021e002c0718063206216ac44440638016000c087851908d619cc0bb817d280a069c99b842706ca193426384cd09a62d4c32d8bbf097100de3d186291099002e08780030a3211ac32684c700164ba496191f1037e06e426684e109c619944bd400b8006043c28c84c716a61934005865b0e3e1c44031903123e207342cf888928b204dc01b4063821e000c28c84c700161c440bb8b530c9a196c38f84e109c6199403184df0a2e0d6c2138bbf097d018e0bd8b6f06cd002e001810f0a32131c5a9864d08d619cc26684c9026e002c81891f10b3e16cc2d383fb07fa2224a2c91e1004e01bc38892dd03be1de464e93a28017043c001846b0c9a146426681370992131c5a988bd0ce613fc0be81bb001643443b092b5011218e4a2c8805247a0ba496e81e907e20ad42e7886314de153201bc0e5177d002e087800308d6193428c84cd037613fc0bd81350992131c5a986730a2e002c91786cf050601a41da85ec8017109c087800308d6193428c84cd037605f4005400d8cc60d9a005c10f000611ac3268519099a04dc2638b530ce612fc49283668007000c1b181d90016056408d8015021e4a042319237010619347f684df092e133c334810b1fe9002e001800b036e06cc0da81ad021e020c326819503ae07641b18365001a12fc0348687006e0f0c7e98b79265e133a01bd137006e018c0f98aed0502111c3d14063808e042ca05400d8106043c001836506c6076400581b7036606d40d6888b1f7a418c3f68b7d062e4e7ca608d7d15ae16a4133829b0c9e088c60c85831575002e041800306ba0d940ec800b00c619845bc800d006d018e001835d0016484c041810f06ca0d8c0ec81d70c9a003c0d7800d00c61324997810b097e01a4a0581ab83e62a0a031c00f0c9a3f4c260805900c619a4085889480c7196401bd137177a063c5e58e20801b2df441b400b8106043c032800306ba0d941b181d903ae19340d481a7001a46bc00784e10cb619845bc800b00be016403184d30c4211bc3698377278e0fe4a608f410356166491f93df044607cc60c8abd006d06ae1a984be80c7018c25881ab0775003e32684cb03862104024810b0cd1003600181a70352020c087806506ba0d941b1864d032a222c0ba8179038e138432d8b790392530c269800d004e1b54389800f06e6166491f8685085640740f98aed006e1aa41968ae2839305e44458003034e06a4041810f06ba0d941b181950c4a1b4c8848313008e4cdc8db843115da2234899400f8006043c32681a7111605e40e38b790cb613840ba8675010601941b281d903ae0124389800f001a42ec538842f06a610c42c187531415071e265804909f1070e304860f099906f6708818f1d21003e02492fb07b20db43058ff5073a1ce42be800e83173ca46e58f351cc20a7478b40038106043c001818b037a2acca7980e7246e3f4c214811b08de136a0dec083142a062e00181c70006020c0878a572736039c326818b03863f4c8d893fb0d860184236846f037a4f1a0c5c10f0106000c52b864d01ce4fec0c541bd907244220c5cc8d081e4e6c0de81c90696062a0e4c1d30b5e2ad49ca808511161fb41ca9109204a009c0dc8ee1076e01a42f6413185ea04c20e3c4291f9506f607081b907a900de54f8aa5155a2abc8248aa0801f07e499240038106000c0078ab3142a48dc1ad8ab10395003e0018083021e06541b0835b006e486c52b8b9501ca09fc16b866102ca011445a800e806f000c1b08083021e00dc52b923724fe3f2c07d84630c9a18e43a88669092e071c4509249235e217484e403780060d6c1b08083021e03949b18085232e09ec13f82d7037a00dc93f80fb0f7a18e4445895e806f19340de86c3107e1acc01b8668837b189423788d2806f06543088659062622d49e38137001d000e041810f0006295c91b8ab31fae49fc40781c306cd000e041810f037a2854a79810f010606f450a923703de118c326880f0c72133c24b908707b2000c1ab8305060e22940e5400386f600047fa819506ce00dc334834d0696072445091a10aba1a7400184250822189c488826883df48dc0ca811f024249940118021003611bc07e807300e201ac0a1836701520d3410d864d0ed204cc0e483bb0d3a000c29888e1193a0e749d441bd8106))) (q (q (ReplayFast.packedGroup 6 0x13dc28d409da9a2002492481db0ade029c2d185ad0a62183437391f1095200d40da82bb10861f5433c87950f2e1d7434585290ab2111c4e2894f10c2247203dc0090c1a0afca68924903b6029c2d185ab0b5a14c428986e7095240c40da80350576210c3ea86790f2e1a2c2398528807b0d8c004403b80020dec440807a801332940049183007600f494d8c590582029c0e2852f0a6224cc49a893924c624dc2ef902a807b329405e803d083a16b42cd828d0012198429a852f0406093201ec0bd0012029c000837b0a5e14c429a85330c1a1084417814908ea122c95a948500761984462810d18b2080c73d88bb1892027401e4149814e14bc298803b0292272c4e289bf06ce2cb42e0833320a207120a4c0090cc24ac2086c0a724c632aa05ec10d017a1aac29785350292002408686610b5a166c144800106f614bc66f8d311972532c4614149840608040a883ae817b04340a480090cc20f9c297870b24ae01b43d38205017905260048661021a01ee053807a821b002408683e70a5e14d40a4820323660eba0a4c10d001219841f392570499043600486d10012198433280a7252a035e49389371262498c2258d24817b00042978d31197214ec618407ba50600042978997137e0df44ba40578a5e015c298907b137a26d44d089c70a4a1904315911280af1e443cb86890d1614949fc403d81e225ca01dc6650013329408682bf08920854004800106f616ac2cd924d085a2b346534009994a043415f85ad0c46166c10a83190012058c206828d021a0afc0b1843d0ade029c2978531246e212405e824f06ce0ccc45181c4801316b43118319021a0afc2b780a700020dec2d5852f0b3614d401e874507be0524004842d183a00eca5c835b1936328464094dd08020c2c57c403b80763074000837b0b56166c2168383079e09ac14781ed194632846408c9f01ae1004956807b06d63fec34f80570b261c04a3384d708f60ea201dc03b0f520272004c10d057e183430a803d0e8a0f7c10a861b0a5e14d41518a89246e11d4004927929fe328c1138c9f18d6129423c4149821a00f415f82c10ade029c2978531136626d44db85b90bae17cca1389b8807b0e0c2108215021a0afc937822f0a6214cc91b8ca318d600f413484750292128c2529307193d09a630686150c362a22105c52f0a6224cc49a820b1271085608682bf24de029c432829d24c104360868fd70429093614780010a5e09a210acc8124fa029c000837b0b5a188c297866329d20c644b0830b06ae326a086c663021a00041bd86150c42186c297860d1a6209343118865014e16b4297835713260c4c10a424d848a231a10ac69b259104361b08215021a4d7c2d6859b051a188c33184b110ca029c2d6852f26160d5c18992c91a661a6c4c9410d814e09343318d2718c20434698424d90ca08542b980a70b5a188c183927d06324a64434824d06c200041bd852f11b90936a68824c842b329443282152616329a10ac3610b4616b4311866329d60d5c18c82b719364ac410a44b18a6a0c02210cca101b2325a113cc93044e3252117c4c1195e08bc65843cf8992328a01dc041007631121c1c001079a0f3c68a429d80020dec935413b824623ba053c0a7027616b431180030df20d749228313097d04ee05384b10275057e3478699070504ee09d857502be12e209dc0a7027653cc210413b814e108409d800106f616ac2cd842d0da2329209dc6230c1a18842668615014e108426992d102ba00041bd8007110204ec97492e5039904ee26680a70842134c311860d0c421854968800700020dec440813b20d60a9c14e44d380020dec07d92e109a51086001842089a722049254421994e00041bd84d309720fe444087590841134e000837b0b56166c6528ab7085a2b3214ec29d1a3112c68c18ca4814f029c25884d289ef1854310883289630d8c0534479800200bc1e784c90e6909a66498c1d0a7632aa053cca704d20afc23c80a724923f2a134c4791fae029a0a4c001005e052439a40a78962000c13482bf08f24924a6886150c4216b430d852f0b3614c4306926f246e2a2408d801b014e1e148f0824b20822a1428f440d883a1032134c26908f2186c3f8926484d311e430a86210b5a188c30d852f0b360d841348319097d11e623c84f709a70afc00184d289ef0d8c23c44d38a5e14c482e91350b0d11e62698ca6822b11e408a44d3994a219498584b8899b000c29144c9829e3262260ccaf19a505260a48c6a89731dfc64044b1983a0644640449582021e7a248c01500ba0472237d00904910c8e191832f140d0a76408829c88db00a414844418b5216c42d08c4e885f124c20a8516885713dc42d44258ce63f62210c00106f64e349cd8880881f0ca44fa43f989f614821f8c5650bde22da1f4c121092a43721ecc1911add0f56534828714d6406410043c5884220c21dbc80d13ed0eb673b8dab032e38da049c0930a0606121caca0b065a0cbc526437f865a0cbc4e84377910e13ec52b43538c2248e4a2f42ef905a0bbc54140c9819651ac0644343865a0c9c4f142ef867a247c196880285670fa463f8eba853b1104515415180da01c493b40ad815a41040a8428381f61e7a140c51110ca470a13dd299050e202c0618a811ef909a6871929d004203f4313925314f105e64488179004d) (ReplayFast.packedGroup 6 0x60c024848f08b2221c08e850f0a3a147a22cc015032a004c0c1804500ba016c0ed804304920d44022805d039a016c0ca81db002a004c0c18043091e01848d98acf0092106422c852326d6148429c86610922132c2da85551159132e0e68877064e22a2247c05d00b606540ed8043008a0054009818320fd012602d806108ae01740ca81db009201142bb84cb091d15de2bb861521a2017403084c709d118560ca805d00b600540098043008a06140ed82a68aef06542bb805b002602a40ca80150c2a45ec35546b3833a38c2247c049008a3b5c7228ee5091e226a355c2130399011e0238043008a19fa34fc5d917051a667d786788cff38cc6d381971ce516d64688447117d11663258856839b1f5c0e6879d0fb61f4c2ec805b008e01140308699066619fc3c886890d3e1aac2f187b10f8a522c3dd835721a21ed422c844b0b691aae021804506ba0a9a34fc6990fa61f6c2ec83330cfe1e44344948b0f76073434dc51d0a451a660e6879d0086011434c9217039a15da34cc1cd00ba016c0ed81cd0f3a016c021804500c209242f184fb08ae00620e6c7db0fa617642dd81cd02ce1a643d9817d0d1a1f0234cc3210f55073602e805b00be01840e68fbd0f4a0cac3d041cd8f621f143d981cd0fb61f4ca5d87950f221c84344948b0f76147434c87cb0f7e1edc28d876f20821ed234cc04922c244843e341cd808601140e6835d242510660248043008a30aa162cc2308320b1234ac5db2895173623586730c9a045a2b8c10716c2060a040c5cd010101562b880548d1f1b9414f452d8c6a14b2342d1a50a5d1a062bc946d191d16b62f280b50b59019e1a4806721c1195e1ed91b0847308d411c85f2821b306c0864629a2a60922313c0dd18d906ee23181ba8c4714c437844bd854e454c6f8447988f212f489d4621945a23b419689ec8c3715bc26a9480806b00d4476461580b6018422c80188c1b000c3bd460b80062732095d2a7025518261438a6914d6202a2efc101034e44a22ebc025262d10d66e38f3d086a3ce225dc4bb1b3108364a889cf134a262410689c6847f536411f86688b6b39b479e82f71e3d093625f824c88f311e48484091a0c6445c1688349012252fa1c4c3890b6343a49ee45af822e18dc2a7923915c24f722d6c4390e4252522d5cbd913220cb459545a38c9a134a2cdcb1317560cb44b7408fa23e023c06545938c9a18e423183ce8b071cb4256457d8b76480217fc14726520bfa2bac5db0ec502be1f980ae8ae71e4c3a6425d84ba3142126c24d18dd01b603690ec8acb0d04572433d8676248442289688677206c49e833d12250436404833b021a28221b8c371022d023e04783e68abb0d1c340455987da1c5c8f4442584d232b20b7c16d02de281a000c00108490fa600083e88883000422041e9800207a229dc0010d2914d600087e482ab00040aa453380024372298c001114d14be0008c9c87c300041f045098002486227cc00126a90a16000828489ef000443340878002021a26bc0010f71106e000841a870b00041c2443b800210ea208c001082109e600082788223000408844d380021c7a266c00128dd13260009470898700049c144c180021a1225cc00125b112d60008ec68963000496d44a980024c72252c00125ad11e600091ca8893000432b442180023df2207c0010ec110360008f488803000481243f1800212d21f3c0010b690f3e0008626875f16eca2443a984b61f321c4d15303f10e0e40d940e86ff05b461742bf824628da15bc16d13ed0a8e33c907b0c82268214ec5bb0b8e25d2147c28f081e274a147c00306fd0a0600f802507f61ad2134c34526ed05c60b681711721093e9e79468849b2b0c47c832111e905e69158178845f184430c80832161056e000815b21b9089e000867521b9085e1f88eb4842b0d6c56d8a430bde2302107c23721c9082e2f7858083e340148ea41c5a0524f020b9cecb1d0a066c6db416390d625a20a8c5d90bca261a0a4c1670985044e3709066821b065436b40d78c720e2205ec5eb042d029e81090a10ecd02761a58b8080f70bb437a4075972a285200ec01d0d6d015e1e48112807b118c3ec403b92c6242419289c68003000401d800980b6018422b4001801200041bd88810076029c3e287b70f6a10fc68c4009807a00ec0248047002a0114004852f0a62471c33286611cf63164423884b1076083c0b98c72807b00ec004836324be0afa01dc009007a2de401d403d801200ec075836307860afa01dc00906ca00f402b859b0012029c2d686230cc200ec27286ab06ba0c4c03a828d2506212203ac00106f622040a8870280af00241b2803d230600f40e2800906ba1984332816109aa029c000837b0b4616ac2d6859b00f644e421681db03e20aec02b8475256a143c28d8ce318ca20846764057801205842cd85ab00020dec89c81db0c4607142d6831309aa029c30a86210c3614bc29a85330c1a14443af8075118e015c62c89df0dfe082a03dc009014e00041bd85a30b56186c29785310a6a145c06b92b518b2080c100880b226a1f5401a9123191500f601e807b057e00242d5862129a249240ed8d2d265602f203dc00906ca002401e82bf00020dec2d185ab0b5a186c2cd835d29a249240e281db00f610b404e8281017a49bc2d6859b051248dc61340bd8366)) (q (ReplayFast.packedGroup 6 0x15d2048c3ff006a145c22780bb014e02e4048864d0bb60f742de89b9138e1aac31f907b1ee2346c2b786990f2a148426a871708d64d3c1bd85ae817702e4048864d0af2029c1ee83ed0bb616b43bd85eb058e1e243ca90f11f86254205cc9cf006a266c31680a723f626ea048c035014e02444e7899b134e08744dd40918af2029c1f683dd012216b43bd8425006a029c1f685db07ba02e2048c091134902e63ca87910e421cdc3448437075e43c41d1856f148202ea048c3ed218e531c2d68795046e271a01ac0a707da176c1ee84990122135426f80b902be267401a90c7298e16b43ca89b5046f24543bd415f8d3217dc85740b98cd60fb42ed85bd1376269c2da80b9215e149420989c9074617ec3a5856f0c96440c2cb87210e6e0e22048c499014e0f7404889bb0c7202e41d1815f134e193400585bd07fe24ec91b91d5059a15643c440b987da176c2de8437058a1c7438d856f0e2a1a243b585450812105c2fa837b138609d405c890e82bf0e8c1d389c902be1e2420b91611385057e32586390bb616f41ff87170e6e0b1c2a285f10b4a0dec2b782cd02b619a2048c49908ea029c1f685db07ba024425190c7298e1e543908737086e0ebc1d1856f008200d44da85ad0c96440c3bd40418b7a190434f90c70f2a1cdc1d7823707da176c390843901a210dc1d280410e2e101c3c886890d32105c2a284d902bd0246201899d0ffa0242201c4990c72029c1f683dd08c6100c339864d0bb607d43908737086e0ebc1d1856f09e107d63c4879503e9100e053904907da16f44d4840300a21c5c7c2878903e912661ee89cf137225440b49054859b0b3424c41c58b7a07148784575936602e4482452b935602e44814529a1f23fd400544f1a902106e23591f7099e146420d409987da176c2de87170e421cdc2cb8409216a026434a43899f661dea053c9891316029c4be807f0c5e24a2053c3ff09e2144c28b80a7089e016426f8593101e040c1c48a7f12ae0c8449444f1814e0ffc22783dd1ee1029e05384f1131626544c044f192fa14644c0898b0af201447c2874d1281029e4bf80a713150f761ff83dc88fb10640484011938600444d8437d925a256c19089a482f31fb40bc42b78d2a15d43b541f1925a26940f88091a0aa2512028c44b0e8e14a2008c53700a213ac23e809100220adc5d08ae7139e4d6412d80030f9a222c51d904d25422f4c05a85111b190ade1be82b7065a117c4e6948b0f024184844898a80230adc278832b09e202441be8ae70a56171460985dd04a22f4c337801089e3129c4874091856e4eac15b837d08be14dc40a805101221704278864723fa262c001816d1435191e2e88647065a262a323c45f0cde4edc39e832d12a6191c03389c889e3024427882b681230adc5e9837d0d6a30442f58091094e273a048c4eb139e000c04846b596ee117c29b88150cde191c39e90a489e30cb422942b796ae0df422f8537102a24ec15b8b590b72432427845758cde0fcc2ba447d8f920c24416437d97c21ad459840518d6e1ae41be845f00a218cc35d873f0e7a1d54394916905e211f235dcf890d7325e4028832d17711ade0288be10d6b0cb44cd42b780060ada028cb1b16622d2c0288b2688d311a417383ce8d57111c31f91ce8b6b10fc3b78fad0a4910160c08404814302842da469b9cf2063c6f44681896a1e7a19fc33f292118562de8fb120ca02643e745e397522e945d38b1123aa1e047c285e3141a09a45b145e3800625b21e9c3d307ae3d9a2bcc8ef11e215e43c08f8511e6415447445e186920b44034906b0c1116d62f394988b0b418c3bd457991de47544734571a0820604800800888070ffc22584030a2651fa004c0090ae115de004868080cf0024033425d80120972140c009050105e60048178872300241c8410b8012042a0b2c00902c903be00480ee8aab00243e842d580120b5229cc0090b09044e00481128a3b002462e445b8012116a28dc0090af113de00489fe879700241e544d7801213da265c00909ad09960048264898f0024381449180121d6a247c0090e49116600485e088af0024391441980121c62202c0090e1d0f0600492c0877b0024382436b80121bf2114c0090dd1077e00486dc839b002436d411d8012400a054c0090db101de00486d280c30024367405f80121b1202ec0090d7d016e00486bc8093002435d404780121ad2013c009004d0116004807680870024202403983be46da009c513081e145a004c0390012004c0e6805d00b6017c03080030fba1fac3fb83c10ff100e600981cd00061fd200cc17d0a35005622388da80130734001851d002a00242888018802b004c31087f5039a147424880150012131c00c84fb0fc6111c52c401580ba073402d800303b5004e02e805b032a076c02180450026002400c811d06b60922009c05b00c2115c030805d00b6017c22c94e301524a242e8937f07fe06540ed8049007200540098043008a006434e83bd260610641248adf159e011c6d783c706ae046c73d8229005e0dac457853721ed116602e81cd00b606540ed80150012006408e811b110d0476024819509f6178a054c05d002a073402d819503b6004c0c1804908b202a4443869b0239116600a81950026060c22c804780ba016c0ca81db008d116602e81cd00b606540ed80150026) (ReplayFast.packedGroup 6 0x15628c8a7f0ce6023402a903123e23fc42cf81f90b26203c412947b02064b7202ac1670a3212a453f805506660d343bd809b0c5e0c844b4893d281e259204dc9cf12ce09544a84055814e059c28c8a7f0136272c4e7896712a21764a5d82550ee21e54126877b0b2a1c8403480b11312111c02a409b8a3229fca1c84a90c5e146453f809b0c860c8404f89648137146453f8003127a000c03cc321095101b603c82530a3a01e402e90d52456147463c807920d6354c02e806d053e37640c9809b09520c041788e48853f0174a3681779fae0d9a03cc05d053e0b7403c81771c850b761b28e42853f0d7472142538a3a01740c08349019501b6915860900da0f5204dce5b1bb20bb4254407980ba395403c82751aa64cdc72140799b2e3954184805d0302390c068946d25fa37646a9819300f20d6404d8e510d421bac19882f1246239220e8c0fb05061ab20bbc26b1caa365c068946d1bb2398414d836300f6396a07fc17303a215e2072c90f12160284486855f208e23f2050c03b01ca129c12987f32082029c0508579121616e4487817711fa111c31c806509be19347eb866909ca15bc07f88f882ef028463b80e48143094c485825301ca243c01d88fd07ee408c48090c70f2a1cdc3ae904102fa23e486881c102ee05ec62a80a7094e1fcc0b385b9291e514c34a89090ade0b0431c864b081e0b74050877b2392290405e923f08b643ec58a841284a70394129824d084a47642b8840f0c7a192c22a85790ece1e543c886e50d1244844a889c7222e0d1414f877a884b00ec253867313861b7c8ec85710af2164c2079117057a252c212864b0ef61e5434789bc863b0af4764425381ca0fdc339803b04a6408c4e5832512ca0c362b8859284a74104868852302fa259419289ca81cb240c18689ae807700ec22989cf007700ec072831d04a621d447c4253863a039412988fd10a2242a129c31d04a603942e490470996432c866856f02a22614346886102ce1612265c0e504a60c742e484cb208e260a265c64322421e047c281510cf10c76072850f12060c3619584a884a7143c4a380e511ee172443640e58076259c48680a70a1e26bc33a83ff08ea272c2ec895120aa1e5425487550e42094c0f8859305ca0c744e087ef1f22262407291f284a72c1c4c4403b80762544184850f007626bc48682530c860b8c19c90830f2a1e4437d830d131217949fb84ed087100ee184803b064a1aba19bd07b129900ee01d8309066d00ee184832521061e443448a8b21964334485803b0ade16ec35580a6895312a44978929127624e44288936895324e449b8035124e24ec26589330c5612a2272d1d90ae2103a265c4cb12561366232850f2082436c90d8c0e899724ec31684a98eee027a253c3f70a72139c86d449992ee00d44e5447d985a38d2234cf191e560a646e643af88e20de219bc337075d106e339841a88ab129c29e443990262122202c64509f10a3e001828e80b7016c202414d832a043208ac14d02290f4e1fa91da87930f241e944178cea11a213dca6b04f509e613c880a80930124265441389ca139c02244098426029a203d23114ea3fca1e5cc150795100e4fe89e1064227e21eec80d07ba0cb4a5243dd95760cb440643af927a254419288f6874f24f4491832112a10e96504832114750cde19b832729410cde52f832f16bd0bfe2ef82fe858f0b1c1a2833716190b1e4f1833913ed04ce09982c6871344247d1921d00110d0e99b8b7c85ff0c541739128858b385c0c98d8482e30d0c2bc40bb800641ac05d416f82e205ba095c2f5025502ee05d82c515650b360018c6c858f3c5c0998e6105ee3cd2162c0030c4d09be17a82fe84d306446a9416f82de289a05dc0bb031e06446a5424b81c6110a11bc4a921210476125811c843b1914326927f243618e42c9800b210e00220e2cfed0c9a14ca05dcd590326378204ac1dd012902e691b8064814f26e44db89bb1262252432185d923aa1e047c286788123060400440558bca10e2028c5d90bb62f4a01ac0a707ba00d4028899b139e19ac1f685db0b7a43c481681c50f12270c2b787170e6e18dc9a784090bea0dec2a592390b32243c13793cd1392192c163405180aa065405383dd00a2024405d80b9135e1cfc1f685db0e4210e439b845f08aa180430a40bb806a02441ff851500a2029c1f685db07ba16f4824902d038a43c42b787890e2e1cdc9a784090bea0dec295826f0cbe113c68b40918122014402a8035014e0f742de80bb21e2431c3c4821d06fa0d2c23e421d8a320fb438b8409012e4d3c1bd83ff089e145c60540bb8122015401a80a707ba0ffc86389a50a32113c28b8f708123014402a80a707ba1e543c887970e2e1d7482186890d1643c405c80910a3211ac32686730b7a170c9a789c106f602ec8fb85af074615bc2bd8557138d02ee26a9437137102e685289ae81231e5c34587910d12014405390f1134a51f44dc405180aa00d405389992092263c02890c7131a146453f89592976250a02ac0350af202e402a805104d2250a028cf8500a216aa02ac0bb014e02e41f683dd012208744e08055138d0876316902d137a18fc04f409187fe00d428b844f017219b405383ed0bb60f742de8537012243c40e28d170f121e2c2b787170e6e165c345934f081217d41378fa506f6)))) (q (q (q (ReplayFast.packedGroup 6 0x199432a83070cba13345d7851b060a0d841ab8663000a078c880945f23464c142e790fb0386023c10b80ef07d209f42f6886309fe042c07f4217882a113a047d2a114d2023a002c3630cca195433983070cba13345d7851b0cc60d5c1b0850900860fa406683050602434424e821708d20934002839a842f0d8c33286550ce60c1c32e84cd175e146c1f4830506c20d5c331848f2456507490e870d043611cc441938d26be41ac13582170c42204476f421785fa37c477682171d6a3b6c0158ea1059d0c0628b8053096a027c1748473014a115476582bd06020a3a239c3d50fbe084c15e446d942a1a0452b44698ce611c4466443b8762106a0b9c9cf0656243a0b1d063049a0b4430440df82e60654835839922a6221c21d80df1032058c765443b832a0e646548367087643a2156d06b055a29a20e4c1c919210be66ec818f1c5d05660ac82f888b71d3c86f8398887f522c877914085bb0b744ed42919d7e0a447724425817641fa20eca6314c229945248a67088e2aa48ea43f1a01e1e2439b87210b76111c8fe8fb30c0a16da1efcf870cd109de13b8d7b04e235c213bc27704ea3bca011c02322690eee042803087671924255426381b223ea031c0631429097e3fe90548073159c01c8a73088e29da023c02107ce1014131825f008d0c262cc907885b71a6ca4b88228577097488d415f887e17940af4295932e00d42f142418b26147a010c021003612d402341eb83f607ac30891b8847f0d240344077804e01dc43d42258bde3bb210cc23308d105260a488070d6636920f2c4c326f6135a0f0c02b028a43920ebc27f04860b6a0e1c64b0ad506ce2bf807300de17ac520839107660864013418b8a2600ec288410b9be2063c74240d981ca23fa031c887083a296201cc44b14f9008e1b181a70046203c0018359011a01542888308804719341b181a703ae076428c80390a2218e426f800b0cd20f7c08583bb1fea008c08d92b4807306b40d9835d03b207845bc806300720c5a031c19506ca069c251835d06c607845bc806303b205941128519096612bc32d84e10cc2075c21281b5036619340c5823b03ca187c25887af06b2233491e82eb05ba23949b780f11bb2384406c8295038507961f8835925020b7463141e183b2075c0d38363084a06d40d681b306ba0d940ca81e10c2218dc7f6855b062a000c1ac92351fa6062c46793a71fe60aec19e82ea83c306d40d681b30c9a0d8c1ae81a706ca075c0ec81950cd20f0c0f2803903c10796334810b031608fc12081e508651096326863909be14a408586688367000c1b1835d0946069c1b2819500aa144c22781b100c73d2c7358f2d00c63cea0d8c473014d06be4b880351359062e15a818b026607cc19e8a512115069e0d781b106ca069c21281b304660ad430642238b4a50c20d3c45b084a06c40d381b306ca075c0ec846d0446120c001833c89070c5c3f685a904ce193c09e446da3460794a5b8287113d116e0d881af00d2069c229d3b50499064674581911af510961b181b103663cdc1ac82ed246e385a14bce950322360a119c2331b7a0a5c6e142f982ba146a0b1c2f902c510369cb93b487c7184c2c9851a87bb137c326806522a6002a1e4d153225d0e863c3879322210dc62eb92ce86b3000c2544063846a018a1aac37107410c06001830086a748ac1ea434da0d60ad2180c34507b90a3612b828d0b3a1822178c21b1ffe164216ec2ed05e23bf214fcdb51d5a0a6475942799c12381414c8d8c810f00c4071825b010e0784a02931525c60d8c1ae922b221201a431282e727ba135c180857b0bd907fe4f889d713ee21844f041e186ba0c5a043c25b010e23aa0d4ce6f1e420bdc7a040878062038c12d80870cce010c1aa83e31f460d4c9714087810e00c40b080e303523ef437c41a985ca0b9c071825b061e501498a92e311ae135c0348ffd03fd021e30880310cea186420682e701c6096c04386f9032a0d2c9f18fbd000606a40d3851125c6130403484751ffa1dec36082331b1e370c4108dc680630784018825b168e144a018c27903c200c48fa82870cea222c92983d500e2196c329853314ae0c242544279850e47d47f98a6b14d219d41ae922b1f4609e41ea8693226a07fe0f9860c83c3096c5a38a6b23ea0a1c0f0829f0a0907862478a7f23ea0a1c0f0830f234a517ca0f41e18062096c5a38653002500c68fa828700620b7412d8b4714d647d4143867506b20d34187835d069607fc82b81010272164c03881e1141d0d36143922b069a44221acc28704b6470418c834d87aa091c9ee433192e225e44b580af12e900c6a2f8030861338941768f408603091c33a868485bb096c5a3844e83ff0d9c187825b168e07fc32880131dd107fe772825b050e47d47f9836714d24e8c1358b4705ba0c04025822d11560c3c1598ee91d7e3ad417680131be23f2c039807107aa009496a81ff11be0b3a180c28b009a0f2216ec04b11563afc7768ee508da35b202bce231cda3db402b8f64853f11940f042538c720f3c241866883c307b4247817f1f4e19d428b93850a0a009c307861724562a240f0835d14ad078623581e1131a26944cf87750b35078653f846b0a2e15e43539209129625444a18775127d03f67eb90e301fa0c52081c1e1062d027e9158c3c81370654742818f0979) (ReplayFast.packedGroup 6 0x24402580cd226a0d941b1809526f60bc40478f41046a06a47b88e251ed20f1c5c9408f86ca034c8aa913b02c2076c06e91350122001c85b80e3004a4bbc04a937b05e20d8c24385131866077415c8151061e0d4c04741518cea001c3298480812b20dc243851303ba025418c80d985ca0362012c09101a645540b081db01c6037489a90b7000e0d94012903908ce0bc441b84870a261f0c61983bf0cc24e8a048c0d322aa19d489d836302c2076c07180dd226a41741b28465012200941fd93850502121c1d783bf091a192c188830f02a20d7c0474091a2aa11940698639031a02440e6418d8cea194c1e740d381a62dc40b081db01ba42dc8aa80e3000e0634020836506ba19845e48c050326017a0c6c00706ba1634162417b8326376a0a2c147028a384a0a7c3651c16064c6bf40d3a2aa05840ed80e301ba42dc003836506ba05ec41b818d2152312c24385130536034c0a7417ba2aa05840ed80e306ca2db453584be82e708643bd414f829a2762089d041035a4342059ca69016503568cb930b010a4cc204cc64b09c901060aa85db0c42148c22380410fd228843f38a230cd616ec8238a1f21a2166c227815f1a3a07d400287170e421cdc32f80991e7a3eac9a785cb1846419411c8fb3029e03541e890e48083055431081730bf217ec08990d102f618bc4fb844708ea01044f2417b8c42111c2ed817a822705540d981730c420554223862b154616ec0e290c7145228c408990cd0eda1df20e2c5bb0f2a1e4439b81131846478c512417382aa05cc0d9857d00fe28a20d9ca3b160e289a0b9c62102aa111c2ed90d1089e348468e817302f728ec50994070b7a0fb4a6387950b2e28cc39087371f6610dc2f889dd074629520b9d1fb0c41055650b81551432403c3c08f85143641544fd4155943218bc4f34151850e29a48fa922c82331feca454113a0861a242fe908881d303a41be410b8ed61cdc7c294bb03ea2542081c5bb0b72270207fc36508dd03a60748c6681df08ec203855481d301e44a880a1139652ec3c89043049a12a424c898901d251a44d740e98ba226244a894bb0f2a1d743c982e30ce203a43bd8fd5138e523c29689c109b22662074c9510c82128c12a820d02ce41044cc845d05c227042b1811880f301e405040c185861a544c440a18142029a059c25d10c502864b480b30182259c4b285bb12ae00d482380d712ba0284287904107ee03a433985d10c7a190431f84b506fa258c81184df1faa0f742028a6f00b103a64b389570bca19e43ca873701d22574428896481d3255c0598967018213ac339850f08ca410405084a70ba225842e0896528aa1a544b182c10c960f3c25a8bbe816702cc07440eba86e186ca2940e992b221f44b340db8c0a180c3b240d98c4a0b9c3e1802681af25545bf832d15f101660028668800f016400381d90a45016600380e301d63ee424586610cca03a4a368f411eee3dc474e8d871e6217bc205400798da0b341b2835d16f2036433a867300b2001c06b40d98ca614ea06bc1b504460cf467c40cb8c32194c1f1408fa456086c0478f2b111e361413a841c811f017c0478e571ca6397413a82f30839023e0ce8dc31b8e09d417a841c80bf35540ce8d4080b706548a986a480af2e741718b72809b144490285128073017ca5b811306360fec1fe801d85ce009a002c673060e197400e800506c20d8c1ab86550cc6148c2d18039009a11a440080570b4619cc2668009151e15e202bc1c508d9013633186650cba19541ab836306c2001400e80390a4611ac20d85a30ce60c1c26683052456507490e805d0e1a4c143898027043a314c3418f8b08760bf402180cd009a043c775906b236222e414581f31d66083c1388ea6809b15e4026805726d21a9202bc43304220a52026c34d063900e618384fb0a46168c33984cd038a00e4400804d0af2092483581630195013627d8377115a1a6c2c092930b1a17bc52c4039a0c63e8c90e80cb04920a3c2bc401d800a0c141b183570caa197433286630006146428d84fb003a3efc831922b062e040c10d85a10b5215342b483590ef60834546862f02e640340a890050545007628c851b09f6000c1ac80a706fa3244a1c83a720aa00d43c8868923aa25dc4c4904106ea2662002c30706c20d8c1ab86730caa19743328005000604142348039096a115c0bd805503aa093428d84c925ba00741434039800619cc0e7805502a90016183836306ae19cc32a865d0cca13345d7851b000a189423284fd062a0e6401c858d08060b1c1d28339140e280c2268a0080730d8c1ab8eca800b0d8c33286550ce60c1c32e84cd175e146c1b083570a120014037803907d20134247922b0622016c06b85170726517c971921f01b1013623488010012030c19a869b01fd00e603783050072200412680c500d100e6037941d243a10340d9821e800b19cc28483630cca1954183865d099a2ebc182836106ae198c0218005011e440406d80ef01c2042c5f4854d0a360fa406c851708ea127402682ab042600e402b410b80860c1404791010ce6087c1578a4121f60ee42a7880507f603f47f485d301b3102415582131216107406c8579120210fc48640ef8ce60ad407781e705e2096401082e881b7229415a821f03ce0bc452084690771023e03480db05190016339850906c6)) (q (ReplayFast.packedGroup 6 0x1d042798bce803732446098bcf0bca00f451b86771f861e5c34583450c86015c0b3933915c601845da80571396014427d801b06922d5432684e517ba49fc9f340619f4a2ffa02bc01b00a22f3c5ff8c13007a28dc64882bf00724d245b283eb08f619dc321855d06922b8a028cc13007a28dc00d846b179e179433b8643068a3f0c5ff87950f261c8437780510a1a16cc2d383f704b22ed423d8e9b216a450c7a680b1032e2b8c1ad83490572015c17d405199220144571816718262f3c2f2803d146e19dc7e187970d960d144e581a1016208fc899405182ce304c01e86770c862f3c99c8a3680372dcc00d8a37007b000c4e5401b98260d145f58b5505be006c606904f0f261e5c37786cb0d462b8c01e8b9d063e272a01ed12b033d006e5f58b55007a2b8c028846117f2272c18f801b173900f63258beb16aa01845ee81950bd602f401e840f00f64e8c427856f180e46942b9870922f22a5412b82d128460ae203dcb5505be0d1410390750dde15ca030c2df068a19b4094864908ba18d48ab8051181a2b8ca4d8061040e41d437686ef28f21e4c2c7920680c3192c324884f0ada301c1d186070b05014616f866d025219248bb87930dde1cbc0c486a3095a301c4158c0c807b2fe45f589cb02da4cea00dc1950036059c02e82bf091d006e32491770f2e1b2c1a28129034a02d45e74011858200441b08015003603a4050803d01ca18e426f94810ade10e4a7283250abe042c02885f2807b006c05080e9002a0d6c1b280550a263b24185843929ca06bc617849880370054008835b06ca05e400d803d00c2144c31c80cb09be02e4843800a80c3007c917803b071601ec9208432807b00f4008806105aa1dea030c011002a0d6c91581790fda006c01e801f06c20a4c393818b0cb6194c29884f71732018201ec01b002a0d9401e40618952046c16e403d8316146a00ac36100220d6c1b282d705a20b642098015245605e43f6801b22123e8c233861927ba00f428d851309ae29bc1e9403d882618e40ba803d246e14a42f684d70a25005600882d705b2104c1b0863901d2520432682d106b60cf405080a706ca490c7658015001604d4030811d246e137200ac4c50ac212a419089cb131200544a8407b88c60ec41e9401b86b6106400d401186c2004200dc35b0fda0d9400d401186b60d94008851100aa03a43f6801b9f7e4f8c0be82a504c2072c393813c80230d6c00880e90fda147400d80c701d20d6c915813d047a04cc03d401b802203a400d84a906b648ac168937305b9031e00880e90a3a0d6c9158365047a01ec28d8157026501ee4a1894512a2251ca49895280370d6ca06401181de006c41f80110486038200dc35b06ca3eec090806b023e49fc00d81cb018e0b44069401181de0d6c1b2883f01c212a40768ec9103e06c4008807b03ae09fc29f845280f710cc8d683e52886152403d9158802301541ad948127ba18dc102801105a2442419d40ed907e0d941ad864d01da08a4022948127ba47741ed86370d86081418a82d1067a3b22077c35b00aa0d9427184e100c20384121883d096e21549b940e18952048416e40d3a81a0932044cebf05da37c203dd23511c23fd2029cab324fe01d2023c0031345008682e9135008e054c7dd81db078203741ae80211e9e04c46ea8e9d033615e2023c35d0042011c0108365017631041b18053052e022403d82691c5d01ee0a3807b04de04ac17682352502382203dc0f101ee03cc3838de080a702ec62083651842038c0de8b7d00a602ec17c832301a6368c6f08e8d01a20a6c03d40d3861603dc503832d04dd014e70a818f1d29011e3c78578804330a4288848f01d2014c307861d0c2e145c1fb802105020d9402380e3016612fa023cc2900a6183c30b80072836011c1e18668816709745a3404780a6183c30e86171852144428b83f7008e123c010828120ba0d9407080d30ba202ca070c0e9084e0aec1dc824d00d20a248d18037150608cc71d40b387ee0a0482e8365085a0e7405980d3891e0932023c48f07ee0d9406e906b01a6011c534824c81a7123c2e8824c808f185c30e860f07ce10841b58046819b41ac0668886818b03840e980c4819b189c83588970c4e033486a8176819b28d404580fb03060c3c88b40c3a712030a04ac3450682291a047c19504924304352404f8896111c5d1402584f20bb46e28f1105323c8a003c35d004a03a49158365004a001c0b081db01ba03a489a82f10a460ad40b94007804a03a4003816103b20d2c32d81790fda48ac00f804f011e02441a1818b15b20f2c274409186960d9404381ad1f45023e1fa8113077a42b4429404f804a03a41a5817903b20d8c00384a906ca0584228804f0a2e144c23f8487020a4f8c1fd8379036206d42d483bf120e0aa41c8404f8ca6009407481a706960d8c00384a9014e135428e82dd0a4e03bc3a48133208625144a390ab127d0096001852322aa1354012804102aa013c8688621147228440af8a36809f00940aa80d322aa18e489d800702c2076c07180dd20ba42dc04784870a26013c7f08b4f051d013e1ff815508ea05840ed80e301ba033489a90b706ca0d8c0a784350976387c04a804f046a0514079937b0aa64bc417882f71e35023e1b4887e804b001c0b090b703b60374071915501a644ec01292ef029e) (ReplayFast.packedGroup 6 0x44a1c80810a3226244d780a7002e126422383a70c9a0fcc2f2835900060ce427787e11332420423184df0c7210dc1d184cf008a48dc09b92050165020600b800301d209341ac94390022028419085d9011a01544d780811332117c31a8733074d0206231880f0756019426f8639256a04dc289804d06da02ca03dc77b05862432020c0170c42010403d89f723aa1e2c345808080f7010405e807a81032a6c0aa407b8c42010405189d7012a27ac4f0867b0f2e1a2c3c88689224227bc04084d900f62792040c0a3076e02040588016812b028c1db804113ae179c2c480b7094227943c889e90d12448404a89ee8163010480787811f0a41640aa40a3808205c42bc8049051d025686590cd0ade07fa040c0410c5e18b44f440418af227d4020831f140d010600b89fd01020254020409f84ce028c82640959476188482a879120861e543908a270bb2055429090a507e6111c21b8a1d07460eaa020ca3b13fa020482a87912086289c0aa8041214a2872040c579051e0254509825b147617644fe86430cf21e543ae80b102fe0604024808102aa07943cb868b0f261cbc3aa83f70c4202e404f802700ee11c41bc8a2100820e8c7db8a1c813f18840aa8a3b13fa05fc0f286430cda027c1ad935b13ea07b40fd82df145e0ac42dc86330a82026450e8477286d02e63aa837b01720e24013835b26b627d40f681fb145e16e43cd40b986f6174439b8755071a0e2c5178a1d0b7218c42a0869503da0b049bf408193ba17444fe8a3b14663f8c9bc8861145e15bc04081eb071a009a058c7930e521e5404a8a130af20fdc8208a1d20c6470402e86210162096c2008fa3063227d41ad82e705422d1c51080a3084601dc2f640b18c421cdc4e994870b7e1a540aa4095802e28ec4fe825f0c4101ee7d2815480db0db496a83de80c3293c40b812e80b3025420e405185ce0b943898696803b0b9400e40498cea1782023c7ad10e1011623383d2808729a413d403f86ba085201ec22f10bd006e00182ee802f006c00b89cc8037006c1968b57002f00fc05880170cee00f400d874d0f2240843448975224201444df403f802e19dc3218345007a452400d4017818e00fc00b8bdf007e010c5c58b670c860114a048bba808b00fc00d834b24561fb401e87910e7640843448167174a448418b831517b616a43088048808700fc00d8327132d005e0638003139a005c0018058802f006c2e385c1008e010c0228c911f7a00f400d8167002e19da02cc03d0036411c4c340478036011c5464045807e2f7c5db80511811010e01f807b165d00f6058804308ca02e40ca8061007a01142838123091d0116036835d00da0ccc02c864b1f2a010c065850f00c2186488b864b017200f433b801b024e011433e90510f2617fc31786ef1556459c59b406d80c2016433b80b900da034c09180ca80db016430c8061221248ac31c8043062609942d092250406445c05c803d0cee0d94003946d266e15dc09182ab012a1f7a02cc04300c2060405c863908ca0654339803d0cee13942078311061e00240368365000e417489a8535280a127402c857706a60e3c1b8812306de161c15587df0bd60252036c0610086103c1878677017201b409180d3824e0d14765406d80c2010c207830f0cee00f405c819520ae15dc0f480d3134604a403640d3832a295c83586a4817302e4063c9f3003602f6196857881730184021800300363efc485832b06b1018601e801b00c203a41968b0880c300f400d832701d1010e021801a807b006c021803d00c202c601f801b132e0cb459740618ce6324418680b1003602e40308064817318e4326846b09be0164058801b0c46228462980618276048c03040b189be203c8a990d10c9a18e40fc805880f72c5c0288b4c808f01448a8403f8036049403d9119007e011c01e807b0162253c61d801a8163000c01f403d8a3229fc01e4047808e00fa03dc60b007f006c01f857900c30cb44f9403f8cee324401f806117f619d400d89cd22da0cbc0b68743152e1b342f08ae50682068405a8bd080c3006c3219115008701ec5a0403f9922006c092862d007e010c32183a10e5e45040304043824a0ecc5f6403f803618b4021803f008a082409340458036171c14e832d162d010e00d862d08aa44cc321834522ca1724485403f8cea1784021803f068a1592021c5ed098500fe33a85e101061934235847504b61f342e884c304d60fdc15680b122120c64269905f06b605fc9bf8a691fe6029405c81f702ca02f438683b514de195c9d38043008a08b414580d5037e050c0a9803f1d6a09cc5e682ce817b19640e140b98e26151c0e140b189860ab433a85e1010611d412d87cd07ee0b9c172904d01460294013871300ee0e1c752842300862d945d88c39073e3cd41768b228107130c2e682e705ca17b4156849103024cca03dc32d135901864d1801b065a2cda02bc35b07750146866856f00a2432c26c805700360cb44d689871f2a093c4d14057966e2d045a8824f16450146028867508c63e5c8668247072e18ec32692b5219613642c984b90a76023420b923702b60b94880806b0ea201247e991c50bda148413f834f06cd01461cb863b0c9a137c95a84d921f2020c290803d8036000c1ac83210141006e60989cb0006272c00d8bf9146e05b45b983450fc2))) (q (q (ReplayFast.packedGroup 6 0x1544d783f301b613d202ac00501d500ee254805708aa017c02a804122ea0d1c3ca87910dca1a248ea803b1219017e22a80a70952017c19588fd10a2240a02fc55f052624344c4807b135e0944223869f0c020ada02bc5dd0526029c0058057139e254424c89890cda19ec22387950f221e5c390873720861a2c7d9805f135e44f41f990a50082162c21b8999069605e44e083a308c61d5a02fc25b014e3efc00280830046040c18c861101d5015e005825b052600d405384a90c5e017c0328069131625e402b83f10b4e26c4268808300ba008c15691c106324ccc82682e700ee02949814069895218bc1c1405d9f7e008c02e40658b7600d44a98941127e411c4a38fbf01320af408c894280bf12a4317800b0526029c2f691d50f023e1402b867b066d015e01a898b12f20fc426189b0808b3efc011403d895218bc03f81f080772e1c4c4403780ea3f2c5594033868e0d1455d40318692030a010c0210015009e3088478804300c401990630042009c01b4021806200840198041028244ec3a783190a36026c12d818a804f00c402080df06b6009c2c981df006200840139153006618441738479079200f4289804d071602cc443803a80630084005835d05fd009e33a800a8043002c013880f0041009e019804120c6009c1ad8045054e41ac066803103163ba2022d06306ba009e02080df0292009c9f640218066008401bc5111dd100ce247800a804f0374020806b027e148c0a440238046009c33a803306ba00da019c02300660d2486f40338046009c045910906ce00740029038804f0b449b04023808a009c187835d06b619d402b850109f6016c28d864d0b9a164c93f80230852113c8d490710066195c267402380ae011427d8017004e0d7433a830f0a02016c28d85cd0c9a14bc0c0835706b6096c1c080231fe64dfc14387850ba201bc035835520e21a0c34e8eb31dd617bc7358f6b1d72241c459405b8ca6196c1e740238cea009c187804500ae140429784fb0a0605fc00b835706ba0d6c11f851b0c9a134c011805f00b60dda02fc64d099e3e1ca4f829f0d523b7202dc25b0cea04e4262806b03864b8c2f6828480af0114013830f002e0d741ad86750062012e75a8ee909fa4d7c76f852f04490116013830f002e0d741ad86750a42015c018818502123ba4297935f11bd009e884922b0c22186431282e7004e0d941b1808728da096c82e913501260f540719405098e4b8c9028669262e1b1c06a4027804e010490b80270082010e1fc86a4804f44241738625047e19d48a99057046e43ac2d88043098a48ac0208093008a061401384fb06f24c5c76482dd003501160c0852080870b9c2d8813920ae48ac77080450302010a022c2e7004e01441b985ed2032491a021d0eb22a6309410984a9057a385c1768f36805719d411b40238952008c8d182dc804b00d4198859a804712a4012877a803706544068af706822aba008c011065a0ca45224011947a0cbc556400b80160d74008400789f6323c03280068023008c022800b002244d400d818709f60d9461e8645049a00ac0968069035500ae98a80dd0085008e00583650022006c322824d004600ac01bc693262a1822011c00b0022006c9dc8c3d030e19145b88101092a097422c802300f100ae0228037049a09ac0058365003651b4022836300220104025802b058a3cdc70b8dcd1cc63cac11a80d1016a3d3c0f0935f002e11147a6402b80960934135804500160d8c1b2801b28da0044020805b1cae39746cc8ddb02f6052c11a829b01a200ac02f90e51cde4d7c00b84451cd9016e020819d028a363c6e18dc703260bb407982f51baa017c7ed88d701c6216437981611b9e1ac408a8dd28017004400d800b030e016c040c00506cd016e00880450036002c02d9439049a010416893610101016e022800b0112004400d818709f6010402d80751d920b44086405b8016006c008818709f6010407d948300b50226008801b030e13ec005804500820d9c7eb810f092a41ac0474081806e17a4541407994d201e4143400b8022006c61e81870c8a01141ad808109f6140c04483771d6648dc7e5921b088249fc00b800b1dba17bc775808d0499002e0358fd302b2032c005408981020d6c00b801b00221e7c0838645092a061c28084fb0112039c291865727f6136a044c52f10390206008801b008a020414183571dd202249af809503923b7a040c35b008a020410940958baa2d22046ca69050e218c93640818022006c61e8fcb00e209349fe81d080f3218c100401b802e0114008801b00f202342908e848037011401b835d002201043438045012a006c82080810b7a19cc837874b0e2e1c847d59143012e058c541401b812a19cc008905d0d0e01140208021287217641ae86c70392068c00d80e320d6110c24440958d0e011404a943907de00da04ac41f065a0c7c5c8408d808205ac0b6816f065a2c0203cc673008a50e42ec80790d0e006c0e481a2803701141998163003501e604694390bb2011400880410d0e01e40e4819b03450236343801120d601140e48db3251636d2040c0d7064e0c7c58c407980f201140088523039211ac73f928b04b2142a03cc04500220334022801101360102022c01700f2273c00880410142029c4c4844702d20cfa008c003014203a41ac824d0642) (ReplayFast.packedGroup 6 0xb22002c00d004e002433a80010222146c002800f0a5e094c93f400f890a232a002c00d004e000433a81110a36004c8a9800905660104003835b23820c64010825b0856147c2978117000a12e4056820314f601c40078899002208c4062842f26e20f5c45c867f019e00b484681b6801b009c00480010c32193432586530ca2445c91982b3001a01c4035822100060104003801b06b60c64018801904b6446c45c867f075a033c44c8011036e0f5c17b80472129006e01380090c9a186488b80030082192c0068071044201ac329851b000248cc15986510cea007401190ed0e4e4cd445c8eed019e3b946b68eb507ae00a413a8037041e0cb4643847c801b00047e580270c9a194c28d80010c32445c328864b013a0c548e0831900420d6c2d0825b001a147a00cc04115be41ac9d0400d804e000400f80ad27d64e84101801117820032008c3d91d0d00363f98a87152217bc3c1400980020d5c07e4001804e000c00080090a2e006452b938d0046002a004c019001200340018041001600ac01a801b0046004421884550bba068a004c0030016295c83580410032008c01a8011072a02d46da400180320034339863908ca00042878a570936127c042838b0006002402d4001803200042278ac7271a0034022800a80030034232800114ae457c006805d001500060068465003219cc000852f00660204187800a806713eca4b821280030064019835b05b600040054033801a006421e84fb11bd006650a800d0032145c01580628033221c50a800d0c72119482080f514b200cc19688e2801b000c00680190a22232200cc03900320104003830f06b619d431c85930a3e3ba410982cb00fa237c224804c8073061c00cc021142a221c0f7851e801b01040068187003100de1488eec8067013c590402b806e00ac27d8033002a002c00191830082001c1ad80170cc2082c4564037802e001600280150862111c1ca4005807a00ac01984fb07ee001401b800b20c617b420040378a4613ec00a83f711c23f5401b91c104b6413404f831908460b9c03b403780820d440a680810d36454c07f402b807a010401b802b007a00cc01c802100820d4482b845b242d00e601e8033087a0084287927f09fa010400a8673000e005c1ad830f0a5e012c01f402b807a008427e80330a1e00e4005802100820054339843d24fe00ac835803a8057008402080430cb600ac2d18bb1242d010e339802102fe008c020801507ee10f49d8803b266a01ac911403b802e001c01f830f0a5d00e601e8041006f002c01ac349000d00ce00a802780060104005800d86ba001e013922b001a06540119337002e00cc1b1913506ca006ca3681fd04ee0bac20e8a5b14ba018400387de8067009c00a8363032a44d41b2800d00364e440118017266e51b40fe827705d6296c52e837f14a5009e013800d032a005400d867506ce02041c28fd7030a02144114027804e003400d8049032a00549b18823006a454c0214027801a065486a400d832a006c33a8021001a00e428f8ec9002a0654010864d0a7602ec0cc824b188d003600b80151f46006c33a800d06ca418c18a869b0e4e18641f4400d862e005400d81951f4619d42d48261004e00341f090c50c52209a013c26704c200547d18195003619d497e9135291206445ad83150c22186429a80f90021003600d8eaf1d8a17bc0068ecc803f124c090401da61613ec1204001800200f40204001800200cc00e8059065e005200ec1950045006e000803d008200cc00a832d00350006199803b06ca0b4488b90630c2218643128001003e009c00a921d09f64d8c01b8053003a01d40ae84970e620e3c0dd851a804f007c01e8520803f000401d906306660d9401e804121aa485a000c03b05a60b4488b910105ce189430c8611066648ac831836106ca00f402082610cea0154013907100e619a40008697261e007c028870d0b0e0c242a8401f810a022c01a4001807a098402a922b222e1314000801d243a1482000d063007a41c403991170c4a015c000801f0b3e150c1bc401f803e0b4405591170c220d94912851700a60052000d06305a200f413090930ba617ac000852080af007c831803d20e201cc8a982d305a2445c880861106ca098433a922101b2424c2f5806708220f1452b801480ab415c8c2403b80aa0ccc9159063007a098402b8041010a022c01d803480af00f488b82e72456418c1308185010244d499e835e80ab0ccc915803d04c21484040921d226a4bfc1af4049804600f60018014807744d41af4035832a005490b9153042500ce0198ae706822dda00cc5210041005600b800b006a005422a85d9007a2694a0387950e6e00ec1a4906312a2059c00c8049008205f44d780af131101260ca8345228a1e3200cd06302ce25444d280190f32010200cc01920c500ee053890d0abe03043bd4015801600d400a834b004600962918020802b002c12d80351f4644240b380230c22189400a93e3012200941b38b470cca3f5c026851a806b002c33a864d00761dec130834920c648ac01a823f00920b44304933d011607040dc80bf25c60d9c0e3824502c900d6005803b0ef6418c0b391170c2200d4254845500aa0cac131841d0c8621e202ac5d90cda157c053890d13122544223864320aa1a7c3ca87910f2e09b439b90430d16)) (q (ReplayFast.packedGroup 2 0xea488d855b0cb22acc0368fd303ba004a003c0050082001c1ad80350002454c00680090cea009c3088625061e0b9429886690c46089c00c8a8921ea0acc0358fd30192003c2498424800b01040038005061e0092007c67f075a1a7445c8acf1b5e08ac990802f079a1bdc7fc869106060bdc371832908fa) (ReplayFast.packedGroup 1 0x2a005c00580030cea000400280070b2649fc33a8001001a00140038593094a01ac039811122a6009c00483190152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26817 : (runProg 6 (evenMask 217) (s26817,get4 s26817 0) p26817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h46 h47 h64 h78 h90 h91 h96 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s26817 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4130 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z914 u90 90),Z4969,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1937,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R Z7092 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4406 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,Z5159,Z1115,Z1115⟩,⟨Z2164,(R Z6234 u16 16),Z2164,Z2164⟩,⟨(R Z3237 u47 47),(R Z7302 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4759 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5332 u90 90),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2334,Z6610,Z2334,Z2334⟩,⟨Z3620,(R Z7535 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z645,(R (R (R Z4852 u78 78) u103 103) u112 112),Z645,Z645⟩,⟨Z1735,(R Z5533 u103 103),Z1735,Z1735⟩,⟨(R u124 Z2701 124),(R Z6835 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4194 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R Z5027 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨(R u121 Z2942 121),(R Z7159 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z254,(R Z4534 u103 103),Z254,Z254⟩,⟨Z1153,(R (R Z5197 u90 90) u103 103),Z1153,Z1153⟩,⟨Z2188,(R Z6326 u16 16),Z2188,Z2188⟩,⟨Z3378,(R Z7399 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4783 u78 78) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u30 Z1507 30),(R (R (R Z5366 u90 90) u103 103) u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6663 u47 47),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3684,(R (R Z7627 u46 46) u47 47),Z3684,Z3684⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4871 u78 78),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1764,(R (R Z5586 u126 126) u127 127),Z1764,Z1764⟩,⟨(R u117 Z2741 117),Z6926,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4274 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5059,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,Z6066,Z2033,Z2033⟩,⟨(R u57 Z3011 57),(R Z7197 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z321,(R (R Z4660 u112 112) u120 120),Z321,Z321⟩,⟨Z1182,(R Z5231 u120 120),Z1182,Z1182⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨Z3427,(R Z7453 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1570,(R (R Z5393 u90 90) u120 120),Z1570,Z1570⟩,⟨Z2585,(R Z6728 u47 47),Z2585,Z2585⟩,⟨Z3739,(R (R Z7727 u46 46) u47 47),Z3739,Z3739⟩⟩,⟨⟨Z746,(R (R Z4892 u78 78) u126 126),Z746,Z746⟩,⟨(R Z1817 u103 103),(R (R Z5721 u103 103) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2758 53),(R Z6978 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4020 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4330 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z5091 u91 91) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),(R Z6154 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7261 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4718 u120 120) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R Z5306 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2276 124),(R Z6480 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3503,(R Z7477 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z590 68),(R Z4820 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5430 u91 91) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2649,(R Z6782 u16 16),Z2649,Z2649⟩,⟨Z3800,Z7810,Z3800,Z3800⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4937 u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),(R (R Z5788 u126 126) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z7064 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4150,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z4978 u127 127),Z922,Z922⟩,⟨(R Z1948 u46 46),(R (R Z5859 u120 120) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7114 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4416 u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1124 u94 94),(R (R Z5174 u112 112) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2174,Z6270,Z2174,Z2174⟩,⟨Z3331,Z7323,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z431 65),(R Z4763 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5336 u90 90) u120 120),Z1447,Z1447⟩,⟨Z2345,Z6622,Z2345,Z2345⟩,⟨Z3641,(R Z7574 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4857 u78 78) u103 103) u126 126),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1740,(R (R Z5540 u103 103) u126 126),Z1740,Z1740⟩,⟨(R u53 Z2721 53),Z6888,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4218,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z5035 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,Z5998,Z1971,Z1971⟩,⟨Z2946,(R Z7170 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4548 u103 103) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1161,(R Z5202 u90 90),Z1161,Z1161⟩,⟨(R Z2210 u47 47),(R (R Z6340 u16 16) u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3385,(R Z7412 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z512,(R (R (R Z4788 u78 78) u90 90) u103 103),Z512,Z512⟩,⟨(R u30 Z1517 30),(R Z5374 u90 90),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z6678 u47 47),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3710,(R Z7656 u46 46),Z3710,Z3710⟩⟩,⟨⟨Z733,(R (R Z4876 u78 78) u112 112),Z733,Z733⟩,⟨Z1787,(R Z5671 u127 127),Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z6934 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z3987 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4293 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5073 u90 90) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2039,(R Z6086 u46 46),Z2039,Z2039⟩,⟨(R u57 Z3015 57),(R Z7211 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4678 u120 120),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R Z1203 u32 32),(R Z5251 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,Z6426,Z2236,Z2236⟩,⟨Z3446,(R (R Z7457 u16 16) u46 46),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1581 96),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2602,Z6742,Z2602,Z2602⟩,⟨Z3759,(R Z7779 u47 47),Z3759,Z3759⟩⟩,⟨⟨Z751,(R (R Z4897 u78 78) u127 127),Z751,Z751⟩,⟨(R u4 Z1827 4),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),Z7003,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4344 u91 91) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1070,(R (R Z5101 u91 91) u127 127),Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z6170,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3102 124),(R Z7275 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4736 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5313 u90 90) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2290 u112 112),Z6502,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3547,(R (R (R Z7483 u16 16) u46 46) u47 47),Z3547,Z3547⟩⟩,⟨⟨Z601,(R (R Z4825 u78 78) u127 127),Z601,Z601⟩,⟨Z1659,(R Z5476 u91 91),Z1659,Z1659⟩,⟨Z2661,(R Z6788 u16 16),Z2661,Z2661⟩,⟨Z3823,(R (R Z7827 u46 46) u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R Z4942 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),Z5802,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),(R Z7073 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4166,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z4998 u120 120),Z940,Z940⟩,⟨Z1957,(R (R Z5868 u126 126) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2934 121),(R Z7124 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4498 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1128 u94 94),(R Z5185 u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2178,Z6286,Z2178,Z2178⟩,⟨Z3352,(R Z7349 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z461,(R (R Z4768 u78 78) u90 90),Z461,Z461⟩,⟨Z1490,(R Z5353 u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R Z6644 u47 47),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3651,(R Z7584 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4861 u78 78) u112 112),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1749,(R Z5564 u126 126),Z1749,Z1749⟩,⟨(R u53 Z2728 53),(R Z6902 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4240 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z5046 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,(R Z6014 u46 46),Z1975,Z1975⟩,⟨(R u57 Z2954 57),(R Z7185 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z281,Z4566,Z281,Z281⟩,⟨Z1172,(R Z5208 u91 91),Z1172,Z1172⟩,⟨Z2217,Z6358,Z2217,Z2217⟩,⟨Z3413,(R Z7428 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z518,(R (R (R Z4792 u78 78) u90 90) u112 112),Z518,Z518⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5381 u90 90) u127 127),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3721,(R (R Z7682 u46 46) u47 47),Z3721,Z3721⟩⟩,⟨⟨Z737,(R (R Z4882 u78 78) u127 127),Z737,Z737⟩,⟨Z1793,(R (R Z5691 u112 112) u126 126),Z1793,Z1793⟩,⟨(R u117 Z2750 117),(R Z6939 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4306 u90 90) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R Z5079 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6110 u16 16),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7223 u46 46),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4696 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),(R (R Z5264 u103 103) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2240,Z6442,Z2240,Z2240⟩,⟨Z3489,(R (R Z7464 u16 16) u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5408 u90 90) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2611,Z6750,Z2611,Z2611⟩,⟨Z3776,(R Z7794 u47 47),Z3776,Z3776⟩⟩,⟨⟨Z755,(R Z4905 u90 90),Z755,Z755⟩,⟨(R u4 Z1834 4),(R (R (R Z5749 u103 103) u120 120) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),(R Z7023 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4361 u91 91) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u30 Z1087 30),(R Z5114 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7290 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,(R (R Z4749 u78 78) u126 126),Z387,Z387⟩,⟨(R u30 Z1305 30),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6526,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3581,Z7501,Z3581,Z3581⟩⟩,⟨⟨Z615,(R Z4841 u78 78),Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R Z5502 u91 91) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6797,Z2667,Z2667⟩,⟨Z3830,(R (R Z7837 u46 46) u47 47),Z3830,Z3830⟩⟩,⟨⟨Z882,(R Z4947 u90 90),Z882,Z882⟩,⟨(R u53 Z1883 53),(R (R Z5819 u112 112) u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2880 u64 64),(R (R Z7079 u16 16) u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4175 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R (R Z5010 u103 103) u126 126),Z956,Z956⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨(R u121 Z2938 121),Z7146,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z248,(R Z4514 u103 103),Z248,Z248⟩,⟨Z1135,(R (R Z5192 u126 126) u127 127),Z1135,Z1135⟩,⟨Z2184,(R Z6306 u16 16),Z2184,Z2184⟩,⟨Z3359,(R Z7384 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z470,(R (R Z4777 u78 78) u112 112),Z470,Z470⟩,⟨(R Z1498 u94 94),(R (R Z5361 u90 90) u126 126),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2440,(R Z6658 u46 46),Z2440,Z2440⟩,⟨Z3677,(R Z7602 u47 47),Z3677,Z3677⟩⟩,⟨⟨Z717,(R (R Z4866 u78 78) u126 126),Z717,Z717⟩,⟨Z1760,(R Z5576 u127 127),Z1760,Z1760⟩,⟨(R u117 Z2737 117),(R Z6914 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3886⟩⟩,⟨⟨⟨Z88,(R (R Z4254 u90 90) u91 91),Z88,Z88⟩,⟨(R u4 Z990 4),(R (R Z5053 u120 120) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2001 u47 47),(R Z6042 u16 16),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7193 u16 16),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z303,(R Z4616 u126 126),Z303,Z303⟩,⟨Z1178,(R (R Z5218 u91 91) u120 120),Z1178,Z1178⟩,⟨Z2223,(R Z6386 u46 46),Z2223,Z2223⟩,⟨Z3420,(R Z7438 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4797 u78 78) u90 90) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1566,(R (R Z5388 u90 90) u126 126),Z1566,Z1566⟩,⟨Z2572,Z6718,Z2572,Z2572⟩,⟨Z3733,(R Z7715 u47 47),Z3733,Z3733⟩⟩,⟨⟨Z742,(R (R (R Z4887 u78 78) u112 112) u126 126),Z742,Z742⟩,⟨(R Z1813 u103 103),(R (R Z5707 u126 126) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2754 53),(R Z6944 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4314 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R Z5084 u90 90) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6126,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7242,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4708 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),(R Z5293 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2249,Z6466,Z2249,Z2249⟩,⟨Z3496,(R Z7472 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u68 Z583 68),(R Z4816 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),(R (R (R Z5417 u90 90) u126 126) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2635,(R Z6775 u46 46),Z2635,Z2635⟩,⟨Z3786,Z7803,Z3786,Z3786⟩⟩,⟨⟨(R u96 Z792 96),(R Z4922 u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1848 68),(R (R Z5772 u112 112) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R Z7049 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4382,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,(R Z5136 u126 126),Z1103,Z1103⟩,⟨Z2151,(R Z6220 u46 46),Z2151,Z2151⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7298 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4754 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5328 u90 90),Z1358,Z1358⟩,⟨Z2323,(R Z6588 u46 46),Z2323,Z2323⟩,⟨Z3586,Z7513,Z3586,Z3586⟩⟩,⟨⟨Z639,(R (R Z4848 u78 78) u127 127),Z639,Z639⟩,⟨Z1706,(R Z5521 u103 103),Z1706,Z1706⟩,⟨(R Z2691 u60 60),Z6809,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3854⟩,⟨⟨Z894,(R Z4952 u91 91),Z894,Z894⟩,⟨(R u117 Z1907 117),(R (R Z5833 u120 120) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2915 57),Z7087,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4118 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4142,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z4970,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1945 u46 46),(R (R (R Z5852 u112 112) u126 126) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2921 57),Z7098,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4407 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,(R Z5163 u126 126),Z1118,Z1118⟩,⟨Z2166,Z6246,Z2166,Z2166⟩,⟨Z3317,(R (R Z7303 u16 16) u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R Z4760 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5333 u90 90) u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2336,(R Z6614 u46 46),Z2336,Z2336⟩,⟨Z3633,(R Z7536 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4853 u78 78) u103 103),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1736,(R (R Z5535 u103 103) u112 112),Z1736,Z1736⟩,⟨(R u124 Z2706 124),(R Z6852 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z5028 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R u121 Z2943 121),(R Z7160 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z264,(R (R Z4538 u103 103) u120 120),Z264,Z264⟩,⟨Z1155,(R Z5198 u90 90),Z1155,Z1155⟩,⟨Z2189,(R Z6330 u16 16),Z2189,Z2189⟩,⟨Z3380,(R Z7400 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z493,(R (R (R Z4784 u78 78) u90 90) u91 91),Z493,Z493⟩,⟨(R u30 Z1508 30),(R (R (R Z5369 u90 90) u103 103) u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6664 u47 47),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3686,(R Z7639 u46 46),Z3686,Z3686⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R Z4872 u78 78) u120 120),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1765,(R (R Z5661 u103 103) u126 126),Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R Z6928 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4286 u90 90) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5069 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2035,Z6070,Z2035,Z2035⟩,⟨(R u57 Z3012 57),(R (R Z7198 u16 16) u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z328,(R (R Z4666 u112 112) u126 126),Z328,Z328⟩,⟨Z1186,(R Z5233 u126 126),Z1186,Z1186⟩,⟨Z2232,Z6414,Z2232,Z2232⟩,⟨Z3428,(R Z7454 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z546,(R (R Z4803 u78 78) u91 91),Z546,Z546⟩,⟨Z1571,(R (R Z5395 u90 90) u126 126),Z1571,Z1571⟩,⟨Z2598,(R Z6733 u16 16),Z2598,Z2598⟩,⟨Z3741,(R Z7728 u46 46),Z3741,Z3741⟩⟩,⟨⟨Z747,(R (R Z4893 u78 78) u127 127),Z747,Z747⟩,⟨Z1818,(R (R Z5723 u103 103) u126 126),Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z6979 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4334 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z5095 u91 91) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2112 121),(R Z6156 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7262 u47 47),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4719 u120 120) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R (R Z5308 u120 120) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2278 124),(R Z6482 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3505,(R (R Z7479 u16 16) u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z592 68),(R Z4821 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5444 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2658,(R Z6784 u16 16),Z2658,Z2658⟩,⟨Z3801,(R (R Z7812 u46 46) u47 47),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z845 65),(R Z4938 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R Z5794 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z7068 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4154,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R Z4991 u103 103),Z928,Z928⟩,⟨(R Z1949 u46 46),(R (R Z5862 u126 126) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2931 121),(R Z7115 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4420 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,(R (R Z5176 u112 112) u126 126),Z1125,Z1125⟩,⟨Z2175,Z6274,Z2175,Z2175⟩,⟨Z3337,Z7334,Z3337,Z3337⟩⟩,⟨⟨Z436,(R (R Z4764 u78 78) u120 120),Z436,Z436⟩,⟨(R u30 Z1450 30),(R (R Z5338 u90 90) u126 126),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2346,Z6630,Z2346,Z2346⟩,⟨Z3644,(R Z7575 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1743,(R Z5547 u120 120),Z1743,Z1743⟩,⟨(R u53 Z2724 53),Z6892,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4226 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5038 u112 112) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,Z6002,Z1972,Z1972⟩,⟨(R u57 Z2951 57),(R Z7173 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z277,(R (R Z4550 u103 103) u127 127),Z277,Z277⟩,⟨Z1163,(R (R Z5204 u90 90) u120 120),Z1163,Z1163⟩,⟨(R Z2212 u47 47),(R Z6342 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3386,(R Z7414 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z514,(R (R Z4789 u78 78) u90 90),Z514,Z514⟩,⟨(R u30 Z1518 30),(R (R Z5375 u90 90) u112 112),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6680 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3716,(R Z7657 u47 47),Z3716,Z3716⟩⟩,⟨⟨Z734,(R Z4877 u78 78),Z734,Z734⟩,⟨Z1788,(R Z5678 u126 126),Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R Z6935 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z3988 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4296 u90 90),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R Z5074 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,(R Z6088 u46 46),Z2044,Z2044⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7212 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4679 u120 120),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1205,(R (R Z5261 u103 103) u112 112),Z1205,Z1205⟩,⟨Z2237,Z6430,Z2237,Z2237⟩,⟨Z3465,(R (R Z7458 u16 16) u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4807 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1582 96),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2607,(R Z6744 u46 46),Z2607,Z2607⟩,⟨Z3761,(R Z7783 u46 46),Z3761,Z3761⟩⟩,⟨⟨Z752,(R (R (R Z4899 u78 78) u120 120) u126 126),Z752,Z752⟩,⟨(R u4 Z1828 4),(R (R Z5745 u103 103) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z7005 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4346 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R Z5104 u103 103),Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R Z6174 u16 16),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7279 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4740 u78 78) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1299 30),(R (R (R Z5316 u90 90) u91 91) u103 103),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2295,(R Z6520 u46 46),Z2295,Z2295⟩,⟨Z3550,(R (R Z7484 u16 16) u46 46),Z3550,Z3550⟩⟩,⟨⟨Z602,(R (R Z4838 u78 78) u103 103),Z602,Z602⟩,⟨(R u1 Z1663 1),(R (R Z5479 u91 91) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R (R Z6789 u16 16) u46 46),Z2663,Z2663⟩,⟨Z3826,(R Z7833 u46 46),Z3826,Z3826⟩⟩,⟨⟨Z859,(R Z4944 u90 90),Z859,Z859⟩,⟨Z1871,(R (R Z5812 u120 120) u126 126),Z1871,Z1871⟩,⟨(R u117 Z2845 117),(R Z7076 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5000 u126 126),Z941,Z941⟩,⟨Z1959,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2935 121),(R Z7125 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4499 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,(R Z5186 u127 127),Z1129,Z1129⟩,⟨Z2180,(R Z6294 u16 16),Z2180,Z2180⟩,⟨Z3353,Z7364,Z3353,Z3353⟩⟩,⟨⟨Z462,(R (R Z4769 u78 78) u91 91),Z462,Z462⟩,⟨(R Z1495 u94 94),(R Z5354 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6646,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3671,Z7586,Z3671,Z3671⟩⟩,⟨⟨(R u30 Z669 30),(R Z4862 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1750,(R (R Z5568 u112 112) u120 120),Z1750,Z1750⟩,⟨(R u53 Z2731 53),Z6904,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4246 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z5049 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R Z6018 u47 47),Z1976,Z1976⟩,⟨(R u57 Z2955 57),(R Z7189 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z291,(R Z4582 u126 126),Z291,Z291⟩,⟨Z1174,(R Z5212 u91 91),Z1174,Z1174⟩,⟨Z2220,Z6370,Z2220,Z2220⟩,⟨Z3415,(R (R Z7430 u16 16) u46 46),Z3415,Z3415⟩⟩,⟨⟨Z523,(R (R Z4793 u78 78) u90 90),Z523,Z523⟩,⟨Z1553,(R Z5382 u90 90),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6702 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3727,Z7699,Z3727,Z3727⟩⟩,⟨⟨Z738,(R (R Z4883 u78 78) u112 112),Z738,Z738⟩,⟨Z1794,(R Z5696 u126 126),Z1794,Z1794⟩,⟨(R u117 Z2751 117),(R Z6940 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4310 u90 90) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5080 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6114,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7224 u47 47),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4701 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1213 96),(R (R Z5267 u103 103) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨Z3491,(R Z7466 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),(R (R Z5411 u90 90) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2613,(R Z6760 u46 46),Z2613,Z2613⟩,⟨Z3778,Z7797,Z3778,Z3778⟩⟩,⟨⟨Z756,(R Z4919 u126 126),Z756,Z756⟩,⟨(R u4 Z1836 4),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z7028 u47 47),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4362 u91 91) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,(R Z5127 u103 103),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7294 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4750 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u47 47),Z6570,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3582,Z7503,Z3582,Z3582⟩⟩,⟨⟨Z621,(R (R Z4842 u78 78) u112 112),Z621,Z621⟩,⟨(R u65 Z1698 65),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z6798,Z2669,Z2669⟩,⟨Z3831,(R Z7838 u46 46),Z3831,Z3831⟩⟩,⟨⟨Z885,(R (R Z4948 u90 90) u120 120),Z885,Z885⟩,⟨(R u53 Z1885 53),(R (R Z5821 u112 112) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2881 u64 64),(R Z7080 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4107 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4182 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u91 91),(R (R Z5011 u103 103) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1964,Z5966,Z1964,Z1964⟩,⟨(R u121 Z2939 121),(R Z7148 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z249,(R Z4520 u103 103),Z249,Z249⟩,⟨Z1137,(R (R Z5193 u90 90) u91 91),Z1137,Z1137⟩,⟨Z2185,(R Z6314 u16 16),Z2185,Z2185⟩,⟨Z3372,(R Z7385 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4779 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1499,(R (R Z5362 u90 90) u127 127),Z1499,Z1499⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z6660 u46 46),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3680,(R Z7615 u47 47),Z3680,Z3680⟩⟩,⟨⟨Z719,(R (R Z4867 u78 78) u127 127),Z719,Z719⟩,⟨Z1761,(R Z5579 u126 126),Z1761,Z1761⟩,⟨(R u117 Z2738 117),(R Z6917 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z3959 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4256 u90 90) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5056 u126 126) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),Z6050,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2980 121),(R Z7194 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z304,(R Z4642 u126 126),Z304,Z304⟩,⟨Z1179,(R (R Z5220 u91 91) u126 126),Z1179,Z1179⟩,⟨Z2224,(R Z6390 u47 47),Z2224,Z2224⟩,⟨Z3422,(R Z7439 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z541,(R (R (R Z4798 u78 78) u90 90) u127 127),Z541,Z541⟩,⟨Z1567,(R (R Z5389 u90 90) u127 127),Z1567,Z1567⟩,⟨Z2576,Z6722,Z2576,Z2576⟩,⟨Z3735,(R Z7719 u46 46),Z3735,Z3735⟩⟩,⟨⟨Z743,(R (R (R Z4888 u78 78) u112 112) u127 127),Z743,Z743⟩,⟨(R Z1814 u103 103),(R (R Z5713 u103 103) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2755 53),(R Z6967 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4012 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4322 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z5086 u90 90) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7244 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4714 u120 120) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1231 u120 120),(R (R Z5294 u112 112) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2266 u60 60),Z6470,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3498,(R Z7474 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z586 68),(R Z4817 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5422 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2639,(R Z6779 u16 16),Z2639,Z2639⟩,⟨Z3787,(R Z7804 u46 46),Z3787,Z3787⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4923,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1851 68),(R Z5775 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),(R Z7050 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4384,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R (R Z5141 u103 103) u112 112),Z1105,Z1105⟩,⟨(R Z2159 u46 46),(R Z6222 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7299 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4756 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,(R (R Z5329 u90 90) u103 103),Z1367,Z1367⟩,⟨Z2325,(R Z6592 u47 47),Z2325,Z2325⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩,⟨⟨Z640,(R (R Z4849 u78 78) u103 103),Z640,Z640⟩,⟨Z1712,(R Z5525 u112 112),Z1712,Z1712⟩,⟨(R u124 Z2694 124),Z6820,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3861⟩,⟨⟨Z897,(R (R Z4955 u91 91) u103 103),Z897,Z897⟩,⟨(R u117 Z1914 117),(R (R Z5834 u120 120) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2916 57),Z7089,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4143,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z916 u90 90),(R Z4975 u120 120),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1946 u46 46),(R Z5855 u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2926 57),(R Z7103 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4408 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z5170 u126 126),Z1121,Z1121⟩,⟨Z2169,Z6262,Z2169,Z2169⟩,⟨Z3319,(R (R Z7304 u16 16) u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4761 u78 78) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5334 u90 90),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2342,(R Z6618 u47 47),Z2342,Z2342⟩,⟨Z3637,(R Z7562 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4854 u78 78) u103 103),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1738,(R Z5536 u103 103),Z1738,Z1738⟩,⟨(R u124 Z2707 124),(R Z6853 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4206,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z5030,Z970,Z970⟩,⟨Z1969,Z5986,Z1969,Z1969⟩,⟨(R u121 Z2944 121),(R (R Z7167 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z270,(R (R Z4539 u103 103) u120 120),Z270,Z270⟩,⟨Z1158,(R Z5200 u90 90),Z1158,Z1158⟩,⟨Z2198,(R (R Z6334 u16 16) u46 46),Z2198,Z2198⟩,⟨Z3382,(R Z7402 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z499,(R (R Z4785 u78 78) u90 90),Z499,Z499⟩,⟨(R u30 Z1509 30),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6666,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3691,(R Z7640 u47 47),Z3691,Z3691⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4874 u78 78) u126 126),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1770,(R Z5668 u120 120),Z1770,Z1770⟩,⟨(R u117 Z2743 117),(R Z6929 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4290 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5071 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2036,Z6074,Z2036,Z2036⟩,⟨(R u57 Z3013 57),(R (R Z7199 u16 16) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4668 u112 112) u126 126),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1195,(R Z5234 u127 127),Z1195,Z1195⟩,⟨Z2233,Z6418,Z2233,Z2233⟩,⟨Z3441,(R Z7455 u16 16),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4804 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1572,(R (R Z5396 u90 90) u127 127),Z1572,Z1572⟩,⟨Z2599,Z6734,Z2599,Z2599⟩,⟨Z3756,(R Z7730 u47 47),Z3756,Z3756⟩⟩,⟨⟨Z749,(R (R Z4894 u78 78) u120 120),Z749,Z749⟩,⟨(R u4 Z1822 4),(R (R Z5730 u103 103) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R Z6988 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4338 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R Z5098 u91 91) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2115 121),(R Z6158 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7269 u47 47),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4730 u126 126) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5309 u120 120) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2282 124),(R Z6484 u47 47),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3540,(R (R Z7480 u16 16) u47 47),Z3540,Z3540⟩⟩,⟨⟨Z595,(R (R Z4822 u78 78) u120 120),Z595,Z595⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2659,(R Z6786 u16 16),Z2659,Z2659⟩,⟨Z3803,(R Z7820 u47 47),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z849 65),(R Z4940 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R (R Z5798 u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z7070 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4992,Z935,Z935⟩,⟨(R Z1950 u46 46),(R (R Z5864 u120 120) u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2932 121),Z7119,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4472 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1126 u94 94),(R Z5179 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2176,(R Z6278 u46 46),Z2176,Z2176⟩,⟨Z3341,(R Z7339 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z4766 u78 78) u126 126),Z440,Z440⟩,⟨Z1473,(R (R Z5339 u90 90) u127 127),Z1473,Z1473⟩,⟨Z2347,(R Z6638 u46 46),Z2347,Z2347⟩,⟨Z3645,Z7576,Z3645,Z3645⟩⟩,⟨⟨Z657,(R Z4859 u78 78),Z657,Z657⟩,⟨Z1744,(R Z5549 u126 126),Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z6897 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4230,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5040 u112 112) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨(R u57 Z2952 57),Z7182,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4552 u103 103) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1165,(R (R Z5206 u90 90) u126 126),Z1165,Z1165⟩,⟨(R Z2215 u47 47),Z6350,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3388,(R (R Z7419 u16 16) u46 46),Z3388,Z3388⟩⟩,⟨⟨Z515,(R (R Z4790 u78 78) u90 90),Z515,Z515⟩,⟨(R u30 Z1519 30),(R Z5376 u90 90),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6690 u46 46) u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3718,(R Z7674 u46 46),Z3718,Z3718⟩⟩,⟨⟨Z735,(R (R Z4879 u78 78) u120 120),Z735,Z735⟩,⟨Z1789,(R Z5685 u126 126),Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z6937 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z3989 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4298 u90 90) u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),(R (R Z5077 u90 90) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2053,(R Z6092 u47 47),Z2053,Z2053⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7220,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z334,(R Z4686 u126 126),Z334,Z334⟩,⟨(R Z1207 u32 32),(R Z5262 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2238,(R Z6436 u46 46),Z2238,Z2238⟩,⟨Z3467,(R Z7459 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4808 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1587 96),(R (R Z5404 u90 90) u120 120),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2608,Z6746,Z2608,Z2608⟩,⟨Z3762,(R Z7784 u47 47),Z3762,Z3762⟩⟩,⟨⟨Z753,(R (R (R Z4900 u78 78) u120 120) u127 127),Z753,Z753⟩,⟨(R u4 Z1831 4),(R (R Z5746 u103 103) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2785 117),(R Z7006 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4033 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4354 u91 91) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u30 Z1078 30),(R Z5111 u120 120),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2123 121),Z6182,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7280 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4744 u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1300 30),(R (R Z5317 u90 90) u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2313,(R Z6522 u47 47),Z2313,Z2313⟩,⟨Z3574,(R (R Z7486 u16 16) u47 47),Z3574,Z3574⟩⟩,⟨⟨Z603,(R Z4839 u78 78),Z603,Z603⟩,⟨(R u65 Z1689 65),(R (R Z5497 u91 91) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R (R Z6790 u16 16) u47 47),Z2665,Z2665⟩,⟨Z3827,(R Z7834 u47 47),Z3827,Z3827⟩⟩,⟨⟨Z864,(R (R Z4945 u90 90) u112 112),Z864,Z864⟩,⟨(R u53 Z1874 53),(R (R Z5813 u120 120) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z7077 u16 16),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4171,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,(R (R Z5005 u103 103) u112 112),Z947,Z947⟩,⟨Z1961,Z5954,Z1961,Z1961⟩,⟨(R u121 Z2936 121),(R Z7141 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z225,(R Z4506 u126 126),Z225,Z225⟩,⟨Z1132,(R (R Z5188 u120 120) u126 126),Z1132,Z1132⟩,⟨Z2181,(R Z6298 u16 16),Z2181,Z2181⟩,⟨Z3355,(R Z7366 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z464,(R (R Z4773 u78 78) u103 103),Z464,Z464⟩,⟨(R Z1496 u94 94),(R (R Z5356 u90 90) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2399 u78 78) u126 126),Z6654,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3672,Z7599,Z3672,Z3672⟩⟩,⟨⟨Z705,(R Z4863 u78 78),Z705,Z705⟩,⟨Z1752,(R (R Z5570 u112 112) u126 126),Z1752,Z1752⟩,⟨(R u53 Z2735 53),Z6911,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4250 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z5050 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R Z6020 u47 47),Z1984,Z1984⟩,⟨(R u57 Z2956 57),(R Z7190 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z301,(R Z4606 u120 120),Z301,Z301⟩,⟨Z1176,(R (R Z5215 u91 91) u112 112),Z1176,Z1176⟩,⟨Z2221,Z6374,Z2221,Z2221⟩,⟨Z3417,(R (R Z7431 u16 16) u47 47),Z3417,Z3417⟩⟩,⟨⟨Z526,(R (R Z4794 u78 78) u90 90),Z526,Z526⟩,⟨Z1564,(R (R Z5383 u90 90) u112 112),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6704 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3729,(R Z7701 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z740,(R (R Z4884 u78 78) u112 112),Z740,Z740⟩,⟨Z1799,(R (R Z5703 u120 120) u126 126),Z1799,Z1799⟩,⟨(R u117 Z2752 117),(R (R Z6942 u16 16) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4312 u90 90) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z5081 u90 90) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6118,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7234 u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4704 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),(R Z5290 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2242,Z6458,Z2242,Z2242⟩,⟨Z3493,(R (R Z7470 u16 16) u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z580 68),(R Z4814 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),(R (R (R Z5413 u90 90) u120 120) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2623,(R Z6761 u47 47),Z2623,Z2623⟩,⟨Z3780,(R Z7800 u47 47),Z3780,Z3780⟩⟩,⟨⟨Z757,(R Z4920 u127 127),Z757,Z757⟩,⟨(R u4 Z1837 4),(R Z5766 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R (R Z7031 u46 46) u47 47),Z2806,Z2806⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4368 u91 91) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u30 Z1090 30),(R Z5131 u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2136,Z6210,Z2136,Z2136⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7295 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4752 u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1347,Z1347⟩,⟨(R Z2320 u46 46),Z6574,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3583,(R Z7509 u47 47),Z3583,Z3583⟩⟩,⟨⟨Z637,(R (R Z4845 u78 78) u120 120),Z637,Z637⟩,⟨(R u65 Z1700 65),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,Z6799,Z2670,Z2670⟩,⟨Z3835,(R (R Z7843 u46 46) u47 47),Z3835,Z3835⟩⟩,⟨⟨Z887,(R (R Z4950 u90 90) u126 126),Z887,Z887⟩,⟨(R u117 Z1903 117),(R Z5826 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2883 u64 64),Z7083,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4186 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,(R Z5019 u126 126),Z966,Z966⟩,⟨Z1965,(R Z5970 u16 16),Z1965,Z1965⟩,⟨(R u121 Z2940 121),(R Z7149 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z250,(R (R Z4528 u103 103) u112 112),Z250,Z250⟩,⟨Z1146,(R Z5194 u90 90),Z1146,Z1146⟩,⟨Z2186,(R Z6318 u16 16),Z2186,Z2186⟩,⟨Z3373,(R (R Z7392 u46 46) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4780 u78 78) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u30 Z1505 30),(R (R Z5364 u90 90) u103 103),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6661 u47 47),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3682,(R Z7619 u46 46),Z3682,Z3682⟩⟩,⟨⟨Z722,(R (R Z4869 u78 78) u112 112),Z722,Z722⟩,⟨Z1762,(R (R Z5582 u120 120) u126 126),Z1762,Z1762⟩,⟨(R u117 Z2739 117),Z6919,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4266 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5057 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨Z2999,(R Z7195 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z306,(R Z4644 u126 126),Z306,Z306⟩,⟨Z1180,(R (R Z5221 u91 91) u127 127),Z1180,Z1180⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,⟨Z3424,(R (R Z7440 u16 16) u46 46),Z3424,Z3424⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4799 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1568,(R (R Z5390 u90 90) u112 112),Z1568,Z1568⟩,⟨Z2581,Z6725,Z2581,Z2581⟩,⟨Z3737,(R Z7720 u47 47),Z3737,Z3737⟩⟩,⟨⟨Z744,(R Z4889 u78 78),Z744,Z744⟩,⟨Z1815,(R Z5719 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R Z6968 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4326 u91 91) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z5087 u90 90) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2086 57),Z6142,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7245 u47 47),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4716 u120 120) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z5302 u127 127),Z1235,Z1235⟩,⟨Z2270,Z6474,Z2270,Z2270⟩,⟨Z3500,(R (R Z7475 u16 16) u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z587 68),(R Z4818 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5427 u91 91) u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2645,(R Z6780 u16 16),Z2645,Z2645⟩,⟨Z3789,(R Z7805 u47 47),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z814 1),(R Z4935 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R (R Z5784 u120 120) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),(R Z7053 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4388,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1108,(R (R Z5144 u103 103) u120 120),Z1108,Z1108⟩,⟨(R Z2161 u46 46),(R Z6224 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7300 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4757 u78 78) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),(R Z5330 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2328,Z6602,Z2328,Z2328⟩,⟨Z3603,(R Z7518 u46 46),Z3603,Z3603⟩⟩,⟨⟨Z641,(R (R Z4850 u78 78) u103 103),Z641,Z641⟩,⟨Z1729,(R Z5528 u120 120),Z1729,Z1729⟩,⟨Z2696,(R Z6825 u46 46),Z2696,Z2696⟩,Z3866⟩,⟨⟨(R Z911 u90 90),(R (R Z4964 u91 91) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u117 Z1917 117),(R (R Z5837 u126 126) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2917 57),Z7090,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4126 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4146 u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z4977 u126 126),Z917,Z917⟩,⟨Z1947,(R (R Z5858 u120 120) u126 126),Z1947,Z1947⟩,⟨(R u57 Z2929 57),Z7107,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4414 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1123 u94 94),(R Z5173 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z6266,Z2173,Z2173⟩,⟨Z3327,(R Z7305 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),(R Z4762 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5335 u90 90),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2344,(R Z6620 u47 47),Z2344,Z2344⟩,⟨Z3639,Z7567,Z3639,Z3639⟩⟩,⟨⟨(R Z648 u78 78),(R (R (R Z4855 u78 78) u103 103) u120 120),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1739,(R (R Z5538 u103 103) u120 120),Z1739,Z1739⟩,⟨(R Z2715 u120 120),(R (R Z6878 u46 46) u47 47),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4214,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z5034 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,Z5994,Z1970,Z1970⟩,⟨(R u121 Z2945 121),(R Z7168 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4546 u103 103) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1160,(R (R Z5201 u90 90) u112 112),Z1160,Z1160⟩,⟨Z2204,(R (R Z6338 u16 16) u47 47),Z2204,Z2204⟩,⟨Z3384,(R (R Z7407 u16 16) u46 46),Z3384,Z3384⟩⟩,⟨⟨Z505,(R (R Z4787 u78 78) u90 90),Z505,Z505⟩,⟨(R u30 Z1510 30),(R (R (R Z5372 u90 90) u103 103) u127 127),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6674 u46 46),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3708,Z7641,Z3708,Z3708⟩⟩,⟨⟨Z732,(R (R Z4875 u78 78) u127 127),Z732,Z732⟩,⟨Z1782,(R Z5670 u126 126),Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R Z6933 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z3986 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4292 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5072 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2038,Z6078,Z2038,Z2038⟩,⟨(R u57 Z3014 57),(R Z7200 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4670 u112 112) u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1198,(R Z5247 u103 103),Z1198,Z1198⟩,⟨Z2234,Z6422,Z2234,Z2234⟩,⟨Z3445,(R Z7456 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4805 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1573,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1573,Z1573⟩,⟨Z2601,Z6736,Z2601,Z2601⟩,⟨Z3758,(R Z7778 u46 46),Z3758,Z3758⟩⟩,⟨⟨Z750,(R (R Z4896 u78 78) u126 126),Z750,Z750⟩,⟨(R u4 Z1825 4),(R (R (R Z5734 u103 103) u112 112) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z6989 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4342 u91 91) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R Z5100 u91 91) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2117 121),(R Z6160 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3098 124),(R Z7274 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4735 u78 78) u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R Z5312 u126 126) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2284 124),Z6486,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3546,(R Z7481 u16 16),Z3546,Z3546⟩⟩,⟨⟨Z599,(R (R Z4824 u78 78) u126 126),Z599,Z599⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5469 u91 91) u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2660,(R Z6787 u16 16),Z2660,Z2660⟩,⟨Z3806,Z7821,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4941 u90 90) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R (R Z5800 u112 112) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),(R Z7071 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4162 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z4995 u112 112),Z938,Z938⟩,⟨Z1954,(R (R Z5865 u120 120) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2933 121),Z7122,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4474,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1127 u94 94),(R Z5181 u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2177,(R Z6284 u47 47),Z2177,Z2177⟩,⟨Z3351,(R Z7340 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z459,(R (R Z4767 u78 78) u127 127),Z459,Z459⟩,⟨Z1485,(R (R Z5352 u90 90) u103 103),Z1485,Z1485⟩,⟨Z2379,(R Z6642 u47 47),Z2379,Z2379⟩,⟨Z3647,Z7582,Z3647,Z3647⟩⟩,⟨⟨(R u30 Z658 30),(R Z4860 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1746,(R Z5557 u126 126),Z1746,Z1746⟩,⟨(R u53 Z2726 53),(R Z6898 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4238 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z5045 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨(R u57 Z2953 57),(R Z7184 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4564 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1167,(R (R Z5207 u90 90) u127 127),Z1167,Z1167⟩,⟨Z2216,Z6354,Z2216,Z2216⟩,⟨Z3412,(R Z7425 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z517,(R (R Z4791 u78 78) u90 90),Z517,Z517⟩,⟨(R u30 Z1520 30),(R (R Z5378 u90 90) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6692 u46 46) u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3719,(R Z7675 u47 47),Z3719,Z3719⟩⟩,⟨⟨Z736,(R (R Z4881 u78 78) u126 126),Z736,Z736⟩,⟨Z1790,(R (R Z5689 u112 112) u120 120),Z1790,Z1790⟩,⟨(R u117 Z2749 117),(R Z6938 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4300 u90 90) u120 120),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1018,(R Z5078 u90 90),Z1018,Z1018⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6106,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3039 121),Z7221,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4695 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R Z5263 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2239,(R Z6438 u47 47),Z2239,Z2239⟩,⟨Z3488,(R Z7461 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1593,(R (R Z5407 u90 90) u127 127),Z1593,Z1593⟩,⟨Z2610,(R Z6749 u16 16),Z2610,Z2610⟩,⟨Z3763,(R (R Z7791 u46 46) u47 47),Z3763,Z3763⟩⟩,⟨⟨Z754,(R (R (R Z4903 u78 78) u126 126) u127 127),Z754,Z754⟩,⟨(R u4 Z1833 4),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),(R Z7013 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4355 u91 91) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1079,(R Z5113 u126 126),Z1079,Z1079⟩,⟨(R u121 Z2125 121),Z6186,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7287 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z384,(R (R Z4747 u78 78) u120 120),Z384,Z384⟩,⟨Z1302,(R (R Z5319 u90 90) u91 91),Z1302,Z1302⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6524 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3575,Z7499,Z3575,Z3575⟩⟩,⟨⟨Z609,(R Z4840 u78 78),Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R Z5498 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z6791 u16 16),Z2666,Z2666⟩,⟨Z3829,Z7835,Z3829,Z3829⟩⟩,⟨⟨Z877,(R Z4946 u90 90),Z877,Z877⟩,⟨(R u53 Z1879 53),(R (R Z5816 u126 126) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2878,(R (R Z7078 u16 16) u46 46),Z2878,Z2878⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4174 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,(R (R Z5008 u103 103) u120 120),Z950,Z950⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨(R u121 Z2937 121),(R Z7142 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,(R Z4510 u127 127),Z228,Z228⟩,⟨Z1134,(R (R Z5189 u120 120) u127 127),Z1134,Z1134⟩,⟨Z2183,(R Z6302 u16 16),Z2183,Z2183⟩,⟨Z3357,(R Z7367 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z466,(R Z4775 u78 78),Z466,Z466⟩,⟨(R Z1497 u94 94),(R (R Z5359 u90 90) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R Z6657 u46 46),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3675,(R Z7601 u46 46),Z3675,Z3675⟩⟩,⟨⟨Z716,(R (R Z4864 u78 78) u120 120),Z716,Z716⟩,⟨Z1755,(R Z5575 u126 126),Z1755,Z1755⟩,⟨(R u53 Z2736 53),(R Z6913 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4252 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5052 u120 120) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1998 u47 47),Z6022,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7191 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z302,(R Z4614 u126 126),Z302,Z302⟩,⟨Z1177,(R Z5216 u91 91),Z1177,Z1177⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,⟨Z3418,(R Z7435 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z532,(R (R (R Z4795 u78 78) u90 90) u120 120),Z532,Z532⟩,⟨Z1565,(R (R Z5386 u90 90) u120 120),Z1565,Z1565⟩,⟨Z2560,(R Z6716 u16 16),Z2560,Z2560⟩,⟨Z3732,(R Z7702 u47 47),Z3732,Z3732⟩⟩,⟨⟨Z741,(R (R (R Z4885 u78 78) u112 112) u120 120),Z741,Z741⟩,⟨Z1805,(R (R Z5704 u120 120) u127 127),Z1805,Z1805⟩,⟨Z2753,(R (R Z6943 u16 16) u47 47),Z2753,Z2753⟩,(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4313 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R Z5082 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6122,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3086 124),(R Z7235 u47 47),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4706 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1219 96),(R Z5292 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,⟨Z3495,(R (R Z7471 u16 16) u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4815 u78 78) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5414 u90 90) u120 120) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2634,(R Z6764 u16 16),Z2634,Z2634⟩,⟨Z3782,Z7801,Z3782,Z3782⟩⟩,⟨⟨(R u96 Z790 96),(R Z4921 u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1838 4),(R (R Z5770 u112 112) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),(R Z7038 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4380 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u30 Z1093 30),(R Z5134 u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2138,(R Z6218 u46 46),Z2138,Z2138⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7296 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4753 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1349,Z1349⟩,⟨Z2322,Z6578,Z2322,Z2322⟩,⟨Z3585,Z7510,Z3585,Z3585⟩⟩,⟨⟨Z638,(R (R Z4847 u78 78) u126 126),Z638,Z638⟩,⟨(R u65 Z1703 65),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u60 60),(R Z6803 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3837,(R (R Z7849 u46 46) u47 47),Z3837,Z3837⟩⟩,⟨⟨Z891,(R (R Z4951 u90 90) u127 127),Z891,Z891⟩,⟨(R u117 Z1905 117),(R Z5830 u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2914 57),Z7086,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4187 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),Z5021,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R u121 Z2941 121),(R Z7155 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z251,(R Z4532 u103 103),Z251,Z251⟩,⟨Z1151,(R Z5196 u90 90),Z1151,Z1151⟩,⟨Z2187,(R Z6322 u16 16),Z2187,Z2187⟩,⟨Z3375,(R Z7393 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4782 u78 78) u126 126),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u30 Z1506 30),(R (R Z5365 u90 90) u103 103),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6662 u47 47),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3683,(R Z7620 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4870 u78 78),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1763,(R (R Z5583 u120 120) u127 127),Z1763,Z1763⟩,⟨(R u117 Z2740 117),Z6923,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4272 u90 90) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5058 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2032,Z6058,Z2032,Z2032⟩,⟨(R u57 Z3010 57),(R Z7196 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z315,(R Z4656 u112 112),Z315,Z315⟩,⟨Z1181,Z5226,Z1181,Z1181⟩,⟨Z2226,Z6402,Z2226,Z2226⟩,⟨Z3425,(R (R Z7441 u16 16) u47 47),Z3425,Z3425⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4801 u78 78) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1569,(R Z5391 u90 90),Z1569,Z1569⟩,⟨Z2582,(R Z6727 u46 46),Z2582,Z2582⟩,⟨Z3738,(R Z7723 u46 46),Z3738,Z3738⟩⟩,⟨⟨Z745,(R (R Z4890 u78 78) u120 120),Z745,Z745⟩,⟨(R Z1816 u103 103),(R Z5720 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2757 53),Z6976,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4328 u91 91) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R Z5088 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2089 57),Z6146,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3092 124),Z7259,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4717 u120 120) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R Z5303 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2271 124),(R Z6478 u46 46),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3501,(R (R Z7476 u16 16) u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4819 u78 78) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),(R (R Z5429 u91 91) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2646,(R Z6781 u16 16),Z2646,Z2646⟩,⟨Z3795,Z7806,Z3795,Z3795⟩⟩,⟨⟨(R u65 Z840 65),(R Z4936 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R (R Z5785 u120 120) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z7054,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4396 u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1114,(R (R Z5146 u103 103) u126 126),Z1114,Z1114⟩,⟨Z2163,Z6226,Z2163,Z2163⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7301 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4758 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1417 u32 32) u60 60),(R Z5331 u90 90),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2330,Z6606,Z2330,Z2330⟩,⟨Z3613,Z7520,Z3613,Z3613⟩⟩,⟨⟨Z644,(R (R Z4851 u78 78) u103 103),Z644,Z644⟩,⟨Z1734,(R Z5530 u126 126),Z1734,Z1734⟩,⟨(R u124 Z2700 124),(R Z6826 u47 47),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3868⟩,⟨⟨Z913,(R (R Z4965 u91 91) u127 127),Z913,Z913⟩,⟨Z1924,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1924,Z1924⟩,⟨(R u57 Z2918 57),(R Z7091 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4129 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26817 ok26817)

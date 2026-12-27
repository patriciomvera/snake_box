import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10604290126) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 1026920781202620470) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 981884781841825846) (lf 51132727140365) (lf 51132727140365)) (node (lf 679987) (lf 1044916484390543380) (lf 679987) (lf 679987))) (node (node (lf 1812062219) (lf 95666572345390) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 5234917420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587159) (lf 112157702864972) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326211) (lf 124807723647008) (lf 3326211) (lf 3326211))) (node (node (lf 1243022086067363844) (lf 112159112429644) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 66524279119897) (lf 95665028235310) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967070879) (lf 117656200872022) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 1044959919931719728) (lf 3244337) (lf 3244337))) (node (node (lf 12617678988) (lf 125353386295396) (lf 12617678988) (lf 12617678988)) (node (lf 1613893) (lf 102263037575220) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 855760901658624012) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375461) (lf 8191093036038052151308) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 10604232711) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 1026932875830526028) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 100064014827574) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007157) (lf 855766399216762902) (lf 2007157) (lf 2007157))) (node (node (lf 13758505101) (lf 8321925125) (lf 13758505101) (lf 13758505101)) (node (lf 12282388643) (lf 100063611633708) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 1026932873280389196) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260685) (lf 828752498033885220) (lf 3260685) (lf 3260685))) (node (node (lf 7895918115861830975622) (lf 125353251864654) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 102816351084699) (lf 8486340039101441851438) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859779) (lf 1035953266674679908) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 1022421581634715708) (lf 3473723) (lf 3473723))) (node (node (lf 158331889188880) (lf 8456634373) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630687948871) (lf 117656066375732) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 693632414584619022) (lf 2056429) (lf 2056429)) (node (lf 3457387) (lf 8191246162823429537812) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 126450682658821) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 117658348355670) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 102262903521338) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 792718203456716826) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731791) (lf 100063880069125) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930791) (lf 112157702848556) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 1035947767908483150) (lf 14564384921) (lf 14564384921)) (node (lf 3211543) (lf 1022413883576811558) (lf 3211543) (lf 3211543))) (node (node (lf 12416393367) (lf 1026938371710943318) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 963865985822670894) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 8456732792) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 936853182742134846) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 100066161770540) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 8322416692) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 1022425976594284558) (lf 8389501029) (lf 8389501029)) (node (lf 3408249) (lf 999900278654697504) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384583) (lf 819750798753185838) (lf 1384583) (lf 1384583)) (node (lf 91277957880799342247591950) (lf 126454441427046) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569875) (lf 1026922977675739194) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 999883786316136474) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 102263507779642) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 119855223881772) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 8456732750) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260709) (lf 828759095103651888) (lf 3260709) (lf 3260709))) (node (node (lf 14698111123) (lf 119855828041818) (lf 14698111123) (lf 14698111123)) (node (lf 12819341489) (lf 837769590141796404) (lf 12819341489) (lf 12819341489)) (node (lf 66527500755045) (lf 675616916563476492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473751) (lf 124807858061382) (lf 3473751) (lf 3473751))) (node (node (lf 100617059377319) (lf 95668115832878) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143177) (lf 918834387863830582) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 792714904921833492) (lf 8523735087) (lf 8523735087)) (node (lf 3441023) (lf 8560118009296671146032) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 119857371365381) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 100066162360374) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947084) (lf 8486529194683838267446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 82470016122902) (lf 2007267) (lf 2007267))) (node (node (lf 10403045515) (lf 9060335668) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688721) (lf 126450682724396) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232641372183) (lf 8486466156383682871372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 118753900298272) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 112158508154885) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 819750794927980590) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967054545) (lf 1026940569861783642) (lf 14967054545) (lf 14967054545)) (node (lf 3424565) (lf 882806688678707256) (lf 3424565) (lf 3424565))) (node (node (lf 105014032031887) (lf 126452159528965) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940561512800755716) (lf 1035940071326974004) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 893027) (lf 891789698677653516) (lf 893027) (lf 893027)) (node (lf 3359079) (lf 8191029986742780477454) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 9060122668) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 112160790265932) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 8043699252721969889338) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 1022425977131155478) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593089371192508422) (lf 9060728884) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 837769598262853778) (lf 102259816349740) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076770979996205891734) (lf 1035940072937799756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 855774095798157348) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 8926396494) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 837765196658720814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 125352782200932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211583) (lf 1022425979681292348) (lf 3211583) (lf 3211583))) (node (node (lf 158331889188880) (lf 8322482181) (lf 158331889188880) (lf 158331889188880)) (node (lf 98531217821735768159698950) (lf 119855089664052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056431) (lf 738668410858405902) (lf 2056431) (lf 2056431)) (node (lf 3441009) (lf 6936804516513626652694) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 9060614188) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 1035947771666677850) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 8486466146488078221370) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 846761398985261082) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 100064014286853) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 125351037091884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 125351842578510) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195163) (lf 1022420480646676518) (lf 3195163) (lf 3195163))) (node (node (lf 14564139161) (lf 117656670634070) (lf 14564139161) (lf 14564139161)) (node (lf 12819325111) (lf 981880384332185646) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777095) (lf 16845135904) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 1044959920871243838) (lf 3342663) (lf 3342663))) (node (node (lf 92370051022980) (lf 117658348077100) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973352521) (lf 8456732724) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 1044913185855660046) (lf 8389500973) (lf 8389500973)) (node (lf 3187075) (lf 7010591500505180471332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384581) (lf 981880385338818606) (lf 1384581) (lf 1384581)) (node (lf 105015240155303) (lf 10604216440) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443449541) (lf 1035930176930496570) (lf 16443449541) (lf 16443449541)) (node (lf 114852565098911132447113276) (lf 124805575901216) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659219) (lf 102263507877946) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 125352782102572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 981902374833176662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 855780692867924016) (lf 3227943) (lf 3227943))) (node (node (lf 102815008776339) (lf 119855828140122) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 100063611633716) (lf 1564849) (lf 1564849)) (node (lf 66528037642341) (lf 76972457984012) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277145) (lf 999913473130086480) (lf 3277145) (lf 3277145))) (node (node (lf 127005338427555) (lf 10603839540) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 1026920777310126134) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 846758100450377748) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 9060122629) (lf 8191246182614638837816) (lf 9060122629) (lf 9060122629))))) (node (node (node (node (lf 1138821) (lf 10604290160) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 981886983952089146) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 1026920779055136822) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 747680008159674390) (lf 2023635) (lf 2023635))) (node (node (lf 7453250302387237781643) (lf 119855827861556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 8456142892) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038389123694614) (lf 963882478899740748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 122052435230752) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238889312262) (lf 112158642372613) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 819750797746552878) (lf 34638710399003) (lf 34638710399003)) (node (lf 14899937488) (lf 1035947769519194202) (lf 14899937488) (lf 14899937488)) (node (lf 3522871) (lf 936849884207251512) (lf 3522871) (lf 3522871))) (node (node (lf 122608365592727) (lf 126452293746693) (lf 122608365592727) (lf 122608365592727)) (node (lf 13758963909) (lf 112158642372660) (lf 13758963909) (lf 13758963909)) (node (lf 1007727) (lf 1022435872064864268) (lf 1007727) (lf 1007727)) (node (lf 3539303) (lf 1044913185855111182) (lf 3539303) (lf 3539303)))) (node (node (node (lf 565253) (lf 117656670355500) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 126454441230414) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434573) (lf 918836586887086138) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 1044917583902171158) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911371) (lf 963870384741597238) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538930286613) (lf 1035930175722176556) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882121) (lf 112158642765900) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 891802892817186852) (lf 3326223) (lf 3326223))) (node (node (lf 5972893719) (lf 9060679758) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 918829989817319470) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 126452159610982) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 103360737542204) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 8926511224) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 125352379449396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 792711606386950158) (lf 1859755) (lf 1859755)) (node (lf 3359091) (lf 7305757412386998288406) (lf 3359091) (lf 3359091)))) (node (node (node (lf 335889) (lf 8926494764) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 119857371660378) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761491) (lf 963872583295090746) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164312) (lf 882790196004290586) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5436219409) (lf 918836587625283642) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 117655261069356) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 126451891093582) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 1022424878693253158) (lf 3178785) (lf 3178785))) (node (node (lf 1270064574753816586) (lf 117656200593413) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819292319) (lf 1026916381008625710) (lf 12819292319) (lf 12819292319)) (node (lf 131407143297191) (lf 138001326563388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440975) (lf 972885278296047684) (lf 3440975) (lf 3440975))) (node (node (lf 125355601207428) (lf 10604183596) (lf 125355601207428) (lf 125355601207428)) (node (lf 14027399367) (lf 8412553067204515938358) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 693635713119502356) (lf 7584211047) (lf 7584211047)) (node (lf 3416479) (lf 8191237164420267802660) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 95666572230702) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 837765192095219756) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154915823812) (lf 102262903799866) (lf 134154915823812) (lf 134154915823812)) (node (lf 14093884496544365527102) (lf 124806381305888) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013723795) (lf 112159112151116) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8053981228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1026938371241181270) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 891809489886953520) (lf 3375405) (lf 3375405))) (node (node (lf 10403094669) (lf 119855828156506) (lf 10403094669) (lf 10403094669)) (node (lf 1515697) (lf 102259816349748) (lf 1515697) (lf 1515697)) (node (lf 108807456308923179341512744) (lf 747674510601535500) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440987) (lf 1044959922616074328) (lf 3440987) (lf 3440987))) (node (node (lf 8486285992611741450374) (lf 10604118068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 100063880265782) (lf 14698504331) (lf 14698504331)) (node (lf 958563) (lf 1022424877485293588) (lf 958563) (lf 958563)) (node (lf 119855827861509) (lf 8191246184813662093372) (lf 119855827861509) (lf 119855827861509))))) (node (node (node (node (lf 1204359) (lf 10604290172) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 102265185599546) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 100063612108854) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 828744801452490774) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 8926396468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 963870381587218476) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 981896877275037772) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 747687704741068836) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532435) (lf 117656670355534) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665754) (lf 837765193437495342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811075) (lf 119855089909850) (lf 811075) (lf 811075)) (node (lf 3309881) (lf 124806918537272) (lf 3309881) (lf 3309881))) (node (node (lf 999903581552459926) (lf 8322416645) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 8053702708) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 666610816820346894) (lf 811051) (lf 811051)) (node (lf 3309929) (lf 999877188910809102) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1613957) (lf 125351036813317) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 10604232782) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 1026922976333381690) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 738675007928172570) (lf 8121147447) (lf 8121147447))) (node (node (lf 783713206245908614) (lf 1026920779659116598) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 102263037575212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248486510616) (lf 117655797940302) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3277077) (lf 1022435873675477028) (lf 3277077) (lf 3277077))) (node (node (lf 3825475609) (lf 8456355847) (lf 3825475609) (lf 3825475609)) (node (lf 1548475) (lf 95665565319214) (lf 1548475) (lf 1548475)) (node (lf 8707908163813707907236) (lf 126452293927014) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260741) (lf 1044959920737026108) (lf 3260741) (lf 3260741))) (node (node (lf 8338730055520019054755) (lf 8926511228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 126451891093556) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 846754801915494414) (lf 7584194661) (lf 7584194661)) (node (lf 3506547) (lf 8191291199919214952470) (lf 3506547) (lf 3506547)))) (node (node (node (lf 598057) (lf 8926511148) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 125354929782884) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 981886981401952314) (lf 14698602707) (lf 14698602707)) (node (lf 1040507) (lf 1022431474957811738) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 963872583899070522) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1026940568519524396) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 8322416718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326241) (lf 1022435873809694758) (lf 3326241) (lf 3326241))) (node (node (lf 10671579275) (lf 1026940570734198874) (lf 10671579275) (lf 10671579275)) (node (lf 105015911243935) (lf 95665968250926) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076843046387410583718) (lf 639588119544446988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211601) (lf 1044942872669610052) (lf 3211601) (lf 3211601))) (node (node (lf 88859811084653856798556166) (lf 95668115456046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 837769594705231926) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 738671709393289236) (lf 8523735143) (lf 8523735143)) (node (lf 3539325) (lf 8560081975002093977638) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7379454317793767374980) (lf 95665833492487) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 95665967710252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134154513055892) (lf 102263038115898) (lf 134154513055892) (lf 134154513055892)) (node (lf 3227907) (lf 124807186710560) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 981896877879017548) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 8456699948) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364418639) (lf 117655798153302) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457327) (lf 1022435874480783408) (lf 3457327) (lf 3457327))) (node (node (lf 103364428988556) (lf 125353252028516) (lf 103364428988556) (lf 103364428988556)) (node (lf 13356277955) (lf 1035930175722176564) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659625) (lf 828739303894351884) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244383) (lf 999876089398689804) (lf 3244383) (lf 3244383))) (node (node (lf 1384489) (lf 918834390145531958) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 963870383869182006) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 972858890016981012) (lf 974931) (lf 974931)) (node (lf 10604306484) (lf 8560226106682844512324) (lf 10604306484) (lf 10604306484)))))) (node (node (node (node (node (lf 155653) (lf 10604306510) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 100066162245686) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 981884782378696758) (lf 51132458639373) (lf 51132458639373)) (node (lf 111830139851395718072385586) (lf 1044959918052671508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5033385995) (lf 100064618266676) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 117653515960364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775721031) (lf 112158508171340) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 124807857881120) (lf 3416479) (lf 3416479))) (node (node (lf 10268876947) (lf 112159246647372) (lf 10268876947) (lf 10268876947)) (node (lf 11511025036863824265240) (lf 95665565106222) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967038111) (lf 117656200904790) (lf 14967038111) (lf 14967038111)) (node (lf 3309873) (lf 846777891659677752) (lf 3309873) (lf 3309873))) (node (node (lf 87421577519247) (lf 126452897808486) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953832472922519257092) (lf 112155421147188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108541313192) (lf 1022421578413490188) (lf 128108541313192) (lf 128108541313192)) (node (lf 3391845) (lf 8191147079233580695564) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 10604306558) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 112160790151244) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 100064014860342) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389599349) (lf 882787996981035030) (lf 8389599349) (lf 8389599349))) (node (node (lf 918813498284261508) (lf 8926494772) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 100063880069164) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 1026932873683042380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 1022418281489170468) (lf 3293453) (lf 3293453))) (node (node (lf 7896026202252887867526) (lf 126450682937349) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 837765195719196718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 1035953266943115364) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 882808887701962812) (lf 3522875) (lf 3522875))) (node (node (lf 19327623192) (lf 8926511216) (lf 19327623192) (lf 19327623192)) (node (lf 98530627489893313900199942) (lf 117656200593460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 1022401787338113038) (lf 1941707) (lf 1941707)) (node (lf 3285391) (lf 8191291198819703324692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 126452897726508) (lf 581639) (lf 581639)) (node (lf 59926672416805) (lf 117658348388438) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027432081) (lf 102263037739066) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 1022413882771505178) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473615) (lf 100064484622390) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930775) (lf 112158239719468) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777865) (lf 119854284357710) (lf 1777865) (lf 1777865)) (node (lf 3227927) (lf 828753597545512998) (lf 3227927) (lf 3227927))) (node (node (lf 14563877015) (lf 1026938371845161046) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672815) (lf 963865986091106350) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 137998105337868) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 972881979761164350) (lf 3227975) (lf 3227975))) (node (node (lf 88253503491431971867082756) (lf 102265185058860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 8456634420) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 1022431474152505358) (lf 7315693645) (lf 7315693645)) (node (lf 3424633) (lf 999907975236206624) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646727) (lf 963865986695086126) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 10604183664) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352197) (lf 1026922977944174650) (lf 14564352197) (lf 14564352197)) (node (lf 14020088513050675347548) (lf 1044919782925426714) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1812111379) (lf 102263641997370) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 125351842578476) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331868826) (lf 8486484176279750525014) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309861) (lf 1022418282294476848) (lf 3309861) (lf 3309861))) (node (node (lf 12550627467) (lf 119855693889626) (lf 12550627467) (lf 12550627467)) (node (lf 1564861) (lf 918834384642424884) (lf 1564861) (lf 1564861)) (node (lf 57731273498697) (lf 1022399588180606988) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178841) (lf 1044959921408114758) (lf 3178841) (lf 3178841))) (node (node (lf 127005338443943) (lf 95668115849262) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 918834387998048310) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 1022413882368851988) (lf 7449731119) (lf 7449731119)) (node (lf 3473791) (lf 7010609521500759752752) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 119857371717722) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 918836589168787514) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 1026920778115612726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 124804636344342) (lf 2007251) (lf 2007251))) (node (node (lf 11476787339) (lf 117656670355508) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 7516618796) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 963882477960216652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 124809065988128) (lf 3547567) (lf 3547567))) (node (node (lf 10256632912558071889926) (lf 112159112527948) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 8043600166933097791534) (lf 12416639129) (lf 12416639129)) (node (lf 1827033) (lf 1026940570130219098) (lf 1827033) (lf 1827033)) (node (lf 3473717) (lf 1022424879901212728) (lf 3473717) (lf 3473717))) (node (node (lf 122606218076303) (lf 126452763689062) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758931139) (lf 112157702848564) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 1022425976460066828) (lf 893003) (lf 893003)) (node (lf 3408231) (lf 792711602964267022) (lf 3408231) (lf 3408231)))) (node (node (node (lf 106501) (lf 102263641554988) (lf 106501) (lf 106501)) (node (lf 3154468875) (lf 117658348077134) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929465358) (lf 8486421110491804434490) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 1022431474689376278) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593105863934074886) (lf 837769595309211702) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538930286643) (lf 963872580610506796) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 112158642667596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 1022421580024102948) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 7516831751) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 7896125293534955274286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 125352648048740) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 936852083230507068) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 8926494840) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 119855223881780) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1022407284896333838) (lf 1958091) (lf 1958091)) (node (lf 3457393) (lf 7969822184643240591382) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 8926461996) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 119857371545690) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151171) (lf 963872582355566650) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 1022420479841370138) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957261) (lf 100064484638774) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 7516831788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 125352379449422) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244315) (lf 855775195309785126) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 117656804851798) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 981880384600621102) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 137999715950628) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375437) (lf 891820485003231300) (lf 3375437) (lf 3375437))) (node (node (lf 1026913085091496068) (lf 119857371365420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 7527109351664846848054) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 1044959917650018318) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 7010609514903689986084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646725) (lf 1026916381612605486) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 10604232824) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564237461) (lf 1035930177198932026) (lf 14564237461) (lf 14564237461)) (node (lf 14093884496544902529118) (lf 91266109194272) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403094675) (lf 102262903357447) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 126451354222636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 981902374967394390) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260711) (lf 1022421580829409328) (lf 3260711) (lf 3260711))) (node (node (lf 102815008776331) (lf 119855223881733) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685090993) (lf 100063880069172) (lf 12685090993) (lf 12685090993)) (node (lf 66527500738633) (lf 124803965255692) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293529) (lf 1022439175163199568) (lf 3293529) (lf 3293529))) (node (node (lf 127005875298467) (lf 117658348077108) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 1035927976699084854) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992432) (lf 1022420479438716948) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 112159246352389) (lf 8191327247407931654200) (lf 112159246352389) (lf 112159246352389))))) (node (node (node (node (lf 1204357) (lf 10604306544) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1035930179480633402) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 1035927977907241014) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 1022408384944848918) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 125353251864628) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 837769590141796396) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 8486484170782192386124) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 124809468690464) (lf 3227913) (lf 3227913))) (node (node (lf 118208171548823) (lf 112159112544332) (lf 118208171548823) (lf 118208171548823)) (node (lf 33539064422427) (lf 819750798014988334) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859683) (lf 119854821408858) (lf 1859683) (lf 1859683)) (node (lf 3211577) (lf 1022431476971077688) (lf 3211577) (lf 3211577))) (node (node (lf 122608365592719) (lf 126452763705446) (lf 122608365592719) (lf 122608365592719)) (node (lf 15369576645) (lf 119852807864372) (lf 15369576645) (lf 15369576645)) (node (lf 909387) (lf 1022439170599796748) (lf 909387) (lf 909387)) (node (lf 3211625) (lf 891790797719519246) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1155205) (lf 117656804573228) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 10604118094) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434569) (lf 918836587021303866) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523817079) (lf 1044959918186889238) (lf 8523817079) (lf 8523817079))) (node (node (lf 6420178585566483398790) (lf 963870384875814966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 102262098051116) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 1026938369496236110) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 1022425978070679588) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 8926494798) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 963865983540903982) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 126452293828710) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 124807186972732) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 8456699911) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 125352647884852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 1022413881966198798) (lf 1663147) (lf 1663147)) (node (lf 3391859) (lf 7969840199041750106134) (lf 3391859) (lf 3391859)))) (node (node (node (lf 598033) (lf 8321859591) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 1035953269224816740) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 8412697184591615311930) (lf 1794259) (lf 1794259)) (node (lf 13872496543863466164280) (lf 1022424877887946778) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956877) (lf 102263507501114) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 117655797940268) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 126452159529038) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 1022425978204897318) (lf 3211553) (lf 3211553))) (node (node (lf 1270064576834265106) (lf 117656670683222) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12819226783) (lf 1035923580263383086) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 138001460781118) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457359) (lf 1022435875822960708) (lf 3457359) (lf 3457359))) (node (node (lf 1368103) (lf 10604216364) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 8486340043499488362550) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1022401787740766228) (lf 8523751535) (lf 8523751535)) (node (lf 3441021) (lf 936838888621211684) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1384601) (lf 95666572296238) (lf 1384601) (lf 1384601)) (node (lf 131404458746023) (lf 918829986595848236) (lf 131404458746023) (lf 131404458746023)) (node (lf 118761350267028) (lf 102263038017594) (lf 118761350267028) (lf 118761350267028)) (node (lf 115457101795695841518534718) (lf 101161713991712) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14161207443) (lf 112159246368844) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8322416684) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 1035945569556414550) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 1022425978875985968) (lf 3457325) (lf 3457325))) (node (node (lf 12684845205) (lf 1035953267547095140) (lf 12684845205) (lf 12684845205)) (node (lf 104466222612656) (lf 963872580610506804) (lf 104466222612656) (lf 104466222612656)) (node (lf 108807751456828358694338600) (lf 1022408384273760268) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490139) (lf 124809468690524) (lf 3490139) (lf 3490139))) (node (node (lf 8486322021408760414342) (lf 10604183604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 100064014483510) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 891794096724164628) (lf 958547) (lf 958547)) (node (lf 126452897726469) (lf 8191327249606954909756) (lf 126452897726469) (lf 126452897726469))))) (node (node (node (node (lf 1335431) (lf 10604216327) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 102265185615930) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 100063880544310) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 1022418280549646358) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121270128132100) (lf 9060614196) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959857203) (lf 981884780365135916) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 981896877409255500) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 1022408385884373028) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 117656804573262) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550600218) (lf 7896044228741662457902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811043) (lf 119855224127578) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 1044936275599843384) (lf 3359035) (lf 3359035))) (node (node (lf 999903581552459918) (lf 8926494832) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 47834058006599) (lf 8322138164) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 1022398488803180558) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342697) (lf 675621310113693716) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 125353251864620) (lf 1105927) (lf 1105927)) (node (lf 33538393350187) (lf 981902377114878038) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396576851988690042896) (lf 1035930175722340410) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 1022407285701640218) (lf 8523800679) (lf 8523800679))) (node (node (lf 783713206178758790) (lf 100064484524086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568007182266614972436) (lf 112155421147180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900403601495359512) (lf 117656066375758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293461) (lf 1044925280483565604) (lf 3293461) (lf 3293461))) (node (node (lf 5972959257) (lf 9060728910) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 95665967972398) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 8322482288) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293509) (lf 882809987213590590) (lf 3293509) (lf 3293509))) (node (node (lf 1351717) (lf 8456732679) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 126452159529012) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 1022420479036063758) (lf 8389533805) (lf 8389533805)) (node (lf 3539315) (lf 855780690384781344) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605869320014184452) (lf 8456077319) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 125354929799268) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 981886981670387770) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 972862188551864346) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 981886982274367546) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 1035947767908483116) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 8456634446) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178789) (lf 124805710577702) (lf 3178789) (lf 3178789))) (node (node (lf 12550660251) (lf 1035947767908483077) (lf 12550660251) (lf 12550660251)) (node (lf 105015642808479) (lf 95665834098734) (lf 105015642808479) (lf 105015642808479)) (node (lf 9076870067985174806694) (lf 1022395190134030348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 1044959921273897028) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120682653817520134) (lf 981880386882322478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 918834384776822838) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 1022407285298987028) (lf 7449927759) (lf 7449927759)) (node (lf 3359103) (lf 6936804525309719674918) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 95666572329006) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 100059182432300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915709076) (lf 963882476215320652) (lf 134154915709076) (lf 134154915709076)) (node (lf 3260675) (lf 104460248924192) (lf 3260675) (lf 3260675))) (node (node (lf 1243006692703223812) (lf 981896874993221639) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136297) (lf 8456732716) (lf 66524279136297) (lf 66524279136297)) (node (lf 1576312102422495310) (lf 117656066588758) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3522863) (lf 96763667775536) (lf 3522863) (lf 3522863))) (node (node (lf 10335977612) (lf 125353386246244) (lf 10335977612) (lf 10335977612)) (node (lf 13624729795) (lf 102262098051124) (lf 13624729795) (lf 13624729795)) (node (lf 128108541542600) (lf 1022418279878557708) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277151) (lf 7231862344203410636812) (lf 3277151) (lf 3277151))) (node (node (lf 2751782949) (lf 100066161967158) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 963870384137617462) (lf 51132727140421) (lf 51132727140421)) (node (lf 974899) (lf 1022435872601735188) (lf 974899) (lf 974899)) (node (lf 100066162434102) (lf 936857580318883910) (lf 100066162434102) (lf 100066162434102)))))) (node (node (node (node (node (lf 90119) (lf 117658348462166) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 100066162311222) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 981884782647132214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023669) (lf 693636812631130134) (lf 2023669) (lf 2023669))) (node (node (lf 9597722763) (lf 102263507337268) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 119852807651372) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 112158642389068) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 114355853721632) (lf 3449251) (lf 3449251))) (node (node (lf 1220755) (lf 112159112495180) (lf 1220755) (lf 1220755)) (node (lf 94300641405253634983526424) (lf 95665833541678) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610245099679) (lf 8486529214475047567450) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375413) (lf 1022420481854636088) (lf 3375413) (lf 3375413))) (node (node (lf 105014032031895) (lf 126451891093509) (lf 105014032031895) (lf 105014032031895)) (node (lf 11953940559313576148996) (lf 963882476215304244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108407095464) (lf 882782499422896140) (lf 128108407095464) (lf 128108407095464)) (node (lf 3424613) (lf 8560226075896518934540) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 3490021381) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 112160790216780) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 918836583800078394) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121131109) (lf 1022424877619511318) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 9060712500) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 100064014286892) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1035940071998275660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326221) (lf 846766896543399972) (lf 3326221) (lf 3326221))) (node (node (lf 7896026205551489900678) (lf 126452763508814) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150620029082) (lf 837765196256067630) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1035953267077333092) (lf 1876069) (lf 1876069)) (node (lf 3309885) (lf 1022424880169648188) (lf 3309885) (lf 3309885))) (node (node (lf 19327623184) (lf 8456634375) (lf 19327623184) (lf 19327623184)) (node (lf 98531217785703672605851654) (lf 119854284357684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 78071969611790) (lf 1941675) (lf 1941675)) (node (lf 3375473) (lf 972859988789952534) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1171591) (lf 8926396460) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 117658348404822) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912656949392) (lf 8043744288718243676218) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986667575) (lf 828747000475746330) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957263) (lf 100063880069127) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 112158508154924) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777817) (lf 119854821228622) (lf 1777817) (lf 1777817)) (node (lf 3277079) (lf 1022418281623388198) (lf 3277079) (lf 3277079))) (node (node (lf 12416393365) (lf 117656670568534) (lf 12416393365) (lf 12416393365)) (node (lf 1432213954964701230) (lf 963865986225324078) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 108203214782563847118798886) (lf 137998642208788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 1022435875420307518) (lf 3260743) (lf 3260743))) (node (node (lf 88255274378863047984037892) (lf 112160789856300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 8322482228) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 972855591482097678) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 999913472794427424) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187973) (lf 963865986829303854) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 10604216432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352149) (lf 1026922978078392378) (lf 14564352149) (lf 14564352149)) (node (lf 14020088513050675347516) (lf 1044959918455324698) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812127763) (lf 102263642062906) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 125352379449388) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331803290) (lf 981902374027870294) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162407) (lf 846773493613166640) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 119855828107354) (lf 14698111115) (lf 14698111115)) (node (lf 12819308721) (lf 981884780365135924) (lf 12819308721) (lf 12819308721)) (node (lf 66528037642343) (lf 693631315072991244) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211609) (lf 1022435876628267088) (lf 3211609) (lf 3211609))) (node (node (lf 127005875314855) (lf 102265185058868) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107537483) (lf 963870381587415094) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 828743701940862996) (lf 16040911023) (lf 16040911023)) (node (lf 3539327) (lf 7010609525898806263864) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 119857371365383) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 102265185222714) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082885) (lf 1026920778652483638) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 738672808904917014) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 117656804573236) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 8053489708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 963882478497087564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 6644531232) (lf 3383707) (lf 3383707))) (node (node (lf 10256777027746147745798) (lf 112158508154887) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717040758936) (lf 8412535048407959912494) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827025) (lf 1026940570264436826) (lf 1827025) (lf 1827025)) (node (lf 3408183) (lf 891813887933464632) (lf 3408183) (lf 3408183))) (node (node (lf 105014031999119) (lf 126452159528967) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840311491) (lf 112158239719476) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 1022431474018287628) (lf 892971) (lf 892971)) (node (lf 3424615) (lf 936826793187606542) (lf 3424615) (lf 3424615)))) (node (node (node (lf 172037) (lf 8926117932) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 119857371365454) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644899552838074382) (lf 918836586081779770) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564533) (lf 972859989528608790) (lf 7852564533) (lf 7852564533))) (node (node (lf 96216999387275) (lf 918834388602028086) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579237) (lf 981886979388424236) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 112158508515404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 882795693562429476) (lf 3260687) (lf 3260687))) (node (node (lf 2214797335) (lf 9060614222) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 8043699246124900122670) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 125352782266468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 972880880249536572) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 8322482183) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 1035953265466703924) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 747675610113163278) (lf 1958059) (lf 1958059)) (node (lf 3482023) (lf 8191183113528157863958) (lf 3482023) (lf 3482023)))) (node (node (node (lf 139271) (lf 9060679724) (lf 139271) (lf 139271)) (node (lf 90673421184014633310388236) (lf 119857371611226) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107586627) (lf 963872582892437562) (lf 6107586627) (lf 6107586627)) (node (lf 135805122822326) (lf 855768598240018458) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3288604689) (lf 100064014286855) (lf 3288604689) (lf 3288604689)) (node (lf 93696104703966975552176150) (lf 8322138156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 51133398278171) (lf 125352647884878) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277083) (lf 1022421580158320678) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 117656670666838) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325087) (lf 981880384734838830) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 138000521257008) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 1022425980218163268) (lf 3457357) (lf 3457357))) (node (node (lf 1026913085091496068) (lf 125354929586220) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 837769591484006454) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 675621314609987604) (lf 15906676941) (lf 15906676941)) (node (lf 3375485) (lf 7674728330355460833316) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253521) (lf 1035923580867362862) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 10604232828) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443449493) (lf 1035930177333149754) (lf 16443449493) (lf 16443449493)) (node (lf 14093884496544902529086) (lf 124805710135328) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013707411) (lf 102263642095674) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 126452159529004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 191321265094732) (lf 8486529212276024311894) (lf 191321265094732) (lf 191321265094732)) (node (lf 3309863) (lf 882802290632196144) (lf 3309863) (lf 3309863))) (node (node (lf 120409073901723) (lf 119855693938778) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 100064014286900) (lf 1548473) (lf 1548473)) (node (lf 66528037642313) (lf 738667311346778124) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 1044959922079203408) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 119857371365428) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 100063074959414) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 1022421578950361108) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 9060335621) (lf 855787289467928636) (lf 9060335621) (lf 9060335621))))) (node (node (node (node (lf 1597573) (lf 10604306552) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 102265185501242) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 1035927978175676470) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056419) (lf 792716004433461270) (lf 2056419) (lf 2056419))) (node (node (lf 42334217707533) (lf 126450682724357) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318457376912) (lf 918834384642424876) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881991) (lf 981896876469731404) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 127550328954912) (lf 3260681) (lf 3260681))) (node (node (lf 118209782161559) (lf 112158642372615) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576050203) (lf 819750798149206062) (lf 34638576050203) (lf 34638576050203)) (node (lf 827491) (lf 119855089844314) (lf 827491) (lf 827491)) (node (lf 3227961) (lf 972878681226281016) (lf 3227961) (lf 3227961))) (node (node (lf 855771350710796430) (lf 126452293746695) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369609413) (lf 126450682937396) (lf 15369609413) (lf 15369609413)) (node (lf 909355) (lf 1044912086344032268) (lf 909355) (lf 909355)) (node (lf 3228009) (lf 936826793993306126) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1220741) (lf 119855693643820) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 10604183630) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 963872580610670650) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147495) (lf 84669039378458) (lf 8121147495) (lf 8121147495))) (node (node (lf 711647915559436422) (lf 981884783251111990) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538661720085) (lf 102262634922028) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549304248486510664) (lf 1035945568885194830) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195157) (lf 1022431475628900388) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 9060712526) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 981880382318821422) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 126452159676518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 999902478013808700) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 9060728952) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575462789254) (lf 125352782102580) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 828740403405979662) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424627) (lf 8191201127926667378710) (lf 3424627) (lf 3424627)))) (node (node (node (lf 335897) (lf 9060712492) (lf 335897) (lf 335897)) (node (lf 34637904994347) (lf 125354929684580) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728707) (lf 8486484160886587736122) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466033208) (lf 1022425977399590938) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879456911) (lf 102263641718842) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091751) (lf 117656066375724) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 126452293746766) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 1022431475763118118) (lf 3244321) (lf 3244321))) (node (node (lf 1270064576834265098) (lf 117656200593415) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015911309487) (lf 95665565597742) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266394278) (lf 138001863434308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490127) (lf 124807723843652) (lf 3490127) (lf 3490127))) (node (node (lf 56628540203047) (lf 10604232748) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 837769594302578742) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 81370504495124) (lf 7584211023) (lf 7584211023)) (node (lf 3473789) (lf 999889283538714660) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646745) (lf 95665833492485) (lf 1646745) (lf 1646745)) (node (lf 131403384938639) (lf 1026916379263352876) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154915823764) (lf 102262903865402) (lf 134154915823764) (lf 134154915823764)) (node (lf 3162371) (lf 124806918242336) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 963882479369502796) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 8456634412) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 1035945570093285462) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 1022431476434206768) (lf 3522861) (lf 3522861))) (node (node (lf 12684845197) (lf 1035953267681312868) (lf 12684845197) (lf 12684845197)) (node (lf 1597507) (lf 981886979388424244) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487591464) (lf 792710506875322380) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3539291) (lf 127558583386204) (lf 3539291) (lf 3539291))) (node (node (lf 8486322024707362447494) (lf 10604216372) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 8043744286519220420662) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 1022425976996937748) (lf 958515) (lf 958515)) (node (lf 9060679685) (lf 7674737355146901635140) (lf 9060679685) (lf 9060679685))))) (node (node (node (node (lf 1597575) (lf 10604306556) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 963882481047224396) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784587) (lf 100064014762038) (lf 52232238784587) (lf 52232238784587)) (node (lf 1728691) (lf 846759199962005526) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270329483268) (lf 8926462004) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959873587) (lf 1026920777309929516) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 8486529206778466173004) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 792723701014855716) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 119855693643854) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178115550791936065562) (lf 8043618181331607306286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 119855224160346) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 1044959920468590648) (lf 3391803) (lf 3391803))) (node (node (lf 999903581552427150) (lf 8322416647) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 56630151028807) (lf 8456355892) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 675618016075104270) (lf 1958125) (lf 1958125)) (node (lf 3359083) (lf 7969669061156398088212) (lf 3359083) (lf 3359083)))) (node (node (node (lf 122887) (lf 125351036813319) (lf 122887) (lf 122887)) (node (lf 33538124898341) (lf 1026938373388664918) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716465226540187664) (lf 102262098214970) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800663) (lf 747682207182929946) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 100064618741814) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 963882476215304236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549304248486395928) (lf 117656200593486) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3326229) (lf 1044959919126413348) (lf 3326229) (lf 3326229))) (node (node (lf 5973155865) (lf 981902375437156438) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148527) (lf 8043744282121173909550) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074083391570215076) (lf 8456700016) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342661) (lf 1022424880303865918) (lf 3342661) (lf 3342661))) (node (node (lf 29140078338083) (lf 9060728956) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416071) (lf 126452293746740) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 882783598934523918) (lf 7584194637) (lf 7584194637)) (node (lf 3252619) (lf 999895880608120864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187975) (lf 9060728876) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 126454441377894) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 981886981804605498) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 1022435873004388378) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 981886982408585274) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 119854284357676) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584816600607743361050) (lf 8322482254) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195173) (lf 1044926379995193382) (lf 3195173) (lf 3195173))) (node (node (lf 14698143899) (lf 1035947770123173978) (lf 14698143899) (lf 14698143899)) (node (lf 860289795624386718) (lf 95665968316462) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1908841) (lf 666609717308719116) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 1022431477910601798) (lf 3342673) (lf 3342673))) (node (node (lf 88859811120685952419553286) (lf 95668115734574) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 7896125297933001785398) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 747678908648046612) (lf 7449927727) (lf 7449927727)) (node (lf 3383707) (lf 8560118003799113007142) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 95666438127662) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 102258474123308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 981896874993238092) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 124807320944672) (lf 3293443) (lf 3293443))) (node (node (lf 10182836929063844724740) (lf 1026932874152804428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 837765192095268910) (lf 66524279136281) (lf 66524279136281)) (node (lf 1576329145188302926) (lf 117656200806486) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3178801) (lf 124806381666352) (lf 3178801) (lf 3178801))) (node (node (lf 12617728148) (lf 125353252061284) (lf 12617728148) (lf 12617728148)) (node (lf 14161600707) (lf 102262634922036) (lf 14161600707) (lf 14161600707)) (node (lf 128108541542568) (lf 846753702403866636) (lf 128108541542568) (lf 128108541542568)) (node (lf 3318163) (lf 7674584201973245181964) (lf 3318163) (lf 3318163))) (node (node (lf 3288670247) (lf 963870386419318838) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 8412697182392592056374) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 999880487781253140) (lf 811091) (lf 811091)) (node (lf 102265185689658) (lf 999907975236386886) (lf 102265185689658) (lf 102265185689658)))))) (node (node (node (node (node (lf 155655) (lf 117658348478550) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 100066162343990) (lf 7046766629) (lf 7046766629)) (node (lf 100344827885064449117683724) (lf 981884782781349942) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056437) (lf 1022401787874983958) (lf 2056437) (lf 2056437))) (node (node (lf 10403029131) (lf 102263641554996) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 125351036878892) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 124808529051680) (lf 3482023) (lf 3482023))) (node (node (lf 1253525) (lf 112159246712908) (lf 1253525) (lf 1253525)) (node (lf 11511308765289750265880) (lf 95665967759406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610177982622) (lf 1026940569324912730) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391797) (lf 1022421581366280248) (lf 3391797) (lf 3391797))) (node (node (lf 122606218076311) (lf 126452897874022) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940561512599404548) (lf 981896874993221684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 909421) (lf 1022424876948422668) (lf 909421) (lf 909421)) (node (lf 3457381) (lf 8191020979543525720078) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 8925904940) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 112160790249548) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 7896125300132025040954) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131061) (lf 891795196235792406) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961448974183116652550) (lf 8926511156) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 918836583665713196) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 1035940072535146572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 1022420480512458788) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 126452897726542) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150619963546) (lf 837765196524503086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 125352647983204) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 891816086956720188) (lf 3162431) (lf 3162431))) (node (node (lf 158331889188880) (lf 9060728944) (lf 158331889188880) (lf 158331889188880)) (node (lf 98531217821732469624815622) (lf 119854821228596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 124804099473422) (lf 1958115) (lf 1958115)) (node (lf 3408241) (lf 6936723451720333836310) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 7516553223) (lf 1237127) (lf 1237127)) (node (lf 59927477755949) (lf 1026940572411920474) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728595) (lf 8412679170193105797178) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1022418280818081818) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731789) (lf 100064618840118) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 112158642372652) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 119855089664078) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 846767996055027750) (lf 3326231) (lf 3326231))) (node (node (lf 14563877013) (lf 117656804786262) (lf 14563877013) (lf 14563877013)) (node (lf 1432213954964668462) (lf 981880383795314734) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 108203214782563297027211302) (lf 137998776426518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293511) (lf 1044939574134726718) (lf 3293511) (lf 3293511))) (node (node (lf 88255274414891845003001860) (lf 10603839532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 8456699956) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 1022435872199081998) (lf 8389501005) (lf 8389501005)) (node (lf 3473785) (lf 7969786163542802956324) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1253509) (lf 981880385204600878) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 10604232816) (lf 97318524510351) (lf 97318524510351)) (node (lf 14161584277) (lf 1035930176393625658) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050138345532) (lf 90166597550112) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5570256915) (lf 102262903357445) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 125352647884844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 981902374564741206) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 1022420481317765168) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 119855693922394) (lf 14698373275) (lf 14698373275)) (node (lf 1564857) (lf 1026920777309929524) (lf 1564857) (lf 1564857)) (node (lf 62129454243881) (lf 1022401787203895308) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227993) (lf 124808529150032) (lf 3227993) (lf 3227993))) (node (node (lf 100617059360931) (lf 112160789856308) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107553867) (lf 981884780365332534) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 1022418280415428628) (lf 62129454063665) (lf 62129454063665)) (node (lf 9060057093) (lf 7969885253729721565240) (lf 9060057093) (lf 9060057093))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857371734106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 963872585442574394) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 1026920778920919094) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 1022407285433204758) (lf 2023651) (lf 2023651))) (node (node (lf 13624369291) (lf 119855693643828) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 8321925164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511405016791359471638) (lf 963882478765523020) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 15234465824) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546404981246148614) (lf 112159246745676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 819750797209681966) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 1035947769384976474) (lf 1777873) (lf 1777873)) (node (lf 3424567) (lf 1022425979412856888) (lf 3424567) (lf 3424567))) (node (node (lf 122606218043535) (lf 126452897906790) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369543875) (lf 112158508154932) (lf 15369543875) (lf 15369543875)) (node (lf 909411) (lf 972854491970469900) (lf 909411) (lf 909411)) (node (lf 3457383) (lf 999877188910317582) (lf 3457383) (lf 3457383)))) (node (node (node (lf 303109) (lf 9060335660) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 125354929586254) (lf 3959775243) (lf 3959775243)) (node (lf 1712209) (lf 918836586618650682) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1022435872735952918) (lf 2007269) (lf 2007269))) (node (node (lf 96217938927759) (lf 100064484245558) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538930286629) (lf 1026922976333217836) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 112158642733132) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 1022424878559035428) (lf 3293455) (lf 3293455))) (node (node (lf 3825410071) (lf 8926462030) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 918829989548884014) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 125352782299236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3350935) (lf 1022435875286089788) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 9060712568) (lf 11208532131) (lf 11208532131)) (node (lf 963880284776317062) (lf 125351842578484) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 1022408384407977998) (lf 1859787) (lf 1859787)) (node (lf 3539313) (lf 7010609507207108591638) (lf 3539313) (lf 3539313)))) (node (node (node (lf 204817) (lf 8321859589) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 119857371643994) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586579) (lf 963872583160873018) (lf 6107586579) (lf 6107586579)) (node (lf 66527500640313) (lf 1022421579353014298) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5436088337) (lf 100064618856502) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730988573316399126) (lf 1026938369496236076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398212635) (lf 126451354222670) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293467) (lf 882796793074057254) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707979) (lf 117656804884566) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819292335) (lf 8486529190285791756334) (lf 12819292335) (lf 12819292335)) (node (lf 135805726941351) (lf 138001058127928) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359055) (lf 1022431477776384068) (lf 3359055) (lf 3359055))) (node (node (lf 125355399856260) (lf 10604118060) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 8043618185729653817398) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1022399588717477908) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 882795693092667428) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384593) (lf 95666438012974) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 819750793317302316) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443285653) (lf 102262635364410) (lf 16443285653) (lf 16443285653)) (node (lf 14093884496544902398014) (lf 96763667415072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403111059) (lf 102263642112058) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 126452293746732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 191323345494092) (lf 1026938370838528086) (lf 191323345494092) (lf 191323345494092)) (node (lf 3326247) (lf 1022424879364341808) (lf 3326247) (lf 3326247))) (node (node (lf 120409073868947) (lf 119855223881735) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548465) (lf 918836583665713204) (lf 1548465) (lf 1548465)) (node (lf 66528037642281) (lf 1022407284762116108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391835) (lf 124809066020952) (lf 3391835) (lf 3391835))) (node (node (lf 6715398561535624495238) (lf 125354929586228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698504387) (lf 100063611830326) (lf 14698504387) (lf 14698504387)) (node (lf 974965) (lf 882786897469407252) (lf 974965) (lf 974965)) (node (lf 117656804573189) (lf 7969885255928744820796) (lf 117656804573189) (lf 117656804573189))))) (node (node (node (node (lf 1138823) (lf 10604216325) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 102265185566778) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 1035927978309894198) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056403) (lf 1022413882503069718) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 126452897726516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 100060793061420) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 981896877006602316) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293449) (lf 127558583386144) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 112159246762060) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558541550665770) (lf 7527109347266800336942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 119855224062042) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 1022435875017654328) (lf 3277113) (lf 3277113))) (node (node (lf 999886538786652302) (lf 126452897923174) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 7516831796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811083) (lf 1044959917515800588) (lf 811083) (lf 811083)) (node (lf 3260777) (lf 8191291195521168441358) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1351813) (lf 119855827861548) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 10604216398) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418185) (lf 981886979388588090) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 124804904779802) (lf 8121147479) (lf 8121147479))) (node (node (lf 783705509597364358) (lf 981884783385329718) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 102262903357484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549287205854838808) (lf 117655261069390) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227925) (lf 972867686110003236) (lf 3227925) (lf 3227925))) (node (node (lf 5972893717) (lf 8926511182) (lf 5972893717) (lf 5972893717)) (node (lf 1423205656064065580) (lf 95665028448302) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9003074085041039229092) (lf 126452293894246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 1044938474623098940) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 8456732677) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575395639430) (lf 126451354222644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 1022418280012775438) (lf 1941613) (lf 1941613)) (node (lf 3473779) (lf 8191246163922941165590) (lf 3473779) (lf 3473779)))) (node (node (node (lf 598041) (lf 8456077317) (lf 598041) (lf 598041)) (node (lf 34637904994343) (lf 125354929750116) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 981886980865081402) (lf 1728659) (lf 1728659)) (node (lf 1024123) (lf 936833391532834842) (lf 1024123) (lf 1024123))) (node (node (lf 14026940559) (lf 963872583764852794) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 117656200593452) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 8053981262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277089) (lf 972868785621631014) (lf 3277089) (lf 3277089))) (node (node (lf 10671579283) (lf 117656804900950) (lf 10671579283) (lf 10671579283)) (node (lf 105015911309471) (lf 95665834033198) (lf 105015911309471) (lf 105015911309471)) (node (lf 8781695141208057757862) (lf 138003205611608) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178833) (lf 1022439174357893188) (lf 3178833) (lf 3178833))) (node (node (lf 88858040197222780681601030) (lf 837765198806204462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 837769594571014198) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 124804502126612) (lf 7584210991) (lf 7584210991)) (node (lf 3506557) (lf 6789194543922755797030) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646761) (lf 95666438111278) (lf 1646761) (lf 1646761)) (node (lf 131404458745999) (lf 95665833492524) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098997070428668052) (lf 102263038083130) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3195139) (lf 103360737280032) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 981896874993221637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 8322482220) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451407) (lf 1035945570361720918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359023) (lf 972874283179769904) (lf 3359023) (lf 3359023))) (node (node (lf 12684796045) (lf 125353386180708) (lf 12684796045) (lf 12684796045)) (node (lf 4765294659) (lf 1026922976333217844) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659657) (lf 1022413881831981068) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342685) (lf 1044959923018727518) (lf 3342685) (lf 3342685))) (node (node (lf 8486322024707295297670) (lf 10604232756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140427) (lf 8412679167994082541622) (lf 51132727140427) (lf 51132727140427)) (node (lf 974947) (lf 1022431474555158548) (lf 974947) (lf 974947)) (node (lf 10604306476) (lf 8560181070686570725444) (lf 10604306476) (lf 10604306476))))) (node (node (node (node (lf 1204363) (lf 10604290174) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 981896879556739148) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139599) (lf 100063880609846) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224480056518695862450) (lf 1022420479572934678) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758472331) (lf 9060679732) (lf 13758472331) (lf 13758472331)) (node (lf 12550856883) (lf 100063074762796) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068487) (lf 1026932872743518284) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 1022413883442593828) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 119855827861582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124557991190806554) (lf 8412553062806469427246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 1035953266137808996) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 855787289937690684) (lf 3440955) (lf 3440955))) (node (node (lf 158331889188880) (lf 9060712560) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630687899719) (lf 117655797940276) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941731) (lf 1022399588314824718) (lf 1941731) (lf 1941731)) (node (lf 3391851) (lf 972858889278324756) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 125353386082348) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 117658348290134) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226405969936) (lf 102262635085882) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 1022408385213284378) (lf 8523800631) (lf 8523800631))) (node (node (lf 1140973581) (lf 100064618807350) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 1026932871938015276) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 1026940568519524430) (lf 1777879) (lf 1777879)) (node (lf 3162391) (lf 792724800526483494) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 981902375571374166) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 963865985285799982) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 8456732784) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1022425979815510078) (lf 3162439) (lf 3162439))) (node (node (lf 29140078370853) (lf 10603626540) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 8053981236) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 1022424877082640398) (lf 7584194605) (lf 7584194605)) (node (lf 3375481) (lf 855785088431357984) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253511) (lf 95666437521454) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 126454441410662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 8486529196882861523002) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 84669039869978) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 1026922978682372154) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 119855089664044) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 8456699982) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227941) (lf 1044959919260631078) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 119855693824090) (lf 12550627475) (lf 12550627475)) (node (lf 12819341497) (lf 95665968349230) (lf 12819341497) (lf 12819341497)) (node (lf 62129454243941) (lf 1022398488668962828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424599) (lf 1022435875957178438) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120685952352403462) (lf 95668115800110) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077641) (lf 8043699250522946633782) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 1022408384810631188) (lf 8523735119) (lf 8523735119)) (node (lf 3408255) (lf 7010609516003201613862) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1812045835) (lf 95665967710215) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 112155286732844) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106587207) (lf 1035940071326990412) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 107758783856672) (lf 3318163) (lf 3318163))) (node (node (lf 1243022085866012676) (lf 1035940073541779532) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 66524279119913) (lf 918829986595897390) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967070935) (lf 117656066654294) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 1044931877553332272) (lf 3211569) (lf 3211569))) (node (node (lf 12617728140) (lf 125353252077668) (lf 12617728140) (lf 12617728140)) (node (lf 8338874188302428700867) (lf 102262903357492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1049465172316979368) (lf 1022420478901846028) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3514795) (lf 738667310877016076) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 981884784928833590) (lf 3825541159) (lf 3825541159)) (node (lf 59929625501773) (lf 8486484158687564480566) (lf 59929625501773) (lf 59929625501773)) (node (lf 811059) (lf 1022439171136667668) (lf 811059) (lf 811059)) (node (lf 112160790339660) (lf 999913472794525776) (lf 112160790339660) (lf 112160790339660)))))))
set_option maxRecDepth 524288 in
private def p29538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc2e986590cc241dc2f687a50d1a1f6c33586710c7e0cec82f8b68a0ef0f8c21885d30cc20a141438b03069609fc19180a5053e10ac5b487530c7e1a1c3f1866aa0eb2c0c0f68b68a0e718a433250718f9e1f443d3505f853e0c8a7e4c20d040e3f2280bc34d13e5405680387a4a0230f9432c8fc78fbe1a0c3b787db0d1a1f3427586630be6135a2d4c5d30a9f1964336424386962c0a11ec64b023a0baa0f2c5a90b5a2f1c11e833b0a9e2df40f28b0306862da414f901683cb153c5be8243178e079410782150b9e16ac2d481d303c62ee45cc8bbf13e619fc33587e10d0a1e3480a467f89e213dc27c8ba7173e05b4808454f847a2f1c121833f0682153a11ecbc5047a132e2e48a8c84e7419c3ed423d8b3a169c1218215041e2f148318bc703ca195c10881f90b9e16ac2d481d30cda1f6c3ef87e10d1a1a0c34287cd0f3e1ecc38786650cc62a341998b7d20be2ec428a8273052e187414f860316d20b24167812f06121c6433f876b047a2e9c0b384e6847b195c26584490b362e7c25c823b047a12fc7e342738b3a169c2d485ad048608541078bc50cae418c2e78bc703ca19b43ed868d0f9a19941968a8d06662df482f8bb10a2a0c8c194827302ce2c0c5d3900f20db0f9c5cc50638c4218a429b8bb0a02b173c2d3859d0a2e40542a2506186662a3280ac55f20be2ec237dc61d09591a2e34586fa83cb18ec31f8bb903ca2da22a7cb0303c22da213ac7c50f19097e112828704bd090e0e98275035e153c5d38243160607a45cc8bc709ee405282dd0610a8940565df8bb90c76145c2e7866b0fc21a143c685450abe2ec431790148487090c5e3500ba016166a2a3c3a10a8d1d863c787ad0ec1090e2a78ba70486091e27b8b9884872e6413a871d04a6153c5d3865b036e06bc0e9889f07ce091c82d8bb903ea145c1218a8ca0b7153c5d383e704ea1c74123865b036e173c2d685a903a607ac5df8b69068619cc3f186870df2418c12f822916fa27cc1a683228e3b18ec31f8bb903d62da2123c32d0a9e2e9c32d85cf06722df411483410ce61f7c341871d062e17fc1238a8c9f970ce45be4247844a196c1a086730fbe1a0c3cf859b0b922f12121c2250b9e15445be83410ce61f7c3f189f30d061a1c3cf86f90b36097c123824306a23f2a2a8c5ad0b520d24191454f84ea06dc8368bb90aa2153c2f281eb16062e645e3905b0a0227ca837c29d062d416e82d84f9173e116425f84a2a0b72da431f865920b6173c33987df0d061c742298b690b5616a4274814b20de2df40b689f2a0df08a414e831ea0db41b431d8bc6a02b169c2ce9014a0db14fc13a81af0b4e16748378bb120da160c1ed862f0a7941be5e28bbf0b76145c2e781d30abe18a42a287890d1a1e043d287cd0a5616ec32b85cf0cca17ac11f8a8ca0db09d40d785a70b3a417e3178536a0b716b42d4833b068227cc5be816d065519ae32c866aa02b14dc80a853c84eb227c82e906d173e416c83782df04ea417c2f28bb9178e18ec32c8517177e173c2d485a703a6114430f866b0fc21a143c685450abe18bc5d8506d84ea417c2f28bb9178e18ec32c85171732173c0e983a120d9418632c9060a0df09d482f8bc70bca2ee40e984510c76196428b85cf0cd61f84342878d0a8e0e6425f84a88e97135c204876d0fba1d2a836c54720c31e3434287e10cd509d682f8bc7173209cc13a889f20ba13c427c89f3173e04740ce505f913e41740f885510c922e645e3906120be13c427b84f9174e2e7c22c84aca0bf2f1c5df8b0303a641b44f985ad0b52417c1a08b7d053e41aa82fc6590b9e41bc82f85cf20e141be1128a8ca0db0d444f95061978e19645cc8bbf1606173c0e982e105be41845cf863d09f227cc83686730fbe1f8c34186870ede1be48378b7d045241c6831825ea0df2e645e384f90cb216b42d4832b02da052c5d3844907ce137a836c5ad0b520d045be906b82b60caa834c76d20cf1f743e650658f5a1be2831c2871519418608e89f2a0bf1be434387e30ce141760f785e503e5416e024864b0a9e07ca38bc30700b61c5c82cc7a30d29415e1bc83b0839700dc10781caa0ab1ad4829c7cb0da5055622c84e282a705540048152a0a3031c0cf504f823e192c090457d8c9215f2826c3d10889412e01a814500f1127e2a683d5093d072e0d781caa08f012c82350499d060ef4743504786f60eba24fc049093d4116024821300f1127e0f980270765127624f849d0c3d410e02583d500f13eee1b383711f7541061ef85828dbb1f2c36e503f841e01240d781f2a07b09a4024821103e91cfe3e4873e8883110403c503b87be01e281cc7dd0e3540de32c829d0c7e0c7c80f866ca06b1a0c3ef5001a00213a2296c5150c5a17142965033823a129a29ac51d0a6940c636187bd0d5540be325861ea05b197c1f584e6a057056c1925029823a0662813c6590bbe0f9c33585f909ad409628e9023872a14f2810c62b0b920cd4332501f8fbe40763e8871ca0370a6c18b452d838214b280cc661202f0ce4191501587b6160a809c6590eda1dbc34686830f9a1f7c33185870cd5404622c84e8a01f19642f082250cda40362cd87df20171f443cf50098c46171c33250078fba1f6a802c4e70c3a0ca2801c4e72003117c23080288afb147c2f281ed0ab515ee2bd80770af9) (ReplayFast.packedGroup 6 0x2f1c2e9808f16fa19642d2859d0b6e19ac33886850c6218fc31e833b06822ee45b48b9f160627cc0f6811d04f60dc417745b7978e023c5be86590b6e1f6c3ee87cd0cda2e348418a8d06662f12336cbc709b22e9c2db9011178916863ed871b0a8f196433685fb062d136622985a10b46139c0ae89f2899740e43e642778bd60a1413d42238fba1d3a0f2c5170a8d023e5cc85df03ca09dc3b786830fbe132c58182330cb2088c047889f0d0a19c426c8bb906761794141827b01aa062c04480b484ef09dc2658b03083f0ce483f4277978a023c0a58277083d1a1631d85d90cd509de13b85a309962c0c1a58bc50466088c330889f113a0ce40af816702c60c8c5d3860d0c3a0a942758029171a0e2c84a84790a1205c420a4277867209da26dc5af0c32139a26cc4cb160608cc047866b0c7e400c5b444ab8742150a20fc4ab0d0a136213bc27702962f142658b03046619640478661113e22740af816702c62e9c83684db09be13ac2238449171a2e7c25f841f212b18341528471071600a213bcbc509962c0c11986590446023c330889f113a0c9c194833b06b20d54306861b0c3a0a941538b690d0e05bc5d38fc7171a0fa42da82770a0e12fc238838b0052027c048507b81aa02d2801c661053e0d24195468d87b601e2265c9f320f6178432c808f21262da431f86730fb61a343e6909509962e9c5e2816d0cb21984801832d0cce171c5c6909d87d6114c273500382da227c44e816f8cc2400c1949005054a0a9c0b744cb811e41ec2f0865921262da431f8673212a1f6c34687cd213a17cc5e284cb0cc54276047907b0bc219648498b690c7e19cc3ef86830ede425483684d6a12b19642f0907b011e424c5b4863f0ce61f7c341876f044614045d38503173e11245cc83e709be052c84a509b83420efc84cc6d7212f416402d5095844614045d3834d0672088c330889f113a0c9419382a5054e2f142d285b3047213ac0148b8d0716143420950038cc216cc11b823920051c563de8714a1270ce483150918436160a2a8c29f0aa141ee19c907aa11f1dac38cc77d0e314236224848c8f43174c335459b8f42166a289c6610c3a0a94153851309d1422e330816709ca138c2d9861d06551f3e34187cea10f10c42f64fc78cb60f942e38fc6a1031a343e68664a0ff1984119834b064d41f61ca8412a0f70d0c4f98b6920c7056c83150758c1a187423a476d8fba1db226cc65b09b613642c99086a0e7196433846f98bbe19c2111c22313e51a1e31f866e8d0b195c3ed87df0d1a1a0c3e6876f09b613642c585f30cc519fe077812684470d3411185b30cc2056c83e42238446056c330907e8447056c1198b030cfe2e9c32d808f178e178419c906316d218fc1a186730fc21f8c34286870e1e1be41a6823316062f1c8318b69068618fc2f082230cc20c9414b81990336042405282cb04c641ae179828506e5418e330829f06ae0c9222bc45508ae00a233fc66102da1392047c08f178e16cc33f408f811e2f1a80bc64b023a0bc2047c08f13e512ae0b38ba6811f198480b808f20d5129625586110949417e2f086590c7e0d0c336408f854a19fc0478247848e2e9a33fc661173219fc4f9505b8cb218ec2ec866ca06b12fc288408f87de0fc42788661113e2274047802908c2138a815c215041e14da813c51f0a4607c2811d00d0cd51e76346879d0b351dce2cd87cd0fba1e720f2c1e5177d1a2634487728f3f171c275871d89ee196438e86630f9a1a343b687db204d1c7627b83e70bbe19642f785f30cd6090c26b46f78fa21dba0f2c89d03ca06bc10781c882df0fc4289408f811e05bc289c3ef00510fa61f683e90051107e1a58322881310c420442618cd6090e81a876e83cb074c5cc81e5044616942d885b304662a345818bc5050e16fc2e9865904862e3483d82610fb61f8c34686870f4a1f3437c85eb04be157419d834320c62da44f98665053e144a130c2870b7e174c32c86710cd60cec1a185ef0bee2da44f9829f0a2619943e687cf0d1a1a0c37b879d0f4e09842cd841f0bd9144e330832d2055090e14385bf0ba61964330843107c617b43d2868d0f3a1f6c2cd85f713e619fc33541e5951a2e642e986590cc207940e9889f113a417c5c6907b21022e9c12185130b6a0fb41f4879f0cd619c438e833b00520a9c195816913e51e7e0e98b9920be2e3483d851321022e9c12183e70b7e174c32c87df0d061e7c811859b20b6089431d863f20e9408e28a9022a0b72e6482f8b8d21022e9c121866103ca074c83d85130b6a0fa41f683e720b6408e5d8862f2045416e2e987df0d061e7c2df86590b36089458187e10d0a1e343ed868d0f9a19840e9889f113a416c5dc81e900520a9c0af8329065a41cc5e2505b8abe1512289c5d30a26147428f8bb1177218ec2af905aa11309d43f0424387ce2e3483d85bf0ba619643309089048619ac338863f06762da414f832a848717345d885150cc21f6c3ef868d0d061f343cf90830b360cb41128243064d42260ad89f2a10f17e433550858a42148c01450838b9a2f148398bb0a10327cc330816d20ff0d3483ec339064d41ee33084f7174e27cc1f5867ea0bf079482f5075a0ea2ee283cc63d09f219aa82fc33920bd41de3ea874d8f5a1d3282fc66120be13dc5d389f3069a05b4193505f8862)) (q (ReplayFast.packedGroup 6 0x7fc3dc50f388a643c61ca8470a1df19dc35450ed872a114425f862f08e141f62e6907ca1cf022405a429385260a4403c50e588a61382866c29b063d432e2e38662a18f173431783950a6942ce31190958b8e13ac81b90690cc502e606b80b8a06f112427583e509ad406e10b81d0a00b03bc08f500189fe3e8e22c84e08fbb08a418f448b8d06122a3e8c2250b351f2e1bc83b28f930a9c84a47c58056432a336c6590cd91d2e32d874a8117011404547618a2e1d823e1c65f200112ae32084aa8f7b198480247bb867e40da3dcc51721cd1ede3258fa28f5b198486647ab8cba406a3d1c03f21651e5e28b90c684d30124134425f8bae097a18dc65d063514a628a85288a87145c2a141c5805e07120e3c02f038d070e01781c2870f00c41c3438380620e0a1c2c0310709026e015809a812f00ac04b40998056026204ec02b0139043e01f810e821b00fc0864111807e0442085c03f021503f601680fc814f00f405340a9807a02a2055c03d0155076602081d883b701040ed41d78082075a0efc04103bd04060168100871300c41c441dd8082077207fc02d01fd03ee01680fa874b010c1d243a780860e9a1d1c04307450ea602183a88cdf196433745458a2e15123c1c7d10f051a5e3ee86968f131f743c4467b8f4619ea39cc7a30e711bae3d186ea8dc31e8c37046a18f461a823cac7a30f2d1ab63d186ac8e8b1e8c3a246798f7a19e23a1c7bd0f291cde3de87368dd31ef437446c38f7a1b0a35bc7bd0d6d1cc63de87428e231cc438846f58e621bd22cdc7ad0b351e6e3d687aa8f0b1f143e147098f8a1c223bbc7c50f091cbe39787768e7b1cbc39e47998e5e1e6a3aec72f0eb91d2639787488efb1df43cc472d8efa1cb2392c77d0e491c0e3be87028ddb1df437646e38efa1b8a33bc7cb0ced1cd63e587348d931f2c364408d8f920232393c7c90e4d1b963e486e48c071eec30147b18f72180a34cc7b70c051a5e3d8860280b71a6402d46918d2e016a347c69100b51a06347805a801f1a04007467b8cf6003a33ec67d001d19e633c800e8cef19dc007476f8fbe1f443b784de8df3196437c43178cba0c5a18fc65d063d0c6632e8318863b197418e46638cae198a334c6570cd1199e32b8666a013195c80446738cb219ca26fc65b09bd135e32d84d689bb196c26e452b8a2a14aa858c04b21c9427602390b0a0f7011483d447b809611ea827c047209d4176024905ca057147481550578096415a33fc0470cfd41e62ef907882ab197c0aa449f842a127a820c221208107be02481ee83e301240f841f3809207ca0fbc04903ed0ece02583b2876f012c1db43b180960ec21d7c04b075d0ed602583b483eb01240fa44e58cbe1392271c65f09c50cae330832a89d3197c27444e18cbe1382273c65f09cd06e629181b886ff14841bf40b7808a02da05dc0450175156e28f855a8243011c0904123808e048a093c047024d049602381248173011405c40b3808a02ca05ac0450169028e01980a2823f011c08f45378a3a14da29dc51d0a75156628f85588aaf147c2ab45558a3e15522a9c51f0aa5072601b81c883a300dc0e841cd806e07320e7c037039d0e5e01c83968647198419143258cc20c92193c661064d0ca63308328a043195c81045398a3a14e229ec51d0a79409e32f909c9f4300dc7d044db8cbe136a33ac049204d023633a800e811702cc045808d0b6911761d9852106fa187a22dc45b08ba00a2875c5b10b5e024484250e985d2064417650e78bb21512872c37b0761438e022804904f9438651b84f91485437e2e281c1049540ce02584a49f47140c8194fa180c2006c0e64f879f463e1c2118fa08e37195c38d50dda00e1e0286dc5170bba190c86d50d98682436286dc1d50a8943662f085a18cae168286bc6290b82199632b86648e170adc125870b0de71eb4379501b8452406a833c20d0e2d168633290670b411d4e3d68752a10313d4335471ba1021c6a86ac65d04520cf418b50d3856e1e1e3c387ad0e1543460e08ea6a19f07ec76f50b7a16e016a866c26704da0caa865c05b216e02723c6c78d0f8a1d42864c7ad0f0d431e2ec85428d271ef4349805aa18b1d740d0872f0db1430e3c287c50fa543060a0807884d309a40f850bf8ec61afe3e486be8f671f443d9860290530cc419988288d2b1a5402d50bd8342429685286c2a1771d9435ac7cb0d6942e65488331157142de84f8690a16b1b540d450b381c20432858c143023d414e0cf869da0a61a72857c343164d41be5eb906f184542b614d829d16d51c3e3e2870ea15718b43dac7c50f6a180a383c7d10e0d1d9e3de8766a1531b44353c7c90d4d429e0d08767214b1ef436a50a3867a308a3b0c64109161d842a150a18eb2427e3e5869c8e9f427c27a874ea13f33a427c8cc6a1070cfc837c3411625209e1998331104d41b65bb8335155d32ce27a84f71965416626c870a8d2b1a5407d87a30d71404625e900380b641643b447db8ece1ef43ad478f808a0a0a36fc7bd0dbd1dfe4bf898100f11d7e06b80788eab052403c474f89ee32ea23dc45906fa0eba239c4730c1611ea391c37d06f211c2343c65d067e1a1a341c7c50ebd19c63bf87548cdb174c27a863d204518c606e80788b6f1cc439144d98f5a1e3a123c65d067e41ba047cbbf178e023c26c8246811f) (ReplayFast.packedGroup 6 0x38408552718abe329a933c51d0a3e2eb45d88565175d49969328f5b07863db2867d267219e3af26fdc13b026637ea937c2d903e549b635c80faa4d7031c92ac07f012d46c628e852322f533e628e851f19f246c46774deba4aa2ee2158c2b11bd60abc6ed42b185620acc75352699d920ac46ef5267840e080474d526587960f1c7a75263818e033c6c651a38d6a468a930c041007a36ba92fc085016d497692d8f0103fa3b7a92dc20b04023b0224ac3d3092949662cd87210639495e7b38cf38bce3bf2676c51d0a3e33b467a856919e547762dc91dca17f043485f84b6a4ab157c5df4bb78ac22eda929c0bf212d494635380a6a49f031c03f9053012d493628e852322f13dbe78c864f1edd492e7238e3b0566374a924c5271d01491e096810c8e731ce43625245808600fc71452438c1e186428f8521076212a2920c51d0a4648fe10d81cca47b1df434844958a3e148424a83b2a477427c04b5231806a48c291cc55f246f3af470182b31e3948d673a8e690566375a919c21103e148c60758087210945363ea87cd0f3640e48a685e882c305940b08028a45f174c319854ea007400c25b522d8e8a1da2915c1430932048a914c21303e5489e3b384b6a44b06bc0e45223854a08dc191510d8ab644342a945358a7a086c29a45298c4a14a21f5c3eb09c9144e30e85128f8716cc11b82390f85488622484dea43f18fc2a751e5a3ca1efa0e8c21903a141a635686cca06f40dc2759068a43b447433544ab8a2e12aa90dc5430ca20e6425784a2a20b175428b8565220948660a08124a42f1f543cd85e88a2713a41f88512a42b116425150818c7a4202909c5690ca14846157852aa41f1f843c28650a41b16dc3f2854ea04b18bc812520b89fe0552891c4ff22454826064828d012e427c37f47078e0e1f02903c54f0b2a0c5a902c65324071e143d452018c8e154a34cc59b0d3147fe10d81d0a3fb0a6434b51fb874241e427c87e30ea610a28fcc227062d47de2ae82850bd547d62ae90c6a3e70f9433651dd8ba618cc2b491dd0a9d479e8f387e2a3e31e0c3d35175a2ea1f828f7c5690a5647b432945298ad214a28f6c7830f8147ae803854e8f5f1bd43d751e98abe14a28f3c79b0bd54796803866aa3c718ac1988664a3c3405433551df82ce409a8eed0150bd11c4686d81d50f221c4416751db8182067a8ecc2b30385475e09180f181e603c430f51d58e921ac28e9c23103d2179413d51d1a3861a0220dc1430932048220ac41b0b461052862c0cf218a10ea8e7c2a5046e0ca28e6c0fd23970c0c38c86baa39315040ec51c7819e42d28e2c14104260b6418651c38d7e042a8e0c02b01961a02297c52f081e0e5a2a4c549076146fe02c805500a2429e85384b68d8f1d2436351bd86ee0e0a8d5d1ab0db546ee085800d03ad46e68d980faa36f114c0ae84e2a1cb0fac87251b58c0a184423a51b38e7a1af28d8c55f19e946be1e086928df7192c08e86fb202d0bbe32485e503da1552173c2ef0c260b9a8d6c13701c2121c08743058356013c02886ed0e321b8c0ed83050ac2071a8d5c6e503b145de0699176a35312fc88851a781c203ea8d2c5310399468e07e8009012d468615f81daa33f1264888519d85b60b4c30f519b838a1a8e37186a2a3331b7c34f8096a32f038c07d477b8d5a1dea250c4a1075d46461599190a32b002404c519381c203ec35986bf0f45464602b8059038e04048c7c6e30d75463616281ab03b5462603e9188a317427c354516781fa459c086518981521aa484f8098a30f021406980b48a8f401c81c8546a30b186c30782eca30719748c0859b0e421f8c2a351818bee17fc8bfc54f22fb407c18b517b842e07328bcc21903991a3601c868ca2ef021405151758f0a194a2c5c4f50b1545ce2c3854ea2e30394085516f87923db28b6cf5f1db215047b8516b88b6129a3e5c3cf0f9545a63c287e0a05f0e6424846618cc20a7c817515d853e45728b3c6b50d8145962f08672a2c71c2415c5161853e0d24192515f8d421ae28aec35504660caa337c6330cdd456e0f682f0a2b303bc090515785320b2a8aac29f06920c8a8a9c1c10c5a14aa8a8c2990f691c9619887aa866f0cdc392867ca29f18d43da514d8b1a0c728a5c0c7013945260e082b6a27b171c89e51478b82172457142738cc609cc33751458b2e135a8a1c0850051450631f86391a7941a62e39068a27f04fc08f513d8b922b023e8c5e30fa144ee11c8326a2731a5c3e65099a132067a89bc143024944d62c7866aa26711d4239862f072d44c625f912f88a211d2896c38b08e105be0b3816ea257059c8165129844e0a6c18e458b8c66188c2c551278fbe1f3c33151258b8218a4331512387d61382809c34b21e9162e80984d70b16164c33182730cd5444e398875aa1e70fac2e6839521e61424209502b8aa615642ce85e52056444c0f75121895e194288fc45308e144761398664a23717942a951198366072288bc167067205ba88ac0d704fd444e0d78536a2230de41d7510f88a211c2056c235015a09fa886c21503dd442e077904ea2131bdc26b510787061cf402d51058956440e32891018f121efa87fc7b30fbd43f604480b2a1f71f3c3e050f9844215fa87bc6250ac2194a87ac233064502ee04480ba8e071a44381828ea0d341a433447b9841a))) (q (q (ReplayFast.packedGroup 6 0xb5413f537f819e4a3a9bec5b90ad217a29bdc4310bd147c68f885e887d714040ae83eaa6f3165c3da53778c821ed29bac1d305e60ba29b9c6e30cf9471e34991c6837308c40f481b887f30fe42f651518c7245429b8c0d901454dbe2e5859aa6db03bc97450878baa421a9b5c5650bd51f0e11983268a271f0c2898328a6d334ec69385611a614d9e2b48d34a6cb1e6c2f651ef8b7247ba9b1c59d0b56104a9b0c5d70bd543d61aa90f4a6bf016c3ae843aa6bb15740dd8536a6b715a49ab535980960eb401447898f121e928adc14302413f9e324915a9f573fac7d584891fcd4d5e2b28d24a6ab011c022819ca6a7346c66f84f31a014d462798cfca69f09ec83d8282a69b056c192534b8c6a17442b285452202194a29ec53d0a6a07229a4c23306b20caa884d081089213d488487dea68f08841ea8584a68b43243cd852b047e17aa8fbc5e504f647dc2aa534381d20482823c23103ce06e223dc2ef0afa0f5423d904709cd4d062ca854e89cb1704314852a88c3110c0b084e309ca118422fc3f10051110e22f83ef09c111062218440a67f15a499ed175245d496632e9258a3cf174c2dc922f0ad2479a13bc5e505de07b42ae8276a67715f43bd82eea66f18b42b49334a24711648915205a40a17aa8f6c5c50c5a15a499a91ed22a54a062dc855f25024cda3ecc335044a0a1c81090df0deb1bd43ec511da23a153a99cd1e309961c9299bc55f21b547e614d832f23f14cd617c86390ca54aae09992aaa1e318bc87847c98c3a1f22806c6592019449e2dd9126a65716ec9955291840a4a42999c13b214d12761e7849ca0ab04cc82a51cd826a4732882c64122091176025845c8e970f943a5520d8c7e4832183c13d060d4c4e1e69312a17b039485e41dd8402077227ec08109f91ce61df8738a5d718cc9755331825a06828fdc13923b51c462ef91fa8c87190c38851a987ae46a28c0c58f2301416e14e905aa43f174c90f531f82824c7a25ec3cd09794c3609a930ca65f0f842c25297826a4a5a96ec0c525b94a8606292a0a54b0314952529d878e4a7294cc13125314cb6096924ea5ab04cc07d5189817e46228e4c2012391476610291d8a1ef18d487b52cf84364b52297c3df0a5d469610d91a4a56f04fc95b52cd84424b3a953c3db254d494610a92cc8a5316e4294454987aa1522255c5db095512861e884a08f7318ec3dc513d8b7644f28a3c5bb228d1e8e09587a28f2f18ec3cb4269842209a237ec0c3051e494437e525f81a6497a858c3d12161415e1e79056a41b0cfc9068246a0b7089c19f8316a01b145c806905aa24f449c90f532ba23a487a2c3c5870b1a45fa994c15b20fd4c9e324855a8eab08743aa53258bca155a25cc3df043e161225ac4b500ae12e2991c3c901a21a0229dc62f0a754c863ca8768a63f0b6c186531d88ce11bc30f50e78306439a1d1c483074648b691684b68747120c21083a2860f193c183531b8c8e156205cc18f01714c6601f81310d254c5e0d581c483d7012401481eb023d062e06b818b21cd4c56071813701f54c4e1069311827a1a4a25ec13d0c9e12f2987c0d521f94c361598100a617427c971530984b24a0a983c0d7016d4b9e06d92e6a077087c81d530581ba087c14a53038dba4aea980c46b03014bfe01381cc880b171c1f284eb08094bf60b1815f21094bee1f18404a5f3148428f86190c1e128c97bc3d107614bd65228a3909e62942140c0c1216909e614085ad04f14bce2eb8262a5e3145c2e8879ca5df2f64594857d18d91f963f29072a1eb0a7c87a51e98b7247a2976c5bb23c54bae311921c8f7708a43dd4fa38a0a3e8a888c12b234d127624e9110a5d3050416b811e89771da425d52e78822028a972c40125c701f497150258b9a40920eec25d03b94b8e05f8098a587108496152e18356075a009c0190026051c1ee8078a5bf414c04c52dd81024a8296dc18f230d4b663a4805aa5af009496b41dd8a82077296bc499075d4b5629981cca5a7043c968c6c7074d1ce61bb91ad0e720e127f1c3671fc54b3e0a4830c8e830e9c3a08384a59b15340f952cb8a9a4b261ea83b0a58f0f441d7477b87aa0eba27ec0c5084a1324054877b09f94b1603f8098a57304cc95c52c3877a0e8a85ec12d217a0432960c22100f14afe05f80a8a57b03c409042e38292411216ec2dd05c6187a95dc6d303514ae60709054a56f03a40c681209047114c271481f9046207c03c52b5808646ba959c011002e01e2958c3bd084210ea956c1872559468e84f91a2a55f04cc8cb52ad892e4562955c02d03521b4c36a86b525531a4c00380faa54f14cc1cb52a5884a02a2951c25d014d48961079224a543108c054529f84b2029a34ac02d0d294a761bb854107494a6e0c490fca2b3050c8ac47418e6a1d02137c6230cc9099e133826f0b694a66243810ca52f038c15980fc8a6314c40e552958286125c09052938d224a4638c8302a51f04b407290bd021542ee09b80fb217612da946c0ef21394a2e0fd81ab038d4a2611082190a6d464e0959192a50f033484c50558342415407d5285879e444281dc0dd20754a0e04080a68117064c04552818a561e0c3c5527f8112421293ec0470092461293dc04701de42140ac811ea4f30ac47518f05056a379a93bc0c11b8549d62f38e86972b15045ca52738256) (ReplayFast.packedGroup 6 0x18e419f87b3245e1f8438782cf0f0a1f8c3cd85d30cba2a3c45084d505f61ed2139c22d02960d7419f87b3245e1f8c2e984810c720a7432e8623265650f42dd912704e60c4c267859b201a05fc0be93af0a2a041c4148a87151229fc86380a10af10b261a98372845f04c485f422d853a0cfc3d9922f0fbe407418f82270b1a0d743e786390592188c8f1827314fe209432e829d067e48bc3f085990c721ed4224844d089e089c116822f0b1a1c3c16791dd0cee1d9418c855d218e2a1a18cd22f0fc21e143f1879b0ba618e42f48651267a0f2417e84b685930a7419f922f0fbe407418f82270592189c54742c9853a0cfc91787df203a0c7c113884f045a08bc2cc83190f7618e43f0870f059e1e1432e87b5089e113419b867d05f24cd43769395059215bc0ec42fb8a3614642c486390cf6023436b81a31cf60d9c1b48e731cde0bf417d828b282a15b43404337909e0cda1f7c02f26e64a2a167c041007e0b3a19bc853066d0d763d9835d0b760cfc91787df0f9e478ca1e8a8508a64e444df435d8f66120419f830f057e479c28e862f267e052c0bf817d275e0414a0d865f08a643cc905939109ce45dc2d185b30b560fc41f7928926e2028c1b9805d06ba00a413e81b703d2193430f533f867e48bc3ef901d053a0c7c1138adf08a64e444e951e7867e48bc3f091e727b650d45d951e78f0a2b9c99b8a8ea3bb0cfc91787e10f0a1f8c8648639053a197428a862523ce4cfc8ee852924261ed406882fd05f60f1422490028f671ecca118331287a2a2aa17c3c12131507e23a847909860e5a9a0c1af259d1ece19f9341067e1eca9a0c7df203a50bc57952898c5e041c944830ca1e743cc87242738b8e09ca3d9c639283d09ce275827321961ecc26887cd200e40e49a0543d8666508aa1ac625067e48bc3ef901d0fc6174c2df9434a877189c99a44d58bfa1354a1cc65d044e16fc2cd5437886e10e48015435a68a416a909c625242550ce3129344a863052c0cb542fa3f22f02a16cacd23f22e6aa15c15d278950761e6869289030cb4a118481065a2a3c113941d241950a6253864720ad509e1a9827aa84b114425f84a5094e1814323905708ed508e31c8623048d12063138480a843159425551ab835646ac0e353c58a02208a240c32d0c720cfc14e8603278a1e14387870905f24cd415c8655059603841e684812175507e917854f0bbe3362a0ec5df1735506e5d48adf27b634522cac5df09ee19ca2c3c5df09f219ca123c29d067e161c33282470b29506632385e50aa9505e037806d06190eae32383ab09454d069a0831ea82b17ac2f493230ca1504e0cb819906a6497aa08c5d30bbe28ca3ddc5e10f75503e0ac80b1033550360ab81190331411e04f815902fd116e32885e907d312bc823437f88b60fa41bf8028a817027c1f68416871b17341f4838d0051502632384a6a0d7174483554078aca1e5aa02c13f02450e361c68412a2af0be48ab5403811a47022cac5872239091e3e685952072091a900c5e5240147ae36881a28f671ecc2c4858f23d6198a995c5d326554d162b49344a8034d642ad53ff8b76198a9fec21d20954fee02380450329458e8b187d28af315e42bb8078a7f3146c73d93f7829a053c0d253dba7b648ba9fac22724194fce2b2863904ea1e149ce82c10ca5069633d86d70347068c02781a4a3ef08c48fb536f866a4472893c5d3224d45ce32e822707c64dba3d9c6570f661ed43ef87d322e54fc62b28542a7df18cc3d04243848642029f6c5d32101451632d866b0fc245143ef53eba03e48ba9f4c29b05794f9e1a0922e8f0f07048a9878705794f9614d863322ff0d042f0822922fd0ab629582ad0ca508f61a8823ca7c71ed43b884d6a7c3196428b85d90d314f7e81c8780a7bb08d414153db8fbe40748fc53d98da2069a9d2c3e727494f5e14f93d58672404a852d0a50221122e24587e0a7a717849755173a2e6198a9e8d25f03350dfe9ac838d06fd117e221845f09c105960b283f109d14e3628b938ca69b0ce49a650d98666089c2e490d8a2c3059c19c9160a0d715949ca906b0bd544e614d913923c54f3e2dc859aa79b084414a538985424e22282c15d02ab14140aa5343827e4d0a9e5c5e122394f263eb90caa28b1ed437b91448c07196430153c78ba616ec88e51eba3d61f329e2c71f2789180e8c086030f6a16dc9e2c7e1240d46062cc9180a787171434c47b1833a066404480b68ce319c43d853c195c6158457551fd8c7247f29dfc5170bb60f9c2cd514f8a2e453a9dec09302fd4eee35b875aa773082c84c53b7a07217fa9dac5af0c3d4ece1ad8276a7632d340f68d108bff16642ff8316a08f10bc28841e78542411c0f381b10b564d3a8fbc1e923ed1d6639a8758a75f00cc01a817aa75b0f2c84c53ab84660d6419353a9827242629d3c6e903b54e962f1859a8dd71bac36b53a38092012c2ad41d783ae1bac362536b8ba24daa9d0c14b20514e7e0ea825ea143428421d539d8ba2159431a8544a737059c90550a9a15206829ccc07f272f031c96f53958aca18d432945398b9a14e29c9c5d50bd54dde28b9376a5f710c497d539182ba1404271538f88b2187a9c6c5db0f3940a62819028a717009c1c6853ca7130a8c01453878c9215629c2c5d526f54e0e0f682e8a68f0bbc9a3857ca703)) (q (ReplayFast.packedGroup 6 0x73457a8bc3065e434285fc5b1015e4554639851d1a52147c699860f0c36148c57a84b124660ba2258c2f314c62f0c3128561065e0a6c85f423d8a3e14742bd40af8a3e14742bd851d1a52147c69980af14c649345e185611d7a070457a40af896202bc1e983d914ce1474694851f1a66183c30d8351047a0ba467e8cdb03960e847598f630a4e3d32258c51d1a5226844d2851f1a66186c53185611e3a3a5c7b8836f02723c041048a67047a33f4258928683c303bc93f40af934e268c30785a70b62186c0f091030cea0d3c175814300f20a4c13f80af14cd440e307861b06c60ba20f0c1e106a2299a0f0c4af0a3a34a428f8d330c1e186c17481d303c22d642ee8a630c6a18942b091030a89514657a832f17853ff628e8ffca89b0f7ca2352d7978e2ed42b08bbca27f1594530500b818e3ffe099819e9ffb114431786608ebf0f743af43578b761c72008c15b06ae0a7c08e934900ca004405b81948b1711242c548d5897e143c022804b0a16235447684af11b244fc46e84f311ca402c7cccfff1f32108c7fe513f8a160114023815d0ff943be1f187109643177c590500b89d6234447786230c6e177c84087e10f0a19442ae90c711c645a446f4d3d8b92402a66bc3d325ae48aa494c0fd001a071a0b6ccd7273605b2289c92d125200a20b6c16d19ae144c69dca3f09f228ca289c4f1134e268c289416d82da335a689d0ef0151335e6398c3d09f228542828c4a98df0b140ed4bbf81d244fa5aad41706e5144e0b383390a252bc60c2928c8e4715f4391933a94c7298c69e8b5518de51446898d3b15e2089c19985c919ae0f9c2ef865b289a2efc31586651f461f54a2dc5f70b35516619982270682513e2f085a096ab424c5aa8c1986724ca25aacd3d16aa34ea14ac21d05292d565aa8c190c7e17841a1944f15e22efca2bc5c926dd515627590caa8a70cd490e5451a856298aa27c62b177d51363ef87cf15e234ec8108bbea76b0f441d945f58bea19920f2c64103c9197e052842c89d3197c9da84e8a89747e480f8586a8930a1c1ae53cf8a2a4f3a9dbc65d0cca1f543e693b70df11dce28a85c10ee6435a38dc71b0639511e28f851d0b0145f686491268b431684a2385f522f9511e2a785ef0b41416e199905aa88b0cfc90f54438b761992903c63f240d0dee2ad855506f61dea886c22106190a968e78325064e183430982a70b4a16b411c853d221a0de40144237854a08dc195544183823aaa0f2c5db03c950fe1c7853ca87b401c2d45435810e00a29c7c65f271d0c2e1a7827b0526045418582e6a6f717549bd541b8a2a506a90dc635243516ce2d98412982b30540aa4c0594320d044f04b3d98b608b46024b35967a13e459a4bcda0be2f329bdc56926f550b612880c904952fc6620822d17e130561168c14a847306c1168c7097d708b45f5541b8b8a1f4238ac1390e2945a631993ef22d2484aa0acb4305de2fea9e4c34120e54f16588833f1649402e112900aa75f13dc51a46f984524e9221cc4f70df10a2614484390bd94e2e28a833328721f5486b53838ba641ca979c225050e4bca9bac55f09554dce0a584dea69b037422242478c7e091a960c7d30f0a1f5426c86350c421834302854526ea194a8bac60d0c0a4e0a38ac3030e2a42d27d1c5df09ee19aa615c3e7185531b64f0828713a531ae319917527dd31a62ea85d71675319e2b2855f1a55317e1e983b298ab041c2394c49841a426261dc62f072a105429a844094270f7c960415582aa284a615c5df22112f4e2e9910896f318f43d0415598d605546364ab189e642520aacc3b02aa31242ef84f90c7a19ac3ef87cf15612c86319866a8cc7157489345378c5e14da0aacc6718d616ec6368c6718d6055459087b717a6417c31f866318d105561a98c6b18be2c840aa8ab196f24084558415598da1edc5e9863f097e319c3ea87cd0f36401c3d0815518aa13dc61d41558a06448c6158c3b1f4614440aa835d0b6616ac858828504fe060c2524c5f98d631a46338c6d0c66198c82f8bd30f6f12fc22887b68cc7188c281934d0fc61f843ef879b0f0a1f3c331845b0aba15a462f8451218e30ac275939118a94d3663385d318d94cfe8b49080a3771b0c37491baa66b01f4053532b87b200e402280d50ea905b60b693c4a6131a249e450b7a16e49aa944c4f3206d479e0708694a3bb0f942cd51ab83f646aa8e8c5cd27150c1e1068306a2cf030c98450f38c5e43ca2c3c63d0b0d454e1a6934ca24f17148a941b3836645e286ac04123a1434e0378584a17f17148a981c121a5421e2b08d289513145c34c4853867a278a3b8c7710eea1ed42db8599063920962c491e28f670cbc57d406d80ea01b2247c043007e123a326c5d519c101b603684448c070cf458345a394be1594532457988623a1226ac29d21a905760ae8196899f03848b3448184520c5a1aec5bd210d0cde1e6900286330de41cb42fb8ba617a2167c5bd158909ce31790c7072a15748908470845b0a7431c833f0f6648bc3f0870f059e1e1438484810cba0d74116814b029e053413982f90c4e4cdc9ed9335059619542b7856d045e112430191510662146428d884f0cfa05f437180f9038a0aea139c35d0f6609cc17d85f1067e48bc3ef901d0fc6174c547943907ce50b217dc27306ba08b40a6814f053a) (ReplayFast.packedGroup 6 0xda45ec832f16d90da6057851d10b23042158c0af183a02bc611851f182e1474608855f06d20ac431a8c2086d308f478080a9067602bc2d385b104f63b7c12b8b14856302bc28f8c170ba21474608855f03a640fc2a282b10f160cb4a3740a9815e1474054851f184215ec1b442b1815e14741588c1090b343445b64369815e147c0548c170a3a30442b08c231196233c43e8f491e3a0d8c1b48f391e023a5c10480cd24922f64198871485632a949a28b6c81530ac41b780a88f1f147c291821103e50d6642c80490b4e16c41ac878f10b129e67738ec090b3186c9a440a994f221f4057851f0a461484054835310b23c1c7758ded03e640fca3180771d560ec40178f3f1cfa010c1e08e4f82724a1a054c9f701520ac428e8523067231940e78ab903820d8c75540eb806a148c290808901d600a26f6c5a70b6209ec3458f4881530ac4054887d0a3a148c0e78f2106c63bac6f68eab1f9205dc0b98d831c9e3ca6120807f24113c861588f2106c63d22790c51d14f202bc345885913aa4f7c52d4a79815229e428e8b5105620ce45948b07290a4f7a773c2c51c2d392e0c680f69b772d440e08a788d17147c291821503e50ac6054868b21720ac4790479181820bd685480a685630ac4583835313ed0ac643e8f050f2202bc28f852305ea0ac476481f303ee09c481e903f042a36ec7738ea724f23ce47948e4b246235fc120807d24113ca628e80810dfa157c1a98a5a856321f478282f7015e147429182c51c3e3ca48fd8073027e07341584f2990fa3c1428e851f0a46148407482b12482073479c80770a820ec479451fb823e06140c68e4b1cf236ec06090dba1524a0a3c8c04700921e4285cc0a91a4b16c430d87b3202651a419447b3a17231e43d98bc895df384c71985411c5121662d385b1284d1a2e28f8d3901522d4c345851f15de14746928523039e43445de468b8a3e186c809948b02a909960e08ea2815302a428f8523015e094c0fb851d04ca0754766836906c61a2c6328c7928da18a40dd928118e51a2e7648ec10b62186c194868b1ae6091442c468b9d9221f4762851d0a461a2c0e78a91047e3a6a345c17124d10996054851f132e264c0aa82650d151e4670f82c51d911a2e28f851d1a4a148c5de8aef039e5102321c5b10c360da41b7832284cb0d8c92440a9a10e52348438229053a147c29180af04a607dc43e85dd03aa190c86d8edf1d8a3b343c5879106d240743458ec11cda0c7c13280cd01ca47ec04086d10d4e1afc0549247074249d4769548d8a3a147c6928aef27be2ef2a36ce9b0a3a51b4764487da10e21f2a45c33315dd522619e947782aa0754594487d8c360db42d883670646169c1b880af245209eca3b8edf1e723c047a4825716522c5443e8311058e3994719814124f5521628e851f16a62d642af8b50a46752147415087a466147428f8a63210e34ca8b7d16f079a0f2c7b2516fa2de3dc2a43c3c1077e3dc2a42ce6d0a823a5aa41c3c7079a3d4aa40ceaf25163b42914c51f0a4648a2a3fc51f0a420ec29a4d47b269151f6467899703aa2202261c4c31d2d51ee0b4816b210949262d8861b2491180e3018b80a8f3308c5b6833117b151de28f80af044214742c0807506194f7e89393df23f151d61f09473843e511aa38cd8708023d3aa37c7cf21ad51b685c8c85990a2f2285cd0b9066a0ccc5c0546b8a3a147c11083db0b0151a643e888125f94cb66cb8e33265a3992a33cd6b1ce20904734485990ba216497e5465842a07c2a31c20504123a7a6f6ceab1e0e0acc6f654619d8a1504787545f88220e5aa2ec51f0a4212641d953978cea0ba29a2c33521a1492697e8328a30b183c30d851f0a460bac1349184898749247344349831a43aa057c0af24664d1411e93970986183c30d851d06920ba40e58c851d790d26261834918f20d8c261823d272e1ecc79c54519d7a09046cb539789862f229a2c4c31792147c28e857b015e48cc9268ebd0986321669781c115f5130e05785b10a3a147c261857b246632149a291551e720cc419a8ab8a68b0db42614c85a466147c28e857b05e616ec5da8bbd178e18a42e8939506da1f1c79c93451521130e05782bf24fa130c11e8c8528a23c747019239246e3af410291cd01be038c8428e6502b227da91cc51d0a46073a642c51d0a3e00dc453897f2472264a261c51d0a3e15ec01a927d020a4214a288f1d1d2e04e4261807b07e6027c9cb8d96898704e428e85230a42130c1cb807707720f3c1eb81cd1ec63db475e8043019e00bc102909889873dd430c851f0a4218242388f5b097e130c287850b07663db47bb8f6307f610846425451a46602ba26dc5230a42136a94ac18f252933562e885d519a94d5e0698078a5930a6c19882b699e733cc7ba527f842a19d293ac51f0a424b22919c51f2465136e0b084daa4af05cc082817721d548ce91985690abe34da919c51d0a3e4d5c69651038c1e186c136826b05d142fe92b8f74a16f3a5c93a8e70934b0b8413f49a18c3218242b1c3d908e912c67408d871ca6031c09990b68523002496a40af8a3a34a428f8d33057e16c4057915518e608f4148856309622bd22b1c51d1a5226844d2851f1a6651447828e791dce3ce41068139019a15842b1871685230a441b490be852316c4057915518e6147469485230522)))) (q (q (q (ReplayFast.packedGroup 6 0x3abc159929701fa394c06f81e10306019c9879103023d0d960c490d106c91c66108826b0ce90d960c48f4f061202ec7858135005a425c0218041007a3d347688dbf06ca01dc1e983d50cea3d4c7ad826b0c9e3bbc2f38a6286cb00b40c48f4f061202ec7858135212e010ca3f8f4c86130ee41e483bd134a3d4a0c4c1891ca6038c05d8f0b026a1bfc07e86b50da63a041848dbb1ddd0c2605d91b10312394c0718f0b026a1bfc07e86bb0e321ae437083650a3e473418482bf047a1e3c7ad9481176f15a45db470380fe032404b46ff81763c2c28e85230566133e0e78eae83133a0405d8f0b026a03e40c480cd018e03047778d871b7e46c40198175008a062c0f092791eae389462f84ce831302ec78581350312067a1b2c51d0a3e07e41068f5b07be15fa0c4c0bb1e161b540c48eaf01763c2c8d88eef041204d4016851d0a3e148c2909241039a3d6c03b92b51e51062636986b5261902ee28f80bb03123bbc74081331b761b541b290411eb50d960c48eef04163a04066813306ca00b481e86928d5b082c95a428f80fa025a0c4c189051e1ad428e85230d5a361c019808722f605d47578f25056a3a0409980fd01be038484280471c491ab687e86ad051e49347578e810266468c12486fe8d5b493475782b50dfd12c6136929a831306247404365808236cc9148ed08313394c14786b5255d02ee07c802d0c32186c29185211e9e1ab41b28ed1008243447828eef03fa3a0409991791e7a1c0c12982591b7e011405d81890066034c04280291c9602ca0c4c0bb06ca3b447828eef03fa0104356802d1b0e3c8425840bb9e0a3bbc1b28ed1005a010486881fd1d0204cc7a786ad22f23cf438182591b7e094c0c480ba8e073d3c85c86ad0e0545e60fe804104ae42e43814f218a3a148c12091791d5d3c1674083651da2434402086ad005a04cc8d88eaf03f64262764c2b501f91bfe1b58f2486cb1ab47a782130cea0d9406880c51dde09ac6df46ad87721bfa1b2c36524520b64712812b1b660afc01690970d8a49ca1b2c2130cea094c28e852306ca1b143568ec91dde09ac6df80ab084645ec7a68eaf24ea081c7ad4ec984063c82147c6c1051e0d967649228851f00b47688041051e38940958f05207a1a3c1b290d1a10e3d3a1b2c28f1c4a03848688364a1fb031c74050d18d820f741e88f5325323d32843c0cf1d010d96768828f1c4a04ac782802d00821b0481e868f0c1e186c30a851f0c12421c7a9924308ba3d341b291aca10f3b441478e2502563c1401680410d8240f4347908718be14247ab508781c204ac0878365858e3cf41b290871ddd40f628f852107721bfc7738f5b07823ca61d88f4c9dcf0884a2646ff8a3a147c37f4d25817e4cd2147c28f1e7a34941b28eee9a4b421c76881fd1da20104016851d0a3e3ca434783b91dcd1bfe87c9264851f3b4481e8ed10dfe0dc477781fd1a4a3d3c068828f2173147428f85e70af63d6a692ced106e23bbc0fe8041005a147c8208f5b1a4a3ca43479087819a3a0281ec25706e23bba80cc18321f93f2606781a09e5304cc7404f21a49a3aba782c1fb03fa3bae75791b11ddd3b9e69290f91eb5317e23e851f0a4212142448f5318be3d32764c2d9057e49cc7124db3808200fc76882d91c4934961dc948307822696a2e8f4c90fb1a9c99a485382724142301c07d0a3e148495292bf1e9e109c97b8f4c86d3037c72980e301ca37c47128035008e43aa1acc15921090d16316862b15cd0c8e78e8ebd055e3ce217bc5a70b621a2c4d2927e856303040668db284cb00d492b40af8ac2157c53140a98a3a147c29180af01520ac442981cf0646094c1b483450e4e1b4443e8d250c0607cc3c7806906b22e046328ab904ca0bdc0e08e9f1cd236ee066819e9a4b0c8c129832d1a4921f61b4832310a60ac4054833b10fa169c2d8861b03a60b1c160828304ca386c0c1832a86d30c8c15880a9067621f42d385b1061e1ecc1b481d3058209ec1b78f0486d30c3c3d980a906760c8c7758853015e169c2d8851f0a46148430181f30d161e3c03b806904fe02c401483b11dce0c3c43e80a90f6602bc301878f06d20cec1b943698a3a02a419d83231dd61484291851f015e0c3c3d9860303e601a442985a70b621e3c13f80b10052094c0e782b110fa055c843851f0a4607cc0fc878f0d1648dc780817706d1180e19180a90676169c2d8827b06de3b22191c5230a3a073c15880a9015e147c0fb8f211d360c8c187833d1b76180a790c5230a3a073c15880a910fa0b047518f210a3e02bca3e8853056202a419d85b10c3652240ea832b132651ea191c3230a3e148c05781f70a3a073c15880a91d360ce43018f2903822ae2191c51f0a4602bc0fb82b101520cec2d8861b06461ecca3b8ec89e53319419e8b509dcf214c15880a910fa147c5de8b9d1dce3c747b182c3074238cc08c8ba29dcf147428f92d690a7147405482b11e52296c19d887d015e27dc50d88531dce27540e08ea305f229aa794c0a9067616c430d90189e4336ec5834eeb8b4e16c4022804905053b9e2d385b10a3e40fc8d8827a86d30da47328f291b2d37b61209208982f17ac838944290b30b1c70d426595721474632887d0a46073c1328b808a8b3c741608ede86d33a8c75e82c10d163a6a158c0af05622a948d8836f0c86) (ReplayFast.packedGroup 6 0xf5c1cb83f31d1e035c7348207007216bc30c846b03123a2c04d8e3709ce39d403f81450f8a026482281310d3e39b49198e0b0dd206ac0ec8adb04a6132405c8e9281ff3a5c91c8e69040e00bc02280390a3e148c74383cb01fe11ac74584b11ce242dc49380d1108e4c6470580e9210a0214a338aeb1502084c9374a818a3a167c2909233079e502c1cb484781a2011401c875b1d1e041421f9085080202146b544b181fe11ac7458e871d2e011401c851f0a46148438c8e6d0962032c6b58085005203a470583711cea461432782c51826415c91944b1a4721c6407f8e6d008211ac7458e971d0e0f2c7348207005e12c484b876906e212f473a44b188d63a2c09e83711ce903fe74b8e870796375c07f8d6b0196211c2588135026e39d49958e8a896348e473487191cda010474b8207005e00e434786b50962465c71b44b18e3239b406a80450a46148404481e10052382c06f90d5058e12c473e48479d0e03fc6b580cb1bae3a5c1e592391cd2081c0228039216e519c423817b03c2180c70540ff9bae011401c851d0a46148406980850052037c5408135026e39d474583d926560e5c73890b701fd2a0602285210a4600e4042802901be375c7438e97247239a430c8609159a034473887191cda06ac92f825304da317c65f80fd0d661b948e48a811d0532fe1b8923498bf39f473487191cda037c6eb86190c36382c07b82c702ea470c73c86b31d912b3674b92391cd2081c74383cb159a011429085230072021401480df0d2a375a566c6190c12010c01f8e831c162a061e7945d08e9249e73a8e970c9e42dc53146fd808a00e42d7851d0b3e14841ec8149072e4d5c20b46e181921f1204dc51d0a420f5c1cb83f3049235ac30c86091d1611d40c48e3700fe026c34f876709791a862358dd70a3a14841cb83f31ad600e437e86b90d421b8404e809b0192002c73891d9265639d237ecdd7008a444470581e102f51b26110904a8aeb09241eb9473025235ac73880c90a3a14841cb83f308d63b9c6eb8e75026a027434f86b70202490491a41298a3a148c91f946681ff0fcc7438e970796147428f80d1041610fc3ad86b70e8603fc07d9111025204d470580791cea51741098219246639a468f857503824f020eec51f1bd6499a0b0c00d03ba0582357cf6d08463d8a352c33f01510bde03e86fc83bb147c82b8e830846109c7438e930a3a14841eb839707e609246b592e30d3e1adc30c860903ba375c23a817b22224ab470541dd849235ac05f802b07ae00e428e852308d63a2c1df81dd1c164c640fc81cd1cd2511c1038e9683bb041408386e91ad602fc01580a50a3a148c023908521d6056493d81cf03ba0afc7348e9728e60bdc7388e6d040609649704161801a147c0b090571d050d660ab83588cd333345648333187113f682b8f5c82c300340b084fc8c0704ac8f345818dda1aba2b1c3bf262113f628e85211d0e0f5c12483971ad60fcc8c4449585b248a20eec3c10dd200f430c8609095e4c4c23a8e75249a39a410393191c1603a45df92e9057e0b6473e81dd1cd905860b08e8e87ff0ccc33443b3959a0cc4554416187320ef400683b302c10fde5b88b9b06662a020e1c6190a3a14843048563072d058671b8161018a35ac03e8401214202620b0c03902c224d40e18157146d05860758e0b02e2375c06285230a420ffc0b083f709d644449dd843a87ff147428f806300c20124493858124650fde48f81c302ae28b21d9c6190b5e052c2738081077a031428e852107660fcc1cb83db25421ac43ae843d07fe13ac28e851f199a0fdc66943ff8a3a147c65f8cc107ef157c74b43b3877a031421d87570d4e4b721b4c51f20ad0c4e2ec921c8493147429083d728bd054e1a080a881d7011c07781c2817718643048474801b3a041248f5702a6394c0758dbf001a37c4060817302e23c946c380bb00fa180c8c58096849300346f881531ca605c412441538766142c1d9850f1eaa03ac6df8f5709920da430c85af0296139c040800d1be2167c28f8f4f08264a9421284fd0d5228b463e8cc10bb21b240cd817707fe0fdc0a9833b1e4a0c4c80643699eaa361c075814b06d236fc04082491eae1324301906902a109266c380eb1b7e0ecc7aa8509092a3d3ca388f4d08464622075c3b301d6142c7ab40eb9c963d3c84382491c4a317c022800d1be203ac72990bd1d0109267258f4f008a00346f883b31eaa00d40748249210a3d5c03d80851b0e51c406580990d4a1d749588f4d07a65172725c50f076536ce35f91ea934b489c34f46ff808e012c25444cf818e42f21d9c6190c1211c21b2c04522850c260749084849303a494a4245831e12a20c4c04501d5043e28f8521276902ee12482451dd5003600680bb1e1608241028eea801b062405d8f0b026a003471280e10dfe03f486880e1007e3d3c05d8f0b026a00b428f85210d661ae435f9097077249941de8f4d076611f408782bf058a1a2c768400d83123d3c05d8f0b026a00b4023830906ca1ae4843800d1b7e00f4347909f24723abc159929701fa394c06f81c31b0e4b8ca388f548387148c29080332869003628e8523099e0d9435c89a51dde06247a790870612011c05d8f0b026a00b4159929701fa394c003800d03c21a3c01986dd1b0e09040e149a5808e02ec78581352362)) (q (ReplayFast.packedGroup 6 0x371c6ad9343079a026423e89a4861714840068039008e14741eb839707e6092404d851f21d6035c82b8079064607e428e830b03961b8484c80431caa4e646c5430b8c1e186c174924d0dc21da484c4265808e49ec08f812321d6063c97c41cf808e00340828107049200e40e7927b0692047a0e7c047001a0f5c08282490072183c2d386190b62147c15f82d705c2073c8759057256e128c18580b8839f06246e58dc71ab636dc93083cd0056193c83340ad801a02ec1eb86190c1211d408285210a4600e40e68047005201ec28e839707e6041c124809b0a3e029413290eb208e49ec0e7934308fa02b41d9905706450ece37080c1007a0ecc971869f0d361a4c353813b0aea4db416c8f4525463b62056c0470b4e07e4867867500f20b8406e80ac87671b846cb8d911ade04ec35041cd8176147429181cd039e026c060851f001a0f5c92187cb0646077492282490dc20ecc6cb8d911ac6362c6b784870d43081c80143b3801a0924370809b0182147429083d7072e0fcc03e92e30d3e1a6c34986a70cea094c05341cd8a3e003405d83d724861f2c30c860908ea041408382490136147429183b30312073c0e643b38136003412483d70c32182423a851f24861f2c19186a1007214741d981cd1f4243aa1d9c09b018e00ac28f800d07ae490c3e592450072011406b807903f20eca350cd5b1b22358c6c58189090e03fc6b344db819a031c6bb43b383ba4262191d4871ebe0f347b141dd827604b471741cd8dc249146e58dc71b56356c6cf8dc1079a04ec10380c70253121c80140bb813600348b78391039a04a425888590176371c6d58323108d02ee04d800d0722073409480390a3a167c2918521017604ec6fd812d1eca3ae471780e9008e00a426d81dd28160f3c7af925708463cbc92486690e2e07041d940bb90b2026c0068391039a04a425880bb22de1a84493820704160dc474f4927801a0e440e68927007a426404d4927805e08bc37081711c75216604d8129096200341c881cd22de372c7b88ebd007a04ec01781a10da21b543538693219e19d4024825303ba02ac1e786ae908f04ec01788468ed3010c0208ed2825302ec022800d007218643048475020a0624842836d010a05fa05dc00d0722073409480ba872301dc03081dc839b147429181cc8177026c258857522de003405d8dcb1b6e36ac106802f21320c8e021803b1b820f3c0ee40bb8176026c258857522de00f43508859064639747328e3b041a00bc84b876909790c8e8b7809b0aea12c405d86a110b20e4401e817302e20c8c3708c4890b300f47898f191e3a391c751820702e200bc3478d7b213e4b922bac13b02723c5a1c8c03d0176026c258916f001a00e42d7851d0b3e1484350857502e605c420b839700c60f3c26d92fd0dc20e4438b86af108f081c84c471797060fdc5cd8b9309d63cca1c8ceb51d660e4475346e1805e00ac6b746a1807a026c006851f21b6068412986d10dae1a9c82b8675212e00bc75a92dd1d6519d60fc8675219d15d601e8e651c8e38ec106802f213112c606792768723108c1fb42eb9b3637d46fb827188464312117c02d005e376a094c00d008a07744d08189001a01140ee807706d200e404d860f0c36147c2918521020a00a4117812903e207cc13882ea825302140bf852300ee14740e690cf0d4204a499694511e0104a6307861b05da1864254916f0a3a0e440948cf919da15845fb41298c1e186c176851d0a3e04a45318c130abe30321c8c60f0206491430c84a90a3e0e441b18575027229e425882f9019a261484c46a1810a0dbc0bf45759d8a216478344b1a2da2bbc24382c31e7d04a609484b10c9e3c3c2438e1a89633d949bf8e2e8723040c67c8ced05f25182117c189008a1484291800d00720414014808502fe01ec0ee8077072201d41b4822f031e2efc9a1847d06c60afc291851d039a183c8b7809b0c36147c174871903e2094c25886e10e2e1a842ba80af14411c5e7b78cf314c51b866c68ef51d6a082c6f646a1819e10046c58d911af635bc021813d041a193c01787168aeb147428f8ca5194e15a464e44b19ee23c046cb8ebd237e37b2117c60f0c32186c251934302464adca07939683bb00e430c851d0b3e1484304839708ea502c082908482c338cc1e08e2882533974732864f1c8d040e28f9267176e077207fc0e5045d026e0b0800d0c3218246d3809b07b603fca39946b020615d423a4103801a05846d380ff01360f6ca238e751ce2082474380d11bae04d401685210a3a0f6c1cb8045007216bc2cf8523042a086c7368e69246a01040818e8b082e021401480df01fa1ae435d909725224124162945d1c15040e25780ba81ff1474290809b07b60e5c02280390b5e167c291846b1d1603fc74384170792034c042802901be03a40818e0b0d1a490409881f90442085410f8e691cea39b4738802f058a034486a40ff8a42147404d846b1d160f6c1cb83f30a3e092482b904128e635ac2bf8e831cea39c409481f900860efc09e86e08137011407f83d701ae12c435093fd08d63a2c28f905709621c6491992391cd23a5c28e8e750c9e026c69081c117711a8607f86190c12143c23a44b187ae092491c8e690c321824a3384b10d4211d2258c2491ad639c4064923928ce3a5c28f90571d060f04021851d0a42) (ReplayFast.packedGroup 6 0x34056846b03860fcc04d81031bc603346fa81251bee0ef40b0843f0eba1b640d1416182060034056846b1bc6147428f85e70af6380a092c09b02060034056846b1bc603340e183f30a3a148c1248d5f024a380c7738de7027206a4369909f013a090491f8dda824b0034056846b0492357c04d81031bc603340e183f307b200e40b08de70292073c0928ddf01ae366c971825910fa1a6a0b0c3c102060034056846b1bc6082c1248d5f0056026c0218e4e824b0f04081800d015a11ac6f1820b0492357c04d8043019a070c1f98039029204946cd80450ebe08646ed82410f8a05ec09681e11b9d049600680ad08d60f640a48039208a377c2a08d5f0206378c0e183f30b4e16c428f80a525c6096413e869f10da1ba403c91c9043206ac6ed4103801a02b423581c307b200e42d7859f024a105c06e94730206380c1388df502c208341008de705c6377a0b0c09b02060034056846b02c2379c09c81251abe031c01583d928e6380c021942e82c3026c092800d015a11ac0818d5f018e00ac1ec859f038616bc20b94731c0603741f9803926561d546cd80470076012c9718dcf1bea1a7c09691ae8207003405683d9024a51cc04d8161018e03046cb8d5b265646c46bd8d6f0566040a0b0c16105d6026a0b0c00d024a147c1c8835902c2415c6c5416187220d64182809b0266003405683d908d6070ca3983f3007208bc04c807b000a002434a92b902c2011ca2e908501de39520b0c51f20ae05821c8c00d015a0f6423581c3024a51cc1f9809b0072365c11792e31cca372c02281e106d34ae471943598086026c099802d0b3e0034056846b038616bc092841701ba0fcc1ec803907820c14301868f0d2a1ad400480991ac646c40238d6f0eaa4c346bd43058b3e0034056846b038616bc092841701ba0f6401c820d040e08041828d7b05c635ca182c00d015a0f6423581c328e60fcc97191b1219e1c646d542eb8266414a138c369001908be06392af22be4b12092c2eb02ea0364291851d22f6003412480ad08d6070c1f983d9013600e430c861b045e033c2588f671bee3ad472c8045010a1c6499592af210a3b5478986bb0d7a03dc159872f028613b403c84c9043e3dac7b68497031e0c1415f8124845f0bac0ba800d049202b423581c307e6026c1388df71ba608bc6cd83590d621a9c3ae86d10342015c21d8369084637d21acc00d015a11ac28f92dd20ae37d2117c5230a3a45ec00680ad08d609c46ed82491bee0bac0ba822f07b2026c01c86190c3601140428719265642146ef8de701ee01040fd813928ba37d4191c3bd238d09c6006809b007209c40228085210a037c82a427185d605d406c85230a3a45ec0068249015a0f6404d803904e21d541c8832306b2381c291851d22f60034056846b01b200e41ec875505d605d492582491cb2147c0a1945d00f2087c1088e3f1caa39942118b9486b3038c82a4323813604cc00680ad07b236dc6d18dc31b56367c102945d1b82010c1de826484e3026c099804700960d6495c800d015a11ac0e183f3013638a46cf83bd04e10bae06c85230a3a45ec0068249015a0f6404d803905d60c8c99587550962011c0258359072238a46cf8e0f1c3e108c15a888887234ae404d4359813612c495c8e2a86930ef484b4323801a02b4175809b0266148c28e917b08d649e4080830b8d6a0c2636981a285d70034056846b0a4614748bd822f01b209241ec809b007237dc06782eb008e050ca2e875500f237d46f381f900860ef49d442eb81360034056846b049237dc06785230a3a45ec6ed8dcf05d6461493c8de70f1e08146ef82c50e290bae04d812d001a02b423582491bee03640e183f307b200e49958755009637d41de82ea85ab1474291925d22f6433a132c0e30d290776110868c839f169c2d8851f0a46084c0f881f3208a0b5406e9114839b011c18441298c5a1e1a05dc3c908761f6c25b40ad801a02b41ed80bb04920e44a2340bb815a1864290800d0a3a49043048475020a041c1ed8397013616bc2cf84170dc251cc26d80bb039a3be474f813b039e1a2c09481fb1d81073e00683db0a3a147c87c81ce82530f6ca398ef90072147c34582651d82490c70b80410f9604a477941cf801a0f6c28e8521072e51cc04d84db020a0fcc01c852324fa00a403d92de839b02ec04d80ad001a0f6c28e8521072e51cc26d86190c1211d408283f30072148c0e68047005201ec04c909f0da651ac2ba81a8839b003405683db0a3a14841cb9241061602ec04d947309b61b841f9851f248607743e581cf1d7209040e6430b8a3a147c0fc857e839f49140e682411c1e04a475941cda0a6027205dc0ad01763642094c3bf025102ee00683db28e635dc9208d6f04061b8404d813b001a0f6ca3984db0a3e415c6c58043213502b604d800d0072183c30c861b0a3e182405d83d7049211d40838105039a011c0568265039e02f406680c700f2356c6bb90570e3208741749103256e02e425141cf801a00e405d82490c3218241eb8475020e04140e68265057e14842918047005201ec28e839707e6026c28f81cf00aa04ec2ba8d91249a0b6482b80991d723b648b6869f03564e9a0e7c00d007202ec12486190c120f5c23a8107020a073413280ad0a42148c023802900f614741cb83f3039e0c2c0c483591b96))) (q (q (ReplayFast.packedGroup 6 0x13c05680131ce2030c05ccda7020a0212056c00d070218643048478810b00cc291852106c9013e04280c9017e032c009800d070216bc2cf851f009e02b405c810f0a12382c6d38e711d063a3c74981030e321224201923308323222056ce870c1e186428481c30959013e04280cb0026183c30c804f0952070c743404f810a004c05681251d16382c06480bf0026013c029800d1b4e39c474181030e320ddc2439233245a0e9a092c0850173032c0098e86815b147c29083b681530f4c1d840859ad6004e029800d018e0304056801324c6356c08187191b2e35cc0e18d8b06ee15040428d630152359c07280b9074e1b1c92340b98386362c24484871b2614246c840a9801a070c6c583770312062c6af8d9309124b443d14085818e004c05692630206365c0608d5b0e3235cc0e18d8b0a8202a402281e1010902a6006851d0a3e00dc0928972810b004c06380ad0182356c38c8d7324c6040c6cb81c31b161504022800d0c1e18642d8861b0a3a147c6b38085006a04fc0548d7f065205541888d8304da063495b80b909461d7c10b8a53024b149c6b740a9810a00d40e68013018e02b40608d5b0e3235cc93181031b2e070c6c58541001a46c46b7852706c216c430d851d0a3e360c195815514a602c40a98b4e810b031c0098d67015a03046ad87191ae6498c0818d970386362c2a08045017a00342d8861b0a3a147c8d88d6f0a4e02144b98161210a360c195815514a6045c3528c08810b004c06380ad0182356c38c8d731ade06ac00692630206365c2938d5f01c6070c6c5854106ee013402980310a3a147c03d800f0cf6294c3a486cd031e4a741d3815109e6364a009c0bd002612c4042800d070216bc2cf84130145004e29180ad0a3a45ec060800d0a3e040c0098dcb1b56149c0e18dc10152371c0e780490f1e09a415f81d7092a36dc092864f1996295c1d0811d19dd075e6e38dc1001a183c30c851d1b3e12a424387391b3628f49188194839f030400980a90386370400680ad0206372c291851d22f636ac2938daf0a820dc4092cdc71b96147428f8db70c9e3482054c0c10026070c6e0800d015a040c6e585230a3a45ec6d58527006602f428f83dd024a367c0548daf0a8225d43aa91851b6e0b14604412587ba00340608013038637041bb80ad0206372c291851d22f636ac293803300a602f402381430eaa01e46db82111b5e150407e873b070903f60d5805300a21bb4371877d03b64a2c17c8572815301243c787552309004e00980ad008a00cc042908502ae41ea009c0450066021484280ad0e32040c291851d22f6013405e861b0a3e004c05b825304da1eb407e81c3024a02a474d8e3b1d663aac2a0815506220dbc753412581be00342d786190a3e381c7078e131c522bbc0d583772392055427381250dcd070e28f852125ed02a600680fd0a4e0214056907b008a00cc84287190c1e186430d851d0a3e18240e692db023213a408780a9038637fc6ef8df51966150468241c3801a149c0228033010a421406f804f00a602f405183f323720e2400640fd815a021405e80b704da094c00980450066421406f87190206148c28e917b009e01447198edf1d7a3d240e68e03038603f435986e525c20dc42a241c39c06148c28e917b1d7a0ad491b836b1e7105860c6826d0165049600680310a3a147c0d585270cee053c682410387be51ca009c085017a02dc0568085008a00cc84286190c36042407b826d1b66037c0568719008a013c05e9247021611f40878013058e0b1479f8f07253208740a2875f1e89004e06f8ecd1da60b0c94c8ec51db2087400940eb83ae042a056c4db056201140198085210a00341c086190c12041423c409b86164aba006c09b024a04cc0168103001a02b423581c307e603ac12484db03e609c40e786d30daa05846bb86ad1b15073e04d800d01d6092408184db039d07ce04d800d01d6092408184db024a04cc11781f32576026c00680ad08d6040c26d81250266070c1f986b502c204046bd82b3248235ba0f9c09b001a02b423580eb0492040c26d81250266070c1f981f2845f026c00680ad08d603ac124810309b6049409981c307e63b9c0f9cd9703e34aec0b0d09f0d6a0a4404c40eb82060034056846b038616bc2cf841702c208f40f881f31eda3c0407582091e3907ce0f88103045e07cc106820b1dc508be006851f07960f0427e41f382c20494955809a83e3167c11e8161001a02b423581c30b5e105c11781f105c603ae1758043077a03aa0f8c103015a00342d385b10a3e148c0fc925d0dfa07cc9c081f081d7026c092813304ca180c73280eb1c650b8e1178305077a010c05681490b3e040c11e8161001a11ac0e185af082e026c092813307e60f6401c80a1208a0b54132860305c6390c0758e16860b08bc05681490b3e040c11e8161001a11ac0e185af082e026c092813307e60f6401c851f05d60284822925b05c612fc3e58ef285d7049400680ad07b2026c7b1945d06d10b8e01683cb0bce10fc3ad86b7255108be05681490b3e040c11e800d08d6070c2d7841707b200e428f8ef51eda082c05090451daa010411783c11eba12fc3e5422f81360034056846b02c2167c0e185af082e049409982650c0639640758e2a839f3ffc09241618206026c06780cd1de90496006851f20ae) (ReplayFast.packedGroup 6 0xd744994069853645fa00ac015002221da01bc037007214e2033c33100cb0d041824011806a00cc01c8473052200d401c8473095e01a4032832b06b2073c00885d3006e2414311830b22d2157429d88fc80cb18bc0088035007211cc0d584af02c21f34032900700cd01a6008806900d6058631081d7288501ae03480110ba600d4019832b00d60ac40b0944303c30cb40c041618c46258a035c32b06b224f4a2a862b111501a63ea879b002216ec2e98037007201a4035853b0c5e15741ac832b0bd6058414381e1106101ae034806a83c300442e982b1111d058600885d3002a218c158886680d71f3480387d50f36432400885bb0ba6196400a885f112622742b48529245e17ac2f483f504aa4f3a034c7cd200e00d401c81610c5e11cc0d584af00ca019e4a49079125d01963e690070fa61e14008806700ca01a4035863327de484c0f041c3827a400a0b0c7cd2072401c00885d3002a0d6419581c30562218c4a4905f05c64fbc458816111ad070e3e69039200e004400a886712c624f482f82e327de070c46d8161a12605821b2c6330ca900460088844860b08a4a2741cd86661682008c5c9002a004431f886f11320d0c2f0862b26dd004618285c9002a21bc45d81cd1132298c2f090d90f9a0cd497588e1200e05b4408895f002242044a243058c4618ac44e42f1867245520ebc32d03ad0b8e1a08724856b0a64134428d8fc61e6c17d42718ba617aa0f9c8e9212620620f0c1e11281075e01a8033030107368108898838741e445741898ba616ec90e4015839a019c0328035007201a403581d7056a0c140e1862f002a228c4be81c103e623a411688c303120a341388472851b00d401b8039051a11ca00ac30503ae172c0e18621056a07cc17187cd200e18bc0d5801485c740843328333110900560e68659002a177c1f1907911ae250411388270ee500560e6806700ca0054034806b11a608b4457818926761a1449241f3838618349ea41c3856a07cc451862703e60ad4451832b12ce0d644a681cd09ea075c1f282e3060a172c17888e927ae070c635899a85e30cac4b38359129a11240e68633002a08b4113829b11864f8499d898a83e70b8c1958305056a075c31182f103e6408444741f385c60cac0e682b50c66019c032806900d61f4c3e68785200e194c0f9818927de257a178c1cd0c4618cc01a803928aa0bc43e942e386b20cac0eb82b5006e00e42ae853b06ca0b8c0e6879f09d6162c48c4365807200dc2ae853b06520ad21acc0350072114425f8476865325f42b4899a860b075c0e683050c5e2144195832910690cae01a803908a611e2182c1cd056a18cc422883b0ad20c1441681ab20f220c2194c79f10590c6627a9036856b075c0e68035007206ac4a482b512f218bc4d5847914c6114c2e982b112c50ad64d581d70b860734314884b0356252431e892f0bbe13e4a29889c85630f94275910883af00d4019803903ae0ac448241d7839a00dc01c81d7056a23f429d862f1216157448086230ba60c2e3198035007211cc0d58479095e23d42298651267e23e20ebc035006600e4158830a839f073c0eb430b839a18cc18584af097e0c643df921312010c6647a81cd200e41e4478430b806a00e423942b785f20a6415b43058c4a00d401c87e105e31e1432884af08e50bae2ef921c85c7257c2b48958839b073448982b5806a00cc01c82b188e60a462878414839b229c4d189b11372188c151806900d60a444b683e509d651543e987cd0f0a1db4a1d81cd119618bc2c282ef132617441a792c08547019c0328037007201a4035855d0ad214ec3bf41cd9362188c0338065006a00e4034806b2876232c0c484d7088e17e40e64291806a00e422982910c5e11e2148c9b11372188c4d1829127fe1f543cd85bd12fe4dec49b429188a60fcc4d189b100ca00d4019803900d201ac23c862f12fe161449b84450ad210c47fc84031f090a361468fcf1faa0ff42848fd2851b00dc01c840308023f442848fcc84e300cc01b80391efe3dec7c083fb0a123df2134c515215509262dd8666845f1814308847883e722d444782f912c5070e46188a305f226aa0c4c1c3031201e401a84f103e60474a1241f383e6070c0c48079039e075c27891b683e7070c0c4807903e6073ca15896c83e71edc0e141e18efe13e449041d7927a13e448e41cf83ae13d40e741d792a613dc48c41cf89e624da0e1c18900f2070c40f41cda24211da0e1c80109f220140d5c035007212fc239418989e2062402280470356207a0c4c045008e13c40c4818b03570d6c0ce418b900e13e440141898096012402384f10c9612b430e845905e20d6c40184f7101d058640584f51009054e06a93cc824b035c826410f879e0c62081c02b007a494a07bd18f252d032e12c828c81731194236861e815b0a8c07b404f8ad2174c2e086330f421f8c9758c6b21924842026c0131c16013c00980ad009a3a1c06280b8809b004c02780ad0a461474065917b1cd205c471b80e50c3616c40bb83291cf2013400683810a3e040c261810f1b4e02040e18e8306ee054c0928e6d246606ac0aa833107dd054e28e851f0a462964691819504d248ca092c78f06e24612087c5230a3a45ec00683810206130c30d81710b6205dc1948e790a3e1c640e1923302aa2eb41988d228197)) (q (ReplayFast.packedGroup 6 0x1f6e2f293a2825704cc09547cb81863e321bec411254d0276120809c826f4a141d7837d08f104ae09b812b1f491f26096813b1f391f1695992e6826b03bc0914101826a472c08047bd8062441a3d6c33f06822c2a3d1c7a30f5a082c0fe8fdc8f5b1e8c7eb82011fc11e8e0ff820d04123f623c7d1b305511e36135821103dd1e1e89d80288eff189c63547738c8e12a217ec325064e004430985ad27450b2e17e82cb0262195224ac5170aca12523b4c57d26764a14013853c80170964005439b873610a22fac333044e17242fa83168ebf159490d41cd844e07323aed039200e0a7419f920683571f5486481ab224d1d561f385d509d11ce62e494588e4b089c199920c8e33183430e84708e2f04d415989288dfb14cc97f92a6836714cc0d984510c3d1be606e83df08891b8632b91388db3280c17c8a628d8f0a6c14e8b6c8c030a6c5e1444f81aa01e2226c53323fd1056024821500f10c7e09c84148637089c18f42eb96ea0a645e742bb97b20a645c041ad85762abc0d6834d13990aee57389cd035a2ba41a882bb1539091e3158331048d06b60d6831b035a11341758ad8868b497c0ca42eb95ce2ba45438345066227343db8acf0c7a13d4564914705d51136229939113990c6e3638aae835b2b9c5748a9d0c7e196441f8ae515c608b43118aaf067215fc56c844d157e06b456784f508922de43f087df150e1e1423b86f705f219542cb84df095e0c6a0d6cae5107e2a74574822d155e15fc56c844d157e0ce431f84bf150e2b2427b8fa307ce1f7c0d686f709be0c6e0a58325064e08e42b142bb86360aec123444d95d21e7c564431b86622a1a15dc62b150d08ae1049098840f08a41a0831a835b1124567844f089a18042fe86230fbe1f3ca2a8abf0fc21e1438487e30c66195c36384bf153a0be4a1d8ac90caa177c1f383cd21760aec10381ad228e166a0d6c83f107220f40d681c50db6023403d822b0ac6404c53a46cd8c3e11c41c0800c8d8f424c4e646bb8abe449a23fc63704ea1e148a7854308fe19420b4c2a702d20c9235bc2f90c721952008d07f00210d569b287e285071794119835503da45749a7808905051ace1e283848d632a141998b748d5b095c90446a5848249aa1fcc5bd0f360fe42cd43f586620fd22c9c5930b1e4f8a075c02d02660334340400b83fa46ec35580a70012002c07546a181ca121408640ab884a02aa05fc0bf2152349234ac34122c909fe119834b04fd197e1cc865e8d1731845be9127156919d61ad811d0afa07b42f28fe7075a169c05893dc8a97152c81f4667850e4d82318c65b23b9170e31585c28817171c205462d87ae180e06d84448bf70f5c222406d80da1442203c3e30b7a10c420345c58956422483c41d586860752205c02b00620f94275840a8b8700bc016833127d10a964c485c50b860a922e2c841066a2252152c5c5005e0a944ad87cd200e1f4c3848923005a225415e85fb1f462642152c5c50faa1bcc42085c90fe600ac01782a504a2089c2bf81548b8b210481088948b8718ac44a43b186a20dca152c32d0fe60ccc0b7815483ef096c26d41f583ea07dc03b80270761004600882a48b83004461d437f80220dfa2d8c01128010e36008838c8b4f00449c4445f8022117a2d0c01126b11106008844088c30044230416f802205ba0f5c01103d5163600887548aff004488b457b802240ea2bac01122d50a4e00882928ac700443e444578022115a2a2c011208907960089042805300440144079802201e20eac1d503c915069e2834306822f5224ad43b092a1efa0f2c1e52112161a29cc01107ba18c2296c12f021514a606a8b548a4f1714a19434980860d22065c0c30195148e063933089fb010c2b144ed8cae34f2274c6570ee5139e2dc937a89bb196c37c41298b8a04a20f0c43103c10ffe2e483fe86f716ac1bd415384d6054a26dc0c12505132e2e98c68898718ec9f044b18cb64e9224ac62723f911de313915088bb18948f7443b8c664cf220cc379258d105e2de92fa882b082494343fd8a62153422e4349819e0d221fac7cf203a0a6c8f1858d062d0fbe8be87e2879f059c3de43b7a7de437429443b38c0a182c2544397827604e432a43919f6e108c7dc42e780920114023834f05ce0dc413c4389809601147e28f8f08463f0a1b4c497226d0d6609d81a8865700445094329891242f2185c3d9233d0c162dc85bb181d0c0e09a82b306050aa61bb83bb070906de10981b70552107c0f742b1878600c406781390d1d0a8e31b85d507421594148c5430f1a10a2132c4f91475095606392c483e70f0c1e58ff683c30f8c2ea842883af16fc1128287049506ae19782270536070431685c50faa1f4c3e690c90de61c2481c852d049650b496482bd063a0f1c104813504c9005614c82f9002901ae098810c8073004402390c0806b031421180aa806713542659008802300444d1806b00661f4c3c28011137218ac0088035007206ac23989b112a612bc15186370ca100ce00889a3137216ec035862b006a00cc0f08664839f16ec0b0c33d267101ae00888a6806f112426e40158c5a4522008c0111336005401b828710a100de008899b002a26ac01b87a5200e417c91788c3068207ca01bc06b0022266c00a85e10bd600dc194406b8022266c2df8850806f17ac2ae80371216) (ReplayFast.packedGroup 6 0x19a4799443d801a0ddc28e8a63087a15846644ae7801a3d9c1e180310a3a147ca3a83e11dfa43e4a238f19042a3b6c020831e8b1b0fec21f43dd81ba0f742c64615866a06b2189c6410625183e30a860e95cb065c40349a1a0de26848574adb946a2b6c4fd4ae380c60184a2348f191e229b256dca0d045a28e2567c139159d2b6622b8474959f04bc09e8fa4959b2b3431c863f14d52b365028633141110f61de83a5222610f2485c90b1961289632582ec9383270c4ea89c1045a27424fcca29144a282c11689f882d71e1c0b5802890ab2b3442a8faf058a3f7a380cc5709ee30f2065c1fd04b2032c0ec86e90e01098e2f082628a87150c58c4acd90aa0b0c1608fa695931534a3242f784120bda4bfc60b225d24ce5af897f164d21de319863f10ed1f260a2910c82571f240954575894a012c2ba460b8c0a182c25348778c76304a122c2450945109643b8421084a3e4a0cec11d06a20672095c12b126604c47cd4abf84820712557cf8b0bce3e4254ec3c920051f967f984871f69045e113865d271902b608b80ac89030d043f284808b370f8c2de859a934715744d146b78c4e1ada544c6590bc2089481143ef87de4fba543d0c703592a1624184891f6522162dc8884848711241214a81950213dc27a8cb69503330c27c8ce48c632cd427a84f71665177628b85dd0c61264e31e899294f3188c3158b9e94eb191415a49a3a18e268a529c62327fd28f61c091e8932718fc4c94a138c4627324f2d07917cd27365e3862b1a8126e62df8287044a093a4d8d1f51871232e28b88ca935744049ca49a584520d048c1427d846209f24d1c83b26d1268684188e89337188c32849938c662fe24c8c6330c7a31324a4c57d12923f9a4c5c22d17c9224e4498d0893134a142a9498596d608b45e2497f962608b45ad497d845a2a8a400cbf119b9150e59d8b39045a2c220e1c5bb0c46159431a944310021f543e984d90f361e149ce85430bd24e5432881fd073a10d40e149799fe23fbc2428fb092e72fac668496d8c2247da4b3c5e503d2156a4b1c22d17d910261f185bd08110ab63c286270b7215a4156826892bf13e490e495b868616a24acc3e7151125162e689448e5319dc39449538a32112c3da42cd83a60b3230dc61b09bd253622a912c928b0e544a24949821240ba4a2c62f0a7925062b49126927b10c4877429187420a4249bc55d0b891dc614d86270c3719743b8460f8c1e186a45dd0d70cca17240d647dda87a1f323cbc5bb0c46174ca21921d0faa1f4c26c87850f2d081e1a093eb040d1e5e2b2879709061942370c62b0dc11f5e062935e8d2b191414e87b48d130d0445d87aa84931a243eb824881871a5480f87dc8017030c00549338f9204ac7cf41b183624692497ca4f14220cc44f6461b8c12186c30c86cc92530de4953486f90a221ba048c2350121249e23983d722650f6e1ed841490a321441978335143123860be884511c1249622b912d0051230e0cd819706a22112175c8c305d50fbe2b483ee924718ac14d871a9243184423847dd86821f72038c07121a524768bb819491eb23d453349199566244e19a8b7a91eb23d4531427d83d209f2485cc31195a08b45f04905920a279419a89c2920b0cc419989be92030cd455348fd86620ccc53f48f98c66479432948f191e229a2121c5d30486137a3b7d01d0f9e17d22cac3e70ede165247aca15045a280a478ca19045a281a474cb5f214631e2470c34d0331100e006840307f6363246dc5c9044e1c6a46bc0cd018e3e0a469cd19167a34723f2c5b70fc9232e32c863b21fe1a12461c29d05362d9217bc25b05ed22ee80f8694916b40c469248b18e7e0e9a2d1c5a314d122be36886d30d7e427c8ca810c8d8f0394923409d81920272350c65b277d0aee36382ba81570314055466782761a820dbc5bf0ccd03b607681b684cb13dc1324303840a0c0a065c1fd0195229e0fd918c8f9703343e547c982661f2237ec21b0df9228e0fd93168523176c148404f8c4e013a2d8c6470b612276311944283eb15340fa4899879615ca442d1f10a5515062a0888518ee0cf461048858a822d721e9c3d3110922569a9889509ee13d465c4895998a13e46734893845a2ff22d4c5a9202a09c213dc59d0b4a09ea447c0cf01823e5a445d1e10bd922169388ca090ef21dc7fd42f5825a0bd243eccd307ce343a43bc4271f2921be4fa89bf06662792436c0a102fd219e10d9118801704bc00543ed830a4562048c3ed0121167e812907d244a0dea209c59f0b5e104a3c3d22302d21e1a422c0e92809002e162800a83e707cc4229098826b050c09a4863843e113a1e9c5690aca32721dac3d30769217e113925890b3174c66a4755844e0ccc3aa48559f523f941638fda90a3270c19889d290972bdc1988ab4908f04cc84c4845878e0f047fa4841a51a05f241fc331066a2aa2167c5bb0b7e0b3a41ec5bb242e20e241dcc6726ce348a41cc62b288520d61f090908b6716942d94349819e4eb20f9c0cf03421b5436b8693069207ca190c339064205f2418c12d214a067a416c2b302011f2e06887ca85eb01f482882f50da60a1c91d48278092084403c481988fa4a12408c07d2549113e022844e90174acc0514805808a034c03c47c587ae1f12400c5bb0c46305a3e2c0db0f891fce2dd85bf10a9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc91080450096011c1c8814b071214440cb888f095e4a3c40a86b70ff1109637a87ff171a0114025804709e60e444d388a90c56109427589170092006c0308063071214444da888f025a12bc0d491050da6265c35a91111f0e11ac9b18557128a16123ffcb8d137a13dc1f38045008e2c0c4a7907908921f7c40e86f72862137a37ac6f50e2b25a4a15881c8deb2c0c5c686f512e224fc83c863d09f21f843ef8785101e0114023851126aa065c1c484af0676056c447896511ba188c116865513360fd410687148deb2e3402f805d00c2018c0ae86f50f9a401c40f9079100d1bd641181670a222354872815d102a1ffc37a900882bb0114023815c971b24d45c6891f2856200a5c6c93b125a2df4581891a96fb4fb43ef87cf111240844174b698c56514a581c4bf16252a368da912f08e6128c087c62f021d10962128f9893e718cc907922e926f31b4532489f879a4ee2312c6270c4a2eca3c3cc7117820cbc579460ba3c643ec35b442b8baa0f8c218842a8b4f14c430f456394f60ccc5b5408f853a18fc0614011951a298c4f9860b0ac6023c5be889f02b6418c9948b6916062f1c82f83430fc61f7c83287cf273e2ee41a68bc50022169a305c08f1f95158e0478b7d0c162e9c44f8bc509d62e344f98339069a056c8a99047064e1e1c2b185b18716143c2d9408f978a41845e389f30c162e9c0478a630b76174c0328b0317320f9c3cf8b8d151a4fd49c58b6917621edc31790c7173e1da42d8460ba85627ca2d8c9371771169e8928bb08937131462a43ad894a182c2289429221d046e104820d0bd503c6078849b226d027e325827703da15f42f291f7046a0eb42d885a702363f9a048c09f012124861f282428f1f181449040fb8f1e03ea5eec25d0f212ede3689050975b120c9994b9581c24b525c9c13b23b52e16162812d22e12dee09d83cd21312d9609d941c96ab0b4c16d80b8969f0f7c20a492788a2249a59ed1d30b412cee25f928489831ad488844a7804e4b3a184c6dd0611045608a864b0982129a242c4851f550e461c88f88966b014c0d042c781ca0b1c0854b2b84b61e42078c0f121391bd619887f88d631bd4358833506622ab237acc5b15be0cbc5d4424b8b922b8c37a824a9627011c8194b0b8c7e4872584c4350866404255ec395221d13362de938487ff176c28b83e70cba1724113885f022e1a643e684cd07fd04a607c8128943b13b464746178c4618cc9e344ed943a324430b84f10a02321c63d83e70bbe2c246138339069a424c9948b8517ba2cac55e83350c7e0d0c3398f1f09d92c26648861718f6177c2788c8b0b762e1419892eb1919185e6468b851916185c613942b190e32442e985bb06624bac27b8c7a95df0d0c31f93ca95d318ac810833522c52b9e2c08d2495c71724332448b8c7a420427a844909151e762ea879c950b0f9c1214a2d8f964d7a470d0212186250230bd0930672056c47046078c0e185c23a49e5866627924fec6350f2d27961978b049357103c20685b4890b121c2428fe88f2b4bd43ca92f504ca13d451549a58bb61a624bcd0791985248e4f28bf49187311483c8c36916315749c248958a3619e23f2c63922ad022604493068c8325e454287e485231904148489389f22b6a3cac26514591d664498c5285bb13dc51b400d801a0b7239bc00d25791c5e00691d6836700340d946af801a467205cc00d01711ab6006938e8cd3003498e4267801a099a24ec00d093903c600680f0811700340454661801a19822dac00d0b69187e006861e8c8750ec90182fa8c330e04202460f84524332304c9fb053227a22d4c2850b5115d608d85748aab155453145c194c62c84519437786ee0e9a2d7ca0f045a27f21c1c38314cd12ee3ca84ba8b2705042a2459181de442c90a812082d7488c0b544ed89da1f7a2c6ca4309ea293a2b0c9ff0686276a2aacd17180208b462b4521982a34e221ec43d245d147e4d586350a3b17449f844e1948241e451a44d785de0552240d13f14d510f6a2293f302a90fc632391f70b4248020f5c5ab07e207ac2aa4413995e10c466f440393ee29ac17c8a0887fb285c19f8a0487f718cc31e8a4087a718cc3294383945210c451c424389ea090a194c33112450b562f089a485a31784240427d8bca09f2076c2d101d90b2e2758fc70f4217bc1f285f92612135a11ec639059507ce8a285910b2507360fe86ac815f0f541fe40a98b9a1702042c5c9039901361028716802722c4340400d801a143c307400d802600341c084130c1e011c0268ae30096012401d8031087a02a404283fb05aa3a1c715812d03e502a6022804b001a0e042098ae31eda372c1fd86af11e5004e307850f0c1e147c29080a9047a158400683810826004c74b8e8707f6021628f851d07a6327c0578ca4802708f42b0800d0702104c30786190a3a14843048643097e507c009800d0706100c1fd92311ed63d7472c83291c5604149a1808511850e0e2d7861909c200341c092650826147428f83831eda3dac1e98c8b190213cc64a4383801a147428f858d07a63d8c7bb837725621d641c146438a16183a2c6c00d0a3a147c1fd858d193e32943ad80af0e6e46f47b145618c1e10f628f85211d1e004c573850b01523dcc2d7861909c23d847b384211eea10f485f851d097e22541b786430ad2) (ReplayFast.packedGroup 6 0x26d4454804b008e12944ab804900c2018c06182f9119e19249c382ed0b0a187487840c38096011c1c840bb802e0174031844480330d0400c88ec807708942ee401d8662004200dc8dd116e1eec434401980320d3440e40198dea207200bc017133e005c1c480c3023613c428589af0aca1a143f087850fc613640248047126a2294a1086272876253c63588c705e62894325861d0dfd005e1c480c30236005c00c801b003a24f4498401d89e21a143f087850fc613642ec863b0cb2188ca1093950aca1e5c23f82ab1111006e278801b0b761a143f087850fc61e6c26c850b00760114023801d0c465084a0393950aca4dac3f6839f159e1ee451682fa803b13c434287e309b224c44b2890726ea43cc4bd401b8d0a1f8434187e309b2176431d803b08922df41f385c5074250843888567091612443fa8131161100661c480c30236005c28584f100360b2c00c401b80c2030c29f83890236018c00b85830b7613c434287e10f0a1f8c3cd84d90c76142c01d8045008e08cc3119407272a15949b58acf0ca20bec14287cb00360efc27f891b0fde108c1158aae803700ec02287f1123e0e7411584231f2100662dd86850fc21e143f1879b09b218ec01d8045008e006448388f30fd6188ca0393950aca4dac1ce8acf0f7219443e5900280331a143f190c900320044315894b0096011c1d9845121da11c451e897a80331a142dd87e10f0a1f8c3cd84d90bb218ec01d8045008e188c9ca856526d64bac56787b90ca20bec3e580bb153a1a8411d87e6802f073c00c80170036007428941cf81860e24278811b0d0a1f7c37b87e10d061f8c3a985d90c76073c3cf83e705ce171422483a10e224884248848b085a0f2c0728131018a10fc3ad87570d861a9c08581d525050b9e53183890186046c0e7879f09e21a143f087850a16012c0238903128e11448768503095225dc44d864b0db243da119c96509fe252a0e7c9610a02204a08dc9bd00c20e24031805f00ba046c4ab8503103d046e06189b50c6a269c2dd851700be017403080631152207ca15848512e24fec224815b0dc223ba061c0c3127624d4498838909e224b444485d30b764bac19a882e81870e2427880c30236265c2ef898f130e260c31186330b76487444b83351085046e1c4811b136a177c278804b009226bc53181cf117e18fc33587e30f3608cc2ae931b0ab20b9c47282e3848e0042119c5bb0bbe4e4c142884d036e1c9443988e50466179487141cf94c616ec02580490afa4c9c43985ad05e223940338010823713c40258049039e15f49c393270aba16b408d89a711020bc44de88ef05c61e9c3e792ed11510b8e0db885c8237012402593270b9e16ac2d6806100c64e1c2c2855d0afa0bc459087e30f36046c47188ed0b764e141bd411b96421f7c80e811b133e21c4171889a82372c843f1879b023641f4266890e82372c843ef87cf0fc21e143f1879b0c660afc01d86230b76266c8f188f905f604c408d843508661fa494941cf809601240e7855d26364c942ac85570b560c1446788bd10c20b9c46388ab0b76019c4414305860a08b430882e711c623b42b487fd11be4e4446e879f06f741f446843058a1613c44d3856905ce260427688ee839f012c024806100c6073c2c2931b264a156418283cf134e260444085b906f626f40b088a8879f08b41bdc4f105ce1092182c6050a1613c446788bd1172218459082e7060a14541db87e3115613741c0911f116d073e285804b008e15ac278804b0092184c2ad87db06f616b42e78655079e109411689a7110222a40e789bc879f0ce41e785070ee30d3437ac15b27f5195646788c7117a264c33585bb0fc61e6c9c2907d1159184e27882e70c26233c46388bd1156177c2dd92eb0662220a309c4ed08490b9e308861300be017403080630672454c173850689db184402f805d00c2018c11689bd12ae1e3c40f83952722245c8598970884b23bc47188ed0c4631ac17c888681870e2406184250a1613b40258047132e255c2b5c4510ee513b6278801b09da15ac4a7894b111a1e7c0278a1d128a250a2b5c04b008e0ecc228910f0ee60e044c3898f076e1e7c4ba90ed11fd13b6025804709da13fc228877312b913b62ea84f1129e252c44685bb25d60cd44194425928e140c40940c38186269c83c87df0f9e267c42490211135030e06189b520f21f7c3e78011109a40844d740c38712109422985d5071213c406188a5115216ec975832d00be017403080631052221c173c167225613b2061c45307121404278805f00ba0184031881f0fe618dc2ea805f00ba018403190790fbe1f3c06182e7205a13b6405817e85cf0cb4975881c8187052c0b380c31056408447640c3853608b497680c3118e0b9c43d442588fa13c4283842512e2224483c87df0f9e25a48108836884b11241f38637084a26f445485bb090a4fec0a5815b244223bc1988770890b0d441a9834d119e22040b088ee884b0f9c31b907904861f843ef814b0e1e40749fd833b06a20d4c1a68425110e08b44414425a2ae218446382e311550e462428fac87131bd43ff8b8d084a2c0c025803b008a011c4ab87ef09ee1e7c276839107121444447812d095e252c311863316421f843c286550ca208342ae90c7128615ac84c44258dea2e341f384f3084a41e43f087df0f0a)) (q (ReplayFast.packedGroup 6 0x3cda0eac51b0a2a0acc0e341cb800e3cb478182bf0a36145c0268ec703fe076c377879902663cdc37286d1027e02bc7918e7700ae36ec0d48ee5017a087c03140af857e146c28b804d1d8e076c3738735000e3cb4043c5190a2a1aca026c0071e5a354428c85170a2a0b6416f82e51e06013409f86691e460f141c2873b0e661cd43be873f0da604cc79b80870a62187c2288737015e3c9c1d384831e6a063c73b8b931b71021e0038f2d05b23c0c28a851905be0b946a8804d0cd23c8c1e283850e761df40998f370e6a1b4c09f80571d4a081473b8087017a067a043c21503ca2d3c7938f2b00860ac2026c2d91e060b9416f80071e5a0afc6f480870e261e4c0268f2302663cdc9a083031d4904ce28b85150c9e08341e68572809b001c16c8de91e063cb428c8515078a0e1439d873d0dc61af402692251d49021e6f48f031aa2145435a86dd009a3a940d781cb0c5e187c02e8de91e5a4c5472480870301040628c8515070903ce24c8f270086015c21f83c125b1002606780cd1e563b9410881d4800f04cc6f482bf1aa2146c28b8e77000e11a423186af1e0603cc08082b31d4a00240ed84571d8e4d0479b40098dca47aa003ce77026637a415f851b0a2e1454791800705b20024763846103b61b9c35a873525aa0aa406f841b1e4d001e79180071cee04cc6f482bf0a36145c28a8f0301e611fc302860d0c5e121476382e903b61b9c35a8735255e0aa47248f2709320fb2242c2bf039620b4752447f9e46001c099847881e735440ff820d040a3b1c79b8ea505be0b942d340079cee050c02b85190a2a03cc249915b00123c0c00381f900b208241c28ee50e6a07543698fc91e55001e24980f322b6115473b81331bd200b402b85190a2a11fc1c287350e7a1af495792d51c92001c0c1868f018236e223fc3c307763cac9638f26801339dc0998de9057e146c28c85170a2a0b5c16c8f1f1d8e11840ed86e70dd21ad439a86ab255e4b541c28e490012014c0c192a31b7111860fe845f86e23b9222bc2bf1aa2146c28b846908c61abc781820d03b63b1c16f82e50c3d11068cb8e48887f146428b847d09323c9c1e083a6826704cc2208e76826704cc7818d5103fe10fc7634441857e015c6a8851b0a32145c28a846b1e4610fc76381db0dce1b9439a86d1166a0e1221fc2df05ca02e2099cd5116a9015e6a88e77026604ec09c812d1bd23cb47818e1d16aa39dc0968e1d026637a4074813b1e5a015c28c85170a2a2114915847d08d63c9c3a08f22884b174c32643dd83ae1ebc0db43cf8c6a16f42b2851d0f124e121d9d07109cd017e1a0828700bd0e7e34e8fc8873b426409d812d21190e462e89204838315a40e0888482d705a40b5438f8cb60f9c3ce438d8cf649b21c4c28712b508e611c8163064d0dfe315862300210286050804a86f72bf41468b1b16522c9c1bf8b1d09ea0dea1bfd42b13ad0dee59185bb164a174c1bd92ea851b2c9c4eb828d0a0a2c72146cb29051a2c5c3cf8b18851b12fc59489d70a0614442178b250c662c8c2dd90ed163e2c642b4828d1f450dee19a8a7086ab112427a88ca86570ccc113824a862f189c3199456862b235c7de80c91ef10c160a181d485e317849e442ed865e1a22173c3150d310b2e1c7802885574a1c1a485ec813f0a7418b4017802e027a149c0170ce905ae00b816a84f3005c1ee426f802e2b6211dc01727f908ce00b892483bb005c0ee41d5802e14e20e7c0170655070e00b86c88153005c0544197802e0dfa0c5c017071905be00b845e82bb005c220411b802e1182061c01702dd02ee00b857e80f3005c2bd4063802e1a32030c0170525017600b84568053005c014404b802e01e2024c1090fc901162de88b08037485c13740198baa070a00bc05d0032012c030863d0036005c2178049008a174c33587df203a018c2dd808f050a09e41a9834b069e1ff43fd905b0fed018e38a80190096018431e801b002e10bc024804500ba018c1a98279050a1fcc047c5d31115018e031805d0096018431e801b103a1ff43d087df0f9e046a031c05d003201840258771083e052c12183e71005017602e87711025017600d804b133e238c49688490bbe17241998047a5d6298a00cc08f10f6018c00b805d088a018449a804b0032161c3ef86f7103a24d4030801b002e011402383eb12d20f9c910814b0a1a065a047c01700ba018c222808f0a1a298c409804b00ba011c3b887b111c60d4411688bc811f005c02585bb0ba610bc00d80610c7a1e843f1879b0bda023c143884d009616ec2e98017085e006c030863d0f421f8c3cd85e90aba15a4543408f802e012c2dd85d3085e006c030863d0f421f8c3cd85e90aba21cc2b490c710d5018605d8807002e143405d877111b2006c02580c326aa052c1a883531166023c432401b8176012c278801b09ea030c403814b02b64d5446c835106a622cc3dd8864803713c40258045008e01844078771032e4d540a5835106a6006a030c0bb00c1046e97687f8817702ec00b40c3808a011c57240bb8a1e14345894061809613c40ae818a80bf0d54917404b8176005c286805f00ba0184031804b12e2057440f404b802e24ec287850d085e22a40258047094a255c27983e7134e017c0248061136a0a8c4cb89bd01860c341b693270c82154419888ee8187) (ReplayFast.packedGroup 6 0x4862043c00101dd00d60268ee500023cac0688057006a060c0c281871cee36e478f8f3504b642a40554035809a3b940008f2b01a2015c72480351e6a063c0c88e771b723c7c85481f6806b021c7938001006a03be796804d1cee3cac1e48ee501a2015c0d386d50ece206425b408780023cac01a8f2d0792015c28c83a2806b00d4724808700e500d60008f2b009a3b940038519255a03bc578813503063cd49158f1f08fa36e4793825b2586475401a4087805a39dc1ec8143009a3b940008f2b01a2015c0438005010201fc6dc8d7d100a07e484c83bd06163c9a043c0e31cee00b40008f2b000e015c28d85191f921b44046804300a3335c79340019cee000479680071aa2014423480f080a30004796805100e711ac6f4405180a23c9c0268ee5019a0004796805703421b4c35a86d10e7e050c00385190a2e415495780df1c92048c956818308fa3cd46dc8427075101460008f2d09321062000c3d7009a3b9400380571cee0334028807300022efc6f4812102823c0c10481790822049c793808725563a941e689291e6d049e10480cd00860efc009909708fa1ae409380df25a905e61eb805100e600040038bbf0301004e28c8517077e004a090c007177e012c80280db02f101ce016802b1bd235f409f80db009500060008f37079a0134772820b00a239dc06683d7036a3c9c1bc92c70226012c06b8db9007a2dea000ce77009a3b940038d5100e6000476380fd1e4e04840da820904063c0c7528141035e46942a581b30e2d04860178121094e3a920dac043019a001c02b85190a2e425c34086d70e7e0e9c23e88451ffe37a2090c02f00563a941be8d7c81fb0de42a4852f01f900060fe800080e701347728e77019a001c02b8d5100b20efc79383790a9214bc07e8ec7014e01ca07ed2510a9a06d485885b480e7146c28b812080a301347728e77019a015c28d851700de01cc0fc805101fa3cdc5a78ec7034e1b44372812183b2095c12c8f1f031a36e207ec1f9019a015c1e680011d8e084c78180b582661d0c85a4001819a015c28d8517000236e40c68f1f04ae02ce0ec80a78dd6069a000c0410a36145c12c81d90dca1ba434086ab0002029a028c1f900e601bc73b83d7009a3b94003851b0a32401408f8bbf1c92007c06f8de900a200b478181dd0a8a3cdc76383cd008202d40758db901020232028cde9003e145c28a80511e6e086c5a78ea51d8e0acc8d5825304b202cc6dc40519bd2392409987930d6a4c52026ce77009a001c02888451bd2015c07e83f3082235f406381f081fb013406e85fa810f08140ea918f2619014602680d91e060f5c04380511e59021e06e8143060a01e441381f9042e3cdc76380871d49036610e821080a301341eb80f708fa014407e83cd01b23cda07ec057096d03666f4851b0a2a03648c88ea481b314cc80d4051895e01341eb80f708fa015c3b587630ece1b8c3be873f0daa04cc79b8b351bd2013428c851701b20e9c02880c71e4e07546be837906fa3a9207bc47d01ba015c09f823b00f2012c4138f031e6e07e410b8ec71d4a021c79680f38c9e0f3425d8132815f04cc99084bc809b02bc026847d1cee3cac79683c9019e036679680d59cee015c853404d809a36e401e8007108a37a40168e771e5602bc79683c9019e0dc47818057216a015c98986931e6e08140ff8ea526823b1a026c007108a37a473b8f2b015e3cb41e480cf06e23c0c06a8127009a02fa06ac02d000e008c3c68ec7008207fc42340bfa50a3c9a057ce7706e23c0c795800700ae146c28c814307b202bc79b821f10c6018c6dc80d9007a35f4015807d017e048c42280df071a37a205fc51908fa125c24c8f351e4e20448ea92c2815f050c067800700ae146c28c820d079602bc75282170096113c06c8db91afa00f401591c100fa03cc04680df024502be1068007005e03cc09a88451c9237a407b81d4810f00bc28b8515087e03cc07e8746809b3cb479580cf031e2eb479a400780ae0134763808702820b5c78f80af1e46001c0fc820103fa3cdc772806301aa036473b8db91afa097405f4007824237a401680af1e46021c0268ec70082001c79682bf00ae146c28b81db0dda072c10c81e51dca084479583c90d22033c73b421187ae037401c41e5810e072c10c82bf0a36145c0268ec703b61b9436881211bd200b40578f230082001c796805726463cac1eb80391cee036c8058d7c83970afc28d8517009a3b1c0ed86e70dba02bc79180870282001c79685151d4a228c0e583c9079a3cac79b807904423b943e282411af9072e15f851b0a2e013476381db0dce1b7428a8ea51146021c09086ef0f321bb46f4802d015e3c8c0a0804100ae1a4405e81dd1e6e15c4145845e824302bc791808705b60b4c6a88668815f021c16b8f1f0282013476380071e5a0afc28d85190a2e14541e281cb1bd203a4057820103fa3cdc77283850e761ccc376873f03be09746dc886307aa3c9c1d3848308fa3cd40c781208397001c79683c5010e0b5c78f804d1d8e0afc02b851b0a2e040439d873d0dda1af40ed81df03fa094c12e8ee51b72035480c8440810f013476380071e5a0afc28d85171e0607fc0ed86e70e6a072c0438f2283973c0c0268ec703fe0afc28d851703b61b9c36e81cb1bd2075475280071e5a1bbc3cc8133089a))) (q (q (ReplayFast.packedGroup 6 0x1ec27880ab07e60f5c8e28ddd017e366406b8073007102fe1f9851b0a2e09640ec930b0dcd027603d8df907160e541f98d451bca02746f080af1c0215244d59285225e01ae0d8806a815725fc942409d9bca12e40578e0080f70e5404e8de5041a01ec700409d813a0dac6f0409d840607f46ec92251bb9021e0188b3b1be501ce10c806b80d63762018c027072a357401580431baa031c04e80311bca04e40398e010782083402d87990266143c6fc4073872a02740188de50272031c021802b010e37e41df822b00e5021e1f984b91bc208240358dd904364cba018c73f07e60f5c0438e0100e208840e78039029237346fc83bf006102761f986d10d3609549718dd11b32035c29190e71b99021e1e0873f010e3784105806b03a2376204dc25903b1021e13c80d91bf200c46e6406b8a361454035407b841201ce25c8de080d709040e286df0d3e0272013cd5d004e0dbc6f0402787ae111403580731c02082c064802b01ae366403e807b1be6009c3559225253e377203dc379250a12fc49340278e62035c6cc8dd5004e4ad4213813b1bfa14246fc40739c02082c064851b0a2a376412081c50dbe1a7c2fd80d7051e3662035c06b1baa146c28a86fd1bb2080c18481c480d7090437e8dd880a3146428b83bf0749002e0008051001605dc6f74059a3423b3a02bc041007e00f46ce8db50b2636b2028c001001639fc0ba809b1ca100d610181c480171044316400988a22a32000c0011c3a00d46f480e100123cb4005806b0d82000470e8035098237a2013c5190a2e0f041d2400980a200247918027000238742848f35091246a47934051806a01446f4403580123c8c235803480a71b449984035806a3cb2026c0dd047500d6005802700123c8c0008e1d00ae354428b804d1afa39dc0638035266620c40d08f27079a0afc36888af06f23cdc07e86e507e64a9c7638ea5114e1f24781404d8016000470e81711c9239dc85e805301fd00d61df922d0061009e0048f23004e3cb401a802d00e500d601a80091e46009c9808f2c806b3cac73b803500123c8c02c81711bd2000470e80e100ae3f2436886bf248e01349394059806a36e402c8de9000238740708e771b723cac0048f2300ae3f24368873f0d7e491c23e80bf077a01ea02cce771e56015c0b88d7d1e620e7c97240359e56000470e8e4901ca01646dc80810069016673b80011c3a392479580cf00123c8c02c807f1afa42f4947804d88fa02fc7958e7700ae0afc06780091e46009c79683d90002387401f832303f201344028ee524be0524136826b10a901660008e1d01ca00fc28d85190cee1b4c73b80011c3a3cac067933080a300048c98e1c804f009c73b4035818a002479180011c3a00fc02b851b0a3219dc01a86c10846043440c8f26806b146c28c8d1280170024791800100163872013cf2b019e0f240048f230002009c70e40318a32145c24383a6804f4ccc005c47d090e02fa004c00b1e5a145428c80090d65002e73b80011c3a002c6f480e10012146428a905500a60e12005c0090a3214540058f37078e0e12005c0090a3214541c2805900a60f0c1dd8f2b1e4e39dc1f08057001636e406b80a70069002e0a380791dca0f840008e1d004e070c20a8f0300163b1a013c51b0a2e036c6be80271d8e096457381d8804f036c6be80011c3a015c2a692cb076a009c23e925115920afc12988b50221002639d87330e6a1bb435386d31cee00241dc805900a60f141e183c707763cb47958f371e4e00c47728fff1bd200d406b80db1b7235f4692825304b23b1c9658027159100d60008e1d0a36145c0a381c3082a3c0c6378ec6806300241e38f3707863cac1e28f2d0e7a1af40008e1d00ae01e40a391a71bd1002673b87330d7e000470e80311e5a01446f48147010e03340678009006a3b947958ec71c9209e45c28f02810f39dc39a86d300024cc470e407b8a32145c21183a480a31cf435e80011c3a015c8d3404d8412082c78192cd1e6d00c673b873d0d7a000470e8031172a37a201ac0c702e235f2018c0310e661cf473b80351c9239dc39a86d3000238740b885231af900d635f80011c3a00fc02b851b0a321b1c072866708fa121c085808d1e6a3c9c15f807b010201fc6dc8d7d01a6461c05b81931e3e0b1c763826b093e3b9479b80cd0416016a003c07f01ca0232000c035000e39240c18db900023c8c0268f2d078a39dc02b81010e6a1b4c8ed400780023c8c0268f2d078a39dc0038de9020246cc957400780023c8c0268f2d078a001c28c85170a2a211423e80510e823c9a028c007108a39dc02880cd019e3b9479583d101ed0146003884508fa0004791804d1e5a0f1406a404d8286001c02688451bd2048c06f80011e46014402b851501f501360008f230a2e11f424b84991e6a3c9c1dd83770e621de40268e49010e13ec2648f30810f3c9c210850f1e5501360008f230776145c1bb8731006a39dc02b8183050236e201ace77000e2efc01a88411e5900d60038bbf1bd200047918057078a040439a873d0eca1af425b92af08fa19fc7244001809a3b9402b8e7700021b5c6dd4001806a000479580070a321d14043913706d211f424c8f3525863c9a043c745000e00d45df8de91cee00b40008f2b009a3b9402b85190a2e3cb41e480871e4e049c1d38f0308fa) (ReplayFast.packedGroup 6 0x4e470881ff008238540ff8d47095e00ac09c851b0a2e36ec06886d11c4e1b941bc854903b6076429782c104a609647108d9d01ae4b1c04583ac8083031c28d8517260a094c0594031801a4d04018804100960dbc70a404ba6823834018851b0a2a09040e286df0d3e49ac0b98e048083031c01581390a36145409f807907b6035c0208173009609040e286df0d3e49ac02cc28f1b41012e6d8803d21320efc0578ef0808304fc1ed80d700f24d0474e8da900fa352c063802b0272214c59586d51d5213f417080fd1d6100c610280a71c1a04fc03c400d801a07e410281ff00d64d040538e0d060a3ada006c00d016a4d0423580c70a3614547168eb7027e01e41ed8ef701ae09046e281c500fa4662006c46f08ce11ac716813f00f205cc72d807f089a3bdc6ab80bf1d6e003412081cd1e85000e01c804100060164025803080d708142268e98806304bc01881731c79012e01c800300b2012c097934106c2029c01880c703421b4c36e81730a3614540438e4080974d040018059018e01cc03c83db014e035c025806b1d5236a417a82f680d7031c28d85150482071436e86d300d5012e77482c3009501ce9a0805900060dbc03980a7013202be1bc92ca814f08141048e9c8133031c015812f00263bc40678eb080e7051c77b8eb70412033a035c12f034d016602080031cd64d04733820500b2016e1b78e6e80b34d04733851b0a2a09040e286db000e01ea001cd6900b601046b893411ada0814017812f00b235d41b08d810586000c06081531ab101666a1812f019a004c0018d89057e03f2001c5190a2e01646c483bf0026121c00192d280b30de42a692f6808304bc02086e50da201640358dbb1ad101ae02086ed00d601cc03d4087957e38e203dc1731c6901ce015803f0a36146403f80e50cf901ae02086e50da204bc6dd405986de0b146ba8e6f0097031c94781731c8100e66c2803906de3bb2020c1ff009500e673f80391e12010471181731ca2032c429404b8a36145c6374041827e016401c8f0910a61b4436986e5213e00e4784820907be146c28b86a51d5a086c912804b1d9e035c0ec82591b7900e61ef8173028a070c1108e5100f202f406b8e7f1dda36f401c8e23263e010435381f706be3cea020cd550da21a6c1ac86a51ea23ab488c80b8807304b4018c007176d0016000800b004e0dbc0028d851dda03240188f511cfe00e40b98e510082014c71140419aaa11b423286af097e211201ccf591dda39fc78480391c46010402cc1731ca10106074813904160324015851b0a2e214c36886d30daa1b9484f92b50d4a3d2c756922b244a016201cceed1cfe3c2409c80c902e601cc72840319cfe3d64018836d1e1100c609d83cd095e3614064802b05e604cc01c8031010e1e4c020803d1e9604fc84f8ecf1b7a0f4406b804b21ce083c72886a51d590016000800b06de00146ca8d7500d60db46bc8d69019a029a035c0010016009c02dc46b1b1d0016000800b06de009c035807b000a0db42358f1480af427c3c9400586da12bc1eb813f1dc23c6c73983cd0416016c002804b01ae36d408186d7015d001673980c9041612bc02d802b07ae01bc05786d30daa427c5b292b5000a015c786809907e60492057ce73095e016c6dd407b80f600ac0b980d3019202bc7188e091c0a0f34105813b249e426412080411c1a489470840af819200ac01f8131015e38d444f8e62815f04c401f80c90056146c28c807f000e0394368867706b202bc74a40d39cde390470a80c706b2032e00386d0815f0f34105868e80f711ac77b8e2d1d12032409681731cb601ce00393d880d70004005836f004e01cc035807b095e00ac73780c91c1200fc065406b8002031c03d813d015e01ac71840cf8272031c28d851504824c0c0e2407b80f605cc23580c71c5a396c029c00700a501ce067807300f711ac744407380f604fc01583d7027a05cc71a8e951cde04cc064879300e6427c01e92551b4a090406b8e67041e012a068c043077e0c7a067c07b02e611ac0678139018e06a436986d5213e1d0c06881331cc61a949128eba81a3396c35292251d6d033e09c80c700563bdc77f8073008603cc40c8ef080f701ec75f8edd019239ac05380b588d63b5a053c139016901ee17987a3005601040b9846f08ce11ac03d8e6f0192032a03dc041027e03a4015851b0a2e031c09c80cf00e601ec6ab800d1e860b04053400d831a00345df40cf8272146c28b8eff03521b4437281db03b20afc1608259023e3d1c0c68dc880f704e402082f3005601ec039807f1dee371412c879081973a54744813d00e502fe28d85171dee3adc6e282410195029e05381da8157031c03e81a10da6427c04c83f3269902766a78379258e049423e840f081a42f413380891c89021e7848e23007e01ca03dce451cb601ce1e6803880d70684368800702e6398a003c03f0056146c28c800680b704e409d8f148073083491e813280630f040218d851e123d44015820d027a04cc3cc805b018e39fa013c0271bdd004e01f84870025009e6ae802b004e0e540188df3010e37e403d809d0072378406c8dd502563734063803f250a11f419b84b91c0100e603d90751bf20e2c0158d45019200e46fe92850942127423e8dcd007e04c403583371c0101ae1f98d450a9201ac4d54039813a)) (q (ReplayFast.packedGroup 6 0x3e8c54a92eb0fc61f843cd8785005629ec069804f00e6431c87680d58aba141c22d40d3954a2a8c54b879f152a056c19c9153069a03460bf9047239e1834153925f0466142c0cd40ad908a0652021c157020a02b201dc5cb007500fe021803f0921033e1cc84af0915033611286f307f226e2038c65d0a2e18ec26188cb0f6a01c2065c659200e44d434b40c98c6a0322040c5170c6a269203bc081155901be03b806f088903262b28390814f17e43b684de8137482c27f80a70135031e31e84f9011d03062ae8565017902fea0c920103d21682048c1590162024205ec4d706f502e61498768816b089c14d91f9063a0cec9d0408989ee0222059c4ef0e5e003a04ec10702b901363c2870928764d7401a4033949e0b74536401b8166294450480ab0c4616ec05a8a290176114c51c809d14360aec4fb84030baa0cc4976860b0066006c3e984af13c6157424087090bca0ae407c804c816b20844fb80bb14364bb487989c10356296a059c0b5015627fc1168a110c4602cca2189ed066a272a05ac0ab159a02ec2e986230b76241490e806d112616ba059c7cd200e48bc19d93ef09e21f4c3c287d50f36174c31185bb0672422c2b089ff0f864fcc4f6816302be2924a1d855d07e21e52055c0ab14d102be27f84592002046c0b281e6815729ac2e985bb06fe02bc0558a17016a0d044ef833b01662814229801125da1f543e6879b200e138427f90010c9612fc00b90352162128a05ac0b3140a29ac2e985bb06fe02bc0558a1700220cc403383f5223a277c3d3863b07f60d3c00b8a5c816729ac2e985bb06fe02bc05582e3142d02be1bf8a6b149a02bca2187cd200e02cc56693af0f4102ce0088a4d14d602bc1bf94430f9a401c9f68a410b7602d450b80b300ce0d3c4ef40b580220ce47fe90f513a2295c3ec89de8167293453580af06fe510c3e6900727da290400887d50f3616ec2e98a1700ce277c00b8a5d275e1a12057c9d1066a0042055c0c327360cb452083fb12be28d2053c61d054203d40b7406d8a0a01b427f8006813b27e42188ada80db13fc891920b251a01b4802409b8c961ab204cc29b0c4e1ed204bc5d70511006e2dd801a81170f841ef851081131a843f18684810f0cbc0009438810308b454d407b981601ce6088c0d181e01ec5e88a0116ce4bb43e6900700e62ff43198fa317d101ce282807280fb40840d6407b96ce303c500815b035a0cd481087d50de60ce460c8b0d277a26e2039cbf720f22fa2038c71f09a60c72035c1ef20ba09fa031c38b08f101660ad817e80ab2eac60382f91a35008e2c68a6c803f007c011864b0ae9014e2818185000d01368da847508e6043c2a9404b934223a2020c65d0d2900e60b68700806b189c15b403188a20452017c777055900ae0158027804e0cd41988a9280572a8c5eb832f16d5009e2b18b60802727dc006ca1b066229b2005caed156e0bbc4be4007897e0eb2002c0c52505000e0058001004e00141ef80390006001c09f8079001a00bc0258ee11a9a05cc0e18221263e390406b835f0cd201fc2358db11dd203b477b8ebf02762f72006c007002635e4739813f005636d406b806304363a840068070805700ac064851b0a2e01f404b869f0dbe1ba40188ea12682010476140318a36145401a402b8482014a009c3df02e6070c05e80d708d6004c1af802b1c9a35946d08e5b00fa04ec595402b88d6119c237802b00aa080c0fe8031033e1b4435381f71b524d046d6403186be00c4765402ba38a1134026802b1ae2003474c404d9ab200346d4403184424c7c0b980ed0d9a0d7c6a9402b8a36145c12c81d90b024a0a009c46708de352435787c8800f0f7c28d85190a2a00c401f8013009639cc0b981c31c6a035c6b4807f000e03946d2802b0cf21b6c35591671cd64d047338203157d012e739814500f239ba009c03107be012c0178013009a014e2268ea0809b051403c844d1d3900be6ba804d1af1004e063801302e6051403c80531c81004e063802f025a0f7c7708079028e3c540558db5013a3c34009848703f6133c7618e4504d60222025c51b0a2a0334025802f040601ac120800d038a1b7c34f805900e305cc722405987be05cc0e180d700b101ae01f83df0a3614646bc81730386359406b80e51ab2020433b86a903ee0d7c6c0404b87be012c6bc8d6d038614cc038404b819a05cc029844d1c7101060fe809a806338646b08173028a381403c8e091c2a00342268e0c801b146c28a82030482466c35240038072000c0068e09027e01e4737851b0a2a08246b4807b089a399c12081c50d461c0a006c139001a3584074813f00f235d410480cd009600c46b8934107b635b406b802f1ab200f402086a700d61b54349817308d635946c781f709b60efc6c082531b120b840fa406b827e01e46ba81391b75012e37280418da236ea018c2090a36145c0ed81d9057e0b0412c811f1b0206346ac400d8272146c28b8515018e00340188041027e01e40258ebf03fe05cc72081a127321b4436986d507e61b9436e87670dfa076c74e82bf038e211417c847d0969012e09c8dbb0da21b4c372909f0dba012c0b98e3d0d4a095474c83f30df9012e104813f01d2146c28b851503b6076415f82c104b2047c035914b038a0fcc37e804a80d70904226804b9d5206346d44041801a) (ReplayFast.packedGroup 6 0x3f40558225050e424c008810301fe437c0eb81bb021a31d4630810b0c56409400e80df063250ac62c410d8cb2175c14385bf00ca0d0469591f92302409439080cd1959042e14385d70b7e424c63a90210faa1e6c2f687cd200e040c32c8225004a055434292f1083a30fa07fc1030de21bcc07f87d5204231d2081c335065e31d2080c0fd1a8202ac8498c770666004441c87d50f360a1c2eb85bf0bda273419581bb0fb234b4812841280af196411285d7050e16fc810862b0fb21f5488e824b0de641943cd85f70c7606fc4dc8263036e17b4066805681fb03f45ae8b5b0ba6021419d80f3044e04043e690070b7e0044194814b2052007483c8b38820302f45ad40fd86f6424c0794057a5c6015c44c409f865e0042012c0250ba6175466f40258f9a401c32b8505004a027c07e81010206042c601909318b1042e803876d0b7e13dc7d1843907ce17e42fb833b09be1f440a590291621040e82f863f1f462d22080c5bf16ba31dc68d822509620ce400040fd820203f460c8c7682030a4c60c8bd481fb18fc7d18c1918b1027e61f8cdf02b6424c5f7905f083e2ce2012c7cd200e1e6c0128cdf01fe511459c829317dd009611385050a0640e42df8101052603f40128c21195e027c266833b0aba03ba080c227207216fc08181010049040e5ae84d51842040605a801081fb089c28285030c8e40e42df8293004a308468d809f0eaa0cec69691f7281a503c0cb4025a00e5114601838f0bee3e8a00eccff0202313400e8d0115a6172439c8b4114c6174c392808517f20cec08187d521921e6c07e82770c920bbc2be91f7021608d4008855d0ef632e4677883d099a0094217818b1439040e531801d020633fa07eccf50a2e04046268ad31a02298c2e98a41287232e48b983e701f9042e1778663002100760808c4d003a33fa081c37f2885040668083390202418c520410197f22b4c67f8a790022172419a8aef1682306452040ff84520d042f0854681fb339c1f58a1c81f7189c31c933704e62962079c0ab14c503a619983fe81cb292c2758a22806f0f942758249006d037e505942b185230cc6188c2f0c66188c06f8a0b01ca03a40798c3281cb03945e58c3301ef13d407640f38bbe3092076c7b71439039661280df18622dbc31580e5185903a690e85c9154d039661985df0c7e30c42dd921d09ee13e45058c290a0a287206fcc3112022dba057c06d069e02ba04dc09b00d9037643792ea817b40840084039986a1edc5064027804e30cc63c8a1318e631dc62180df15620372013c02718ee2ae463c8c7301b22e0481088e1057e1f5463284d90f3643b431790c723a231442ae8c430ef606dca1092ee804f00e401380bd18b20fac05540bd804e004463a8ab520421f3480387d521924fb462690ed18c21a2c61f87d90d76157421c8b25017a03941fe4027804e2dfc55b80e918b603b427b8c4081db316c55b85bf16fe189c31985d327de1f8c3f090c90f361e144a08c6321da431c81282730aba219c91280ed0c2231ac22d82f321d2141a074c3eb224643cc87083ef18c5009e01380e901e613c48728c4516ea2ab487688e118a503ce2dd85d325d61ac489190f316e6013c62340e9804e03a435883eb10dd03a62dd85d325d613c427c90e5186d009e01380f70c6603cc0748b7109ee3e8c07d87e281d303b407487b7138503de87680f396e603a45554027898e188c2dd86330ba60fcc23e93ed089213d43f187e10f361e1407e90c704e640942ae92250c3a184422d8c6b0a0e0bcc87485d30b7613d4975802727da1f843f184f5089203f407980f716de03941bd40fd8ba616ec97586330cb203ec017861481f7174c2dd92eb16ee149c53e40f7a7da1f8c3cd80f316de431c2ae80f5836e29f2079c4f527da1f842e985bb25d61e1419a943b0aba431c55340f1a0ea06e2077d40d281e02fa072cc1901b2039401cc0391566298c6388c3d0b92177c48992ea81cb306406c83eb0ba603940088c59187e31d455a8bd50c5613dc2dd83351615039660c80d90ba60fac07280ed11a61ac45568c370b764bac47084f918a643b462240ed8c4e174c0768c4117ae2adc27b82f923da23e48fa8c6281db189c2e980e915262aa417c84f711f2013c2ae8a8681d316ec31386330ba6408419a88e10faa1f4c975879b0f0a13c427b89b108b5039631985d318320d4c5ba8b7f14fa2dc41bf85bb09ee3e8c90e87e30fc20cb4293879b0f0a2ddc8358273128a25b40aa40d998ee036463940e1853e0c9206fcc5101b21edc50d40d997b22e0462180df186631e406c84eb01bb3174a158a1a81b303743ea80df18661f4c3c286b7095e1d3417c8299082e0e0423980f901b1037e06f855d0ad2431c63240dd81ba31e206fcc7928761f043e780dd8f6620e206dc241006900f601e87d681b331e455c8ae91701034e14d86570fc21f7c3da87cf104901ce5518a9f0b762a9406c8aa10ba64bac19680db035a034c01580bb153613ac0398a950696488c4a240db95462a8406c804f14f5036606c8a9909f22a5a06ccaa301a601b454d8a9709d62a54876807b14f62a9427b8aa1009e2a7a069caa3154a2a7c2dd80d3153201b454d871d152d034e5518aa5153e2a5c83c87df0f9e4ffc3118aa080e729bc2eb8aa30b76131c5528aa10c4618cc54b879f09ee)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c32e813515e61e1c113861b029e053404085890f6a1f84590408184a6306c4cc899d0d32020428c851b1a6219f433c81ed0dda1b540ef81a31cd504d669f813514ca306409a8a6502b633ec09c8d1509ea112432c864516ae17841a186730fc20d3419c9153046e0c9c0b58bc10c1a0a5c2d28269287e349a09cc0bb026b31c469f833f19f62f0466c944b15e504ce27c8cd880d3316c5a586b100d22ea2098c34502fd04be5e4898516fd03f607e812e81570c3c055412f90960042096c529016d04ae9c1866f14c5049e56a8aab06622a0a091cc4f15aa0cbc5d0411f82aa2eec1978aec821734ec533402594c6047c012810b15f1009657c811f18ee3504531801125da1f3481c87d506620dfc2dd89b3044e06ac8fc8d2d067629aca158d1b19be0f9c2ea86a1010e34dc1b7802523a600744a28ab1195d047e531811f02b629aa08fc33920fe015c57c411b89ee2c8208ac33311b5037611389d28037006c5328a4b14461e7c533401b80d6045403580dd00d616ec2ea845101e6006c50f84f725d6047c19a89c4803703cc2dd85d508fa1e7c4068809003619844978a11023e402430b806700321f5419d89db14921e6c00b41158c4218bc0798115023e046c50f8a2109ee013a08dc0f30baa10c43cf8a470382272a08aca2914a2296c27583b3219503761c180dd145101ae5138033086201aa06ec0dd0c5627da006c62301ba27dc528862f0176482c52d8a1b001a052c2b492ed0536453206ec4bf221e026c1c08a51080a41dca2a407d94b62c843ef87cf00f901ae07985d514da2c843f1879b00d6289c876937d14b101ae0798a6d16421f8c3cd8753085607841ae84cd0732157403585a2818f04440098a6d1486438406e8a270b7a0f8c21880f316420a8c06387e314be1d4c3cd842b03c213341cc855d00d70294142893705de4c9413e88f103c601aa06ec01314da438408889f507e6290c31e8659103603cc3138b210fc61f8486484d90f361e14a108a5f01aa29642dc8569076e45a401782fb04e214ac1e284b3089610d410187bc81ab27d4313862f218e17341ca82730aba15dc4e9853d23a218441d781b712ce2782009c1110baa004c06e811b022a2de431e87e30fc21f7c3cd87850f9e03cc06a8121009e01f2090c5bb25d627bc29389be81ab188c2dd90f301aa431a08ac9eb07f619ac3ef87cf0229046e27890e504c9045681089c880fb01f44f740dd81ba291400981110baa045452d862f218e17341ca8535023615dc24d80a1814202a208dc11121e629441f38a450892431c2ae85070f2a29841d0876107d20a4208ac5bb0baa18a408a8a6126ea157c3c582750f061f3c3d484e5288617ac11f89d4822b195c08a844913ee275481087d90fa6278c53a8283141104568ef8a5081bb286c4fb862b002616ec08885d523c61f543e9879b0f0a03742838a5107ce27543aa943914b617dc863855d08b603ca06ec5bb23c620848798a5b03562752009c0dd13aa03744fb85bb022a28a431581111562294405d8a1b23c61f543cd87cd0536004c1f1944911b6045c4f1814b14c211ec00d40dd822a044408d84f901ba41e43ef87cf09f2047408f9021139618ac84a89c4823f279c3cf89ec823b059c411411b822a044427c8507017603762dd85d501ba03ca08ac1110baa291450e879f1476045427885bb13d6046c05d8a0e823718ac19883fb243904560888a1d0f3e28ec411814b02ce27ac507862b05360cc446d89c8822328dc51985bb023604543258a39282227a4315811d141a478c03387d50fa604444ec84d90f361e14278834f002e28c428b863b0dc2111c3af8a34823b28dc08d811513d228cc51a89c711c23ff4517411b822a28dc51a8623147250441fd8a330b76046c8b0879513d2514c4e3411b946e28d43118a3928220fec5158a330b7628344f4833100d248744fe89d909e21e5451884432675045651a8a39146e27ec4f4811513b217841a18317138d04564fd89e9147218fc51981150fba046a08ac60913d228dc51a89fb147218fc00d84c702361f4c3e68785200e1adc3d084af09e21e542288114823728dc81089c6822b0be451b86230e1e1e149f9943b14621574a04941902120b32088c5bb0faa1f343cd90070d0a41cc5bc82f114620cec515801713b1043e4ee8a1527ca27c2086c5030331040e82382328203316463b84f7187d03361cb8348817b175c06640ab8f6608b401540a38c4e0bfc0df870a813f146444a4085823a192c0ce865f095901662fe85f92045015e042828716ba174c5ad80ab16221c941bd828500ae03cc1a6805906e5021602b80ab01e6027c1b3808500b305ac010922302d2056c8a98059064e1834a0b80a30b6208ca042c0110156150402b809f0206505c14a8fe280af02ac19683390a82042c2e98011017a021402b837a817b307c9fa8c74813f03cc080809f069a0dcc1a6816b0042488c0b4815b22a601640be83270c1a4dc42d9846b0465027e05585410216174c04f8c1f010a2f5204fc10b0ba602ac2a080bd16b631d4112809f241902f690f87df0f9e02f2085c0ab0a8216fc6a08b5d18ee4ce4008410181e602ac2df842f0a1a132c2f687a70f4a40743e7900701fe1504080921f1a8217d463b4101983e17d45ea40ff869a056c9e8805881fb040c00840ab8202) (ReplayFast.packedGroup 6 0x1442030c397055500ce2178618804701845368a690c660204011866b00d64e6c019406194da29a431980810046153c335806b180a02bc0194023802a018450c87e3219201ac534802313a627d44a08ffd14b1018606e80b1061e1f7c80e806081631f8c0408a69004629b432c80b10aba02dc08880150ad2168c52c82ef218e278451382290b3502de4fa8a6d0b12165c01180b10aba145c52f82ef13c20b54187885081631f843c287e30f3629b45348633016217c43288653027a27d417f84af0a2a29642c4806b08fa206c40b8a6d010a289c00a943705f502c60a587e30f3602040888015099a289c8138a4f07ce50e44e94081a82229b2035c0c7002901864fa829b10a20c7201dc26f00ba04141658470804723c400a8023144e281c536803b14d2018401993ee80c327d417c862714da18fc3f187e10f361e149ca933701f6297c52c845101a900ee01191df144d008e05d8a4f00d6290c01189f5002a29b49f687e1140e112432c863f056a29641f280b10ba60ce40bf80930fc61e6c20f89e101020d0c34190650de616f440d881713a631b4112900f0076097c0db89b90bda093452f8201086e0abc030839d06ce39ca035c01507e601ac08840b1802a0fcc536814b02ce293c4908a4300360442056c6270c462c12050c34d02b6424c8a9833904720c9c05080a910da0c8405b80ac81530ce4193915321260c840bf8845123902868498339069a056c11c8503013b04b40cd409789ee1652045c62b01a502163178abc810316f404b40758c461892030c0e105f900b6016838c8093413c0f540478b7a47ca00ac049002a2fb40309093008d012600a8cdb00c2011c0ad8049069a018e60c915306720342024c04700c20054640804918322cda024c3430092021427585c7002a0184023834d06723fb45658335021d018600a8c3d002a336c030804714c61edc00a896280c3005461e804914c6188c00a8085098e24ac0988cb72166320403a8b9719922b2c04081ab0139011e0888015802a011c4e78af5069a0214024879f18320ce48a98ac101fe05ac306850b1299011e00a808500922bd43cf84f714c62c843ef87cf0092298c311808b1581005605480490b92021400a806114ce13dc2ef804700920cd44f8406180921724042806109ee177c0318b3f0f6e2c3c53192eb045a0cb419a828d02b60392031c5df010a13dc02485c914c64bac60c812a80c3012467e8b59097e140c3db83ad023a3074089811914c6188c0308c1918e501861a98451010a012414e811501d2052c699819b0c8e0eac12280b100c22cf200ac0a90216299c5ac8353183231cc0248333044e0214224847d07ce195c531837f0c6e4a240508cab0a2a04cc2ed8d3300c6307414e86970e0a00545e140638a4a0124199934726760bbc5e1917508aa018c2ae829b025104ce27480488217021427980a9009217242ef863d02162da44f8410b8bbe02142798449009217241f38a6325d62c8419683350fbe1bdc26f814b010203969d58b00815304cc02485c9010a0f9c2638a63015228fc279863714ce162c544851502160392054c04914c6188c04284c7026202a467e84490c6e04d484a80a0826b08942f1808507ce012432b8139052e454c3008c728153298c02485c9010a0f9c31993d315121e7c19a8515015104ce04283e7098e012432b81330036299c03a8a5528361f8c08d8a6282671edc28180490b920214531811d0c4604cc04086650f9a401c81c8fa3183a135406c413384a603fe19c80fe82570204024411d94c618cc8a08c1c821f02140248bc30e3a2e5a050ccab00ea34a2042c11d01420afc2aa811d1a2e0c3c042810e823b02eca1580a1057e23d2042c0850091043e5258c5718322d1c0508049174a18ac56e85c915dd0286050812b0a0a27c402484ff023a299c5318a15015e0cc4087412b814230043db8a4a81430284600812b2126292a095c049174a315c1988ce50c56345c09587cd200e25e2095c04921ae199468385c700ea3252085c07514a902a65c58075175d0286a158a0322c20124531810b14ce17043ef87cf01020124311809d8092199445d80752279022e0248075010222ea042cba5066a2b7203ac07521da4094863821b072a08bc23984c5106a05742cf4075a04a431c10d81c90092298c31180f921da15740dd809d00ea15dc054817102ee024c8e7808b010202142e48ae30faa1f3437984d9200e09441138c4b09e204aa042c04901020214559409da04a431c10d83950b0602743c781470141027681290c7043602742cf413195024d4466d412b809204ac66d8313199d04ae25590791a6502160248a8b15d62b2c568862b05360af482c84aa8103246419883331515012669f8a630092508c040835114c9020666c8d3f14c60124a118633026a04cc68a80810bbe0f9c7d187e30fbe1d4c37b8a650a0640a409f80848093299469f8135028204ac3f0870f0672298c8498c19069a056c0988bc10092306a0a0cd3f14ca424c60c8c1b06862d5a09fc44726e504d60998d151a7e13dc66c413394ca1414040cd3f19f604cc67d863d01022d5c09a8c1b14ca2f048498c710f0e1a2209dc51b034a39ea040c08114c904e628a93c281030204a158d14810333ec09a8c1b212634fc531813319b20f9c67d84490bbe2f04313863d18e2)) (q (ReplayFast.packedGroup 6 0x1414278804a816713ac1ab8c3e816315742b490c7176901c65c0894118c901765d1894119e101665d58bb50eaa2e72021c2270bb201c442f84d100b100a63178235046250fc014805d008502be8fa801681532c141438a8e8047432401140a7907e0fda052c123024e0cd41998b7281430124663409d98b6420462740218866008202dc05b046501b6050837a80b70414137405380a617cc2f7826109bd014ea218189014e1f32025c5bb16f24bac00e402187ce0e6a004d4390a3204ea003c425001a008402d814b18f2308c14e8017009234741f28d410c722f243138ce1000e340c22484f30156186a003c01702ae35045e4862718460be40ac8c790b7a140c0298007097e40d40048109022601bc0b9809d061a0dcc02582850df202fc0648d3880b700340108c2318f201b4084805b013b35045e487e50e1a40748fc8afa80b733840248d1d0676016c22384491a06140c25f90350336049406b80b10945016e19d8d411792308c32e8017092a34e402d8d030a06191c22884bf206a066c09284a280b710c45e48627184618e414e80491a3a0f9432e85bd08fa13cc422817b02fa024c196874b0c36016c173406d9792012468e865d136e26ec00b8d4119c201b419d810d0332065468184f1014a1124215875108ee011402d809c80db2f246a0862705f218e414e80491a3a0f9432e85bd19c210c4054819909e201b2054c0491a3a19741a9836706c62d7c0bf82292826140c2868d031e22112434c406d8862012468e810d03320654681850d014a11247a086710855008600687b718f2005c0248d1d07ca340c224802102962f2414d8d410c4e18dc3d9806d0c350086681802118f2005c5af822917920a6c0248d1d08920f9432e89b7137616f46a086270c6e1a64022805b19c2027621884f31cae1434730405b8a3614640248d1d136e26ec0a7814d0992023436881a31d2214342bc8ce0808b146c28c8e5f27ee3a32010c00d06b6012468e80171a8200840a590291a06338402d84f3079e078469c822305de1e940224021809234741f280210f6e340c910806d89e6338202dc399074215f469c40218eea16dc63c8bc915f61ecc8944017802e32c400a800d00da03b400680170032037c036802125da1f3481c87d305360cc415f8caf0c4616ec0248c9b1222245432b84490c6e254c3da85990a3617fc0008329029e0534563867d0cee1cb4369834703460a1c02d406d802e32bc31185bb0032037c5f1829d17220cc4976860b05f21f4c25787090f0a0ae499b943b272a03e4651855d195211cc8da862f205644c494240219722005e00b800d0033056c1a680a90a06056c03e833900da0d3411c809c802f005c05780df00420dfc00c80b306620a6c168800d165e01243198b2d0f6e29cc50e8ae3089202ea059c0df002e2bfc010873914fd022e31982f30c9e00541d885bb0b510066010837f0092006406f829b0092005c057802101162cb453984f5022a003450e814b06a240a2045c02106621ce49f28ac2802f022c02480df0042005c1988019816e2e1a00bc00d002e02bc045801501ee012401088fb11ee325c64989fd003231f200bc021015e022c00a85bb0ba60d3c02480df06fe23f4a2187d50f9a1e6c8038017143a41e427a8c7c81170034045804918fa037c0108c9716421f7c3e7801525da2e1a045c0b3017a31fc31d80af01be008434287b7143a11240458b82817b02cc05780df00420a4c50e863d08922e0c55d862b0536408405dc0cb0f9902ce057835b01660a4c2be8a1d250a112431e857d0732177c83c848b0fc212bc3418719129102ce010837f01be02cc0088ca7066218ec0c48014816702bc06f80210c66046c3f184d90f6e2874224808b1712508400a40af81be00840578247016601245c340b381be00840578247016602de27b8b82816702bc06f833f0042091c34387df0ede29fa058c5fb0f1d02be06f8b63015e01245ef40af80422f6c2ef84f707ce01cc31583310cb2408411385c90faa516c90e409b88920a6c31380990c1e254c9fc40219906012464c83e7002a008406f8ac5044e026c50e890d12120b3c121866d17a6053c0a685190a3602ca010c02100fa2f8204dc02117c200f63db800c80430afc5f080210c7e24344848cad12160ce4061806d158a326459885e1044a005491782cf050e026c3f187e120ca1e6c387878525e617b45c7856f0ada0a6431382f9047a033401e8fbb1ce612c2010c021067e037a04dc63f07110206803875d20be0dea010c00d06720cec0b58021010201b4849815b01390206285833b0672488c006850322a6056c0b4860d020602a203ed093001901b660c800c80d71bcc4dc8287017a1004000836f1df5013e25e908f060d0126a15800c806311249bc824280472ea4685912715bd007e311862716fd006e02b8af6802701cc1168ab6801b004c011800d13aa005406389f721da01ac52d400d802629ac00a80c70222004c51480230baa006c21884c70019004e01180150222004c25f8451009e006c03684ff09c600c400f90010136110c00390350b2218bc97b806f07a21614024404f804600540098111224643b4079807d009e13dc4f688e11395013e2e980231642013c09087e280fb008c00a801321da448c0888a4709ee01f2035c8e101e500ce25f910f0066) (ReplayFast.packedGroup 6 0x26e412792f1169a0a1468893b104f602e2013c1510d961b3c33c872d037a075c1a340258022003400c802b006600e43e986230b76195c3db802515722a4442d885715ae0a6c31b844912a61ed413485990a3606b4194814b029a053c022808d09d61b443998017070e068c1ca8e7e804b003401987b7003200ac3d9801100721f3481c87d50f3643242dd8657004a314402e8ba3044e44a48fc814d029e009c5a2804b0bae06dc2f6855d218e00ea013c02b12aa25440088019006600e43e682bf0b76094c1a38cbd0e56027c1c74025803200ac008800d006600e43e987850faa1e6c26c90c906a2188c2dd8637004a094c01380710182310c31784cd27261944a108017050a12bc0aa809123a6016a013c01900561ecc0068033004a094c22480110c6e1edc02480390f9a40e43e98709057e188c2dd8657004e0a6c2e1912923f21b848a78953029a053c1a3851b0e561c9c37486790da2077c4ca81a303da39aa013c5bb009a2e7431783e7022e2ac45de801723a24cea012c011003200ac3d980390faa1e6c2dd8657004e00dc58380250bae06dc2f680b1007701ac00b4037844e11240088637003200ac01980390f9a40e43e98709057e188c2dd86570536170c89491f90dc2254c0a5814d029e146c2c7803b10fe00da01dc0110c6e006401580390fa6188c32b89530d061c243ea879b0de616ec4dc8287036e024c05185ed0ada05ec07c82b90c9e0c042479402804f0064015802680731ecc44e40338056006400880d9006602ac44e4033806601cc01d8033005600e400c80d90022188c15d8bf307ce17545b688cd11921f3481c87d504a60454a1c91f9029a053c28c851b006f1ca41a340338fa61e14384802b00320aec06c80390092004431185bb0cae00cc01b80170f66010402682f90c1650ec15c84af0aba4d6c07c85e5236a2624239404d80b22a42020c6390f0a18bc2e68273218e25148e8804d088e18443bd8ba326ee259c5de403780761f543a6840b09d600cc3e987090f3600ac00c80110f6600dc65e8ad717460d7406d8408806f00ec275802b003203640088623089200dc5588041029624e40224033802218e43e987850faa1e6c3a6803b001a00e41a9802b0c4616ec2819035097e0eb4228811300a6216422d855d26b6431c3178033002d014ea07940d0c8e03bc2518079167900ee01580190576036401c80490022188c2dd8c07175601548f183310c161f4c25787090f0a00d415c933728764e540dd80f91a1a1574688853b236a18bc1c9911b225e04da01cc02b0032012400886230b76036415d8039007608a402988c9119a2fcca3c889d0e361f540a6814f09ba146428d80010cf20dbc36a807303460a1c73740538056006406c803b0b76012401c80110c46058419e8b9d01564eda01dc5bb009200ac00c80d900720aec0088623162a2c1c31c91e306620be430587d50fa612bc3a687090f0a00d415c8653266e4e540dd80f90aba2d445a990250a7614dc83a91b50c0e18bc00b83930b3a154c24e8033026d00e66038b4d02c22eaa015c019002218cc01587cd200e48bc01d8fa30072014c2a183411799014e01587cd200e0044029855d27de13c4917833b001a0194077806280cb00e401587cd200e00ec9f680110c663e8c00c898b1869018e01c802b0f9a401c008863300763e8c0298565003225cc0aa403980561f34803803b27da00443198fa300a615942ae800d00720bbc3db8cb48073003401587cd0022401c01d86331f464fb401c93e70f6e2cca01cc02b0f9a401c01d93ed002218cc7d18019007100ee01d802b0f9a401c00c800d00921edc461803b0b760044033800d00921edc031802b0f9a401c9f780650c61018e01d801100a615942ae802b0f9a401c02482ef19c641e4660403b801a012400880530ad200643ac85650aba00ac3e6900727de13c4917833b05d601dc01d8bcf17fe1eb40778922807718bc033801100561f3480393ef09e248bc19d87d30f0a1c2400c800d0092188c19f843d01022dd4a0782f90d6e00d457484af037603e4078803a80a7004401587cd200e4fbc27887d30f0a1f543cd86330ba6188c2dd845a805700640088623113a00ac19980630aba15a40299455150e005a031c011113a00ac199822d065a0064006808b00e6018c18887b7014e2a14052408b80222274033c01900a5018e0088623001a10ec04589f28057004444e8a53003200ac00b84eb00a70124358402b80a6004444e8633003201242dd80a70d6213dc0478285005615742b490c720d9014e008889d00a60a142f3802b865a006400680490022188c05386b1023613dc3f18c6b0f360bcc1d882c9005601b417c80f480a7004444e85d3003201242dd80a70d62046c3f1879b0bd615742b4805280330034031801880a7029c2188017218e06b48108b7680972b5c1438b44804b2a441438b06802300942dd800d0ba6012c024801100ce478c19882470f9a401c029801d097e140c3db851118062c442178353281e20f4a06855d17de02fc43b8fa280a716ec025801123c61f34803804927da41e4662404b801a012c00b8063156a015c1a985d30092316461f810107ce0dfc07e818900a618fc4c8814b20522f52031c00d069a056c031404b801a0fcc00c85d3001a0dfc07e94430f9a401c0598c59236e))) (q (q (ReplayFast.packedGroup 6 0x40d425f842f038201ec31790ed226211c400b80f9020e0e041f280530006010c290401f801e00440008007001608b446288c1003204bc313804911a618cc2e9865909ea4fb422487e30fc21e6c3c2809908b63a442b6856f00c1003e0088001000e002c11688c500e623048568019025e189c006804911a618cc2e9865909e2140c9f78bfb10021f8c3f0844907ce30ac3cd808728721a0c4a9803106da146c0a6814f011a003c36881a31ce5002e0038011003200040978627001a012446985d30cb2239c4758bd7156e0be48f68c63001613c428193ef18d6313c40087e30fc215742b6856f08921e6c3c28477218e1adc00b84b308620aac2868e84801700440008019025e2f5c17c88eb11ce189c02488d3000e174c32c800b189e027427a84490fc61f84635879b0f0a11dc2b6856f0d6e3a4425982aa80170064008800117ae001c0979035085e190c0088019156e001c000812f17ae47b463184bf0c5e114423883932262041c81a90ed08fa0be402488d30ada20040378603269a13dc18683151f824ccc7f540018002001c319803d003e009c00580210fc61f84341802305e600341a882bf000e174c0088bbb004a2c148ba857d019e1c8a012c011114200645bf80230892001c27a879b06822e6c1f38c2b012e05340a780250a32003a012c01100322dfc00385d328722a3a011c04900222ea2005c027007a006402480070ba6004400580230fc248bc9f680250139008e00580070c660064024801100d20034008800700920064013800b007a1d3c9f787e30f3618cc32c8449005e008c6318c4100da2adc0db9449015d008e0138449001a0044003804906a2002c01e874f27de1f7c80e87e30f361a0c3138001057e18cc32c829b013200c44a981f3029a053c007802d10e9003e28d803f0022003c33d87490e5e1b14277852d091a124402784cd00a1002e010800b0fc1008601e8049000e0044011400b8f0a002c006800105e60c0417f8627004e007c01e8351000e18cc02480110e9e4fbc3f187df203a00848ba872280431d4c3a680190092001c2e98659002205544c682a51a1e2bb408f887d19a60a6c2248021044e04e4a1c91292212254c28d814d029e003c046873d0e5e1a041c284ef012a101a005c2530c4e009c00f803d000e18cc00c80490ba6196400884af0ca21574060850b0a1e0bbc005829b1a1e268c2df822710fa334c3a78449002e1a642188f68804f007c01e800105e600341a882bf000e18cc024801119d200ac5d0862719763e8c3f08785004e2d0ca0a91750aba4484391401f807a001c31980110a2e007c65d80110032313c0248ce9000e174c1f38fa30fc650e456a401f8aca006400380110b8a007c31380a118820a6c1aa401f8aca001c2e2801117350006008800d0002007c01580290c4e1edc5d0401f8002007c0068049000e004417782930aba2e843a7877e80571edc67b4029801a0d440248007002215949a5851f18d6074c1cc84f10df61d3a011c74f27dd0006003800d009200440008ba927da1f8c00f8a8f005600a403a80228057004400c8b7f044e16fc3cd800d00922ea400385d327662e6c3508bba800311f400f82530032012400380110c4e1d3c6358001018100a62d2802880030a6c3138023003e001c3198019009200442ae856d0ade1594177800b218e2634152811f1a1e089c00b84f50892011c49080cb0a32146c000814d029e1c141b6836f011a0ae473980eb1dc1008e00f801100461574177883a80470124003801118d60f4c27a80230f8d007e003863300320124008803d0056007c034402b8056009e00c8011189e0294013401f800e4fb43f087e30f36112427a802b001a0d4431980190cb20044019801f156e2dfc635802f0aba318c863801728923102019c011000e4fb43f087df203a00b41a084490c6613d4341803f0fc61e6c83285d311422a3c05485bf00be06dc979856d0ade03141ce8fbb1f7d00b61a084490c6613d4341803f0cb20bb4427809a8057001c319800d00921964008887900da2d2c3db8b05015a2d0c14d84f527da112406587e10e0a1efc018895301320d940a6814f0a3612cc0168a7713ca0ae2013c00727ce1f7c80e8341001a0d4400887ab040e4e845d0402586822d2a003c0110056340c0138c231792350400c8007004a431c81287b30aba06eca1d8707006900ae0088d411792009c61182f90c72006425f8007010a34bc642845c804f004403e8007004e17345e48c790536197400683511a82189c87990c70c5e409468e855d15f61ecc0dd922510ce16fc11383dd202e2d7c68180b90c6e112469c885912b23382013c01100fa003401287b71a050096008800d000e350463c865d17920a6c69783eb1a3a1454313863708921a5c3c0894115f50046008802b001a01240128ae10032317401980390f9a40e43d98bab016a33ac31b87d30c46195c14d89530faa43244a08d0d23f244a4113896b12de1c243cd86f3057e16ec3178037004e038c07382bd0f6a06ec2c79025002e00ec5a6828700d617b201dc657001a012400c802b004a31745d5829b002200cc01c87d30c462b843e690390f6602d4675863722520afc3ea86f312de25ac8fc89530b76089c86489411a1a00dc01380e70f6a163c8a78d110f3602e42d293b2806f2b841a8807f0106) (ReplayFast.packedGroup 2 0x340248011000234644d489ad003231d400385d3067e511414e87e30fbe407400d8af706a60c6c0a6814f19ba0f9c0044003802200042df8af68003006400380110002000c2df8012800700440008019025e189c006804911a6001c2e98659001608b405590ad00e64f949ed89330676003c00f8bfb08a2)) (q (ReplayFast.packedGroup 1 0x340248d19135226b400385d319ba13dc1f380891a6a0a4c2be933b003a0e641ba93ed0cda090c3f1851b029a053c3a98679085a10a435580048013) (ReplayFast.packedGroup 0 0x150022000457b800100ae094c00c801118ea089c0048c1f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29538 : (runProg 6 (evenMask 217) (s29538,get4 s29538 0) p29538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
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
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h80 h86 h90 h96 h103 h106 h112 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s29538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4078 u15 15) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R Z4960 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,(R Z5484 u120 120),Z1939,Z1939⟩,⟨(R u57 Z2928 57),Z6161,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4252 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R (R (R Z5077 u86 86) u90 90) u103 103),Z1180,Z1180⟩,⟨Z2193,(R (R Z5659 u103 103) u120 120),Z2193,Z2193⟩,⟨Z3327,(R Z6318 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4498 u120 120),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1410,(R (R Z5204 u90 90) u120 120),Z1410,Z1410⟩,⟨(R u112 Z2431 112),(R (R Z5815 u124 124) u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3547,Z6486,Z3547,Z3547⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4692 u127 127),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1712,(R (R Z5339 u90 90) u127 127),Z1712,Z1712⟩,⟨(R Z2716 u124 124),Z5993,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3775,Z6803,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4119 u15 15) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4996 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,(R (R Z5507 u124 124) u127 127),Z1982,Z1982⟩,⟨Z2946,Z6197,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4305 u90 90) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1276 121),(R (R Z5099 u86 86) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,(R Z5695 u124 124),Z2233,Z2233⟩,⟨Z3376,Z6357,Z3376,Z3376⟩⟩,⟨⟨Z541,(R Z4530 u103 103),Z541,Z541⟩,⟨Z1490,Z5230,Z1490,Z1490⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5854 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,Z6534,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4717 u120 120) u127 127),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1782,(R (R Z5388 u90 90) u126 126),Z1782,Z1782⟩,⟨(R u117 Z2739 117),Z6037,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3806,Z7155,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4169 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R Z5026 u15 15) u124 124),Z1088,Z1088⟩,⟨(R u112 Z2067 112),(R (R Z5540 u103 103) u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3013 57),Z6245,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4361 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1346,(R (R Z5134 u86 86) u120 120),Z1346,Z1346⟩,⟨(R u106 Z2272 106),(R Z5727 u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3424,Z6402,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z580 68),Z4598,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,(R Z5282 u124 124),Z1568,Z1568⟩,⟨Z2623,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2623,Z2623⟩,⟨Z3644,Z6577,Z3644,Z3644⟩⟩,⟨⟨Z882,(R (R Z4906 u15 15) u86 86),Z882,Z882⟩,⟨(R u4 Z1828 4),(R (R (R Z5413 u90 90) u120 120) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z6074,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3859,(R Z7441 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4196,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1152,(R (R Z5050 u15 15) u127 127),Z1152,Z1152⟩,⟨(R u121 Z2128 121),(R Z5574 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6281,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4406 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5171 u86 86) u127 127),Z1384,Z1384⟩,⟨(R Z2342 u110 110),(R (R (R Z5752 u103 103) u126 126) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3493,Z6449,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z632 78),(R Z4636 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1634 96),(R Z5313 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2668,Z5961,Z2668,Z2668⟩,⟨Z3721,(R Z6638 u110 110),Z3721,Z3721⟩⟩,⟨⟨Z948,(R (R Z4935 u15 15) u126 126),Z948,Z948⟩,⟨(R u68 Z1864 68),(R Z5452 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z6121,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3883,Z7641,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4089 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R Z4965 u15 15) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1948,Z5494,Z1948,Z1948⟩,⟨(R u121 Z2932 121),(R Z6173 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4272 u90 90) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1192,(R (R Z5083 u86 86) u90 90),Z1192,Z1192⟩,⟨Z2207,Z5675,Z2207,Z2207⟩,⟨Z3337,(R Z6329 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4505 u126 126),Z493,Z493⟩,⟨(R Z1420 u32 32),(R Z5211 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2485 112),(R Z5825 u124 124),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,Z6501,Z3566,Z3566⟩⟩,⟨⟨Z745,(R Z4701 u126 126),Z745,Z745⟩,⟨(R Z1738 u42 42),(R Z5358 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2722 53),Z6001,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3784,Z6914,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4128 u86 86) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R Z5001 u15 15) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,Z5524,Z1998,Z1998⟩,⟨(R u57 Z2951 57),Z6206,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4312 u90 90) u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1282 u90 90),(R (R Z5104 u86 86) u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2239,(R Z5701 u127 127),Z2239,Z2239⟩,⟨Z3384,Z6365,Z3384,Z3384⟩⟩,⟨⟨Z546,(R (R Z4538 u103 103) u120 120),Z546,Z546⟩,⟨Z1498,(R Z5234 u127 127),Z1498,Z1498⟩,⟨Z2581,(R (R Z5859 u120 120) u127 127),Z2581,Z2581⟩,⟨Z3608,Z6542,Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4721 u124 124) u126 126),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1791,(R (R Z5395 u90 90) u126 126),Z1791,Z1791⟩,⟨(R u117 Z2743 117),Z6045,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3828,Z7238,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4176 u86 86) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z5031 u15 15),Z1093,Z1093⟩,⟨(R u57 Z2095 57),Z5554,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3040 121),Z6253,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4365 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1363,(R (R Z5142 u86 86) u103 103),Z1363,Z1363⟩,⟨Z2299,(R (R Z5739 u103 103) u120 120),Z2299,Z2299⟩,⟨Z3443,Z6410,Z3443,Z3443⟩⟩,⟨⟨(R u68 Z592 68),(R Z4610 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1580 96),(R Z5289 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2645,(R Z5894 u80 80),Z2645,Z2645⟩,⟨Z3651,Z6594,Z3651,Z3651⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4912 u15 15) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1836 4),(R (R (R Z5417 u90 90) u126 126) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6093,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3866,Z7513,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4224,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1160,(R (R (R Z5054 u15 15) u124 124) u126 126),Z1160,Z1160⟩,⟨(R u106 Z2176 106),(R Z5578 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3183,(R Z6294 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z415 65),(R Z4414 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5182 u86 86) u127 127),Z1389,Z1389⟩,⟨Z2347,(R Z5794 u126 126),Z2347,Z2347⟩,⟨Z3501,Z6457,Z3501,Z3501⟩⟩,⟨⟨Z637,(R Z4644 u126 126),Z637,Z637⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5324 u90 90) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2677,(R Z5969 u80 80),Z2677,Z2677⟩,⟨Z3729,Z6661,Z3729,Z3729⟩⟩,⟨⟨Z956,(R (R (R Z4941 u15 15) u90 90) u103 103),Z956,Z956⟩,⟨(R u117 Z1903 117),(R Z5458 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),Z6129,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨(R Z3910 u90 90),Z7715,(R Z3910 u90 90),(R Z3910 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4106 u15 15) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4971 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,(R Z5498 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2937 121),Z6181,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z225,(R Z4284 u90 90),Z225,Z225⟩,⟨(R u96 Z1213 96),(R (R (R Z5087 u86 86) u90 90) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2215,(R Z5679 u127 127),Z2215,Z2215⟩,⟨Z3352,(R Z6337 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u15 15),(R Z4509 u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1450,(R Z5219 u124 124),Z1450,Z1450⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z5831 u127 127),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3579,Z6509,Z3579,Z3579⟩⟩,⟨⟨Z750,(R Z4705 u127 127),Z750,Z750⟩,⟨(R u106 Z1749 106),(R (R Z5362 u90 90) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2727 53),Z6010,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3792,(R Z6944 u80 80),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4154 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5007 u15 15) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2033,(R Z5530 u126 126),Z2033,Z2033⟩,⟨Z2999,Z6225,Z2999,Z2999⟩⟩,⟨⟨Z321,Z4334,Z321,Z321⟩,⟨Z1300,(R Z5110 u86 86),Z1300,Z1300⟩,⟨Z2250,(R (R Z5707 u126 126) u127 127),Z2250,Z2250⟩,⟨Z3390,Z6373,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4544 u103 103) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R Z5256 u126 126),Z1507,Z1507⟩,⟨Z2601,(R (R Z5864 u120 120) u126 126),Z2601,Z2601⟩,⟨Z3620,(R Z6553 u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4726 u124 124) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u103 103),(R (R Z5405 u90 90) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),Z6053,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3833,Z7250,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4182 u86 86) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R (R Z5035 u15 15) u127 127),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5558 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3073 u64 64),Z6261,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4376,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1369,(R (R Z5161 u86 86) u120 120),Z1369,Z1369⟩,⟨Z2308,(R (R Z5744 u103 103) u124 124),Z2308,Z2308⟩,⟨Z3469,Z6418,Z3469,Z3469⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4617 u127 127),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1585 96),(R Z5302 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2658,Z5914,Z2658,Z2658⟩,⟨Z3683,Z6609,Z3683,Z3683⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R Z4918 u15 15) u86 86) u124 124),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1851 68),Z5425,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z6105,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3875,Z7543,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4240 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,(R Z5059 u86 86),Z1172,Z1172⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5582 u120 120) u126 126),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3235 u64 64),(R Z6302 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R (R Z5187 u86 86) u120 120) u124 124),Z1393,Z1393⟩,⟨Z2401,(R Z5806 u127 127),Z2401,Z2401⟩,⟨Z3527,Z6465,Z3527,Z3527⟩⟩,⟨⟨(R u78 Z683 78),(R Z4648 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5329 u90 90) u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2689,Z5977,Z2689,Z2689⟩,⟨Z3737,Z6682,Z3737,Z3737⟩⟩,⟨⟨Z966,(R (R (R Z4948 u15 15) u90 90) u120 120),Z966,Z966⟩,⟨(R u117 Z1917 117),(R (R Z5462 u103 103) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2916 57),Z6138,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3942,Z7751,Z3942,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4114 u15 15) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R Z4977 u15 15) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),(R (R Z5503 u120 120) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2942 121),Z6189,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4298 u90 90) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5093 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z5685 u126 126),Z2224,Z2224⟩,⟨Z3359,Z6349,Z3359,Z3359⟩⟩,⟨⟨Z532,(R Z4518 u103 103),Z532,Z532⟩,⟨Z1470,(R Z5224 u103 103),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5835 u124 124) u126 126),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3586,(R Z6518 u110 110),Z3586,Z3586⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4713 u120 120) u126 126),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1765,(R (R (R Z5370 u90 90) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z6029,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3799,(R Z7031 u110 110),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4165 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5011 u15 15) u103 103) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,(R Z5536 u103 103),Z2046,Z2046⟩,⟨(R u57 Z3003 57),Z6237,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z332 u103 103),Z4348,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1311,(R (R Z5114 u86 86) u127 127),Z1311,Z1311⟩,⟨(R (R Z2265 u42 42) u48 48),(R (R Z5722 u103 103) u124 124),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3417,Z6382,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4551 u103 103) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5265 u103 103) u124 124),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2609,(R (R Z5868 u126 126) u127 127),Z2609,Z2609⟩,⟨Z3637,Z6562,Z3637,Z3637⟩⟩,⟨⟨Z859,(R (R Z4730 u126 126) u127 127),Z859,Z859⟩,⟨Z1818,(R (R Z5409 u90 90) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z6061,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3840,Z7280,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4186 u86 86) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,(R (R Z5045 u15 15) u126 126),Z1135,Z1135⟩,⟨(R u121 Z2121 121),(R Z5563 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6270,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4388,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,(R Z5166 u86 86),Z1375,Z1375⟩,⟨Z2318,(R (R (R Z5748 u103 103) u120 120) u126 126),Z2318,Z2318⟩,⟨Z3475,Z6430,Z3475,Z3475⟩⟩,⟨⟨(R u78 Z627 78),Z4626,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1593,(R (R Z5309 u120 120) u127 127),Z1593,Z1593⟩,⟨Z2663,Z5953,Z2663,Z2663⟩,⟨Z3690,Z6621,Z3690,Z3690⟩⟩,⟨⟨Z940,(R (R Z4926 u15 15) u103 103),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z5430 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z6113,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3879,Z7576,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4247 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,(R (R Z5072 u86 86) u127 127),Z1176,Z1176⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5586 u126 126) u127 127),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3321,(R Z6310 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z440,Z4482,Z440,Z440⟩,⟨Z1398,(R (R (R Z5191 u86 86) u124 124) u127 127),Z1398,Z1398⟩,⟨Z2418,(R (R Z5811 u120 120) u124 124),Z2418,Z2418⟩,⟨Z3540,Z6474,Z3540,Z3540⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4682 u124 124),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u65 Z1689 65),(R Z5335 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2696,Z5985,Z2696,Z2696⟩,⟨Z3753,(R Z6790 u80 80),Z3753,Z3753⟩⟩,⟨⟨Z970,(R Z4954 u15 15),Z970,Z970⟩,⟨Z1928,(R Z5478 u124 124),Z1928,Z1928⟩,⟨(R u57 Z2921 57),Z6149,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z4060 u15 15) u90 90),Z7806,(R (R Z4060 u15 15) u90 90),(R (R Z4060 u15 15) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4080 u15 15) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z4962 u15 15) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R Z5485 u124 124),Z1942,Z1942⟩,⟨(R u57 Z2929 57),Z6162,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4256 u90 90),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1181,(R (R Z5079 u86 86) u90 90),Z1181,Z1181⟩,⟨Z2194,(R (R Z5661 u103 103) u126 126),Z2194,Z2194⟩,⟨Z3331,(R Z6322 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u106 Z470 106),(R Z4500 u120 120),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1415 u32 32),(R (R Z5205 u90 90) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2434 112),(R (R Z5816 u126 126) u127 127),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3550,Z6493,Z3550,Z3550⟩⟩,⟨⟨Z742,(R Z4696 u120 120),Z742,Z742⟩,⟨(R Z1734 u42 42),(R (R Z5352 u90 90) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2717 u120 120) u124 124),Z5994,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3776,Z6826,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u15 15) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4998 u15 15) u120 120),Z1023,Z1023⟩,⟨Z1984,(R (R Z5508 u126 126) u127 127),Z1984,Z1984⟩,⟨(R u57 Z2947 57),Z6201,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4306 u90 90) u126 126),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1277 121),(R (R Z5100 u86 86) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,(R Z5697 u127 127),Z2236,Z2236⟩,⟨Z3378,Z6358,Z3378,Z3378⟩⟩,⟨⟨Z543,(R Z4533 u103 103),Z543,Z543⟩,⟨Z1495,(R Z5231 u120 120),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5855 u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,Z6537,Z3596,Z3596⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4718 u120 120) u127 127),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1787,(R (R Z5389 u90 90) u127 127),Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z6038,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3823,Z7160,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4172 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1089,(R (R Z5027 u15 15) u126 126),Z1089,Z1089⟩,⟨(R u112 Z2071 112),(R (R Z5541 u103 103) u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3014 57),Z6246,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4362 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1347,(R (R Z5135 u86 86) u124 124),Z1347,Z1347⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z5728 u103 103) u120 120),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3425,Z6405,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z581 68),Z4600,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1571,(R Z5283 u126 126),Z1571,Z1571⟩,⟨Z2634,Z5874,Z2634,Z2634⟩,⟨Z3645,Z6581,Z3645,Z3645⟩⟩,⟨⟨Z885,(R (R Z4907 u15 15) u86 86),Z885,Z885⟩,⟨(R u4 Z1831 4),(R (R (R Z5414 u90 90) u120 120) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6078,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3860,(R Z7471 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4218,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1153,Z1153⟩,⟨(R u106 Z2164 106),(R Z5575 u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3179 u64 64),Z6285,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4408 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R (R Z5179 u86 86) u120 120),Z1386,Z1386⟩,⟨(R Z2344 u110 110),Z5791,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3495,Z6450,Z3495,Z3495⟩⟩,⟨⟨(R u78 Z633 78),(R Z4638 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5315 u90 90),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2669,Z5962,Z2669,Z2669⟩,⟨Z3725,Z6646,Z3725,Z3725⟩⟩,⟨⟨Z950,(R (R Z4936 u15 15) u127 127),Z950,Z950⟩,⟨(R u53 Z1874 53),(R Z5453 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z6122,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3884,Z7643,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4090 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4967 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1949,(R Z5495 u120 120),Z1949,Z1949⟩,⟨(R u121 Z2933 121),(R Z6174 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4278 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1198,(R (R (R Z5084 u86 86) u90 90) u120 120),Z1198,Z1198⟩,⟨Z2210,(R Z5676 u120 120),Z2210,Z2210⟩,⟨Z3339,(R Z6330 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z514 u15 15),(R Z4506 u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1426 96),Z5214,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z5826 u126 126),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3568,Z6502,Z3568,Z3568⟩⟩,⟨⟨Z746,(R Z4702 u126 126),Z746,Z746⟩,⟨(R u106 Z1743 106),(R (R Z5359 u90 90) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2724 53),Z6002,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3786,(R Z6934 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4136 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z5003 u15 15) u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2001,Z5527,Z2001,Z2001⟩,⟨(R u57 Z2953 57),Z6210,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4316,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1289,(R Z5106 u86 86),Z1289,Z1289⟩,⟨Z2240,(R (R Z5704 u120 120) u127 127),Z2240,Z2240⟩,⟨Z3385,Z6366,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4539 u103 103) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,Z5249,Z1499,Z1499⟩,⟨Z2582,(R (R Z5860 u124 124) u126 126),Z2582,Z2582⟩,⟨Z3609,Z6545,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4722 u124 124) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R (R Z5396 u90 90) u127 127),Z1799,Z1799⟩,⟨(R u117 Z2744 117),Z6046,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3829,Z7243,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4178 u86 86) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R (R Z5032 u15 15) u120 120),Z1098,Z1098⟩,⟨(R u57 Z2097 57),(R Z5555 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3041 121),Z6254,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4366 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1364,(R (R (R Z5144 u86 86) u103 103) u120 120),Z1364,Z1364⟩,⟨Z2300,(R (R Z5740 u103 103) u124 124),Z2300,Z2300⟩,⟨Z3445,Z6413,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4612 u124 124),Z599,Z599⟩,⟨(R u96 Z1581 96),(R Z5290 u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2648,Z5898,Z2648,Z2648⟩,⟨Z3671,Z6601,Z3671,Z3671⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4913 u15 15) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),Z5419,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6094,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3868,Z7522,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4232,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,(R (R (R Z5055 u15 15) u124 124) u127 127),Z1161,Z1161⟩,⟨(R u106 Z2177 106),(R Z5579 u126 126),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3232 u64 64),(R Z6297 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4415 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5183 u86 86) u120 120),Z1390,Z1390⟩,⟨Z2356,(R Z5795 u127 127),Z2356,Z2356⟩,⟨Z3503,Z6458,Z3503,Z3503⟩⟩,⟨⟨Z639,(R Z4645 u127 127),Z639,Z639⟩,⟨(R u96 Z1643 96),(R (R Z5325 u90 90) u126 126),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2680,(R Z5970 u80 80),Z2680,Z2680⟩,⟨Z3730,Z6662,Z3730,Z3730⟩⟩,⟨⟨Z958,(R (R Z4943 u15 15) u90 90),Z958,Z958⟩,⟨(R u117 Z1905 117),(R Z5459 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2881 u64 64),Z6130,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3926,Z7724,Z3926,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4108 u15 15) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4974 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u110 110),(R Z5500 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2938 121),Z6182,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z228,(R Z4290 u90 90),Z228,Z228⟩,⟨(R u96 Z1216 96),(R Z5088 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,Z5682,Z2219,Z2219⟩,⟨Z3353,(R Z6338 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z526,(R Z4510 u127 127),Z526,Z526⟩,⟨Z1455,(R Z5220 u126 126),Z1455,Z1455⟩,⟨Z2507,(R (R Z5832 u120 120) u124 124),Z2507,Z2507⟩,⟨Z3582,Z6510,Z3582,Z3582⟩⟩,⟨⟨Z751,(R Z4706 u127 127),Z751,Z751⟩,⟨(R u106 Z1752 106),(R (R Z5365 u90 90) u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2728 53),Z6018,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3794,(R Z7018 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4156 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5008 u15 15) u103 103) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2036,(R Z5531 u127 127),Z2036,Z2036⟩,⟨(R u57 Z3000 57),Z6226,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z328,Z4336,Z328,Z328⟩,⟨Z1302,(R (R Z5111 u86 86) u120 120),Z1302,Z1302⟩,⟨Z2252,(R Z5719 u103 103),Z2252,Z2252⟩,⟨Z3412,Z6374,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4546 u103 103) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,(R Z5259 u103 103),Z1509,Z1509⟩,⟨Z2602,(R (R Z5865 u120 120) u127 127),Z2602,Z2602⟩,⟨Z3632,(R Z6554 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4727 u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R (R Z5406 u90 90) u126 126),Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z6054,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3835,Z7252,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4183 u86 86) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R Z5042 u15 15),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5560,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3074 u64 64),Z6262,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4378 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1370,(R (R Z5162 u86 86) u124 124),Z1370,Z1370⟩,⟨Z2310,(R (R Z5745 u103 103) u126 126),Z2310,Z2310⟩,⟨Z3470,Z6422,Z3470,Z3470⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4618 u127 127),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1587 96),(R Z5306 u127 127),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2660,Z5918,Z2660,Z2660⟩,⟨Z3684,Z6610,Z3684,Z3684⟩⟩,⟨⟨Z917,(R (R (R Z4919 u15 15) u86 86) u126 126),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5426,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z6106,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3876,(R Z7553 u110 110),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4244 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1173,(R Z5061 u86 86),Z1173,Z1173⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z5583 u120 120) u127 127),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3237,(R Z6305 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z428 65),(R Z4472 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R (R (R Z5188 u86 86) u120 120) u126 126),Z1394,Z1394⟩,⟨Z2412,(R Z5807 u120 120),Z2412,Z2412⟩,⟨Z3531,Z6466,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z684 78),Z4674,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5331 u90 90),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2690,Z5978,Z2690,Z2690⟩,⟨Z3739,(R Z6690 u110 110),Z3739,Z3739⟩⟩,⟨⟨Z967,(R (R (R Z4949 u15 15) u90 90) u124 124),Z967,Z967⟩,⟨Z1924,(R (R Z5463 u103 103) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2917 57),Z6141,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3954,Z7760,Z3954,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4115 u15 15) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R (R Z4978 u15 15) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),(R (R Z5504 u120 120) u126 126),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2943 121),Z6190,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4300 u90 90) u120 120),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5094 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,(R Z5686 u127 127),Z2225,Z2225⟩,⟨Z3372,Z6350,Z3372,Z3372⟩⟩,⟨⟨Z535,(R Z4520 u103 103),Z535,Z535⟩,⟨Z1471,Z5226,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5836 u124 124) u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,Z6525,Z3589,Z3589⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4714 u120 120) u126 126),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1770,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1770,Z1770⟩,⟨(R u53 Z2736 53),Z6030,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3800,(R Z7038 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,(R Z4166 u86 86),Z88,Z88⟩,⟨Z1078,(R Z5021 u15 15),Z1078,Z1078⟩,⟨(R Z2052 u48 48),(R Z5537 u103 103),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3010 57),Z6238,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4354 u120 120),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1312,(R (R Z5127 u86 86) u103 103),Z1312,Z1312⟩,⟨(R Z2267 u48 48),(R (R Z5723 u103 103) u126 126),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3418,Z6393,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4552 u103 103) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,(R (R Z5267 u103 103) u127 127),Z1553,Z1553⟩,⟨Z2610,(R (R (R Z5869 u120 120) u124 124) u126 126),Z2610,Z2610⟩,⟨Z3639,Z6569,Z3639,Z3639⟩⟩,⟨⟨Z864,(R (R Z4731 u126 126) u127 127),Z864,Z864⟩,⟨(R u4 Z1822 4),(R (R Z5410 u90 90) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z6062,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3841,(R Z7425 u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4187 u86 86) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,(R (R Z5046 u15 15) u127 127),Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R Z5564 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6273,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4390,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1377,(R Z5167 u86 86),Z1377,Z1377⟩,⟨Z2319,(R (R (R Z5749 u103 103) u120 120) u127 127),Z2319,Z2319⟩,⟨Z3488,(R Z6434 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z628 78),Z4629,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1596,(R (R Z5310 u124 124) u126 126),Z1596,Z1596⟩,⟨Z2665,Z5954,Z2665,Z2665⟩,⟨Z3691,Z6622,Z3691,Z3691⟩⟩,⟨⟨Z941,(R Z4929 u15 15),Z941,Z941⟩,⟨(R u68 Z1860 68),(R Z5443 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z6114,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3880,Z7578,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z175,(R Z4248 u126 126),Z175,Z175⟩,⟨Z1177,(R (R Z5073 u86 86) u90 90),Z1177,Z1177⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5654 u103 103),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3323,(R Z6313 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4483,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1403,(R (R (R Z5192 u86 86) u126 126) u127 127),Z1403,Z1403⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5812 u120 120) u126 126),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3543,(R Z6477 u110 110),Z3543,Z3543⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4684 u124 124),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5336 u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u120 120) u124 124),Z5986,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3754,Z6798,Z3754,Z3754⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4955 u15 15) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z5479 u126 126),Z1935,Z1935⟩,⟨(R u57 Z2922 57),Z6150,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4064 u15 15),(R Z7819 u110 110),(R Z4064 u15 15),(R Z4064 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4086 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R (R Z4963 u15 15) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R Z5486 u126 126),Z1945,Z1945⟩,⟨(R u121 Z2930 121),Z6169,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4258 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z5080 u86 86) u90 90),Z1182,Z1182⟩,⟨Z2196,(R (R Z5662 u103 103) u127 127),Z2196,Z2196⟩,⟨Z3333,(R Z6325 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4502 u124 124),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1418,(R (R Z5206 u90 90) u126 126),Z1418,Z1418⟩,⟨Z2440,Z5823,Z2440,Z2440⟩,⟨Z3563,Z6494,Z3563,Z3563⟩⟩,⟨⟨Z743,(R Z4697 u124 124),Z743,Z743⟩,⟨(R Z1736 u42 42),(R Z5354 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2718 u120 120) u124 124),Z5997,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3778,Z6872,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4125 u86 86) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z4999 u15 15) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,(R Z5521 u103 103),Z1986,Z1986⟩,⟨(R u57 Z2948 57),Z6202,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z281,(R (R Z4308 u90 90) u126 126),Z281,Z281⟩,⟨(R u121 Z1279 121),(R (R Z5101 u86 86) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z5698 u120 120),Z2237,Z2237⟩,⟨Z3380,Z6361,Z3380,Z3380⟩⟩,⟨⟨Z544,(R Z4534 u103 103),Z544,Z544⟩,⟨Z1496,(R Z5232 u124 124),Z1496,Z1496⟩,⟨Z2560,(R Z5856 u127 127),Z2560,Z2560⟩,⟨Z3603,Z6538,Z3603,Z3603⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4719 u120 120) u127 127),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1788,(R (R Z5393 u90 90) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2741 117),(R Z6041 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3826,(R Z7197 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4174 u86 86) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R Z5028 u15 15) u127 127),Z1090,Z1090⟩,⟨(R (R Z2079 u103 103) u120 120),Z5551,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3015 57),Z6249,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4363 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,(R (R Z5136 u86 86) u126 126),Z1349,Z1349⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z5729 u103 103) u124 124),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3427,Z6406,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z586 68),(R Z4606 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5284 u127 127),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2635,Z5882,Z2635,Z2635⟩,⟨Z3647,Z6582,Z3647,Z3647⟩⟩,⟨⟨Z887,(R (R Z4909 u15 15) u86 86),Z887,Z887⟩,⟨(R u4 Z1833 4),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),Z6081,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3861,(R Z7476 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4220,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R (R (R Z5052 u15 15) u120 120) u126 126),Z1155,Z1155⟩,⟨(R u106 Z2166 106),(R Z5576 u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3180 u64 64),Z6286,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4412 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R (R Z5180 u86 86) u124 124),Z1387,Z1387⟩,⟨(R Z2345 u110 110),(R Z5792 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3498,Z6453,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z634 78),(R Z4640 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1637 96),(R Z5319 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2671,Z5965,Z2671,Z2671⟩,⟨Z3726,Z6654,Z3726,Z3726⟩⟩,⟨⟨Z952,(R (R Z4938 u15 15) u90 90),Z952,Z952⟩,⟨(R u53 Z1879 53),(R Z5455 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),Z6125,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3886,Z7688,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4091 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z4968 u15 15) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1951,(R Z5496 u124 124),Z1951,Z1951⟩,⟨(R u121 Z2934 121),Z6177,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4280 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5085 u86 86) u90 90) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,(R Z5677 u124 124),Z2212,Z2212⟩,⟨Z3341,(R (R Z6333 u80 80) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u15 15),(R Z4507 u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1444 u90 90) u124 124),Z5216,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z5827 u127 127),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3574,Z6505,Z3574,Z3574⟩⟩,⟨⟨Z748,(R Z4703 u126 126),Z748,Z748⟩,⟨Z1744,(R (R Z5360 u90 90) u124 124),Z1744,Z1744⟩,⟨(R u53 Z2725 53),Z6006,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3787,(R Z6940 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4146 u86 86) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5004 u15 15) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2003,(R Z5528 u120 120),Z2003,Z2003⟩,⟨(R u57 Z2955 57),Z6213,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z310,Z4324,Z310,Z310⟩,⟨Z1290,(R Z5107 u86 86),Z1290,Z1290⟩,⟨Z2241,(R (R Z5705 u124 124) u126 126),Z2241,Z2241⟩,⟨Z3386,Z6369,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4540 u103 103) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,Z5250,Z1500,Z1500⟩,⟨Z2585,(R (R Z5861 u124 124) u127 127),Z2585,Z2585⟩,⟨Z3611,Z6549,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4723 u124 124) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R Z5403 u90 90),Z1805,Z1805⟩,⟨(R u117 Z2745 117),Z6049,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3830,Z7245,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4180 u86 86) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1099,(R (R Z5033 u15 15) u124 124),Z1099,Z1099⟩,⟨(R u57 Z2100 57),(R Z5556 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6257,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4367 u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1365,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1365,Z1365⟩,⟨Z2302,(R (R Z5741 u103 103) u126 126),Z2302,Z2302⟩,⟨Z3446,Z6414,Z3446,Z3446⟩⟩,⟨⟨Z618,(R Z4614 u126 126),Z618,Z618⟩,⟨(R u96 Z1582 96),(R Z5291 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2649,Z5906,Z2649,Z2649⟩,⟨Z3675,Z6602,Z3675,Z3675⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4915 u15 15) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1838 4),(R Z5420 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),Z6101,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3873,Z7540,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4236,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,(R (R (R Z5056 u15 15) u126 126) u127 127),Z1163,Z1163⟩,⟨(R u106 Z2178 106),(R Z5580 u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3233 u64 64),(R Z6298 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R Z5185 u86 86) u126 126),Z1391,Z1391⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z5802,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3505,Z6461,Z3505,Z3505⟩⟩,⟨⟨Z641,(R Z4646 u127 127),Z641,Z641⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5326 u90 90) u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2683,Z5973,Z2683,Z2683⟩,⟨Z3733,Z6666,Z3733,Z3733⟩⟩,⟨⟨Z961,(R (R Z4944 u15 15) u90 90),Z961,Z961⟩,⟨(R u117 Z1907 117),(R (R Z5460 u103 103) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2883 u64 64),Z6134,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨(R Z3930 u103 103),(R Z7737 u110 110),(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4112 u15 15) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R Z4975 u15 15) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u110 110),(R Z5501 u126 126),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2939 121),Z6185,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z244,(R Z4293 u90 90),Z244,Z244⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5090 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2220,(R Z5683 u120 120),Z2220,Z2220⟩,⟨Z3355,(R Z6341 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z529,(R Z4511 u127 127),Z529,Z529⟩,⟨Z1461,(R Z5221 u127 127),Z1461,Z1461⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5833 u120 120) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3583,Z6513,Z3583,Z3583⟩⟩,⟨⟨(R Z752 u80 80),(R Z4707 u127 127),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u106 Z1755 106),(R (R Z5368 u90 90) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2729 53),Z6021,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3795,(R Z7023 u110 110),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4158 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5009 u15 15) u103 103) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2040,(R Z5533 u103 103),Z2040,Z2040⟩,⟨(R u57 Z3001 57),(R Z6233 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4338,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1305,(R (R Z5112 u86 86) u124 124),Z1305,Z1305⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5720 u103 103),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3413,Z6378,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4548 u103 103) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1518,(R Z5260 u103 103),Z1518,Z1518⟩,⟨Z2607,(R (R Z5866 u124 124) u126 126),Z2607,Z2607⟩,⟨Z3633,Z6557,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4728 u124 124) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u103 103),(R (R Z5407 u90 90) u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),Z6057,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3837,Z7254,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4184 u86 86) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1131,(R (R Z5043 u15 15) u120 120),Z1131,Z1131⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5561,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3075 u64 64),Z6266,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4380 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1372,(R (R Z5163 u86 86) u126 126),Z1372,Z1372⟩,⟨Z2313,(R (R Z5746 u103 103) u127 127),Z2313,Z2313⟩,⟨Z3471,Z6426,Z3471,Z3471⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4619 u127 127),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1590,(R (R Z5307 u120 120) u124 124),Z1590,Z1590⟩,⟨Z2661,Z5922,Z2661,Z2661⟩,⟨Z3686,(R Z6614 u110 110),Z3686,Z3686⟩⟩,⟨⟨Z935,(R (R (R Z4920 u15 15) u86 86) u127 127),Z935,Z935⟩,⟨(R u68 Z1854 68),(R Z5428 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),(R Z6109 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3877,(R Z7561 u110 110),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4245 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1174,(R Z5067 u86 86),Z1174,Z1174⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z5584 u124 124) u126 126),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3317,(R Z6306 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,(R (R (R Z5189 u86 86) u120 120) u127 127),Z1396,Z1396⟩,⟨Z2413,(R Z5808 u124 124),Z2413,Z2413⟩,⟨Z3534,Z6470,Z3534,Z3534⟩⟩,⟨⟨(R u78 Z686 78),Z4676,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1659,(R Z5332 u90 90),Z1659,Z1659⟩,⟨Z2691,Z5981,Z2691,Z2691⟩,⟨Z3741,(R Z6694 u110 110),Z3741,Z3741⟩⟩,⟨⟨Z968,(R (R (R Z4950 u15 15) u90 90) u126 126),Z968,Z968⟩,⟨Z1925,Z5473,Z1925,Z1925⟩,⟨(R u57 Z2918 57),Z6142,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z3962 u124 124),Z7797,(R Z3962 u124 124),(R Z3962 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4116 u15 15) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R Z4993 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1979,(R (R Z5505 u120 120) u127 127),Z1979,Z1979⟩,⟨(R u121 Z2944 121),Z6193,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4302 u90 90) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5096 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z5693,Z2226,Z2226⟩,⟨Z3373,Z6353,Z3373,Z3373⟩⟩,⟨⟨Z538,(R Z4522 u103 103),Z538,Z538⟩,⟨Z1472,Z5227,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5837 u126 126) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,Z6526,Z3591,Z3591⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z4715 u120 120) u126 126),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1771,(R (R (R Z5372 u90 90) u103 103) u127 127),Z1771,Z1771⟩,⟨(R u117 Z2737 117),Z6033,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3801,Z7048,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4167 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1081,(R Z5023 u15 15),Z1081,Z1081⟩,⟨(R Z2055 u48 48),(R (R Z5538 u103 103) u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3011 57),Z6241,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z334,(R Z4356 u120 120),Z334,Z334⟩,⟨Z1313,(R Z5129 u86 86),Z1313,Z1313⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z5724 u103 103) u127 127),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3420,Z6394,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z566 4),Z4590,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1564,Z5277,Z1564,Z1564⟩,⟨Z2611,(R (R (R Z5870 u120 120) u124 124) u127 127),Z2611,Z2611⟩,⟨Z3641,Z6570,Z3641,Z3641⟩⟩,⟨⟨Z869,(R (R Z4732 u126 126) u127 127),Z869,Z869⟩,⟨(R u4 Z1825 4),(R (R Z5411 u90 90) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z6069,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3854,(R Z7431 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4188 u86 86) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R (R Z5048 u15 15) u124 124),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z5565 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6274,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4392,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1379,(R (R Z5168 u86 86) u120 120),Z1379,Z1379⟩,⟨Z2320,(R (R (R Z5750 u103 103) u124 124) u126 126),Z2320,Z2320⟩,⟨Z3489,Z6441,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z629 78),Z4632,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1605 u127 127),(R (R Z5311 u124 124) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2666,Z5957,Z2666,Z2666⟩,⟨Z3696,Z6630,Z3696,Z3696⟩⟩,⟨⟨Z942,(R (R Z4933 u15 15) u120 120),Z942,Z942⟩,⟨(R u68 Z1862 68),Z5445,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z6117,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3881,Z7586,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4250 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R (R Z5074 u86 86) u90 90),Z1178,Z1178⟩,⟨Z2189,(R Z5655 u103 103),Z2189,Z2189⟩,⟨Z3325,(R Z6314 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z464 u42 42),Z4490,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1404,(R Z5194 u90 90),Z1404,Z1404⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z5813 u120 120) u127 127),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3545,(R Z6478 u110 110),Z3545,Z3545⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4686 u126 126),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5337 u90 90) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u120 120) u124 124),Z5989,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3756,Z6800,Z3756,Z3756⟩⟩,⟨⟨(R u4 Z976 4),(R Z4957 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z5482,Z1937,Z1937⟩,⟨(R u57 Z2926 57),Z6157,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4068 u15 15),(R Z7827 u110 110),(R Z4068 u15 15),(R Z4068 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4088 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R Z4964 u15 15) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1947,(R Z5487 u127 127),Z1947,Z1947⟩,⟨(R u121 Z2931 121),Z6170,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4260 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,(R (R Z5082 u86 86) u90 90),Z1186,Z1186⟩,⟨Z2198,Z5672,Z2198,Z2198⟩,⟨Z3335,(R Z6326 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4504 u124 124),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1419 u32 32),(R (R Z5207 u90 90) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z5824 u120 120),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3564,Z6498,Z3564,Z3564⟩⟩,⟨⟨Z744,(R Z4700 u124 124),Z744,Z744⟩,⟨(R Z1737 u42 42),(R Z5355 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u53 Z2721 53),Z5998,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3780,Z6898,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4126 u86 86) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R Z5000 u15 15) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,Z5523,Z1995,Z1995⟩,⟨(R u57 Z2950 57),Z6205,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4310 u90 90) u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5103 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R Z5699 u124 124),Z2238,Z2238⟩,⟨Z3382,Z6362,Z3382,Z3382⟩⟩,⟨⟨Z545,(R Z4536 u103 103),Z545,Z545⟩,⟨Z1497,(R Z5233 u126 126),Z1497,Z1497⟩,⟨Z2576,(R (R Z5858 u120 120) u126 126),Z2576,Z2576⟩,⟨Z3606,Z6541,Z3606,Z3606⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4720 u120 120) u127 127),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1789,(R (R Z5394 u90 90) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z6042 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3827,Z7217,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4175 u86 86) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1091,(R Z5030 u15 15),Z1091,Z1091⟩,⟨Z2083,Z5553,Z2083,Z2083⟩,⟨(R u121 Z3039 121),Z6250,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4364 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1358,(R (R Z5137 u86 86) u127 127),Z1358,Z1358⟩,⟨Z2295,(R (R Z5730 u103 103) u126 126),Z2295,Z2295⟩,⟨Z3430,Z6409,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z587 68),(R Z4608 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5288 u120 120),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2639,Z5886,Z2639,Z2639⟩,⟨Z3649,Z6593,Z3649,Z3649⟩⟩,⟨⟨Z888,(R (R (R Z4910 u15 15) u86 86) u103 103),Z888,Z888⟩,⟨(R u4 Z1834 4),(R (R (R Z5416 u90 90) u124 124) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z6082,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3862,Z7507,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4222,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,(R (R (R Z5053 u15 15) u120 120) u127 127),Z1158,Z1158⟩,⟨(R u106 Z2171 106),(R Z5577 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3182 u64 64),(R Z6293 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4413 u126 126),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,(R (R Z5181 u86 86) u126 126),Z1388,Z1388⟩,⟨(R Z2346 u110 110),(R Z5793 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3500,Z6454,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z635 78),(R Z4642 u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5321 u90 90),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2673,Z5966,Z2673,Z2673⟩,⟨Z3727,(R Z6658 u110 110),Z3727,Z3727⟩⟩,⟨⟨Z954,(R (R Z4940 u15 15) u90 90),Z954,Z954⟩,⟨(R u53 Z1885 53),(R Z5456 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2878,Z6126,Z2878,Z2878⟩,⟨(R Z3902 u86 86),Z7713,(R Z3902 u86 86),(R Z3902 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4970 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1962,(R Z5497 u126 126),Z1962,Z1962⟩,⟨(R u121 Z2936 121),Z6178,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4282 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5086 u86 86) u90 90) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2213,(R Z5678 u126 126),Z2213,Z2213⟩,⟨Z3351,(R (R Z6334 u80 80) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z517,(R Z4508 u126 126),Z517,Z517⟩,⟨Z1447,(R Z5218 u120 120),Z1447,Z1447⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z5830 u126 126),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3575,Z6506,Z3575,Z3575⟩⟩,⟨⟨Z749,(R Z4704 u126 126),Z749,Z749⟩,⟨(R u106 Z1746 106),(R (R Z5361 u90 90) u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2726 53),Z6009,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3789,(R Z6943 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4148 u86 86) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5006 u15 15) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2030,(R Z5529 u124 124),Z2030,Z2030⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6214,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z315,(R Z4326 u103 103),Z315,Z315⟩,⟨Z1299,(R Z5109 u86 86),Z1299,Z1299⟩,⟨Z2242,(R (R Z5706 u124 124) u127 127),Z2242,Z2242⟩,⟨Z3388,Z6370,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4542 u103 103) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,(R Z5255 u124 124),Z1505,Z1505⟩,⟨Z2598,(R (R Z5862 u126 126) u127 127),Z2598,Z2598⟩,⟨Z3613,Z6550,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4724 u124 124) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u103 103),(R (R Z5404 u90 90) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),Z6050,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3832,Z7248,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4181 u86 86) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R (R Z5034 u15 15) u126 126),Z1100,Z1100⟩,⟨(R u57 Z2102 57),(R Z5557 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3072,Z6258,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z352 4),(R Z4368 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1367,(R Z5159 u86 86),Z1367,Z1367⟩,⟨Z2304,(R (R Z5743 u103 103) u120 120),Z2304,Z2304⟩,⟨Z3447,Z6417,Z3447,Z3447⟩⟩,⟨⟨Z619,(R Z4616 u126 126),Z619,Z619⟩,⟨(R u96 Z1584 96),Z5298,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2657,Z5910,Z2657,Z2657⟩,⟨Z3680,Z6606,Z3680,Z3680⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4917 u15 15) u86 86) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1848 68),Z5423,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z6102,Z2806,Z2806⟩,⟨Z3874,(R Z7542 u110 110),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4238 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,(R Z5058 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2182 106),(R (R Z5581 u120 120) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3234 u64 64),(R Z6301 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4420 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5186 u86 86) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z5804 u124 124),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3506,Z6462,Z3506,Z3506⟩⟩,⟨⟨Z644,(R Z4647 u127 127),Z644,Z644⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5328 u90 90),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2684,Z5974,Z2684,Z2684⟩,⟨Z3735,(R Z6674 u110 110),Z3735,Z3735⟩⟩,⟨⟨Z964,(R (R Z4946 u15 15) u90 90),Z964,Z964⟩,⟨(R u117 Z1914 117),(R (R Z5461 u103 103) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2914 57),Z6137,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3938,Z7749,Z3938,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4113 u15 15) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R Z4976 u15 15) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),(R Z5502 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2940 121),Z6186,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4296 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,(R (R Z5091 u86 86) u103 103),Z1235,Z1235⟩,⟨Z2222,(R Z5684 u124 124),Z2222,Z2222⟩,⟨Z3357,(R Z6342 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z531,(R Z4512 u127 127),Z531,Z531⟩,⟨Z1469,Z5223,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5834 u120 120) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,Z6514,Z3585,Z3585⟩⟩,⟨⟨(R Z753 u80 80),(R Z4708 u127 127),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1761,(R (R (R Z5369 u90 90) u103 103) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2731 53),Z6022,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3797,Z7024,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4160 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5010 u15 15) u103 103) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2042,(R Z5534 u103 103),Z2042,Z2042⟩,⟨(R u57 Z3002 57),(R Z6234 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4340,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1310,(R (R Z5113 u86 86) u126 126),Z1310,Z1310⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z5721 u103 103) u120 120),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3415,Z6381,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4550 u103 103) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5264 u103 103) u120 120),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2608,(R (R Z5867 u124 124) u127 127),Z2608,Z2608⟩,⟨Z3635,Z6561,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4729 u126 126) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u103 103),(R (R Z5408 u90 90) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,Z6058,Z2753,Z2753⟩,⟨Z3839,Z7275,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4185 u86 86) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1134,(R (R Z5044 u15 15) u124 124),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5562 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6269,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4386,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1373,(R (R Z5164 u86 86) u127 127),Z1373,Z1373⟩,⟨Z2316,(R (R (R Z5747 u103 103) u120 120) u124 124),Z2316,Z2316⟩,⟨Z3472,Z6429,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z626 78),(R Z4620 u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1591,(R (R Z5308 u120 120) u126 126),Z1591,Z1591⟩,⟨Z2662,Z5934,Z2662,Z2662⟩,⟨Z3689,Z6618,Z3689,Z3689⟩⟩,⟨⟨Z938,(R Z4923 u15 15),Z938,Z938⟩,⟨(R u68 Z1857 68),(R Z5429 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),(R Z6110 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3878,Z7567,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4246 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1175,(R (R Z5071 u86 86) u126 126),Z1175,Z1175⟩,⟨(R u106 Z2186 106),(R (R Z5585 u124 124) u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3319,(R Z6309 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z436,Z4481,Z436,Z436⟩,⟨Z1397,(R (R (R Z5190 u86 86) u124 124) u126 126),Z1397,Z1397⟩,⟨Z2415,(R Z5809 u126 126),Z2415,Z2415⟩,⟨Z3536,Z6473,Z3536,Z3536⟩⟩,⟨⟨(R u78 Z695 78),(R Z4680 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1663 1),(R Z5334 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2695,Z5982,Z2695,Z2695⟩,⟨Z3749,Z6702,Z3749,Z3749⟩⟩,⟨⟨Z969,(R (R (R Z4951 u15 15) u90 90) u127 127),Z969,Z969⟩,⟨Z1926,Z5475,Z1926,Z1926⟩,⟨(R u57 Z2920 57),Z6146,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R Z4052 u15 15) u86 86),Z7801,(R (R Z4052 u15 15) u86 86),(R (R Z4052 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4118 u15 15) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z4994 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1981,(R (R Z5506 u124 124) u126 126),Z1981,Z1981⟩,⟨(R u121 Z2945 121),Z6194,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4304 u90 90) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1274 121),(R (R Z5098 u86 86) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2232,(R Z5694 u120 120),Z2232,Z2232⟩,⟨Z3375,Z6354,Z3375,Z3375⟩⟩,⟨⟨Z540,(R Z4524 u103 103),Z540,Z540⟩,⟨Z1473,Z5229,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5853 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,Z6533,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4716 u120 120) u126 126),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1773,(R (R Z5387 u90 90) u124 124),Z1773,Z1773⟩,⟨(R u117 Z2738 117),Z6034,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3803,(R Z7077 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4168 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R Z5025 u15 15) u120 120),Z1087,Z1087⟩,⟨(R Z2056 u48 48),(R (R Z5539 u103 103) u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3012 57),Z6242,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4360 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1341,(R Z5132 u86 86),Z1341,Z1341⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z5726 u103 103),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3422,Z6401,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z574 68),Z4592,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,(R Z5281 u120 120),Z1566,Z1566⟩,⟨Z2613,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2613,Z2613⟩,⟨Z3642,Z6574,Z3642,Z3642⟩⟩,⟨⟨Z875,(R (R (R Z4905 u15 15) u86 86) u90 90),Z875,Z875⟩,⟨(R u4 Z1827 4),(R (R (R Z5412 u90 90) u120 120) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),Z6070,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3858,(R Z7435 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4190 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,(R (R Z5049 u15 15) u126 126),Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z5572,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6277 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z387,Z4400,Z387,Z387⟩,⟨Z1381,(R (R Z5170 u86 86) u126 126),Z1381,Z1381⟩,⟨Z2321,(R (R (R Z5751 u103 103) u124 124) u127 127),Z2321,Z2321⟩,⟨Z3491,Z6442,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z631 78),(R Z4634 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1633 96),(R (R Z5312 u126 126) u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2667,Z5958,Z2667,Z2667⟩,⟨Z3719,Z6634,Z3719,Z3719⟩⟩,⟨⟨Z943,(R (R Z4934 u15 15) u124 124),Z943,Z943⟩,⟨(R u68 Z1863 68),Z5446,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z6118,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3882,Z7588,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4251 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R (R Z5076 u86 86) u90 90),Z1179,Z1179⟩,⟨Z2191,(R Z5658 u103 103),Z2191,Z2191⟩,⟨Z3326,(R Z6317 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4496,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1409,(R Z5196 u90 90),Z1409,Z1409⟩,⟨(R u112 Z2428 112),(R (R Z5814 u124 124) u126 126),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3546,Z6485,Z3546,Z3546⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4690 u127 127),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1706,(R (R Z5338 u90 90) u126 126),Z1706,Z1706⟩,⟨(R Z2715 u120 120),Z5990,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3763,(R Z6802 u110 110),Z3763,Z3763⟩⟩,⟨⟨(R u4 Z978 4),(R Z4958 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1938,Z5483,Z1938,Z1938⟩,⟨(R u57 Z2927 57),Z6158,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4076 u15 15),(R Z7837 u110 110),(R Z4076 u15 15),(R Z4076 u15 15)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29538 ok29538)

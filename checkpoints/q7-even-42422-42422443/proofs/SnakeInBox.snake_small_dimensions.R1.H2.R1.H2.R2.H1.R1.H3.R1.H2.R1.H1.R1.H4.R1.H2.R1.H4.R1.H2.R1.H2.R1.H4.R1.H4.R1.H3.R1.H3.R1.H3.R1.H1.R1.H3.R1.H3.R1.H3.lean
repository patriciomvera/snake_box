import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s33580 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 981897974504865820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 131956831289446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 7010510426915794632724) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 9371873825534146887724) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 8855446078252865290324) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072749) (lf 882787995705966614) (lf 2072749) (lf 2072749))) (node (node (lf 12013723795) (lf 1008901982968873006) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 5682272791614206427148) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 8117414157129253093408) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025429) (lf 1080981567239487574) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466222637234) (lf 9371909862027747311674) (lf 104466222637234) (lf 104466222637234)) (node (lf 51133398294605) (lf 7010429358823966933006) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211535) (lf 8560280138883256778800) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1144034160575987740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7896134315035445444742) (lf 9371873843126332932172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 7231970434992514236436) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695688749) (lf 100067235512366) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 9372081016405773746266) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161841) (lf 8117315074638915878938) (lf 7584161841) (lf 7584161841))) (node (node (lf 954862087049461892) (lf 1144014369970962486) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 102266795671606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 6493974566855176880140) (lf 1777753) (lf 1777753)) (node (lf 136905708339384) (lf 6936768495413189017636) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85837127663781805736280076) (lf 11543085084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399665325) (lf 136353133035596) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890978005) (lf 6493974567954688507918) (lf 123709890978005) (lf 123709890978005)) (node (lf 3162395) (lf 8560145037491505184828) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3473751) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 95669054717996) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 9298167931624653324364) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 7010456384819777716246) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892706443) (lf 95666571690012) (lf 13892706443) (lf 13892706443)) (node (lf 1080961228892078224) (lf 136351119769646) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 990868890479984652) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7010609509406131847194) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 15436128358) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764505) (lf 7231916387398939181068) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114783935) (lf 7231952430489609371686) (lf 17114783935) (lf 17114783935))) (node (node (lf 1237135) (lf 1116991671687872540) (lf 1237135) (lf 1237135)) (node (lf 1432213954964701238) (lf 125358553464916) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1843419) (lf 7969849201842958352398) (lf 1843419) (lf 1843419)) (node (lf 3375405) (lf 972885277557784644) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3375461) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 9371783753541599313964) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9298185947122674466894) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 6936768487716607623190) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456911) (lf 11543830572) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 9371909855430677545006) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 6124958620587021942796) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 7010510433512864399392) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 981896877879017548) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424628740264) (lf 131953878499386) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9150593986187708924056) (lf 8560136003903971360780) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3416479) (lf 7305757426680649449520) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 14362001436) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 2089167) (lf 8117261028144852451348) (lf 2089167) (lf 2089167)) (lf 3473719)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 981901273039798300) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 136355548954736) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7010555462912068419604) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 9150548925446248644652) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 9372062998708729348180) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211023) (lf 1044917583902015510) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 131953475846196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384967) (lf 7010438364923710062604) (lf 14564384967) (lf 14564384967)) (node (lf 8121147497) (lf 8117423164328507850784) (lf 8121147497) (lf 8121147497))) (node (node (lf 51131384569883) (lf 1080983764853276677) (lf 51131384569883) (lf 51131384569883)) (node (lf 104466155454618) (lf 9298167921729048674362) (lf 104466155454618) (lf 104466155454618)) (node (lf 51133398229021) (lf 5903633721598635327502) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178773) (lf 7969840217733447778360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1080989262411497500) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 8855392030659290234956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 8560136008302017871892) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524526761) (lf 7527109347266800336942) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 9371972933313251541088) (lf 1728595) (lf 1728595)) (node (lf 16175145137) (lf 7231916395095520575514) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256777027746147745798) (lf 13825515598) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603545) (lf 7231844329804901122060) (lf 48934106603545) (lf 48934106603545)) (node (lf 1024123) (lf 8560081973902582349860) (lf 1024123) (lf 1024123))) (node (node (lf 12819112091) (lf 1135001672419213340) (lf 12819112091) (lf 12819112091)) (node (lf 103916332548268) (lf 117661569302606) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709890928845) (lf 8117288046444081840142) (lf 123709890928845) (lf 123709890928845)) (node (lf 3178785) (lf 972880879511273532) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3227993) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 8264952087519248678956) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 8043735292514105196622) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 6125039690877872898070) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140973581) (lf 1105948) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 8043699246124900122670) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 846773495223779376) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 7231979445490303877146) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 16643981319) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136281) (lf 9298167919530025418806) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622493385) (lf 8560081960708442816524) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523849825) (lf 7010609516003201613862) (lf 8523849825) (lf 8523849825))) (node (node (lf 1297054836503805968) (lf 927841584031383580) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819325103) (lf 138552693194836) (lf 12819325103) (lf 12819325103)) (node (lf 17114603727) (lf 8117540248023215046670) (lf 17114603727) (lf 17114603727)) (node (lf 3522861) (lf 1044943972181082182) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3539301) (lf 1253509) (lf 1253509)) (node (lf 11068316686594672508940) (lf 117659287601196) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132727140365) (lf 9372062995410194464846) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 7969822184643240591382) (lf 811083) (lf 811083))) (node (node (lf 792721505079378060) (lf 981879285692973100) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 31339638464533) (lf 9371927869829187059758) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 7010402336126691033100) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800663) (lf 792721500716531744) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437539397643) (lf 1080976069681348684) (lf 32437539397643) (lf 32437539397643)) (node (lf 1116994424494424216) (lf 7600977394952135344186) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696388745191309338) (lf 882782498147827724) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3383707) (lf 8560136023695180660784) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 15435874332) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505150531) (lf 139652607492186) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510321753) (lf 6936696429023057936404) (lf 6510321753) (lf 6510321753)) (lf 3211577)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 981902372551442460) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 139654620758136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604253569890156580) (lf 8117360107336654782484) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 8486511174787770613804) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 9298167937122211463254) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 7010483408616565243930) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 981883683739484212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796951) (lf 8043699249423435006004) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 6493947545257412608012) (lf 119311441649815) (lf 119311441649815)) (node (lf 8120901689) (lf 891800692518862880) (lf 8120901689) (lf 8120901689))) (node (node (lf 33537319477261) (lf 1026943869269082208) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 113263388508236) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 6125012664882062114830) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293461) (lf 8117423177522647384120) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106501) (lf 3342673) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 1117019159478976540) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 8855401037858544992332) (lf 5973286983) (lf 5973286983)) (node (lf 1108013067185733798) (lf 8117450179329202356244) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 113261375242286) (lf 132503030849681) (lf 132503030849681)) (node (lf 5704933395) (lf 9372081019704308629600) (lf 5704933395) (lf 5704933395)) (node (lf 958515) (lf 8117360110635189665818) (lf 958515) (lf 958515))) (node (node (lf 12282159251) (lf 14362386518) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 125356540198966) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 8560009903114404757516) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 855774094523088932) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 927837185984806940) (lf 1319063) (lf 1319063)) (node (lf 1135011022429913260) (lf 126457662455886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1008927827197329612) (lf 792711605111881742) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326241) (lf 8560280145480326545468) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204817) (lf 3391835) (lf 204817) (lf 204817)) (node (lf 3020251171) (lf 8264961094718503436332) (lf 3020251171) (lf 3020251171)) (node (lf 5167996995) (lf 8855401038958056620110) (lf 5167996995) (lf 5167996995)) (node (lf 136905372803301) (lf 7231844335302459260950) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731789) (lf 123151744991237) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8265069182209072152622) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 972878682836893752) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566565) (lf 972862187813601306) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 16912539772) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 112162668904506) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762026649) (lf 7969822179145682452492) (lf 136903762026649) (lf 136903762026649)) (node (lf 8389599345) (lf 855775194034716710) (lf 8389599345) (lf 8389599345))) (node (node (lf 15100813465) (lf 1035927976698888220) (lf 15100813465) (lf 15100813465)) (node (lf 140200551833775) (lf 125358687682646) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114554583) (lf 675621313334919188) (lf 17114554583) (lf 17114554583)) (node (lf 3178801) (lf 8560280160873489334360) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384593) (lf 3506535) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493458444) (lf 8855401042256591503444) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974501) (lf 7305757412386998288406) (lf 1974501) (lf 1974501))) (node (node (lf 3422724115) (lf 1135001673023848492) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 9372026949020989390894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 990910679573217476) (lf 5903624713299868942348) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986667575) (lf 7010591498306157215776) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 963886877416013908) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 8855355991966666555450) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853147) (lf 972854491232206860) (lf 14832853147) (lf 14832853147)) (node (lf 3260681) (lf 8560145030894435418160) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414894044227608580) (lf 17046683676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926090784102505085681668) (lf 136354475212896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321697) (lf 7969714097152671875092) (lf 6510321697) (lf 6510321697)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 1026940568519524380) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486189767) (lf 8412643151291691417676) (lf 127007486189767) (lf 127007486189767)) (node (lf 127558718357668) (lf 828743700665794580) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465417232526) (lf 9372026947921477763116) (lf 104465417232526) (lf 104465417232526)) (node (lf 62127843434513) (lf 8855446081551400173658) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 8560009910810986151962) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 12214902838) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 9371909858729212428340) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650887) (lf 693631313797922828) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 8117540257918819696672) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 1080990363332509798) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 123158993305676) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718556749) (lf 7010456380421731205134) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227927) (lf 7305766440476973973564) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3473749) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 1144050653250650140) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 8855419052257054507084) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 1044916484390387732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105863934074886) (lf 3178881) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1080961229026328744) (lf 123156980039726) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698586323) (lf 9298276031209849946212) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 7231952423892539605018) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 14630838362) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048137830297449857048) (lf 7231871351402665394188) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980345020) (lf 6936768496512700645414) (lf 16980345020) (lf 16980345020))) (node (node (lf 12819062935) (lf 1035923578652311580) (lf 12819062935) (lf 12819062935)) (node (lf 69823216705591) (lf 139651802185806) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232471756) (lf 7305757407988951777294) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3309861) (lf 990896377800818750) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3539291) (lf 598041) (lf 598041)) (node (lf 3959775243) (lf 8043618180232095678508) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 9371927887421373104206) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579048063176) (lf 8560009908611962896406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5436088337) (lf 783720902088310828) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 7896161322331974303790) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726246480931749908) (lf 5460875833932270125068) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564533) (lf 8560280126788628873242) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 17046757502) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 119859250413626) (lf 136901614297241) (lf 136901614297241)) (node (lf 8265118743802991411352) (lf 7305757406889440149516) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1729451534465302640) (lf 6936804530807277813808) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 11208532131) (lf 1135009369000722460) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 138552827412566) (lf 1597507) (lf 1597507)) (node (lf 2089179) (lf 6789095454835348815892) (lf 2089179) (lf 2089179)) (lf 3424565))) (node (node (node (lf 1646761) (lf 3391851) (lf 1646761) (lf 1646761)) (node (lf 11879686285) (lf 139649520484396) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 8412697198885266473044) (lf 13758931085) (lf 13758931085)) (node (lf 2072805) (lf 8560136009401529499670) (lf 2072805) (lf 2072805))) (node (node (lf 10403094675) (lf 918829990421299246) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 112162266251316) (lf 103915996995733) (lf 103915996995733)) (node (lf 990910679573102740) (lf 7010429357724455305228) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130743) (lf 7010609512704666730528) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 1117009264746889300) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124557991190806554) (lf 9371873833230728282170) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817045) (lf 8560280119092047478796) (lf 53332555817045) (lf 53332555817045)) (node (lf 3244301) (lf 8560172052492199690288) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 1008918473160097820) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853827) (lf 131956697071716) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510223393) (lf 6936714443421567451156) (lf 6510223393) (lf 6510223393)) (lf 3506491))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 8412526040113757855876) (lf 1008919572671741980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 136354877866086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709823844512) (lf 747678907372978196) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 7896161321232462676012) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 9298167936022699835476) (lf 43435743043599) (lf 43435743043599)) (node (lf 1679533) (lf 891795194960723990) (lf 1679533) (lf 1679533))) (node (node (lf 14161207443) (lf 1080959577006932014) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 5903633720499123699724) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 8560136014899087638560) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237069845) (lf 1026940570734198874) (lf 51129237069845) (lf 51129237069845)) (node (lf 855787295844221082) (lf 8412697184591615311930) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718605909) (lf 666610815545278478) (lf 68725718605909) (lf 68725718605909)) (node (lf 3244303) (lf 7010609525898806263864) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447494) (lf 1080987063388209180) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486430125394151096454) (lf 7896161338824648720460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 846758099175309332) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672361) (lf 7527091332868290822190) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 8486529217773582450784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 6789194537325686030362) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087250813060) (lf 12483338298) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730988573316399126) (lf 8264979114614571089974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 6789122472035066576908) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708208312) (lf 7231916400593078714404) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85837127663780156267462668) (lf 1008900880973791260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021045) (lf 138552156323916) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218715) (lf 6936696425724523053070) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375389) (lf 7969876248729490063420) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 9371729710346070769708) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 9371954907919625748556) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 693636811356061718) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892968591) (lf 98964972404764) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 138550143057966) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 828743701940862996) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 846761397710192666) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 16107217008) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 8486466144289054965814) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 792710505600253964) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114775742) (lf 828753596270444582) (lf 17114775742) (lf 17114775742))) (node (node (lf 1564823) (lf 1135006070465789980) (lf 1564823) (lf 1564823)) (node (lf 105015911309487) (lf 126458065109076) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101255887) (lf 8117423154432903200782) (lf 15101255887) (lf 15101255887)) (node (lf 3440941) (lf 990899676335702084) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3424613) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 112161729380396) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 9298194954321929224270) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052578913616040) (lf 792716003158392854) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10805715085) (lf 918828890909671468) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 8265123225404600696878) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330785989) (lf 6493893502061884063756) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 8117315077937450762272) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 1008918475643289676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424628740248) (lf 136351925076026) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1794139) (lf 855760900383555596) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 846773492338098224) (lf 3449251) (lf 3449251))) (node (node (lf 55528357404707) (lf 14630469660) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 131956025983066) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465285902542) (lf 8559982885914686996500) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3506487)))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1008922871206674460) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 138554572243056) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 7231916391796985692180) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3424627) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 9371909854331165917228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 9298140915524447191126) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 6493974574551758274586) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465171) (lf 918833288956182580) (lf 29139004465171) (lf 29139004465171)) (node (lf 846776247694688404) (lf 136351522422836) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16577667287) (lf 7305586270103599759372) (lf 16577667287) (lf 16577667287)) (node (lf 66528440164409) (lf 7305793446681575456800) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 18143888187405) (lf 1080983766262743130) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 9371954898024021098554) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 6936651389728249266190) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195157) (lf 8117414170323392626744) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3457359) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1117018059967332380) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 855765298430066708) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526737) (lf 8043618181331607306286) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 9371981940512506298464) (lf 5839167571) (lf 5839167571)) (node (lf 16175136944) (lf 7305703371390492999706) (lf 16175136944) (lf 16175136944))) (node (node (lf 84023517546404981246148614) (lf 14227767301) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 117659958689846) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 720652911562194956) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040507) (lf 7010609514903689986084) (lf 1040507) (lf 1040507))) (node (node (lf 1319067) (lf 819750793317302300) (lf 1319067) (lf 1319067)) (node (lf 1135011022429913260) (lf 119860592590926) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103322218709) (lf 6936723447322287325198) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211553) (lf 990895278289190972) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 9297969755648862617644) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 9298113889528636407886) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 6789122477532624715798) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731791) (lf 112159112134684) (lf 2214731791) (lf 2214731791)) (node (lf 3691405331) (lf 8265060175009817395246) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369429) (lf 96763667677232) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 855768596964950042) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 16912449541) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 9371954895824997842998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930389) (lf 6936804511016068513804) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523817073) (lf 846767994779959334) (lf 8523817073) (lf 8523817073))) (node (node (lf 10625756950164750401552) (lf 963870381587218460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551866543) (lf 139652204838996) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843407) (lf 5903633724897170210836) (lf 1843407) (lf 1843407)) (node (lf 3440943) (lf 990910671452045392) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384581) (lf 3408231) (lf 1384581) (lf 1384581)) (node (lf 11068316684945203691532) (lf 119858310889516) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 51132458639373) (lf 9372081009808703979598) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 8117396137233185439766) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 1008900883457245228) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 8855446057362144362542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 639588118269378572) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800631) (lf 7969786161343779700768) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 1117004866700378188) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 8117450174931155845132) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 855780691592855600) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 16107044892) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 125359358771296) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555800609) (lf 7010483405318030360596) (lf 53332555800609) (lf 53332555800609)) (lf 3227961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1135024762163740700) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 139654889193596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 8560081965106489327636) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3424633) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015105872015) (lf 8855446056262632734764) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 9298194958719975735382) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735119) (lf 720660608143589402) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980732527781374738436) (lf 1008905281503756340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638441930791) (lf 7896134304032744914996) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 6789095450437302304780) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 972865486348484640) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129505521677) (lf 1080987064797626464) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 116561923440716) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057741) (lf 6493947546356924235790) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326229) (lf 990893079265935416) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3375445) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1135033558256893980) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 9150548943038434689100) (lf 7047028807) (lf 7047028807)) (node (lf 135255433986214) (lf 8560172037099036901396) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833321) (lf 116559910174766) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 9298194966416557129828) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 8560081968405024210970) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 14362001415) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 126456051843126) (lf 105015642841255) (lf 105015642841255)) (node (lf 103971162662587912732344344) (lf 6493992581253686394892) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566557) (lf 8117423166527531106340) (lf 8389566557) (lf 8389566557))) (node (node (lf 12819112079) (lf 963865983540641820) (lf 12819112079) (lf 12819112079)) (node (lf 138551150149804) (lf 131955220676686) (lf 138551150149804) (lf 138551150149804)) (node (lf 1135030266232520916) (lf 8117360104038119899150) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3195173) (lf 882809985938522174) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3440987) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 9371765739143089799212) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 9150548944137946316878) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899561) (lf 720658409120333846) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473613) (lf 125353251864604) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 8486430111093989425198) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 990895278759051324) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 990876586591518746) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 17046683653) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 113262180548666) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 8117396131735627300876) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389599329) (lf 7969849215037097885734) (lf 8389599329) (lf 8389599329))) (node (node (lf 15100813457) (lf 1080963973643681820) (lf 15100813457) (lf 15100813457)) (node (lf 17114325175) (lf 126458199326806) (lf 17114325175) (lf 17114325175)) (node (lf 1794263) (lf 8117243013746342936596) (lf 1794263) (lf 1794263)) (lf 3244337))) (node (node (node (lf 1646737) (lf 3539303) (lf 1646737) (lf 1646737)) (node (lf 11879686309) (lf 131952938975276) (lf 11879686309) (lf 11879686309)) (node (lf 12249052438445024641036) (lf 9150548947436481200212) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2072817) (lf 846759198686937110) (lf 2072817) (lf 2072817))) (node (node (lf 5570207763) (lf 810743599364210734) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447603) (lf 100067638165556) (lf 103916265447603) (lf 103916265447603)) (node (lf 990910679573217428) (lf 6493920523659648335884) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17114800375) (lf 828750297735561248) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698373275) (lf 1026937272199315540) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9150503897146556252218) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 990868890010124300) (lf 14698569883) (lf 14698569883)) (node (lf 3293449) (lf 882802289357127728) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 927853678659469340) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288977) (lf 8117288049742616723476) (lf 6510288977) (lf 6510288977)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1035947767908483100) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 8855365009061525962828) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 7969822183543728963604) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780697969049742) (lf 9372062976718496792620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 62127843418185) (lf 9298167939321234718810) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 8117306067439661121562) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136316053) (lf 12214919222) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680279) (lf 9298167918430513791028) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430036119) (lf 7969687071156861091852) (lf 14430036119) (lf 14430036119)) (node (lf 136905775325369) (lf 8560280130087163756576) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569877) (lf 1135039056419192944) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 125358016593996) (lf 68723570810925) (lf 68723570810925)) (node (lf 51132995575837) (lf 693632413309550606) (lf 51132995575837) (lf 51132995575837)) (node (lf 3277079) (lf 855787288662622268) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3490133) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 1144052852273938460) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 9150566957436944203852) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 8117540251321749930004) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96216999387275) (lf 1089543) (lf 96216999387275) (lf 96216999387275)) (node (lf 8855234388183685070992) (lf 125356003328046) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916739) (lf 9372063007504822370404) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 828746999200677914) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 15033475168) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 6789194529629104635916) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089087) (lf 7231916401692590342182) (lf 2089087) (lf 2089087))) (node (node (lf 1269911) (lf 1080959575597105180) (lf 1269911) (lf 1269911)) (node (lf 69823216705583) (lf 117661971955796) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101288663) (lf 846754800640425998) (lf 15101288663) (lf 15101288663)) (node (lf 3162407) (lf 1044939574134571070) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3318163) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 8264979109117012951084) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 8855446074954330406990) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052579048063144) (lf 6936714444521079078934) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5436219409) (lf 810742499852582956) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 9150539919346505515054) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400518164) (lf 5534662810227242549260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 738678305187987488) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 927853682350473292) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 123157785346106) (lf 136901614280873) (lf 136901614280873)) (node (lf 9150593986187843240088) (lf 846753701128798220) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162371) (lf 828759093828583472) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 13690830876) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 139652339056726) (lf 4765294659) (lf 4765294659)) (node (lf 17114521807) (lf 6936669407425293664276) (lf 17114521807) (lf 17114521807)) (lf 3473717))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12684992653) (lf 8855355984270085161004) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 8855419056655101018196) (lf 14832738445) (lf 14832738445)) (node (lf 1876173) (lf 855766397941694486) (lf 1876173) (lf 1876173))) (node (node (lf 12013707411) (lf 954858787440328750) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 113261777895476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 666609716033650700) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7231970441589584003104) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537319477275) (lf 1144030862511161428) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559987) (lf 8265096210403906191418) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332555817037) (lf 5903624714399380570126) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260685) (lf 972874282441506864) (lf 3260685) (lf 3260685))) (node (node (lf 125906229502117) (lf 1080976068271767580) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 136354743648356) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 7010501419716539875348) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522875))))) (node (node (node (node (node (lf 155655) (lf 3424579) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1080977167783411740) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 138553901154406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827491) (lf 6789194534027151147028) (lf 827491) (lf 827491))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994319) (lf 9150539918246993887276) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551622) (lf 9371954912317672259668) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211047) (lf 972859988790345750) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 1116988374025961518) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571364) (lf 125356405981236) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12618104419007622332438) (lf 6789077436038792790028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577650871) (lf 855771895499833376) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025421) (lf 1026940570868416602) (lf 33537051025421) (lf 33537051025421)) (node (lf 104466222637210) (lf 9371927876426256826426) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398294557) (lf 8117234003248553295886) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260687) (lf 7231970454783723536440) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1135030259721961500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 8043735291414593568844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 7969840197942238478356) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 8264961095818015064110) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298454544) (lf 8855464099248444571744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7583965233) (lf 6936768489915630878746) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 12483354682) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 112162400469046) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603593) (lf 6936696424625011425292) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531562716496056) (lf 792723699739787300) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85837127663781805736230924) (lf 1080958476085461020) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 139651667968076) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733455565) (lf 720654011073822734) (lf 121510733455565) (lf 121510733455565)) (node (lf 3490077) (lf 8117450201319434911804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3178841) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 6862999537914772619308) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 9372026965513663807564) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 8117261029244364079126) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842263877932630150) (lf 98965106622492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3691421747) (lf 139649654702126) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 846758100450377748) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7969840201240773361690) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 16107233392) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 9150548930943806783542) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043081) (lf 7969786150348663422988) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523849849) (lf 8117396146029278461990) (lf 8523849849) (lf 8523849849))) (node (node (lf 1564815) (lf 1144013269854748700) (lf 1564815) (lf 1564815)) (node (lf 12819325111) (lf 131955623329876) (lf 12819325111) (lf 12819325111)) (node (lf 17114603735) (lf 972855590743834638) (lf 17114603735) (lf 17114603735)) (node (lf 3457325) (lf 1044942872669454404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3457381) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 113261241024556) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 9371981930616901648462) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 6936804516513626652694) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 954857687928700972) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 8855419035764380090414) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 6789041407241773760524) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 6936768493214165762080) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1026932874152804428) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 138550948364346) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696388745191374922) (lf 7969849200743446724620) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3514795) (lf 7969840213335401267248) (lf 3514795) (lf 3514795))) (node (node (lf 55528894275619) (lf 15033171996) (lf 55528894275619) (lf 55528894275619)) (node (lf 115462010077379) (lf 136354072559706) (lf 115462010077379) (lf 115462010077379)) (node (lf 1843297) (lf 6493974571253223391252) (lf 1843297) (lf 1843297)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1080980466318344220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834057990211) (lf 139654083887216) (lf 47834057990211) (lf 47834057990211)) (node (lf 13134604255219359170628) (lf 792714903646765076) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 10403045515) (lf 3473779) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 8855419034664868462636) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893157006) (lf 9371927891819419615318) (lf 13893157006) (lf 13893157006)) (node (lf 8523735143) (lf 6789122479731647971354) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190542357) (lf 954862085975212084) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163456660) (lf 138550545711156) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564384919) (lf 8117243009348296425484) (lf 14564384919) (lf 14564384919)) (node (lf 8121032793) (lf 882793493264105504) (lf 8121032793) (lf 8121032793))) (node (node (lf 33537319477269) (lf 1080983764853276679) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504365) (lf 9371972912422530613306) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767885) (lf 8117243010447808053262) (lf 53332555767885) (lf 53332555767885)) (node (lf 3227925) (lf 855785089639366712) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1135032458745249820) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 9298113888429124780108) (lf 4899528773) (lf 4899528773)) (node (lf 135255501365446) (lf 7969849205141493235732) (lf 135255501365446) (lf 135255501365446))) (node (node (lf 918828891447050372) (lf 3383707) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849709) (lf 8264979110216524578862) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 9298240000213807661152) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 792718202181648410) (lf 958563) (lf 958563))) (node (node (lf 10256777044238889312262) (lf 14228168788) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107859607) (lf 119858981978166) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 7969714092754625363980) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 846766895268331556) (lf 1007707) (lf 1007707))) (node (node (lf 10805764239) (lf 11677319196) (lf 10805764239) (lf 10805764239)) (node (lf 138551150198964) (lf 123159127523406) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103322218701) (lf 8117315068041846112270) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244321) (lf 1044938474622943292) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3342681) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 6863008545114027376684) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296258756) (lf 9371900865823608832078) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915977) (lf 6936696430122569564182) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473615) (lf 116557158711324) (lf 3288473615) (lf 3288473615)) (node (lf 3959840803) (lf 8855355985369596788782) (lf 3959840803) (lf 3959840803)) (node (lf 51133264076821) (lf 96765278289968) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 7969849208440028119066) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 16912523388) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289750364184) (lf 9298194941127789690934) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709622493337) (lf 7010591487311040937996) (lf 123709622493337) (lf 123709622493337)) (node (lf 8523817057) (lf 7969840207837843128358) (lf 8523817057) (lf 8523817057))) (node (node (lf 1297089471455625232) (lf 981884780365135900) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 119861129461846) (lf 17114325179) (lf 17114325179)) (node (lf 2089185) (lf 6789077440436839301140) (lf 2089185) (lf 2089185)) (node (lf 3457327) (lf 1044953867785797712) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3424615) (lf 1646725) (lf 1646725)) (node (lf 11068316686594672459788) (lf 123156845821996) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458500) (lf 8043744303011894837332) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 614443) (lf 7010609507207108591638) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 1026915281966759980) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9298167915131978907694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 8117206980551277395980) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 8117360113933724549152) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404368996933625331722) (lf 954876379626373198) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638710399003) (lf 8265060181606887161914) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 8560172032700990390284) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211529) (lf 7969849220534656024624) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 16643981340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 126458870415456) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321745) (lf 7305631310497920057364) (lf 6510321745) (lf 6510321745)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 1144031961552699420) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821732469624815622) (lf 7896134317226884448332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 6936804515414115024916) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465417232550) (lf 9298167914032467279916) (lf 104465417232550) (lf 104465417232550)) (node (lf 62127843434569) (lf 9372026971011221946454) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735087) (lf 7969714100451206758426) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 1026919680013271092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 9371873829932193398836) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134471) (lf 6936669403027247153164) (lf 14430134471) (lf 14430134471)) (node (lf 113643491687329514818043960) (lf 990879885126402080) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384602653) (lf 1117018060839911524) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 117661435084876) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555702301) (lf 6789095451536813932558) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162391) (lf 1044936275599687736) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3391829) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1117024657037197340) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 8265123241897275113548) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 972858889278717972) (lf 1908841) (lf 1908841))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 117659421818926) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 9371981942711529554020) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 6936804518712649908250) (lf 974931) (lf 974931))) (node (node (lf 14429905047) (lf 14362402902) (lf 14429905047) (lf 14429905047)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 103972048106303450790821912) (lf 738667310071709708) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050675216444) (lf 8117450188125295378468) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319055) (lf 981880382318559260) (lf 1319055) (lf 1319055)) (node (lf 1564735) (lf 136353267253326) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520908) (lf 6936804512115580141582) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227941) (lf 8117450202418946539582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3473755) (lf 598033) (lf 598033)) (node (lf 3020251147) (lf 102266124582956) (lf 3020251147) (lf 3020251147)) (node (lf 5167996939) (lf 9371909873022863589454) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 7969714098252183502870) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957261) (lf 131950321729564) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 9298086850338686091310) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 120952923586640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 1044919782925271066) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 17046741118) (lf 14563877015) (lf 14563877015)) (node (lf 136901614297269) (lf 116560715481146) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930329) (lf 7010609501709550452748) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389533793) (lf 8117423167627042734118) (lf 8389533793) (lf 8389533793))) (node (node (lf 123156108083344) (lf 12482723868) (lf 123156108083344) (lf 123156108083344)) (node (lf 17114325167) (lf 131955757547606) (lf 17114325167) (lf 17114325167)) (node (lf 17114554575) (lf 5903651739295679725588) (lf 17114554575) (lf 17114554575)) (lf 3309873))) (node (node (node (lf 1384601) (lf 3309929) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 136350985551916) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249052440094493409292) (lf 9371909876321398472788) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974477) (lf 7969840199041750106134) (lf 1974477) (lf 1974477))) (node (node (lf 1812127763) (lf 11678031918) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (node (lf 972894631594852500) (lf 6789068428839538032652) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 7969822190140798730272) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983751221386) (lf 1035944471454072916) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 8265069188806141919290) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120960977617050) (lf 1044912086343876620) (lf 120960977617050) (lf 120960977617050)) (node (lf 3326217) (lf 7969876242132420296752) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 954875276826345500) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 8560009907512451268628) (lf 53332287299617) (lf 53332287299617)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 1080983764853276700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044291) (lf 9150512914241415659596) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 8117396136133673811988) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104465350049934) (lf 98967723868206) (lf 104465350049934) (lf 104465350049934)) (node (lf 62128917192781) (lf 8855464095949909688410) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 6494001596149522546714) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 1008906381149601846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 9372026952319524274228) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 8117261023746805940236) (lf 16577650839) (lf 16577650839)) (node (lf 136904835801273) (lf 6789149506826970382372) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51131384569869) (lf 1144050653720461432) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 126457528238156) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 7969687072256372719630) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293463) (lf 7969849227131725791292) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3408215) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 6715398563727063498796) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 9298140910026889052236) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 8560280123490093989908) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 94566925828124) (lf 11745239183) (lf 11745239183)) (node (lf 1080961229026328720) (lf 126455514972206) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 9372026979807314968678) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7969822186842263846938) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 15033491552) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 8043699250522946633782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 6936768482219049484300) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800687) (lf 792724799251415078) (lf 8523800687) (lf 8523800687))) (node (node (lf 1269903) (lf 12080021532) (lf 1269903) (lf 1269903)) (node (lf 69823216672815) (lf 119860995244116) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101288655) (lf 7969840194643703595022) (lf 15101288655) (lf 15101288655)) (node (lf 3227943) (lf 8117540274411494113342) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3375457) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 9298167932724164952142) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 747680006884605974) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 11543085061) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 8855401021365870575662) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237843) (lf 5682236762817187397644) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023543) (lf 8117306070738196004896) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 954875280114745420) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 125356808634426) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150562459341049888920) (lf 7969840193544191967244) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3227907) (lf 7010609521500759752752) (lf 3227907) (lf 3227907))) (node (node (lf 12013854883) (lf 13825064988) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 123159932829786) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1761487) (lf 7010456383720266088468) (lf 1761487) (lf 1761487)) (lf 3506485))) (node (node (node (lf 1138699) (lf 3506539) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 8043708252224643252268) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960037978252) (lf 9298140914424935563348) (lf 120960037978252) (lf 120960037978252)) (node (lf 1876141) (lf 7969849206241004863510) (lf 1876141) (lf 1876141))) (node (node (lf 14161191059) (lf 963865986695086126) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 8117234002149041668108) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 846764696245076000) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129505521691) (lf 981902375437156438) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 8855401027962940342330) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 6124985643284297842702) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326221) (lf 990888681219424304) (lf 3326221) (lf 3326221))) (node (node (lf 6641602578041397330052) (lf 1135019264605519900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 138553766936676) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 738671708118220820) (lf 15101305049) (lf 15101305049)) (lf 3162431))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 963886874261880860) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167501956) (lf 139653412798566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 843875) (lf 6936768486617095995412) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3359091) (lf 1812062219) (lf 1812062219)) (node (lf 34637770743823) (lf 9371900847131911159852) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551566) (lf 9372026969911710318676) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523751535) (lf 990874387568263190) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 1144009971790233646) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571348) (lf 126455917625396) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564384979) (lf 6936651388628737638412) (lf 14564384979) (lf 14564384979)) (node (lf 2039929) (lf 7969849211738563002400) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 1035947769988956250) (lf 51129237069837) (lf 51129237069837)) (node (lf 103366643826842) (lf 8855446063959214129210) (lf 103366643826842) (lf 103366643826842)) (node (lf 68725718605901) (lf 5682272792713718054926) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326223) (lf 846777890384609336) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1035953265466703900) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 8265096220299510841420) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 8117414150532183326740) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 102266258800686) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 9298185957018279116896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 7010555466210603302938) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256632912558071889926) (lf 13691297868) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957911) (lf 113261912113206) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 7010483400919983849484) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904768684216) (lf 8117360116132747804708) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10805797007) (lf 1116987273641295900) (lf 10805797007) (lf 10805797007)) (node (lf 139100905971885) (lf 116562057658446) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766869) (lf 7969714093854136991758) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522845) (lf 891816085681651772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 98967589650476) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 7896161339924160348238) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205353373736) (lf 6051252714582900473878) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187857) (lf 1089564) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 7600977388355065577518) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 846773493613166640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16510501042) (lf 8117414153830718210074) (lf 16510501042) (lf 16510501042))) (node (node (lf 5972893717) (lf 16644087928) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 8855446061760190873654) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043033) (lf 8117360102938608271372) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523849841) (lf 8560118003799113007142) (lf 8523849841) (lf 8523849841))) (node (node (lf 855771900466610318) (lf 12214255644) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 140200551866551) (lf 136353669906516) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843415) (lf 990869989521752078) (lf 1843415) (lf 1843415)) (node (lf 3506477) (lf 8560262135479863541828) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1187973) (lf 3506533) (lf 1187973) (lf 1187973)) (node (lf 11068316686594672508964) (lf 116559775957036) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 44535388872717) (lf 9372026966613175435342) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 828744800177422358) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 963864887183458348) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 9298140893534214635566) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 6936615359831718608908) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 7010555469509138186272) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437539397651) (lf 1035940073407561804) (lf 32437539397651) (lf 32437539397651)) (node (lf 1116994424628641944) (lf 139650460008506) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12765696388745191374874) (lf 8117423153333391573004) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3547567) (lf 8117414165925346115632) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 15301640220) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 6789122476433113088020) (lf 53332555800657) (lf 53332555800657)) (lf 3178809)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1135023662652096540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 138555109113976) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134604255219359170596) (lf 7969786154746709934100) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 84671925944459) (lf 3506547) (lf 84671925944459) (lf 84671925944459)) (node (lf 105015240155303) (lf 9150566939844758159404) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 8855446079352376918102) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 6936696432321592819738) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 963869285229969460) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 5903651734897633214476) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121032761) (lf 8117450185926272122912) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129505521685) (lf 1117012563281772634) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504349) (lf 9372026955618059157562) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 5903651735997144842254) (lf 68725987057749) (lf 68725987057749)) (node (lf 3277077) (lf 7969849224932702535736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 1080990361923141660) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 9371900864724097204300) (lf 5436416071) (lf 5436416071)) (node (lf 135255501365414) (lf 8117423157731438084116) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030849705) (lf 112161863598126) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704933443) (lf 9372026976508780085344) (lf 5704933443) (lf 5704933443)) (node (lf 958547) (lf 7969786158045244817434) (lf 958547) (lf 958547))) (node (node (lf 12282175639) (lf 14228185172) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 8117288045344570212364) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 8117414159328276348964) (lf 1007675) (lf 1007675))) (node (node (lf 12819112087) (lf 918829986595848220) (lf 12819112087) (lf 12819112087)) (node (lf 138551150198956) (lf 125358150811726) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053717709) (lf 6936768483318561112078) (lf 139103053717709) (lf 139103053717709)) (node (lf 3277089) (lf 8117540273311982485564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 100067101294636) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 8043744299713359953998) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 7010483406417541988374) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957263) (lf 117656670355484) (lf 5435957263) (lf 5435957263)) (node (lf 3959840787) (lf 9371864819434403758126) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 846777891659677752) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 8117423161029972967450) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 16912449543) (lf 10268893333) (lf 10268893333)) (node (lf 94300641405253634983526424) (lf 9372026953419035902006) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762026697) (lf 828739302619283468) (lf 136903762026697) (lf 136903762026697)) (node (lf 8523751521) (lf 8117414160427787976742) (lf 8523751521) (lf 8523751521))) (node (node (lf 10625756950164750401552) (lf 1008906378532012060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819292335) (lf 123159664394326) (lf 12819292335) (lf 12819292335)) (node (lf 14698602703) (lf 6936651393026784149524) (lf 14698602703) (lf 14698602703)) (node (lf 3522863) (lf 1044956066809086032) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253521) (lf 3457383) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 12248998395249496195084) (lf 8412679184486756958292) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13355992208999971373098) (lf 7231970436092025864214) (lf 13355992208999971373098) (lf 13355992208999971373098))) (node (node (lf 1812111379) (lf 1116987274514333740) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 9371954891426951331886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330671253) (lf 5682263784414951669772) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 8560081971703559094304) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 981897977390645326) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 8412634134196832010298) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853203) (lf 8117459182130410602508) (lf 14832853203) (lf 14832853203)) (node (lf 3227913) (lf 8117423173124600873008) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 16912449564) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 131956428636256) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555735073) (lf 720657309608706068) (lf 53332555735073) (lf 53332555735073)) (lf 3309881)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 1008926169741606940) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 8043708269816829296716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 7010591491709087449108) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768768655502) (lf 9371954890327439704108) (lf 96768768655502) (lf 96768768655502)) (node (lf 62128917192783) (lf 9372062999808240975958) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 8117288053041151606810) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840616371656237060) (lf 1116991672560844852) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 9371900851529957670964) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134423) (lf 7010456379322219577356) (lf 14430134423) (lf 14430134423)) (node (lf 136905775456473) (lf 1044923081460154400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537050976269) (lf 1144039658738401380) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 119860458373196) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 6936669404126758780942) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211543) (lf 7231979464182001549372) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3424597) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 1135043453861691420) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 8486484170782192386124) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 990873288056635412) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 119858445107246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430150867) (lf 9372026978707803340900) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 7010591495007622332442) (lf 974899) (lf 974899))) (node (node (lf 7896026202252887867526) (lf 14630821978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048137830297584074776) (lf 7010510422517748121612) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980353213) (lf 990882084149657636) (lf 16980353213) (lf 16980353213))) (node (node (lf 1564833) (lf 1008901980485435420) (lf 1564833) (lf 1564833)) (node (lf 34638576148527) (lf 138552290541646) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135028616763703500) (lf 7010609502809062080526) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3260709) (lf 972881979022901310) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3490139) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 7527109346167288709164) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 9298140911126400680014) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803241) (lf 8117288050842128351254) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288604689) (lf 136348368306204) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9371873826633658515502) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 120954534199376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564565) (lf 8117540254620284813338) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 17046683655) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297257) (lf 117660227125306) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150593986187843240136) (lf 7231970430594467725324) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8121098337) (lf 990883183661285414) (lf 8121098337) (lf 8121098337))) (node (node (lf 2617548835) (lf 1008908577555300380) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298414) (lf 136353804124246) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1794255) (lf 6493947549655459119124) (lf 1794255) (lf 1794255)) (lf 3375413))) (node (node (node (lf 1646745) (lf 3359083) (lf 1646745) (lf 1646745)) (node (lf 12685025453) (lf 138550008840236) (lf 12685025453) (lf 12685025453)) (node (lf 121509793800333) (lf 8265123246295321624660) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974445) (lf 8117414151631694954518) (lf 1974445) (lf 1974445))) (node (node (lf 10134659219) (lf 11678048302) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 9297996781644673400884) (lf 101716973740181) (lf 101716973740181)) (node (lf 990909030104334484) (lf 6936642381429482881036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 8117396142730743578656) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 1080980467727859796) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 8855364999165921312826) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 8117540246923703418892) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8117450194722365145136) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 981896874993221660) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904068) (lf 126459138850916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510288929) (lf 6493992585651732906004) (lf 6510288929) (lf 6510288929)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1135026961187029020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 9298086866831360507980) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 7010609506107596963860) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8412526041208705155118) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 9372026973210245202010) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584161873) (lf 7010510430214329516058) (lf 7584161873) (lf 7584161873))) (node (node (lf 954846693886673028) (lf 1135007170716205110) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 9372062981116543303732) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 6051252709085342334988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708339416) (lf 7231871364596804927524) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 85837127663781805736280084) (lf 819749693805658140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 131955086458956) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 8117261024846317568014) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326231) (lf 8117423179721670639676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 6862972516317008347180) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 8855446073854818779212) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 6936669408524805292054) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113811198713999) (lf 95666437472284) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 131953073193006) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698602707) (lf 9298276032309361573990) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 8117396139432208695322) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 15301910628) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 7010555458514021908492) (lf 136903762043093) (lf 136903762043093)) (node (lf 14093884496544902529086) (lf 8117360117232259432486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1564827) (lf 954862082686615580) (lf 1564827) (lf 1564827)) (node (lf 1432179320012849198) (lf 123159530176596) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17114603739) (lf 8117414147233648443406) (lf 17114603739) (lf 17114603739)) (node (lf 3260711) (lf 8560280146579838173246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 9297996777246626889772) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 9371954909019137376334) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150634525732254580904) (lf 8117315072439892623382) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805715087) (lf 11543814188) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 9150548926545760272430) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 5903597691702104670220) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 6789149504627947126816) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 963882479369502796) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 126456320278586) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9150593986187843141784) (lf 8117414146134136815628) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260675) (lf 7231970450385677025328) (lf 3260675) (lf 3260675))) (node (node (lf 97867676287139) (lf 14227767324) (lf 97867676287139) (lf 97867676287139)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 2089175) (lf 693635711844433940) (lf 2089175) (lf 2089175)) (lf 3424567))) (node (node (node (lf 1006739467) (lf 3539307) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 8265069181109560524844) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9371927890719907987540) (lf 1695823) (lf 1695823)) (node (lf 2072781) (lf 8117423158830949711894) (lf 2072781) (lf 2072781))) (node (node (lf 10403111059) (lf 981880385204600878) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 8559955859918876213260) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783927) (lf 7969840204539308245024) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944730714125) (lf 1026938371710943318) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 9150548933142830039098) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 6493920524759159963662) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162383) (lf 1044931877553176624) (lf 3162383) (lf 3162383))) (node (node (lf 8412490009117514285188) (lf 1144026463994478620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 139653278580836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101272225) (lf 8117306064141126238228) (lf 15101272225) (lf 15101272225)) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p33580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x306060808ea1ff057c0ea50c98aa64322616d0ff13fa30b42c28c3ca22305dc0c58d1ca21f05540a98722a21b1c7c390816106bd442e25c86c686af0d5c03d5109980a103c5ec51078df2195c1ab87209bdb37bc6bd84811bd944166938deb03323c22881c1ab0c054406025804d068143fe87f859b0b1231f287fca0f0b02287a87ec54f0e3d04be37c8359025e0cea87ac6070d221bbc10586208fe300ec01f90f48ed31da43f850fb86861c8287cc6f30e8543de49b85bf1275403e80781bd05391f1644287c4a1eb152c27c4fdb88ae3f6a879c03b007a3fb2878ce8b1bca05fc6904fe184ae3f82877c64b21db1bd431750eb878e1d0a874c4b30acd3e868748fa09057221441550e98c163e5a873d0e51a4a05fc74750e582ee062c68a50c3899e430a871c2e30d8d43863978257076e0dc2432c2eb10ca22143ed47c390c622543e150df8f9a1fda801d0030d7d437601d803d21730b441aa83089e8f017485c80a09e83019c03582b69e3b00f401f8f1d1e8e182c7a050db8dee43662a1871e90db21b444a8828a1af0b6419c50d58e9224ea869c88510c943462a584f4a19f1a3430f476f91221dbc02e47b19062072c40087b0a13b129484e805ca19b218c44a88a29093052c2fb84371091432e422879591321e52864c55500f5431e2078b9ca18b21bc42a4849909214da852c15d2149222645088890d7d42ae0e590ab0f31430e85e81132183211c3c5c89b0f1542fe1f78b989093212444887ad039942f621b8538a1731ddc3b641cf8f5a073a490c57d2171247648e8749124142ee63b8599186942e62c38583184d42de0768128a16b42d485b8c410b02320a85bc5790af630b285acc9b187a163463e47d38fd61f4a859d0a918251f7e44a87dea1631b64445c89511161afa857c7a90eff22643bf50ad909242ae44887aca1532d941dc8b38a14f21bc3fb505b8dda13fc82d861e8eef226c3bb50a581ce01ea851cbff0e922faa4c2c985130601ea850c83309ad1dc602e87711095427684e876ea13f212484ec891105d1ed63c188910f69426e0b0807a90af1ba4259856710ae217c3fc88b506ea199c39f50518d2a1ba4828509984ea0eba84bc2ad053142561ba90910ad9424e1f183df09e142463fd880310b1423e37d8742913f227c3a1483f912a20fa43cc689092219bc43c8484a0131cbc0b585892011423640187faa1171f84437c88510dd415633790550fed413e39783b9209d107e20f862ca1133fec44e508780f20b02412c8ad10494176303905ca10b103c30f4ff78b2a02647fb508382fa063c6ee508181320fbc239507f9c5e0634784507d889201ea2d2c4b90b4a15d283dc4b30ac91e8644c87a0a0f31ebc83bc77100b91fae44887ea90f321e445088268fdf216c3f7507589661402839c6290cbd1da63b487c0913f1b0c1c0487b90f619ba3b0c761113d1f3e16c87cea0e31b14279484f915a213a829c2d920a5156e16c83c50705155e2ab80770ab50af625d84bd00590ae615e8071057141be38281350681188e3038622a0db0f2c3a143d187a21d0a43bc76910ee19ba835c7350cde22744568876a0d3208c42f87c68ecb1d9442b5067914221427fccff910a1417e82f88b09043221441050658922113c04c8470a0c712b42c08564a0c3030c1e482988f9f1c1409a833a8ecf1d9c3e747cb8f96417e44a886ca0bb103c311505b90de2214420505981ca0afa82bc66f10aa4156442887aa0a70f141c050518e5a095c1dd816b1fe73fcc39f504f85920dc2826c25705920de2825c56508e2412642788ad1035411e0b08368a08b213c456889c8f9b22143e6504386a201743f6877191021dc2820c3df084540fe07381d4851f013411d828f043940f63c5889b0f5540ee06881c8a07303f407d86c6a06f0b4c1c050358cea02ba819c2d1067540c601d82d105ba04727eac7031fa940be283850b0d8d40b601d815900f54086314844520413c460ec81fe9e173c2c217842d1e193c2e78884351e1540860269020a057013411e807aa05303e408e5027846a0d2a812c0f902b20472811c07300e2017c810c2210056109228cc5190a2a1b1a80fc04f088a01ea80ec3650c92080278bc6a10d4a3c5a80dc6fb0d8d4066185835ea02f02a434180aa815300e405447b391361eca807c04d201d405611c804d03b20882809c0e301ce34ea808c04d047a403e110801900f5204644c8810a01b1ca4805856906e6213c3588769113a1cd2805c7290fe21fe43b48765113a215c2b386af0e693fc6397845302d63fc43b487f1109e40261bb86bd0ad53fc63d1881b1fe20682803c1eb07321d8a802c735113a1da43f8888706e219ac35f5003911622543fa47638b360fbc36b80990c0a1844431876320031f0c40f8fe30cda11ca7ffc06f0ab13ff6255852309fd3fee45687f09ff31d844574ff7891e113c2384ff59f2e35542338f9a9fe73f941ba4fdf8c0a1b647ef4ff18bf211c27f7c67f0b613fb6169830a9fd71e6444887829fd31c143634fe7888e1c7a7f2c8af0fe722843f94fe3813209aa7f0c2c706e13f7e0f5861086c71dfc44c882c86c30d8c03a83609fbb0b241bb4fdb8e5a12b42c18564915722b44554fd98aea1b141c34fd78b1a13527eac21b0c653f4e227840f0909196e03780750581196632c80790cb5) (ReplayFast.packedGroup 6 0x43ae37f90eaa3b70e8c58451d985b21b1a8ebc5f308d945de2909176a37b1be48de51d58e922fba8e9c06f023d47462258662a39f07ac36c860ea39b19b41bc51cb8d6e1cfa8e4c3911119471e1688306a38b0e4c8e1c68114e50f4637f83d0a3831b8444551bf85b6087a8dec3550e4546ee1688355060946e625b86c6a36f12b42b351b58a961c7a8d9c3ef0c2146c611a8352a35f115c34b8488a35b0dfc36351ab8ea630228c6c39702d646328d4c7010d8d469e3348564a3371b548cd4817902e20f28d2c6f50c65215e0b58856a2af1b548ab51a3858a1b548cc51a18a4e14028cfc2d3070d4676377820b21ea422e8458320a3370e6c39a51998c0e1bbc445519785a60e0a81ac6972069306e22b8453183541e683c81c8a32b1dbc3c151938cd6453a8c8c4b3095a31c28c7c2c906e546368058372a31708f4111518982ba0d9a8a9c4ab22a5461e0378560a30b0b1c1bb518384a60dd28c0c2d30d8d45fe15e86c6a2e71bd48b9517d8db6222a8bdd0d30c1945e638f862d0a42102427f51778c6a1c7a8bac02305c545ce324862ca2e31d942b3516f821e0e7426c87351076229a8b6c3df084145ae29186d7095616341f784d508da45a64108838a2cf1b4442a876521a6229c307873503c20e2c186516590861afa8b1c6cb0966149c8a651618df6110c225862c8c9b1bec319862d047e198a2a9c5530c9a1c7a05dc0bb0531457e11f821ca2bb05641af515b83ba08728acd03905ee04728abc39d0e6945561f8880100b9454e29384fea2a30e2c39a514f8eca1afa8a6c3ef20f5452e227906aa29305842b05147848e0d7a8a2c5ab09e5450e27f9141907e214a89fc159023944f68228568a27718e438a5139a072047289bc63920b541ee2c0907b10bd44d6457906710bd44ce2d48602a08b411439a4fd787de148c25586d71fad44c609587950ebd44be2a58726910b1bb445988b110de20fc44284ff0c6a1484393512d8af6114c43e511189aa20ec43350e9891e224a872c82b10a9433e284855ea16f12cc2c384530ac941ae3948257072e41aa852c2490cb94256256908588ae159283dc4d520c720dc42947d588a615a2153c76d0faa0a9a82dc3ef0c19413612b8378a09709243304829905220fc27f5035849e21d280ec3df0849405e3ad875e90bf114c42f4ff18b123fc2804c04722593d1e0188f46a00b1cbc84a4879889e21e27f0c72d20953f76121901c9fa71ca480248ad8c0e416a450c4532011215e3978856913700e481a48998072405a44ac6ed2109224e3478fd29123063c888488f831a4392446c72f1fc1221e02190b6910b181c8674881848e429243fc72b21d121f6396907a90f70edc826485f8e5a418a1bac72f06e91836302860c822300cc088461f8c0e187a0f7c03503dd07b601a81ec87e700dc1f943f1806e0fc21fac03707e9027e018809e813700c404d409d80620272050c031014104ae021812a8253010c094412d808604b2093c043024d045601981148167010405940b7808202da05ac041016902e602080b8841f0114107420d808a083208bc033022d0fde01b83f683e300d40f841138066044a41ac72f1fb9104e0238412882b011c20a4411808e104220bc047082d18863038620903b228440e4817914220d23bac8ad0ee9004e4408012901b220440647bf91021efa3dbc8810f6d1dee440877a8f0b22043c248159102205a3aec8910eb9202e448880a8f7b22443de479991221e623c6c8910f19200e44888148fcb200c3f247c990061f223d3c8030f4d210e42f88429077217c41d482390be208a3d2c85f0f4921d6442887a87bb22541ee4863912a224a3ecc8950fb120de44a8836901f225443148019002203a426c801109920c640088309033200440c485b90b621d23ffc85b0ffd1f5642d87d48f73216c3dc4809913620223adc8990eb51ff644c87fc8f7722643dd46bf911e1afa402c88d0d7d1dd644386be8cdf21fc337477390fa19ba1eec80507b901763ba805c8edb1dcc02e476b8eda01723afc76b00b9004e3af80128ebb1d740094ff387761a54395816b04ae3fca3fdc7fb100622dc39f4851915e2284428856c86e31cbc1b843798e5e0de21b9c72f06e50dde39783768e6b1ca439a473f8e561cfa2b4c72d0ad115b6396856c8acb1cb42b245678e5a159a2b5c72d0ad5183e302860e8c2318143085041809e4102788c2391e21409601d9024a04308fc8105029807640a210ec04d0439087e026821e844301341104225809a0892212c04f084910a602784288847013c2114421809e1082213c04f084d088e026822283ff00f40ff40ad807202b2055c0390155048601d8120823f00ec08f411d80760472062c049018904de0258136815f00e405741238076048a0fec03d03f9080e01e8202840300f41004401807e10021ffc03f07fd101601f8404880700fc2014407807e101a650c72919411d6e3ad8012a25b10bc84e512b957e082c600512998162b0c1508a76a24f10941f186c6a24b1b1c891c4c1098600b2890d1211dfa17cc77f51218bf217dc7d450c3828e00dc861511f9e723d6418b8e60a23b086c877511b8ca21c7a88cc1eb04cd445e16c83c520dd3286396872b1941107e37b864b083d324e37386e919250d5e1ac8356a22b1bdc29f8722a227359c717818b1e11)) (q (ReplayFast.packedGroup 6 0x3e492653778b561ce29bac0dd015142ee01c80e300f542d61e983d504390f861f084049243248485a90bb0b1e164c6124921924242d2616cc2d26ea4ddc2ce859913ed4dde9ba8a090b3e30929bac58b0b06161c4fa5373885601cc403927f08ba02aa9b8c4fd02514dbe07782e902214db6015841b043d4d36116934ca15b42b4299536b8eda1fbc1a5536984620c541a5522982b648a29b3c48b08413ffe0398ffea6cb08a40eb81eea6c712dc29f84f4a6c347dc089535f831e4d760e5903d02254d6e220848b22d94d6601b843720ed4d5e04380b2911f223c677817b19ed4d565f5863717d94d4e5ad935187722cba9a7c0ed024d4d36189834aa697003c0f65349865a08829a3d0770f1e044a9a2d0770e261fb41a9534382b613ac2b05341829e03dc08f533f82d62d8a99ec15703a94cee0da829c83ef01d40fb8122a673007402f80aaa66f022406250c382ee03bc861533590ea1fdc1bb533380e201bc1b4533180ee01e41b4532f82ae048a865c129219614ca996c0f90241289e31d863f144d4c9e0a79326a6571dfc0595329a51a1ea2993c0f702394c9601080aaa64704f40945321901a1e6a98fc57f17794c76010811ca6370ddc98cc66d0ad54c5e83184d6946b12cc2b348c58eee026a460c8c3118a01ea45fc8bf118201ea518c1bf0e8528ae5158a350c6e28c298ac15902454c4e1f4845108e54c4642c908d06e54c3e22b8568a0e7111483951e586be0da4187870723ca04aa3b8c7710a65205621883db099e105429a881510954c3617b9114a617055428884430ab941ce11f9072a61318ac1105307847a0882982c6290c561c7a981c1d903f936ae6d5828505123ce26d5cdab050206f46d74dab837a36aa90ec4b324394c06381833a953f1b543688a9ea5ff0b7c1c0515f8c66457c3164ac7893a125c56352fd82b640a2957c6cb255d4bee07390fea5f306fc1c352f78e0246e297ac4f508ee13ca979d13f09e94bc637c833aa5df42dc2c39044912b181c44a45738d8a15cc1c452ed8d3e1212975d26f00e643fa0e7c76f039d476637c91d8a5d31b1c81c82d3227d4b9e0458384a5cb0b44382833aa5c70b5c81c830aa5c3041c26352df85b20e0296ec70d09a94b6e43b87c0a5b321d440252d7a1a6215296ac60d08da4b4e41188669fcf101c2248fe6a5a3112420352cf858a1dd2966c4f109f21b0425e913f0e454b2e36084bb0e3e4b262248400a58f13c427c86c105fe1c8a962c82b09094b0e1a185210e454b0620788aca57f1bfc95ec2d10d8d4aee1298370a5731c0c36352b783b2087295ac6c306094ace1698fed060a056408f52b18c2e13d2957c63f0c194ab637c835520651f960b985a4864743d410588730fca0c8a955c64f22b618ca954c10102064a9e38b86c6a473061c91c52a5a0724a52951c2e903d94a8609b929f82060404363529d899e4a6e0768114a34b19748d286628f6303643d884a0a5330b5416d835ea52f04441a587ef0f2149c621683db022649c41f8529582ae047a949c0d10062050c08b878f0ef641dc001809ca523100c947c67b07fd4a363ca8126a51700c406a875ea51318942878424a50f057406f907ca50b03bc0bb811283d307a41fa52838ce2197a931c67b0cea498a940c05b00ae1204208812d10321e7a93fc4cf07b60fc293ec66124f701d42af527980de157a93bc127001e083293ac6f30e41490e0439243242949ce0ae81d49513091c15f4a858d8213ca541ca850a5e14b45414a85950a148c544527190021e4a937c15f0abd49b638e8660a4d7039c15f807503a949a607190fea4cf10cc3b7522585a24892932c703043618ba19fc231006a010c09f9076866f0cfc3618336a4c7092c225871d0cc549860a380ed09fa04aa92fc55f0dea1b1a92ec4df0d8d0dfe082808b06fe05d292dc2dd05ae0d9292cc6a517dd495e30b8402a4ab0414363525381da044a928c2fb0239493e81c811ea49b13b408f524b8c4a197a924c4fb0ab1491e07c811e864f0cc419386c6a48b03bc0bf8112a4871e0404f52418a36108291fc08b015548f63ca88868f731ee43c8523b87be40743248402a47301fc05a809d0f031ddc3c05237a3da027291acbf5174a164c60952338e8a1d345f9523185d204443c7877b0f6e027400581eea45f1d4c609522d976a2eb43a68bb8a45701fc05b522989d6047a913c24303fd489637c8338a447161c2c589f8a443075c0f7820f0c12186c32f507d807e41f290fc4b3095631f290ec6e30a5a13fa90dc2c91fa5486606680cb1dd1485e0ac82ff06d1485604380b4a42703640678da09eeb10ec21a8f74a4231db442d8646a41f12cc2558c7ea41b483458f86db1911483636686cf162d45be36a916ea03b110480e520b83ae07b2904c3931379481e903838d071e2682903ca5507322752902c39d1341480e3a48c0aa4030b647f451ff82b6048a8ead1d5181547ae16c91eaa3fb148c08784ab09ad47ee07180aea3f304448fbc78b0f2d47d606e80aea3e71a5439f51f18746467a618c10f05d9224e2478c30904b123c7fb8893104a206a836c3cb20da1b0c1c451ef873e1b4c39a51ed8ef61e3a8f5c3c3071147a62298472a3cf043c26c51e5a19614d28f1c69515d5478642787a2a3bf1bcc38f51dd84360d025bbc355238d2dc65bb848f16e1) (ReplayFast.packedGroup 6 0x89c00b802700521c64222871d269e40e47b28f391c0e08a479092571ebe133c8bf86491fba4e1c172929d0f121e4c3bf884d261214d28bfcf6500b6015c0298021003e005c01380290846109423f84fb224614d4363848b108a04146d7877f22fd430e103832f044e009c03b816102b205741ae8f651c0e3b94971934f0bee3ce486193c8a69f18a411050c380524e2c3838021003e005c013820124ae19247af84252186448c92a8ea4a5c7081c1ae8227004e42b67b4823325c5081e1978227215a381c8c482071dc94c26029802909f64f74210862508fe4d9c3638daf020e45fe90a8ea4a15b0cbc113802702b240e41b2939f26123ce2103d17f1eca0cbc1138021003e005c0138207224642b479c82210c521c047b486c704660b5c971d3d31e4142b68bf8f65040e13ec02d805700a600a411782291ed23c8492b8f5f099e17dc85681cc840f0cbc0a98e6100ae014c11393cb039a1ea43d587950f16081c03b844106ca3d7c172929c840f00a4210847f02a6398402b8053044e03ac01393671b5e3d8c2fa8127039a1ea43bf80b904fe081c8f2c21d1e7145fe1979125844e12f60b08366865f008400f8017004e00a416e93d51e4208a41198f391ed20cbc25e8629224a4f7225ed3d51e4208a479c832f04663da416e830f02a6398402d8057044e03ac7b0917f06b20d5438e90390d8e3d9470384bd09fa479493084cf0f2e3d7c3bb934ea2ff4f5479082291e720cbc1198f6905ba008400f8017004e45fc89293daa2ff3d849ea8f2104523ce419782dd0042007c00b80271eca45fc97153df80b60f6c20883f1091e3d8a971c0eb02a63984187805709fa04ac3cb88090f161ddc9ea8f2104523ce419782331ed20b74971934f1ebe0f6c9ef81e980b6015c94e84cf03d14d3e029802908920ffc22e90390d8e381c0838ea5269e13347b393e788ee34f49f2c17f276d4b8e9ea8f2104523ce419792e2a7c73d7c9f0c44908054f5618781531cc2015c075802927aa1c0c19786f90e0a3ce41178f6927b63d949ee8f6109fa04ac3cb878b10124f8417283011c0e4a7408a8f5f0992495a9f0c05b044e009c10086090c2e3d7c1ed83f50992133c9efd3151c0d4f762228424a7b70584225833127b30c9c2af53d585ba4f5436353d78e1a14d29eac30f02a6398402b822701d6009c07e84c3097a041c7038ea5024e1e5c3c593d51eca4f4c17283550222155c0bb81831dca18047b353d580ae054c73080eb024e1e5c3c5802127aa0b9494e81111ebe05dc0c18ee526523d9a9eac227004e4f4e0fe867d04014f2e2fa8f62a65305fc9948d3ca69f015c0a98e6101d6049c3cb878b00424d3c942924503063b9469e8f672653038c19ac47701550cc60b0871d08961572196d3290391054e0a9832d1eb20cc494f432d82a608b479c8335253d054e11393cb1eb2054c196835ea7a30fc469e93cf88ba4f3607180aaa797089c013822d046e3ce47b493cb04414f1e0bb8ee4865b4f1c1968703253d4f261148f20865b054c9e38103044e0cb479c822927923c82196c32d1ed24f1c9e5c627253d4e969d28dae865b4f1c0818227046608bc11b8f211e723d64196815327934e5437a8366a78f089c01393c71ed208bc11b8f3926923d629e3d29f01ee0404113830702a60cc438c8366a78b117423393c3815634f29e0c2211e714efe26484cf07fe3d7a9ded11f04723c829ddc4470ab14ee606a846701394ede040809ca15704f48558128a76b12e42ba53b388d2119c7b384e91ebd4ec609f8237024e0d449b0c7ef0f394d3e09d9361269d4ebe37f8742a75b111c03d53ab80fe032405a53a585263d729afc5f90395153606581c51b5d15262218420864f17fc7728f6301b217f47b383270bca152469e819308d2072c3d58777013a01fc0408daf037a3a922a4d3ab0a9a3a942a48daf01121a0c9ba454d8bfe3b947b180d90bfa3d9c193854d0bca13240dd808b1cc24d7c9d253ab8bfe3b947b180d90bfa3d9c193854b0a9a1794264832b1b5e152475281bb1cc24eac7af84ed1c0e4d7e076935ea7573b9404580d90bca10d49d593a59c0e03e481481bf0b8240dc0ba45498bfe3b947b180d90bfa3d9c19385490a761794264817d03964e943d5847f090220247b0916d08423d7c1ec843508ca0fc29d5cee501da4d740bb8ea5247e4ea6076804300663b9403893a9022a0b940e687a90f5a1e543b7934f061e0d141b28f58a7531e2c3d581cc8657022406e80aa864b0cac19286c6a74f091480f53a5864e17fc77285e50992072c3d493a50efe119405a8f5f001213b49af8e06a74b0c9c2ff8ee50bca13249d280b500124d7c3d88e07086a13b47af43278bfe3b9429d854d0286052409e8e071eb2398427080f7064d4e963c3877f10621ea4250805903954e8e1258368864f0c9c09b53a1801a02729cfc22d04523d641808f20a73b03e49145267808e499a9cdc2d3205d4e6600b801f00f54e5e00a801d00f54e5617a86c6a72701bc038832505e60d7a9c8c04320f14e3e444886b0c454e3623b84e907fd4e2e37b86f508494e2602383db22a94e1e17a8200a50b050c942538585fe40929c1c6170801495e2249256a7030a24059530384724c0a9bfc48101694df614180b2a68f00cc9a3537b8066051c21d9346a6f30f6c30e8412a49b))) (q (q (ReplayFast.packedGroup 6 0x31c80f815d045d204e2228021003e005c013802924ae185c15e820105ae0c1c36387192495016e703813b008600cc02980eb0042007c00b80270052081c02d8f650c863d7c22492570c2e4e0c26482bd04020b9408a92f50f1e34f483b880781aa3d8a321c13b01d6009c1ed84cf03d24a7417282010c120fd40a9880683d303ac3c481538f2a4dc202dc20700b6381c013844b017e3d7c40086430402054c16b81e890030c3c092801f002e009c063807b02c2057c7ac911f1dca0c5410e80cb2749190e30483db061e04ec02181250066014c013875f00ba204440083f50992190c63882211026447a638c44b0c36192420a84fb0ab9190e187812502c23d6488f8315044208747ae861b0526104c6d784811ec5081e218842d1eca02fc7af405b9c0e04ec021803300a6016c7b2844b017e3d7c1ed82091eb231c4321805d1002081c30483f50992134c7b385fd0aae1c1c8214207804e081c1004643803e005c3214c718896010c02980eb003e005c27d812b0f3641dc321c0c700f60d160af822f9dca089e06c8f628413112c021805301d6058438e939927b6031c27d9130840f0b5c703805b1eca054c0f4c30705ae112c010801f002e009c38e83310cbe448c8d4415385ae112c010801f002e009c15e92a7060e4f6c97b865e817f112c010801f002e009c01492570c2e0af410082d724ba0c1c95382070e06197a02dc13b01d6009c01492610f2e1e2c02d8f5f24ae185c264820105ca045202dd2610f2e1e2c09d8643253a1824172820080af04ec0218053004211247b18f5f25164dcc69e4053804e089c02d81531cc202fc7ac8231046e3c847b481e9088a112c2248f611eca3d7c0298e0704120b941a282010c12190a029c1531cc202fc7ac82371ed207a42228f6108963d9427e84491ebe0f6c7b1822d1e72015c029822701d6009c81c862704420c3c095879525021ea46d781b51dca17d40e641e9817e3d6411b8f6904623c841168f3902a6398402d805700a6089c0758027005208bc07c80fd20723a9431381e9044209fc18786f90e0a197c21286090c2e3d847af83db024e1e5c3cd88090f0a0fcc9ab845d1b5e0cac69e84671ec520567f581268c87133c1ed926126420fd21b1c15f21750cbe2b885b2845f02fc11782d7060d08be01380bf1eb208dc7b482311e42089c30a820083d3009c10e821f05ba4ae205fc1e91ed208cc7908027044e4f4c113832f004e07a47b4822f1e7208841198f21003e005c01080bf057a132402d805701d60b9416b8119272a4bdc703862b022a3d843c4878f101a0d8c7b28161064e497c03984471ebe3d8c1ed83f108ba4ecc9e143638f2a054c730805701d64dc20f4c01f002e009c01080bf057a0cbc11380290c86381c0f48f61088a4d3c79c82291e420d8c9ca86250e324a24958865e86c70d8c95882008c8704647ee41e9803e005c0138021017e0af419781531cc2089c08481e905ca0d8c7b284fd09ea089c19783631eca042400f8017004e008405f82bd0992016c02b80eb06c21c1c38c853509e61b1c42381050f163a94089928526523b920f4c109017e132419781531cc2015c11380eb022a1e243ca81e91ebe081c9b88f64840f11240b0871d27b60d8c92d830b25ee185c32f41e981d6015c05f84c9022a1e3c40681531cc2016c11383db04120fd47b2860902c21c749ed844b0cbe496c97b40bf865e054c7308227005202fc7b081e905ca0b5c10386431c0e0c2c92b8f5f04123d940b088138e3a0d9a321c20703d20b5c1978227004e03f49cf86c71e72189c110420989fa016c02b929d099e1e243c787931022203442693df0a65081e0f480bf1ec20cbc0a98e61044e009c0148f69040e08cc1178f211e720c041108e070c361bd4380820903fe44947b286770d06190c2028f5e8413009c19780bf040e089c7b4822f1e72088438086f50c3607a40a982331e420c047038f611cc208247af86710c8612f47b2464380ae13f440a84cf0c8631c2104c32f004e02fc10382271ed208bc79c82210dea08cc79081e903f60d9c013832f017e089c7b4822f1e72088430d81e902a608cc79083011c0e0b947b08e6100b6015c02980eb005201dc037816102ba0ffc7b28ee508ba13f41048d3d031604443c4878f10221dec9d084148413008405441e9844e009c85680bf1ec20cbc0a98e6100b6089c013802906c63d9427e81e90c12204c1108f3904523c8492b8f5f07b63f7470384cf07ea201c4088795082a08249304fdd82b240e438c836490270cbc8b9836083d3054c7308227004e00a41008f2104523ce4110861b0c4e40e470381e927c50d8e0b0871d06c907a61ed805b09fa1054409878b101207a2103c2271ed208bc79c862d044102fe1038227065e009c7ee8f69045e3ce411086f504663c8481c93d31c0e081c113832f004e3f747b4822f1e72088437a821d04663c84861870700b6014c01482e5272a130c0838ea522fe3d942218559273210842f2847f017e3d8c6d7869f242a0d8c252517f84fe054c730805b00ae014c8bf84411ebe3d8c267929d0f121e4c3bf884d0a7217d477281b526ae36ba8bfc1531cc2015c029822701d600a49cc842108fe02fc6d792150f061e3494e811502223d7c26693bf02fe3d9c23b8d3c9fbb430c1038707065e054c730805b00ae) (ReplayFast.packedGroup 6 0x11460638e071e42008400f8017004e3d6418682e9137e02ac15e92f487bb3d641b1c2e906a50d169ec855c864f14449ec930a810b381c042813b028e05144098e60810b34f4403808485cf06d46d740859a7a021404a80eb1c0e044c3c787890f2a04cc02d8f210066014c010801f002e009c0148cc7268e10ac173845d064e14849bd843708623d7c7b083ff057a13cc2bb8345253e1b1c730810505ba3a949a780811e72075c009845108da207c1ee84b502510d1636186250a321092193ce07012a34f404282e708ba04cc0758053268e10ac0148f65068a3d7c1ff93b31ec50b9e09980eb00a64d1c21581130f1e1dec014809d01023a9408381050d8e0b9c7b2928906c50b9e075805304134dec7b140858266025402d8f211c0e00cc02980eb003e00a46648cc7099208247b28147099e13442658f5f08920ffc22e8f6301aa10ec83b876b0ede3d1c3c78777105e0974088809d05d20b9c040807f010a3d647528daf020e041494386c71dca1b742fa92d9094e1a242504133808604cc73042098992025402d8f211c0e014c0758029089608247b384d31ebe100c1ff860908ba0c9c38392a90e3a39847ac813b05d204443c787910ef61edc3f781ef069e002c400809c864f1174225809500b63c84703805301d60c9c730813b0c2a057c0b08ee51eb2034491846159c0e112c1938e610276117404a805b1e42008400f8017004e4e642ae80c72246142c363810524b63a947ac8081246e4dba193c155253e144c2ae420988960c9c730815504110c9e02980eb02760c9c383850f8e3a3d6417481110f221fbc1a943278276112c01980eb03d23b94068832702220b941748f5902c24e8a193c0430896014c3c4878f0f2a41dc1938feb06c73d842178f62864f17f42b041e98c02057c2b0409580b63c8470380950992043408781e9064e34f40bf81991d4a3d9c07f8107020a398402b83631eca18040af92a70ac10d8e02b8043099200cc02980270052133c7af84031ec6182406a843b0d8e41dc3b5879b0f664d9479c862704420c3c382926127ba3d82193c021003e038c05581f11eca133c2668f5f08ee3d9a0f8c44b06c507a608684c90066014c07580291dca05dc0c5818f1d4a34f47b380ff020e04141138e610086015c05f8f65254e4e347af8f63086a41dc3d7879b264613ec2ab85e5039902fe26793bf08ee3d7a04ac05b1e42381c05f82071cc2025477281770316063c7528d3d1ece041c08281e91eca089c7ba813b008600cc02980eb20ee1e3c425879b022a049c17282e9061e3d649e585390e0e0d820f4cee50276010c019805301d6008401492a7271a3d7c0f88f61085a143c055806f018e07a483b83270f36157c27d93228a1f10b422e8227271107c601481eda5121b1a0f4c029271a3d7c09d93990ac2031c2f28f63086a4ea204ace07017e081c730813b00b63c84019805303da3a9408381050c2a34f40cc8f67012a4e640638f6303d23d9495386010ac2157c9d984e90d8e3d7c287843527123d820f4cf63018e04ec021803300a603ac21d90770f1e212c08a82e505d23d642f985390e0e4cca04ace0700b602fc1038e610c2a34f409d80431e4200cc02980eb004e057c0ae8f651eb20ba408a878f0f221edc3f7809503e2482c3048f3903d23d849a79073061e1c1c1a7409580a6025483b8f7588763d8a30ac02101c622620f6c2071cc204ec0298021003e05fc0c18d3d1ece42ec07180a901564ca40af815d04b611747b18f5f1eca3d647ba82e9253a1e3c3db880d03da00441f84207803e03fc752817702fe3b9469e8151217502fe039842b088a112c2248f611ec63d947af814700ae398407f80bf278e3a9202bc44b1eca051c2228f61085603ac0a98056817f00cc029802101fe3a940bf8d3d035a02ac6d7845d2249016e703803300a6008400f805b1cc203fc7528207017e3b940a890ad218618540bf81831a7a3d9c85d80e3035a02ac99484451b5e11747b18f5f1ec244960679388a187054401484c924ae3d7c26784d31eca3d9c954844b0c02158230ace0700b639848568133017e3b940a8820700a603ac01080170c2a4d1c7af80c7203e3d847b1927101aa11749e150ad828e0514409cf651eb24aa494f851327b504ce0138029008e01148568f611e7204cc22286290849185602d8e61017e3b940a882071c0e014c075801f102641f47b080c7008e4d1a05fc20700b6398407f8ea50206381c0298027005205dc30a8f5f0892495c30b9383017e1324100845d05ca4a4c97a8d3c8c2b18547b150ad808e01147b0934f1e71185602d8e6101fe3a9470380d920863d940aa844b0c29410e06c8177028603ac26785f526b91856703805b1cc203fc75281770286081c02980eb255218542648327268e157c02385111ec1185602d8e6104134aa4286855c840f081c7b08813068a3d7a02dc05b1ec2204c7af8209068b10d47b1420980b63d842228e070276010c019805300521854944834500de031c3af879518e2008400f8017004e1c7410493db061e448c9ca8364868b04ec021803300a6005c80f8feb0f360d1483b4feb82c231c6222812501d600a428484250c52447c09346159eca18546384fdd900e34f2638c05b1ec2204c7af8e070276010c0198053004e080417282d7253a1e3c83b8307002e)) (q (ReplayFast.packedGroup 6 0x2e4730804300223da405a8f65087e0144703805301d6008411381b324c21e5c3ca878b022613347b383351a7a4a2c7b141b39c0e00447b48051016a3d947308043087e00cc0298027061e102c0d98daf1ec612040678417103201720d9ce6109163ce418f81b31eb9122e18780111cc210240138221043a0a4c3168f5d0dea0c548c48f58889b3d7418a8f588817186c30e93c0844f10fc019805301d600a403980c701c6037c93393471a7a36bc3bc8209a77e01fc22e809c8173398402180111ed202d47b2843f00a2381c019805301d6009c05c8f6109fa089c772840b1ebe082406380e301be499c3af8d3d1b5e3d8c3c188110f2a12049158417025609fc30e830f23c9102e05a8f6509fa00447b4843f00a2381c26783db0c863c8430583f51012211c9eb42099ec600447b480b51eca01447038043087e014c0108209099a3d9c19a8d3d247a4a2a1f8c70d0a6d089e7b48f65087e00840c5818f044e34f47b3844d00e60cd205cce61004202e403984411ec63d7c9e283f107ef03640f88ee487e302d47b28e07099e010c0088f69087e01440198053004e41dc3b5878f10124a74173c3f705ca182430582011e410826021803304120b9c772420981b20822173c043006607c4117d23d0ebd07c606782e68173398402180111ed202d47b2843f00a2381c05c84fb044e07c477242278066014c014818b031e34f47b38f63044e02fc104c5f50ee107c605c84fb1cc2010c0088f69016a3d9421f80511c0e00cc02980eb0042007c00b81290f361e7c83b884d018e01ec0ae8f590e2614d426784cd1ebe3d9c99481f08173398405c8029008600447b480b51eca10fc0288e070066014c3cd907702674d9c7b180cf1b5d02e6014842108fe398402180111ed202d47b2843f00a2381c019805301d6009c093830f26ce3d8c6d780cf0ebe1dfc90a80b91d4a09fc10e8f39063e06fc7ae40b580a200447b48e070066014c0758027005202d477281331ec2110c7b180d9087a08241038e6100861d7c3bf87950252049c27d830f0842109423f822f043a09fc05c80c31b5d08be88f862f02c21c6c1a2420980223da47b1843d016a3b9406c81331ec2110c29080511c0e00cc02980290a12108423f82091cc203fc752848b041f36bc02091952429082606c803300a603ac6648cc700861d7c83b93470f2a1e3c08886db0252049c25586f109fe0b148b241339ec6014c0088f6900a2381c01980b51dca036493387ad0266398407f8ea502ee4d7a099c04700223da42198e070066014402980b51dca03643af879524ce1e0c0758027024e0c3c09981771d4a06f40df8daf1eba120405c827f043a36aa099c04700a600447b4843300a2381c01980b520f23b9205ac05100223da4703803300a63d8c09980b51ec107c60d58ea4816b06ac0da8ea51b5e033c043848124ce1e0c05a41338266398402180111ed23d8c21e815f0a420144703803300a603ac00f80170052110c85d807b1a7a031c06f928b20ee1dac6d787950f421e3c3bb81f11d4a041c08281398886057c284813883e301fc0bf9245022202749dc812902da1b6c255907a8267057c0148103020204cc7b084430a2204e621285ff24bd04ce0088f691ec60144703808581fe3a94019805300b606b46d780cf24ce1e0c90a405180223da47038027027201640a1813b028e05147728e611eca3d6407f81031d4a014469e817f010204cc7af81f11ec20f6c0428f6283e3110c04a4133888e025694f871b0a260d12042c46727721de440583f307e2182430584c909a63c847b382010c024e5438d85130aad0146703813b1cc205147ac81471eca050c772805100b204e40088f690042007c01390bb0886111c7b08f5f1ec6016c9e78085102220b434f84a2810b0f6c9bc84131e72186c9a4405b8902015e0e08dae8023381c00f80850022050c0a38ee503e23d92008c0850266025402d8f211c0e00cc02980eb003e005c02b80111eca112c0f88ee5041201ec1a280c701ba13ec6d78f63041e221c73080ff0a223a947b08087085e46549bf420f8f2e1e543c587a90226072c26485e50ac1082622581330066014c075802702aa05847308f5905d204443c4878f0f221dfc3ca87bb0f6e1fbc63893691ec23d74104820f061e200410e907704fe0a4c6d780b90816221a107c0eb1eb2014c94b42099e72447c910401180ae021409980951c0e014c075801700520f7408987890f1e1eec4068209096a11742538f5f086e4d6493f83f707e23d843048011088a407c839865f1e72186c107822f02a2057488f44b59c0e0254099808500520f74992820980a603ac0638208894f03ac01483dd02261e4c426813300a6007c23b8f671ec64dec21d80cf0bce031c06c8daf0a6641f477284fb02a23984228c4fd26b63d821eec4c908a1015e042809500b63c84703802900ae13241ee8f6508a3133c2668f5f1ece112423b83fe87bb1c1c02980eb0a1d015e383809500b63c84703805301d6044c3c887ef00ae3d9438e83dc80af02540758e0702261e4c426870700ae3dd429c405782660254703805301d6082402b8f5f00b602542908085003e031c83e845102ba17dc77240579c0e016c04a80eb02261e4c42685210f1e1c1c042813300a6007c9ac90bd08a21c6494f8e610bee015c772815d2175) (q (ReplayFast.packedGroup 6 0x1e480882930899001e0218053005204f40038ea5020e041407c8e0700663d8c06c80b5045d016e3cd8886800f3d8c021813d01d64c8c3cd80070f2e1ddc000807900a600a406c90ab0bea17bc7b28f6700223d7c9c684e91a7a06b41ff4011806e10d483b4007800201c40298021005205dc0bc8e071a7a03ec07e812b1ebe00dc7b180d9016a41da000c0011ec5000e23f842080030044772800301ee398407c8ea501fa03ec02980eb004200a406c80b500b634f40a880371ebe000406e80071eca17d409590ab09f61142095c17d066a3d9a003c01f002e056c9d6400182a200040958f690052000c07d80fd016a004477280d901ee398409e80f91d4a03ac0138daf02a63d8409c84810f06200c3cc8413000e049a0a9c151006e3d7c0088ee501b2000c07b8e6101f23a9407580290882054c1ff84ef1ece05f42f790ab11a213ec0f6c5cb0841054e0a880371ebe11040758053000603e475280f71cc20044772802901f603f405a805b1a7a036409e845d08ee3d9c0be85ef0f6202e485541518052000c07d80fd016a004477280d901ee398409e80f91d4a010c02980eb004e1d7c3bf8795024e04a418784fb02a23d840a98daf242a4d5c23f827f084210a410e8077223e0d7c1b381190dea493a0a9c00301ee39840088ee5027a010c01480fb01fa02d406c80530ebe05447b080f91d4a016c69e801f002e03740a98f6502b6072e221807a82a7014c00180f91d4a03dc73080111dca00a407d80fd016a016c69e80dd027a010c06c90770f5e00842fa81cb02fa02ac23d8f6682a3000c07b8e6101d60044772813d01f23a943ca8127061e1dfc09580d9004e10249b88f6502b604e46d781c51eba0c5418f8f591e720884316871b06cd04e6043937e825700a400180fb01fa02d40088ee501b203dc730813d0086014c07581390ebe1e5409581291ec213ec9b88f6502b6112c95383448273000c0138029006e00d47af8f2124ae185c08c8200825711140758053000603e475280f71cc20044772802901f603f405a805b1a7a036409e801f004e1dfc3ca812702520c3c27d934f0842447c23f902d242a03746d740b5885602d202dc1790062036409e93908023000c07e80fb003e00a40ab8f6300224e6485d8d3d00b602d621e843b085e3da47b281ed1ec1016e07c8ea501ee398406f8daf010200c4063804301fa03ec02980b51ec212049bf805b0f063d9c3b781411eca13ac30093430d8e1bdc7ff40b581f23a9407b8e610062010c02980eb005202d47b281410ebe1dfc3ca9215025202e623f84fb084102d607e80fb005204e202dc46924710046039800302ae00440ea40518e3640e2008c0110bfe3d92008c42b000603dc730804301f23a9402980eb004e05040088f6108823d7c01b81b30ebe1dfc3ca8127061e06d40db8daf1eba4d5c13f821d010e4e0479c4011800603dc73081411ec603ac008800102a603dc730814108560142008c0031ec6016c7af84491ed203dc73084fd028210ac039804300a600840088845251634f419a8f670bce0fc202dc0f71cc2050421580eb02a600dc07b8e6102820146021805303e21d7a008c00301ee3984075802710221e5420a812b000f0c3c20540039ec602e402d8151016a3d947038003099e3d7c003804700823d846d7844101be4e62003c0211c0e02e407f8ea500b602d47b28003099e3d7c2668f672652105c0088f69087e0144019805300521dac3bb800700e6038c9df8d3d035b11749db40079c0e008405c80ff1d4a016c05a8f650006133c7af84cd1ece01440088f69087e014c20b80330ebe1dfc0a8801f002e01ec19a84411a7a3d84040937f0411000e02d8417017203fc75280111ed202d47b2843f00a2381c019805301d600840138003040e05fc0c180731a7a3d9c9e681ad066a11746d78f5f008241dc3b5878f10120b9c08a40038172016c0a8841700223da405a8f65087e0144703805301d6008400f8017268e044c02380410006001c3c78f611b5e1dec40680df00f611047af93b927a1016e20b80b901fe3a940088f69016a3d940288e071dca3d8c02d90431ebd016e07f8ea502ee10fc02980eb00b64d1c02380411ec236bc28d935a80b717d40198053091611047b0805b0d3e4022245c4cd1ece17d407f8ea502ee10fc019805300524efc05f845d1a7a020404e87790efa499c4188f61094211fc92040578196015a20bc0b907ef07046d7831981960c460d88ee4841306b46d74133899e13347af8f67088202fc7ee40b980223da405a8f65087e0144703805301d6398402180b902663d7c267934703670fdc7b14133817239840088f69016a3d9421f80511c0e04cc0d98ee5087e010c01980531ec603642fa81ce8267010c019805301d600a427d84fd1ec21104210813308fe1dbc9a38f63105e148c9df845d094106ce05c80111ed202d47b2843f00a2381c0758021003e06cc7b08441041234f4071833521763d9c0ae84cd1eb21c4c113420983663d8422080b91cc2010c0088f69016a3d9421f80511c0e00cc02980eb00520c447ac815d2732031c06f876b268e36bc3bb820886233d84220843f0066014c07580291992331c38982270992134426584030c123d8c02180d525161db43ca885b025619143238311062e0c64342938e844f044c86085348367) (ReplayFast.packedGroup 6 0x45c3c7877b002202846c582611cc20384124901f0aa2198a0e7c3df085639cc21d843d1cea39e49c18617048a4a2492b925d03b61a0c0ff41b382f2062c0c98e3f1b9e39dc9ce8e75087639ca0d6c6fd0e85054e3368667105621bc242869f0c3d05461ea87428267113c236412b8d821c8a08ad21501ea2052089c07324f1041e3249264820b0e544eb410387be1b1c16f802c8203055c08f924701fa15d2075c38f06e502fe04580a8808b01142bc857f0afa283a05aca1718ee167464d409d814a023a04ac095141616644fc40958b3e167461340858d0602a423e40578d821c7a029c40f0c6e22b2028c1ab0ae901160228a250b06282a022c58b0b0a320a003c13b24a5000e1ef92908003027402280851ec2011c04e80071cc2000c7b2800100a203dc703803301fe3a94038805321fe3b940bb805720f1021600181011ec901160228f61008e17940018f6500a2001c73080f71c0e00cc02985ff012a3b9402b81ce808b011427d800100f200a40f64003808a13ec02880071cc203dc703803301fe3a94000807900a600a404e8085277e13342918f6308ba3d9c05f8d3d01aa4f943bc877d0ede20c402384a100063d82042c051000e398407b8e0700a603ac0428f61008e02541fb9346812b001c73080f71c0e03fc75281770621021602284fb00a2001c73080f71c0e00cc07f8ea5000201e40298029084211fc0d9820f0052000403c804509f64d9a022c051000e398407b8e07000203ac0428f61013a02d47b48245049602547908f591eca0ba402281150f2621343888534808b000405a8f69047e3ce402280851ec202547b2809d00a2001c73080f71c0e00cc07f8ea500f2014c014813307ba4efc3b58d3d08ba1ddc9f240b5810a3d8404e8051000e398407b8e07006603fc752800100f2014c0758029020a3d9405a8f5f0206041c12182391eb23ce43898045044e04cc9df84cd0ed611747b3877727cd041e05a8f5f020604147b280851ec2027402880071cc203dc703803301fe3a94000807900a600a4790810702664efc266845d1ece11dc69e93e50ef21e343b7936f008a3d6411e8f38820f02d47af8103020a3d9404e8051000e398407b8e070066000402980eb0226089c3c787131eb208f479c8045036641da081c0071cc203dc70380ff1d4a00040388021030605fc7b383351a7902d60428f61000e398428d81051eca001c73080f71c0e133c1f386350206000405a84f518e61c4c7ac82431e4218643058c6e816b00a40008079010a3d8400380b51cc104160428f610203001c730800100ea01e40148511068a02d69c5929e813b001c7308101020600a405a8f62812b001c73081010206000403a8079254e0c9a042c0071cc20404081800100ea01e4042843108663d947b492a7068a144c94f408580a2001c73080f71c0e03fc7528001012a3ce411f8f69013a05dc77280851ec502760038e6101ee381c0198053008e014400080951e7208e4790823d1eb203fc752936f0f1e0fdc83b4095812a36bc00381c11cc102560038e610632001c73080ff1d4a021c023805101ee381c01980530ede1e0c9c081c31eb901460038e6101ee381c000807500f2051c0a28f65012a3d62003c00100ea01e400384fb013a04ec09f81411c0e3d647b280510689027600384fb00860494000807500f2014c014809d1eca0d1438381051eb2041c361938b0e2e1bd437c8f611ed210cc0a88ee502563a9407c8e07060e00cc0a982391e420ba41a98af30fda0c5483b854d1eb9054e79c911f0c3a2cca095c00709f6000403c8075013a3d941a28107020a1c5c7b48f590e0e049407593b1277a04147ac800709f6000403c8075013a3d941a2870701d6041c38b8f6900524e2c7b0815127623b9437c86f500a6009c0f08035049a089413f8153025636ba0a9c0cb24ce1e0c9ab415180ea01c42ff81d4820f04147ac800709f6000403c8075013a3d941a28707024a014c0758107047e091488f8f212072381c174834f02734a343f34107800e041427d800100f201d404e8f650e420d12082c00709f6000403c8075013a3d941a28071005208f4125871b00a23ce47b48e0701f63a940828f610c62187408381d51dca05dc4f441079d4a381c7b485ff1dca3d8c35581770d3e28ba082c62f084903ee0839254813b001c27d8043000201e402980eb005213f47b0842503663d8c21d809d1d4a041407c8e07006641dc3cd812701f60c3c11e8243049618bc9c5830b06c1004603f801081f7001c27e8f610052000403c84fb1ec610ec02980430366027475280f91c0e00cc83b879b020a041c212812501d6049c88f862b0d8d027600384fd1ec200a4000807909f610847b1843b26ce36bc23f81b30086049402980eb242a1e0c3cc876f024e00d479082430472447a02dc07500e20752008c0c90139001e7b18007027604fc0a08e071eb23d94000807900ea01441a280fb205d001e021800100e2014c07580210052016c70380fb01fa02d400381290f361e7c3ca801120ee21349458f5f006a34f405483351e423d9c0fb84c909da3d942f3853280b700cc021800100a603ac014805b0f6e001c443801120ee1e5c7af843d0f163da411f824504963ce47908f5903ae0ba40f781150c1213249f04007819e36bc00381b51dc904ae187807500e2))))) (q (q (q (ReplayFast.packedGroup 6 0x190e256810f0d9a0b1c0b5838f0c8615ac336866920060dda91bc383265a389a918c3c325fe087a651c25706ed1afe31f8ca283eb07d41844643858e1b3442988590eca20dc3ec908d09ae0bb41bb870b0cd61afa16ec6070c850b6e16d82dca4571dac2ba52278dfa1b1a912c1771c49488e25f8705257907e601e803b061507d60fc81f5043d1c2630287f70fea434c44587090c1948863b2885ea43705cc3be46238416188a8f0c72f0fe6478290cc239043d482634a9208a4273fe4842520ba12215b2904c69315a148161da874299a333448c6520382d640128fcc6ff23df0f4c3a151e58fe644c28f0d131111147761d292dea0e703b409d9072a2db149c8b651c1832e343a8d0c9bf24e514060928500a32b1f2442c4f11841e112c788518d8dca4b3a8bfc5792129444622384069ebf1b341f791111ebd129e25684a6a2934cc48a44cc9895633228b6c40f09fd31ce2558c72a2cb16642ce89fea29b181c347845710e9452e30391c0a1170b24369908a98e331c41bb513d8da61ca425587caa26319ac35d8370a11712ac845512787120e1416983b2a24b160c8db511382fe34ba882c3ef0265438e1e48384a1870b4c3be50c18dea18b285ec6c30e4942b62278874a1571a5c8a5509b8d2e21d2845c6f11fa5320e0b58c828f7f01340278632841b08343df879aa0f71b9490d4c83895a320a83cc45308e141de0ec821ea0e747e40935043806600dc26c47cb8c0e1f2a820d039024140b6014802b21c540462488132a01307cc182401380261e6a7b0d2d31ec13fae04c8d5e9fc313547eec83b0d7d3dd6303868f10e93da625f86c69ec316048f442dd85ba00b23cfc6cd0f3d3d7e1f792ae9e8f022c0ba4efb82d6221a710cefb0316388279cc84f1ff64c6a788c0750cc539e644391e103451ffe3ff879c9ce33e2c98a8e269cdf08bc4434e5b847a0a6a704c7f51b5715ac334888a8f971bb4445462185161f2c310479f8c0e1b843cf464585aa1912317c6fb0c5d332629384d6997f1cbc4298859111642343358378910f16044434c8388ae15aa517c58108a628ba63bc21703bd31ce37191a098e31aec43a46118b021842637c09904d1309e03a806f056d28be82b8886941f3824753817f1a7d282e7138d5f03163c02504c247056d275e0cb81991e01271616983a1070d270e1d090369383115c2b649bf80e201bc1b348d18c7e32fa456ce11112b3ac40bf8d468c231b5c1f78611110f12b4426487b9d7e3bdc0bc8d5290b706340c88cfe909b114c2b5484b84920afa400c5811001211e3ba88608c234b5c308480781ca02ba400c6d70c7e12b41f784530c1a4b5c2b547d18fa220040c78806908b192487643c387864b7a408c8111dc920561e4903690273a2c0c28d20902334f40bc8ea4901719248b9861908820f7c94748079002060c7454803a22644140c7819319f120066eb817d1bc91f467768e1102ee3ac220ec04f083a00b23c9d0570ad50a561888295053a09043c947bb8e0647723dbc073210d1ec604c86148f3f1cb425688888f2f0d9c184479381c20b0229cc6f10c0e103c29c86bf063e210c282479190de188a3c7c2d9078a0e223c4c2d30efa05c488b8705042a448c8c0477d87920e223bdc4530cde21d4846885511411dc63e288750d3609a23b6c7650ad11dae04580ac8e270b4c38980f91fda489c183471385a64acc0ff80750486047c183464d853e1aaa323c6d10c1d19160f981de8c87095c348872f266918c630281eb049e0e6443b87c11fc5189e31c90f48c4b3f5493284450841187622985872279185e395869504ae0eec43a87f710aa0de435e856a8c2b0a8412792db04d1184e97380ac8c031bbc105908b0c6e43d22a9c2c7071a4aea2a6c6d90fee1fd486987d90c1e1c3c17545398c0e4e3a29ac14326b9146e21693888a33137c96545138d864aaa288c04f224d143e2298fe089cf04f49b444d1810e4df2266c0c92485132e225927c86471bbc19144b58b164632253c6d722990a4e1648292822f051408b448b828a4dba23cc231254511de125926c88a31d3c9014433871a4822217c57d244510ae1cd9204882f1bd42a9420781ca081a0f4c44503d110561d19036845308a4905441386aa4892205c68f11290ff6064922a87ef16748f743f1819e48621eec0db24250d3e09d8886868b1cbc43d4335819a0a9499587d0811302249ba433184724ada06ec0dd266d0c9e220916c863311048204311807a3c42173c0c305390a4e12983b906e109c637d915e81430b5c050424d82d615a2117d09106ed089e7fc873e841f112c2b04209848e426a103c24104e20b02100c159249d07de21d80db0ebd07c627386c683db010c0a0876e83d318a421141db81ca02fa001c0031cde10d4739411785d2045a001c0031ce210bc73941cf8c9a19620d9c15b249901660228a171412163c50f400387be10ac739843d1cf2000c3098400800711e41ef842b1ce610ec73a843d1cf24a240e78e5b1a0e000c27481db1b9e01648b683312476399418681e90aae0ba472685ad036627042e489c30e8a27120edc43b1cea01560ad924e800710ac02a800281430b5401640598876142473a4055839e39dc6838e73087639d472d803f09da0ff46e781990992117421e8e79087639d402c8055085619d49318e6505d2) (ReplayFast.packedGroup 6 0x1cbc5f48c13174a12b42c08679100a2ffa94fc347161d201636686051fc20fbc402529d8eae303270dc4ad0b06386c39a52978df618b28e6c67316110e0e1c187531c1217348e652898ea61734704528790a62164445908d0cd60dda91cc5c117d147360f187510cea30321c1d28725120e0c3ab86cd0dca0b24397867f181627bc2ef859117b248e4255888b10a647342ec8be6a527214c42c888b211a19ac41a52918cfe304a944c5cd250f19fc0f18c12a4f316142cd8b96a4e315e42c889e2a4832f9c2c289eea4731814909c67117f947360b591b68a07011c0218502a31f12b42558c8ca30f461c2ce859913b5461e5d1859b13dd04ce1f78132a2f701cc8c34133891e04ca89ad08d06ed438624b8baaa1970b248704c9d97fe18fc6064c7b84ae0dc2546c681151930a63398bb298330f7c20049fb8fe6419c4fd4a29836e4cea50ec693215928360a090ca8933126424240eb82d603aa4fdd1cd0ad92636302872f0d2a095c43a49898e5e094c43a482d82d620b245bc8b7033a065469348b79e1206446b345c3892e127460c41e383c61d144c48be70e9a2fcc1dc86e5251a2634846928f116e2f642e19286931b078c3a289ef0e96302c8d3867714ed20b639786cd095a20b24c4c74503c61d342e08bf28fab111c27b4709a26a1cfa22ad21324c1078e0f1874b0ce647144f541e3a2f619e43a5874d0e7219cc340867f0aee2fbc53993770b461d2c14987f90eca078c63d8a0d0faa30a20f1c2930e960b2439786cd03c6287451489fb095a1c220f1c6cd05261fe43b287f50dca0b2439792710d9a0a4c3fa88370fee2084869874b0e9a30e44c48c9d131a0fbc3b192390132416c92081e3262611cc23a864108a90c6618c851ea2f749e4919874524f20e2c1dc92890b7a463c944874524f21b942de8be7077227bc0b5917b251f423445b87f90eca12cc39f86650ad94a263a2927907160ee437285c12512463e8c7928d97ce05ac4f752898e8a423445b9287a4c22eda940c63b08152696546816b134949fe33c867317f149e693c874b0d020e2c3398a7317c60a4c33f87f9173e27ac3b287d58b1205ac3ea4cbf997e15aa93ec16b109b162442652798d021d2c3a6838b0ce62fbc2de9278a2f7170c5ec4805900a1c348bd470987de1c2293cc74b0cfe19e45d98bf914e62e7c3498605052645b43fb5271895a36ae0b58daaa4db199c39f4c838b0a320a930c6930e7d48e61299239234d2b5634a8ad486cb01c40378364a4731da46374ad58d262b527f0c60507de3f820a7c14f026d382691c8383165d1e7e1cc824f054231ba1c1c3830f3e0f345fa92611c1141ee5368399160538263cf838324660f345fa479fa0f62d6c164872f0dca0e0c1da86cd0cf22fac30289e51c122f7425685850f3d38262ec8e08a4c7095c1c9809905420dc43b48268a0f738245ad8383076a1b345f989e50b3a0e5c83d908b095a2f3c2e88bdc9c13498c44fd23317e920b62c28cbf1c12227a252c2572111115625880db089e11543ad882d09490bb6087838f05d949063669240a1130dc4844873499931b3466452678c0e1a4482b524385a60c2c07c92b298b71a1c3498c5aa353012c02481c69ebf149c7af44bf897e46a28d3c3930525190e2c28642a24b02f414c4e1b91462274445884f234d14e634785388f231e444204e178ff60de2668c345214e43d23cfc16b111632fc3fa879e913f05ac3cfd31906f10e0e91c870709922cbc892879f2486279420a8b0306c20d1c0878383113e2fd41de8ab90ba6486c2ab8bcf0d86149c8208e1a913f1c1c892879f2486279420a8b03021e48e459782c5068e0d8436684c9113e423c2e8838b17da155c5e782ed0c0e12ac2938cd10fad0e0e38391250f3e279420a8b03021e48e4597834706c213241c18e17074a4cbc996812102463bc475b802100de05e40548d4c87071c1c892879f13ca48e459784c9082a2c0c1b08347021e385c996812105c20e0a921c79f224a48e459786cd17ba12b420a8b03068e0b144f28585021e490c3eb82ed073249363408a6ca4871cb442791a723191e7e3cf8bf5248619cc892516d8e5e094c85651518ba62f7289bc6cd226d1e7e5ad879f0bb22f7241ec23f04451e7e91c8b2f059212b48478bed0f3e20f491c8b2f0dca177c2f08bcf22da2eb2892cbf3224a1d145fa51258bb22f749338b5b035a2f3c29384ab17e648e459786e50d9a449441e84ff0e861bec5f6840f249944962c190670ec244940b291510709499e2ec8bdd24722cbc16481ad179e12ac5f987290d9a1d0c37d8bed2332214c7ed924d8bc22eb291ec25d10e948e69268bcf247a48e492d916324cb19fc5cc524da472498c1e99239249a498e5fa92618ce6490a926c7050e8531c61c9825318e148f691c9261247a49344f28bcf0956149c33f8b990b363d7a930d24d0e962f742e88bf48f870a848e787c32231496e33c8beaa4af1d2c5fa5255a246147a524c38f07262922929d0d30f8a416c63786350c9937e60f583991bf1428637190a0a49b48e4925c67317dd48f691e8beaa1431b3425585270eea4282922c8530ac9418e26b90630ac91536163838d0aa607ac2a652438e962fba920c3ef25ba416a91ec679247148ee058829ca4732fcc91c874507a62fd284dc457213548e63a293af17e9)) (q (ReplayFast.packedGroup 6 0x46361cb89ec9fb73f6c2c19044a01b162c1cb900c9f433e84795517f8e561a4c22788750fee22cc8e583708f23049410287910a09400e39582c92006413a89dc747181144de3758454a15705942b6509d8c6e3f12800c59f21553f662cc905b219a1cd27b0c75517e1084e319862d22be084c3314227844e21fa667c6890d162b5a661cbc913be162c5de4cb9a48216742c189e2993b18ec31b8cb89863152c391495380ee01d432e872684bb09742394897891e113c8b5488790be2154410845307de475c253486790be4b5c8b248638886109241dc6f70e4920e607382c0900b47b400347dd8b12026428747db8b164b8a3ded17f021e12b498b4799858a1b6c44447158046009c0ba464d8f321ef493b464780fe02ca137c26f2605173e29f84f08b77055c81444bf815a02bc3b5880723f60084037811d0fa1101607282c0870f416c1f78f60834b02648004147828e304c0d28bcb070e4a7c58782c513e21b3433986810cf2327453c81e717fd0e1e2dd877116ce0b4c1c381a51796173c0a38c130ee22d9c2dd84050b462fd429789f10cfe2e942cd82d30dca490c0f092890d9a0fbc8b2886721a620ec44b84d509b612ac0848bdb060e12fc1a1913b180d10165e589f10cfe2e942cd86791fb21a045ff876b0e2629e41f7802b013210146b545cf8b76051c60987390b7606945e589f1028e304c3b88b670b9e04240878b0f05a60c2c0f0867917fe191c8b287008c8f1c5443045cf834a051c609877116ce191c3268bcb17d212b44f885850e2a1b3441984d90cfe173a326c9f1028e304c58783992295191e0d28bcb17d212b439685bb0d9a051c609877116ce1c1c18786471066193438a8361161e333c8c64715909e2fa45e5867f174a221c0b291f08c9b06942dd814718261dc45b38343253e0b4c18281e10c9a1c0633f8ba48c9b20e48698bcb22ca4a22323c1a5179612b44f885850d9a051c60984d709b214bc5fa85ad0b9f4a4c5d245bb834a2f2c36689f1028e304c3b88b670dca1c1c187838b07460d8494f8b0f058a043c61887d70fba20ec2dd8be90e5a161425687751992181c6618bdb180e1c0482045bb871606945e5877116ce051c60983a3161e1b344f8929f058a30c43ee883b0fb6208408783a514f2191c5d2859b19922f6c2e78bb91fee16ec5fa4647828e4a420d2c1471826069494446278ed60e1a1a4c02100de04720d2c9f1028e304c0d2929f161e0b14339834887d71cb489684b3229d0d263658609193a452c0f3c399100906960a38c130ee22d9c1d193772571051e4f892a90d921ca43b88b67256e0b4c9658675174a167c0a38c070cee29e41cf8735114a434c41087c5034a19c45ff860520b62f2c97b8bdb2566079c5dc92ef206a2fa490d8ac483cf0e7c2de92ef17d1069695d86350132069430584730cda193463741a5813219341364147a59e19d45d2859f259617943b88b67256e0b4c34c86c912ae254c1cf80990e6a229445188a721a6208443788630f4a44dc5dc8627158a19c45ff86390c8e079c30683eb0b7a2fa42298471028e427406c92e70341051e37283490e2a052c0a381a4a26f1b2433a8ba50b3e0e7c39a88a70f4a2294437882121a6026430392cb256e1ca43b88b67089e40d42398ac507ce4aec1698639226e102c5e58bdb0a7612dc27a810903464b9e0b2877ca5c712cc84246278c4e4aea96ec9c3037e271296dc07703a94b6636492eea5ab19dc1d952b7961e4a7c36492cb256e4b3e33b8a78a5971d4c5fa52b7873a0b1495b919b11461f6417581eb257719c45ff52b78b1648e2957c67517491dc60f1877118261d4460692bb17ea27c41cb86c9259629e41298675174a167c39a889d255e4ada965c1e30ee2304c3a8867718194aee0f1922f0ee3078c3b892b997ea19cc94e52b79ff620d2958c16b0afe4c3a3b8c1e313e20e0c5e5872f0b5619cc6068c2d0cfe19e45d2868117fe29e43028253256202643fb87712567114c2278be90b7a2ee28f4c58923d14ac61298393106a4abe0b59238a55713e425d840081db03b49a352a388a621d24ebc18b13ad134606684d0a3671ba493051658dae46ca82dc6d720b511de22584768207013c081508b88a64b52432c0710cc520b6229857b08e120168e781eb10c90e0e95192ab0ce220b484581e30706459437282c90e5e2e945ed880517fd20b62e9882ca557422c0f192a98ea23032402c4ab1009422e84592a38bb220b2949c3ef251319e45ff508b83c6422c3398c12a3270e4c609914b8d0229e2845c82d0706078c37282c90e5e304c5d289f1253a166c704867917fe201425585bb17b530b61c58738905b464c41687531c120e0c2648731185a1b340f182c90e5e2fa44f183970b8a1cd45e688a30956422c8a583b5211e2f828c9c82d05921b940f186cd07064a244f88ba5072e464a416d293105a2f9a949c673105a4a8c9498e08a0ab095c82a90caa5471d5c5f152938b9a4a8a416c6cd0dca0b2439784ad105a4aa42c2816b252646da954d2a913de1b9425685810e5e0b24402867913cd20b625692a30d9a1b94164872f2556160440292af105a3bec1c983b510a6423c8a58c050d0229c2957c9e70cf227ba955c38325520e4c53183830d022e8a954c38313b5464e256872f02d63bec8c98e6ea5470e0c0f186e50592) (q (ReplayFast.packedGroup 6 0x29e2424c75726411e263c48bf08f87093c3e147cf94722c7c0878c88842b08542fc85f71f95085678c85f31e2904be6098c0d0ea23042062c745227500561e285df005e445c3e7823d0ba600541b4878f025e48c41c585c7018a08523c4ce09190908561b4815902c208544248be913e22c3c5e58bf5253a15fc08792410cea16c471d421582ca107458589ed17ca2f1c5f886db021e12b42bf91b710a6216441b87a7042a135a20ec74d198508666fd889f17e100560178015078a177c65c91170e0a0b6488085d30f1210544e191b9240232843c7912302ca086480b8c0f14ea300c5f28c11178e2b043a3824f0c0e1a346048a2f0839405e65090170e8a1d445f48c0714f22f2c5628c0d0c0e093c3488a2f255d405e6508bc917ce29dc6028c131586093c303868d0e96302c5178fe98cea2e8a6fdcdfb181e1d246084dfba46648ba661ce09177d32e60b8878e825f005438282d9078a44043e79117026a05843c7817102de04ba63ec45308ae2e42424c5df1821107633a8ba080b34a4402280590b2231f21e1cedd1dda098469741339c122fc2097c7050432107492a402f8b8e0b641e285d3018a04cc8ee88b90f1e059409a92ad0e0a04bc89c802f0e0e13ec2d98a0907862fcc4f28bdd16061b54256810f236e214c81781ab037a20dc71d8df31b0a1364065884887870f14017813323ba0f0c3a489ee87870f142e9802f026647741e184c18e922f9a1e1c3c50ba604d495680c5005e04cc8ee878f02ca282445c9053071612b42b388590f4e11443a483c3161a2edc36d84c094132f243a48bbe917332e466147bd8986277c3acd31f177d130e93889e50b0a2f72260c10f0f7a08562fb819e82671d641e282d90ba61c148809117002a031401785c724021e3c2608171098600b410a81328ffb2adc1508a6a826719e4339867f0a0e04d495687050e3e18d42ee87fd0e9e2f145d98bf902662e7a3fec72b241227945ee8b0314da2eb455c8b9917d6115c3184759a0a60f1409a92ad07650f065f7874717e500be2ef80c517960f1401785df0782477460943c1805e177c1e28135255a0b6409780150e0a440488b830f06d64c0c5048fe9182644e44f89201021e1e3c26084c302e200b410a8ac50782303415c82a11bee07ac94443c198261c1c34c86790eb22ffc45c81eb0ffa0f046fd4fe98bbe29e27ecc3b320a528261e28135255a177c587402f8bbe03140178bca87870f143e78135255a445c11e841f25aa48c2017c3c50bbe04d49568b0f005e174c5f483c3118317745dc43c38daa3f6a017c38b25bd00561e28135005e177c1e180150e62230495683b30cee2554496c7471285230600a85df12aa0bc63a28946802b00bc1e19117078a1f3c11e801500d20da41d1894c802b231c1e287cf002a059401783c30716230409a92ad007600fc9b18343129a24248ee8679127e237c0f586d9125a16148db810f05e2214a460c5d3126d22ee1cd839f118114562c887bc818b12dc900402f878a445c3e7823d0bbe01a416c802f06d207e41d1894712aa1d144a6402f878a031496f838b23ba00ec01f9363026a4ab400a81650ba624b44638909129a32e401780938cfa24fa017c8bb005e024c3418926818b00ec01f9363078a04d495691170f9e174c3828937125a231c2c28515018a480228ac03b007e4d8c49688c7078a04d49568909021e237c1cc82d90ba624dc2c283b30a2a48da062c03b007e4d8c49688c71212043c46f839911ea019c5048019047a087c06289430542384439b8e068a2b00ec01f93630ba6171c2d940c58c961454316401580ce0f143e782d9026a1df400a85c724e5005603380150bba03140e348718a7e1c7a421c2ff06bd1efe16d8fe889b7195432b807a89631bec3df44af8c9643020f2c4b310d621c4833884325c617a427f4097807a4e9a049c10f209a229c3d281a30126025c0cf88a3106e229486986d307de3f648b2916f09b608cc21f81e5095e12c40a59016a6471be4885492f925a24bc03d41cb8cee02ba027c04f03954c863a78c10a63717cc7dc40eb858e03aa8c1c393230548ee102923aa6334ccc939428b8d220a2a19cc39f0e6906e619c81b906794c5e22b92e321ca1222947c18b1aa927ee259928f13f60de4457926c938312cc4e053138c6a102a82ec6ed20b92636227898d11654c2e373873ea613154c7f291b2a2fb12b48be518582d6461283cc60510e93f4e35c86ad0d661aec7e945878b0e41e297bd0d3239d4bb6847821ea5cf0e5412987f9114e162c0b587350d620dda965c6d10b0e1cd295cc6050e5e094c3b950df8c0a113c3b9428b876e432c10590df05154ade12281fe85bf0b7c1c442f18fb20bc2959c84f115615a42b386650d6a1cfa82ec68f20b941362cf91568ff71af435a83bb0ff64132954d2ed08154a7e01e803b0611051e0a38b3a8f2f01ac01e803b00d21e5a320c63f0c7230021f6c3ed0c821832949c3970b2e4222948c59700b1163630290348267416c2c68132a2a70e5c4f84e218dc6454a6abce211aad49de1dd83bd16412dee04c8386967f2dec0f18b3ea4a709ac0698266a48314bc70451eda1a6416a8e5c44f131904ce96981328ec70fdc8e58763114a208412e51cb87ee472c45251d79ece36fc1418f4e84bb19b412e51cb873e494a84dc2572135) (ReplayFast.packedGroup 6 0x108433982128e2300ec01c8d491c2606647c042f185e225343888d1e8fe30eec3e4c25724051d8e2c290948e230f2c47a82f1129a1d2c3b187110d02251c46f867f23ba43744938923123249dc46382c924c51d8e34c83cb00ce01ac15f47118e9e1d2c33786810cf21d3c3a582f1007600fc477876311b623ac94f867f0db2239445e88e3021e166c1f787111c16168c35086a5211623a2337c679007200f401f82a10cde264448981eb1a663c8c33f896308ce3c92337c6790cde265448b81eb0f9219fc4b547c9807a00e4699809911ad19be33c8039007e4a7c33f866f0f9207ac48688c32402242a3e4c03b00722454469897312ca043c04c8cf28cdf00ec01c803d007e34cc7918df70f92026433788d28f931fc44ae466f87de02644664599893a3c92230c4691ee50bc6496859900d2019c035806d125e3cd423082f10ce2435401f803b26c6434494986c503f224fc49b893107164b52230c7490e8a3cd41e5803b007e34e423086710cee19bc47988d9120a24041cd9363252623f2337c7490e8a01a4033803b007e01ac036866f11b6245c48993632526243c45d92ef122119be46f86950e921d14395806900ce00ec01f806b00da093c1cd845f132a26449b1929312fe4bbc4c2445f8736181422f44619e6a166439583cb11f6243434a867112e619dc30288e5049e0e6c22fc1eb08c63f7c22f919b114a1f14230887488bf117c2358dfb0cdd118e1cd886110d2203c43b87c9114609ac231919a88c311841354d398da21b5469c48fd91fa4bbc47f4f35925a3c7e33a89269a7319c448a4a1d8da63f6a2ccc92d143a246417890dd121219c449f86750cee249c2cc88de943b24b403583cb00320c3c10e8039007a00fc3a28929128e19d433890ef124e24fc4a0867707de082c7a088df1e3e34e41308f3a92530f2c47a48f1858a42c2476c5830da6411442f47f19196043c485459987de166480c476391e219e447643cb8ec60f2c34088de87971d8c79a87f1079624a448c47f18ec619e449f87f10716231c8038393121243cc49149298fe21d8c33c893f2522437488c43cba276248c12987f10ec619e449f83ef0dae181494883cb0e5601a4033803b007200fc375829320061fdc25584ad21a62874498893720b63f7c49486f70c6a24242de8f690e42075446382f31aad44ee3f887630cf224fc8ee91199212401c46347638fe24a441e5894d125a1b4c33b867111be24fc33a89270b320fbc80c890921ba2464866892321e60e2c3b188c6a19b0ee41ca913aa033466c8668fde8fe30f2c94891190fe24a7c49d874f1a3f19cc4a147f1a522446401f803b26c6347c1e58069007a01ac93887f10a96434494985a90d8a04ac80c838b129a24b44988927126e19c497786d1127d4b5636892ee9a3f446494883cb1a3e25343a3874925aa4c442a589910ce2264a988d2d50796347c4a692910df21c7c49f865112594b5668f894d252200fc01d936321ba1b4496a87f1252616a449b88c71262249c484839d25dd4b561e58d1f24e343544a64d1fa5220f2c94f8d1f0e9e24ea68fd291253e49c433f803f00764d8c86e806900ce38c448489430cee237c0ea81eb127600e401e8931124e24dc46384b301321f742fc8d1ea53f16ac3f840ed808603b27e8c6f50c961c7a79ac67f124d38c633c893e8e2300ec01e803f0e220fbc79a8e3103d6043c45e4711807600e447688d30132043c67e470f8e221c3c7e852918796251c3a2929112994a4e01d803f0972168427b52918ce6251c4a1874b0795260e4c5863f130549c625c803b007e4a42858c60521610f2e1e589550b9a49c2948c5a709ed49c69178069007600fc03685df0abe13d43608150a4ab00ec01f929f24931b1427b52378d8213da919c6c509e90f2e1e5922f12a948c69888566a45f1bcc0a851139be6444c74b520187de02646a051dd874643ca1e5c3cb12a9427667b8de902f2376a1e5c3cb213a4466034806700d601b4497509d928e248c1e883831231403e168929e87972554836895521d60f2c034806700d601b4847900e9833181443b87c122312066248909c8823013402586c50d820d0202ec3db00ba146c40c84c9249210423dcc23f088a18a432e444188823062245c16f05c21df223cc4790f72122a8dbc07100ea4c74054432d8532087205ac13d0659016627086c6808b016402280b4a2df1bac16489fa841b0834093516582ee41f6077934698af092c83e45338876128484f8532941b03d45064c3d80c2075260bc07f066913660db874281db04ec076442f895613621f6c3ed183e162c60b43ed8b12167c62b41ef850a0cd208bc42f03de045a1e0c5ef032627e20f7c57f0b12310208bc42f144a15ec4fe411188a20f02079ca1f0b2627da078c5950b2e30f2007c15701c60752002c7ad0fd61eac3d9878b028a00cc11882e9022e04441a9834b000a003c07980f10dca1b343b781ef0eea21841f646478192191a8a9c93f239e237a89dc2c904a6422288bc23f044132be3689292913f227c6064ca9995218dc657484382b2210a650cc0d19422fd20a3c147182144065b39153182543060739272a02f2d9c1db8b3a9bf71f241354cc38186123204bc245012e112c8d24c658d0a1a2463242eb858e0e441754ca18eaa304a517c07300e2197244fcac50542)))) (q (q (ReplayFast.packedGroup 6 0x1212177c35126c204b2175c28505063d52145cdb31b5a0a046e142678dee21c2114c24f0542099a049c38d04a60b1c0f586d9114a228c44e90d30f8a1f647fd8fdf04ce494c13582eb05de0ddc21c823502fe051483e406d804a00a40ba406b84521ed42684069a42e1be4421406789d6493a01fc141025100f624e849116e900ee00b807b04120924390401b908a4c0c40540199f72359c2338fb4802f0bc44aa85cd002e251c1a384c6802f006c00b82f10796437401f809312aa23d448c82c9076e00ec1a186011282178400c403b807e0f2c47a801721ba24641db82c904ae0bc44aa8093098e006c368806900ce00ec01e806b00da0c341c590890aee495449787550b0643da049c03f098e006c36882f112aa250c78f86770bbe176446f8931126e0e54977403f8652248a00dc3291246024c46f801b127e251c33884a48037131c1ca801721ba0ca401e803f127e186433886490516250a00cc3cb0032006c03687c304e10ca61788955070e0f1c1948742870f005c16986390f2d0ca600b82d30de61bfc3cb4039849e0e4c63787692195005e00b894d08c6249c34188df079623d4484839b0d06166431a867b0796019c0358039057e0e1c00b8019007a1534150893f065218dc0f586f312823c84317874307560f1c10e459988c6242401c8017129a249c34188df073619ec38844a59286005c3a8894c87231b541c884a488c716641c380170b9a118c4a6459980720e1c484801713361b542ef85d91302262c977839d11a9153601c894288c71d5449d41f98eaa46aa01cc90905e22554035806903f20da426380390ce224fa1a3c753127500e64a3803900d601b4304865f068e248c37d83cb0032006c036875321d624ec2e4866f22bd0d1e37d83cb11ea0e4490291c9211a1d4c454893b0cea16fc49392cb126d00e6338893f068e00e449192050cee153446f40398ce224fc01c8463128100e61e588f5003201ac30d821f0b3200e21a3c3cb11ea006403586fb0dfe087c4a0803992320d1c01c466f8b8a10822ccc6ff078e435a263c0171299118e37d801b00da200431641f9802e253478f82f103f224a44aa806b0796006410e90ef0e5219c4379910d0cee18d449f894111be454c30281eb0d22093c23141f9a3f20e1a01cc20b1e39005e01c89090d02237c494801703f21b0c1c38743076a19fc161803b007a3fb43398943124e248c93188c68073131c172803900ce19cc33f83cb00d61a0415d8679007a23d449f894311be249c0f582a10b31190632085f30bee37ba320ce350bf237c201cc0670ce60f2c035868105761c1c01c8901132619bc47544c785ca19e43408673065301ac0368663079623d449f890911be251c4a1863f098d005e19480170746248a194c38b070e0f2c00c801b00da0ca431a864111ea246486587f710de43d440789408c83005c33c806b00da43743d843298ce6250c00b864121ba0e1c1d3832907460e2c145c3cb11ea237c150828a8c8319cc3204869831605dc688432987960064035908f0c5e0874194900e802f0e1c8fc80168c8319044a148198d020ea200bc3870796006400d806d002e203e37d915f100317843e1c5df0841005e339801685170f2c47a89411246246412b828a8c8300e43e14017802e0e2c33c86810c811f0e4a38757127519064a3893f0c821c423d8c6730cc51c461e588f5127e242446f87c31285005e00b83870c731bcc171c3cd0e85005e1c386f323de0e1c379806b00d20d7c391910d0032005c171867900da178431c86730cb918e61c386f30796006400d806d22be40bc21043eb8dc60faa263c3cb00ce00f4035825b054207ac15d8f28870f0bc44aa40398ce600e2199c20b20b9084e2fe885f0e3e215431a91ec807338c401c867f253e19e4178801b00d601b4109897b12ba25dc2df86f30b920ccc4b6897508461974248863721b23f24207897084270bc44aa8e31007219fc94f8679079601ac03685bf0de61724199865d0e3e14841c3821311f2129c47f438792b6129c4b7421380d619e40368039253e16fc37983330cba19fc718803f0d2e084c4b0898b130e0fbc40c43338b920f2c00b8019003601b484785c5098e108480d915f066618ca109c4ad00721bcc718867f0cf201ac036865d0e3e436429084a712d2257c0298966807338c433c83cb00d2019c035806d0426241445f86730cc600e433f88f880730f2c33989030c7e0bc448385bf11fe00e42c4838711f616ac3408d79013223621c3c63f007600fc400838707de05fc71942138ce61a0410988d705e226742df898f0c0a302431c89790b0a01ac03686790cc60f2c033803d007e0aec47782a10f6225ac2d687111eee182c79347b1807200fc90046398d160bc44ce85bf131e1cb446b867f26ee25ac340838b08a61ec4477421385e2231c33f89550b7e01ac03686790ce6198c10983cb00d2019c49b892712860afc49785890c7e16ac7c086810542237a109c2f112aa19fc10983ef124d084e340806b0ce601b433c86630cfe16fc2648069007e17142ae82131306203c4be4213895a084c46a88cb119e16047af421380da1324034855d0426149c4c0895f11ce18fc5bd421380d601b433c8663007e3f1c109863f0c722662407c5271f8d1dee396877a842719e41e58019003601b42e486fb0b8a) (ReplayFast.packedGroup 6 0x4842485ca53076e290a483c3bb077228f2423c2c5108d240e47888528a2b1b6c28a48ffa51e387a47ec413062242e243ec2d503fd21e6378820b081e079482e483386aa1c821bac25707760dd2416c06f06bd188e3488622904737ac0c88cf88fc7087411e823f0e4111b6411846c8ebf043c04c875e8f271cb43c947d58ef61f1e35d8e6e8eb70914125830885970b2c3ad4799858e42c239ec7d509e51ade29f853b17e102d60be80b48ccf002c18282d5043902562bb8117186a117404a859f09b509362bf824c8c9b181c20788788b9f49dc55083b9154d05b607a816c8aa7094c4c487f706e9129e5cf82a1155d11e68b8802e88a34884017441f89a245dc253422b90aa2164106d08d0f2d002e1688304801308ac326878301660024005820c8413082472d441982b613b49dd4379863e14121b9c3bb23e50a3e22985890ac9085e375802f0eca1cac2bc84ad0aca1994334873f0f3222ba017c749042e114445a802f0e7e199c3a78749042e154c3e387f90e721a0433f927f14e62e7c147890313d50a3e1c5890903d63f8c4f5402f8e9e1d2410b85530ff21adc14784510e720dcc0178b6086e70e2c4838372851f1bac3a78749042e2cd43a78749042e1ba45ea8451116a1d343a78749042e30244808c01020e3f542a9867f088223f448b84b70b9d085e419882d21de192c1bc86731586447410b86ab051e20cc41690ef0c9612bc3398553116a2ce43759261176e19d423c841b08322e8c33884010af62ff47da8f330c163efa1bcc3790ce622d434a873f0dd61ba459c8b65002a2f621bcc41f0ce622d41bc873f0dd62ce21bcc3790e7a20b487782050c961bd420f86730fc62ce416490fb06410de620f8673116a24043fc8b4d0dd61cfc33383791465107e4168673116a240420f88ff1809107e45a841f24c21acc34984570e56095c3b9441f883e20b433988b51202318c325911d15aa1cfc37486710cea24446308c1f1002312a20fc673116a107c43e86950e7e1ba45ec487d905a19cc47f88338ce6242a20fc82d0ce622d4480841f180920b6339890c86f30b240b583788f4705ac419455390fa1cdc43e88b50ce61d3c2bb87f90d0219fc5cf8a7313d602642a9873f0d2a2afc4818b61122a4acc3d1881b105a17e40d08399102a2c2248ac16521c5240e0b591828aa7240c48b874f122a1fe437586e9166a2f54017911516c2154c32f49178e9e2f12419c8b50ff20dcc35e8832922b21f43a6874f0ce6302243ec87d121b179439d821890fb240c486887d0e9211443258bc91223099c5ec487d921a15dc45a86e909661cfc332887d10a620fc48849138dea45e2487c6f5121d244637a8451121f12bc32584090e3e148427f490d8e92242e45a8901180924268ed8b60920f0e2c0b58c7b137524163398b609207158c26485e50b6617947f749018d1a4c2a47fd11d158523f65fc8801173d20ce91883750d6e49b23ebc8330fae1b6c08782ed2586135a47dc14d26d508e611c9076845f44b40b5822e91f31cb495148f5862e02d2479c0ad015e00848e948ef8c361b6c2558fdc91d71bcc39141d183a2074c03d48e98d1a4b0218ec83f09560c7489e48bd8daa4bba399c4b3081e1b9c39491b3117a11544588733107e466418ec31d0a09231e1de88c691cf094c45048e5a5a63f7a471c6e908a9237e09f831510ea4d8481348db862e41ca112c223044a01e4015842291b31bb4207868f08ae12cc414848489b7045c0788c9a802f005c26d404f802e013a3dfc0170f7d0b6e00b82da8143005c0504209802e0822081c0170205235e00b912286af005c1ab48d5802e4322440c01711010af600b82bc91a7005c81548cf802e407a016c017005901ee00b807a919b1a541134461919a11847be84671eed11862358460919b351c6a184651a81232e3618722918f082c45e42a784c60a9a12fc26304be34d2461d2b70e4d22fe3688734917b417482f91b29177088c8c5823f0e4d221e1e892ec90eb04fc093482f80fe03243bc8783105e027c05b82a1094521c60b5900c90db1ca470d46158d161852422c72d22f902d607a80b488bf1ca422f4391858e0e421e0c4690781210e37489fa901f382459f42278dd2089a405c72d2135079e36c81e6900315e444347ff872e464a30dc5910c350bc624882f081e315fc07847fb8d2a1fea28cc74d25390bb636d82ec87c314641f047cf81c649ca3e1c687199d1ed60ac815b0e4d1ec636b8fe08f2f1cbc638475f8b1239e224cc68909311c4639490ac85db0b1c17646438e5a190a28dc0370a3509be181826e8cdf2c7c3e78a9b147237e465d442b88560e7c1ce8a468cd71bdc8dc465f86aa2c22017c6eb166a1ba45ea86df005e302230fc66d0cd61cb4256917d2489186e36d91fc8c0340c402c4599896e14fc27945839a5e3c542338f0e8a9b1bdc28f44d190be4b5c82d44c7a25a439487444798cee19c4188406782b613ac9a180670dee1562033c15b00cd075e0eb8478894b005c16d906e88c70b442314095822e289450b93b50129118e38291b880b3056c02c924e800b0514068818b000a40ea215c42b13790f2e01880c90ebd0efe09387ff077d0f1e38281350a3d0eae207921c871b1b8c344840f0c760e1e30f835190da12121a3c337237e0cea194c15b09c2493a178c44f0d12)) (q (ReplayFast.packedGroup 6 0x27ca515cd891bea34c40bf8e98944f289c51544278886109a6d0d25d08f9363e0bf8d2a9b1b056c89c4d89912238f467fc18f032633fa6c1c18b031e33b26bfc1991a4135f60cc8d309adb2ed42488ba098cb1a1c6324d699f763e5418a8e88954b15ec5f3409b9b8e38dc6b98ed31d0e021c04d4aa3954612745524d4985c200b2226c44d1cc1350e5998b2d1656236459344df89be40b42004cb3805a0af41f24c9da2122eda0e4c1c9207a4a12174ce0d1eb60ba479248d1993a23446594d39974612745f94b7196e23522630cef304623b6a0e7cc611b9604fc6f340758896198c0e780751a71350632d8d4299d733ac6a04b7181ae2dc26a4cb7101b6034c6954d438226421c2af4d3b892e12745c84d398886433a18fc31f1f1a39ec18b8f50863f0c7c73383131cb90c7e18a831f1e8534d618a831f1e8934ce18a831f1dbd349e2f080dc9a3f3bb43518f1a8cb319e432c43dd81ae0f721fec3fd1bdd342e1898e48918b03b41ee463f828618fa076c0db01d91ece03f903b0f661eac15088c499d735b43518d68999f37bc2758f1487fb37943518df487970f2c3bf83fc98c7010c6314c7b80823632638c1bb0a3d318e0208d8894a708dc52945c38d32170c31dc63b17e131860a281430276392a1fac43507e9236e46d8e0c92d301244b448db9eb6398c46d8f3c9897032406a8db0983f0904123830c983b352434f8d4296e32dc406880d91a852dc669080d51dd120ce5b88da101923482065c0cb106627ee06a80cf19bd20ce69580c91b49032e06880d9019633aa288c51109191afe37c88328c7f052409e8dcc87e32bbc03d43dd87e20f746d8463b8c761afa2e1c9fb0c7e170a5c5cee90d3e3bba5bdce130d3e38325bac241048e0c225b8c0d10196338a5b6c9510e8e25620fac33d062219240fa4b698896157a591cb23169b1d447b048f78d3223da373c6e70e7d0f7e22483df088219242114b1f8d322c7a577caef12792d2e2538a6291ef04bc062874b181d238647b82a111c12cfe34c811182223282591cbf30eae303a58fd1290eaa29fa563c4911759298670c8a611ba1255634c8ac712aa2b2a076c0cd1b49011e0768e531c86050c023449f893e298c2488a64893f1a6415084a709222ac224dc49b093e2e6254dc97b202a0c2a0e4c143039101360268a9a95df1d544a84ad384c229ba568c0cd01a6337a55dc32708420f8c27b4aad94de0a8455d4a9b814200b40ec830a94ff29b41508ab881ff03fc09b4a619bbe237c7154a53887e4d12526c281050a35f251fc75514d928f63528d7491bf03d446f4a238d4a38e21a7c5cf1589001e2af856109f613241a791f7000d280e01b91548fd334b40c28e948f67072485780b286c708c41b144e784760872093c231062a139c3f387e90f2a1ecc9a58126826704cc640488f93a2064444749fb9812127424b8c1c93a706040c28cf093a3439c84e400985060022040c08100fe363a402cfff21fd1206685848119b501766718d7f02fe364a019c033019e01040bf8ea91d3a3aac21a8467045a120402e44d39a7638140bf8ea28137201404d446b89a611ac0cc89f4939f1a0416049cd8de61362035ce031c1a37f467d8d831bbe098403549c99286251c4ed49bb8ba616c24dcc67313d526de97189b58bbe27824a0c6c30d8a4e5433c89409367276c2bd89e287f70fec01649b185a627524d7c9eb133b27943aa89ee933727ac4ccc9ed0eae27924cac9c9139e274c4e589cd13a2125c46c4993936a26dc4d789b11366131c4dc4991826e071a4c7c4b322864b8a4c5c6db23cd261e38192bc930b023414c498382be15624c0c331047e199a4bfc4910fb9254e37482c70c3e11d2430d1ff12a5004e009812688eb05ac1bb909110fd09761f788610f82206c82d847504ba1a8c134497d821e07ac6ff490b9e1238bc0bb8ece920f241c485497b83ba08824bcc16b246110b6786846b1a55011e7318e831d02374406b8047085a4592117c257045d25de2d393b492eb04ac27a46e78dd61b9c3748b4292e7071c06185e292e33b442fc8e9492df12743ee496d9d923b2c2338d1692d716ac2a592cc9217242c530496981c201ea4b3c253045d259637b913892c740b496449618096013419b495f8132094c2298efb02d61a7642a885910421f14846847118de1a743cb47a38b0a1e8a4aec04d047e01ea3d1c2c7095a05ac79c87d6885f12ac7ee842e8edb05ac1c7876d0f45254e820931502461bd44a9495b89661f7249bc0fb0d8e45d40ba48ff9fde1ce212fc25f126d1a1634586890d0a2b4a01cc2a10071208e4118d271df2065c6f5482391fe0634411495595d61244568494d8bc606d42464947893a123c5024943944627e42488a028c1f1b5c30749418d860b5495b8720906b181448a4769877a26b2305c76910690996132860b14dd24fe01e8b71170d00f601e8b6d092e2da249dc93b0d4a1a8476a493b9d5a1a7c75949379e5a09846ad493181860a6248ac3931229242e51f83bd1499241e483890a925f24bc5c58b4b076e2bba497c92f155a0ef4591492f87760ee4552492d82d64c3a494c40f14fd249e0b584789247248c2fb85f91f6d248e78385f31e0924669cb939902e9245e03c80750ab12406349873f236624043758b42922b094c3bd491191561cfa486c60b0872) (q (ReplayFast.packedGroup 6 0x13242f085d9139e09d45118a17128635cc71b8ed301de2d3451b8f1501a21d5c29a4a2381e2134a4fac03313ea286e2e6855685d30ba478a49f58b9a27d434c8033143219e403a857b1276075c0be899894332864223923709b128662ff926e93f32dec3508a2293eb17344e449d1969a28dc3ab8a24939300cc591409b9286285c04d44618d4a11822bdc57b143500ce01987b38de6378a174c6a51dd9053e072933900750386174814f1bdd012602480e084eb09d4403457b8d4a28aa174c2e905d5073e78a8def1a5611ac786406b983a2dec2358f72806700cc379869902a2173448b8fff057e01aa002c9d1128633546b98e371f26001479b406b8de6028c50c80330b9a176487c81c31ffe178437981510b6201ac38e81cf0c7e19e434092d1015e2dc42bc857b093e0bac6e38d730f663c522bcc5b10fa211844a189f713ea27e42bc8f7c8c7f16c434c88db135d01ae2d883d3122e178437981510a4233f403586810c7d01ae2d886991242286c03589c894571a7c7c04a1b9efa1a847e74a198b9a00cc402457b8d3229fc3fe857b16950386070803a94032dec3518a2291b703c403582ea89a7274488942eb9da638dc0bb8f1485d3063c0be8dde832b11844fc406b8d4a1f4202ec93b03ae286c0bb86a11c71014e17488da808f23147858def18c2011a019c5d90bc215442a7854b0de6014c50080af032a1c744ae90f9036e07140e183cd075e0ea4172806b0aee13a401984b10c9e01ea019c1cf02a200cc70c8a2a8067109c34c82b91392127c434805d09a634840198de480d71a640a882b9157619e4319865d048a0bac0358a2b14323862515c69902a20ae44c98c3511b52866448814e85d71a6415c89c9093e1f42145c2eb051637e47b741958a96178437985510a9e148439088d321fe18bc87c83cd07520bcc0ca4a018de6028c03880530d32178437981510a9e280487c81b7079a0ae41d780e9015a00940118549216a19e48d24a0180e2014c2a585e10bb21bcc0a885210e4243e40db83d3272633f40cac1950c7f1a640a882b90d0a18fc35087d0822f449c1d740538de6014c051c1c50e85014e50c80530aa2153c2ec811712ba1c7412d854b0bc2132487c81c3171609143298a010eb61a042da92492592009404a80ab0196028c5154a01879a28025c5c95d0d32013c33e91a49457250c04d4a1b9d5a38340bb8ee89433014c2a590fe942338dc6b9817f1da5045e2a586f30e4215442a790f9079a045c1ad8a018d020eb2342c9431965075e78b8b8a822f01ec3408aee80a7014c2ec86f302a2178487c83d3079a1a0438e80710a9e152c34c85b5075a2aec33e8a2f234a144c6e940a381e227440eb40538de61c844e680c700be01c412d854b0bc217640a884c90a4243e40e183d32726443467e918b0cfa1a0432286850b6a1b1c25482bd014628ac4a1809b022e28445008a1b00a62862515c0f11456274434f8cce812b03c404a4da19b42065626e86c681e7063c0ca817d1bb5025608b80f3012938c68c08d8c8b1f163c4ef4dfd8b1e15e45f34d799af238c40ca8dfc9c6334840ce8eec9af33d9c77281931a7933ce7188d7919e606447034e319dca34840cb8de49c1711a46834de7875e275a1c1caf515fa2bcc1c18b0a9ba70cc41844d7f9d0e3e4c7ab8dc7001304fc0044d798316063469e462785a6189a67fccff1bce357c0bc8ec69ac306240ce8d0e99ff05ec0ca8dd292f740544bd8308944f33fc71e818b1af123460ca81931ab518ee5a8839314c5170e51385c3144e37fc31d859711a127ce6bf8e0b0326063c679485b90b627ca434cd6110d205e46794e1b85423dfa4cfc2a1133d38666678e1319f605e46ef4e1382ee062c68c4ccf9d2634ac0bf8cce9b07360c6c24e0b9a8e062c7084e0590fa0c1a659c9e913c6277446c89e087f70fec6594e0393ca125c4ee487d90fa0c326ffcf151f5606446b94dfd8322351a50bc11701e6285a4fbc7fd08c227da6fdc9a1054226b26fcc2891e7d30d615089a089b715c42da40f181e2136c2cf858b18692d0e34c849f1a7224fc1cb8f668dcb060474b414f83063a4a07bc0f7029d1b8637186e50dc22d0a004c3170011347e0ad924699d70b541844037806e00c467540ff82aa03fa67ed161252e18bc210802b0439274e68f8f1493a322446f0817919f9075e6f98edd1a5e3bdc74b8ee302fe075a447c88f13a2274c8e08dd49ac321a46eb485b90b635840c58e289bef06340c88cfa9bdb01e493d4de7832605f468a4de380b20be46c64249849225a26e9c1911a39374669781851d2d3736686818b1ba5372e69581991e290bae175828a9b8733ec0c98e369b670e3c1ce8b649b6338340c08eac9aff3bb46bf8de49b5b34c413e44df87a60f3426f4d898d3236224cacd69132936264a1831f132934c60ad903924a20162513ca271a6235840ca8d789a6306440c98fb0944f34c4781819d1e35021604280aa9417388c0bb8ec2937f4ccc95f89be93af282c51389d719e206746f943ed87da282e5058191031a065467e4a0b9416063c0c98cf687db289c4eb8ded07da37ca4ebc19b13ae34ba513cd2513ae37a24f9cf031bea065c69849478d32289a31fc63f128e3b640bb8e3c928f063c0be8de28c7f0ff474c81831e35073e31f81ce92871a644a18947092e) (ReplayFast.packedGroup 6 0x132c0ad92470bc2176426584ed0d320fec019939d037614841ee86fb0dfe1d0408e844b0cc2412c23b8659047e137c230803c823b0f7437d87410dfe047401984cb273a1ce437d87410dfe13b41fd81ab0b9a09dc30c85c313a109de9ce87390d3206ec290901525fa0c044e78d890af6170c33e8d40823b132c276803301f2056c08e83030c32173401983fb099606ac0ad80f9023a4e1434c939d037614841e083a7139e09dc2bd446588d21194694465387260e5c53b463f88821232265c5cd099619fc1fd8b2289970fec2e68033022648fc265462f888e11f2265c5cd006606fc01983fb0d3206ac591908f099618bc50c81d713f2062c4cd462f8d0235021e0cd411432075c2bd8193078106564f9819481b727945cc859b177d035606a80db019e338a29acaa51745137e18f8d4286bf01c41af44b18de628c21fdc6f307bb28c4019c5cd0065066e0cd80f303063a3a175c86921e101762d983dc8077075c49d805d02ee2802019c03b0aae1bcc48b869902a23ffc15f805500660bac402847b0cfe194a1f8cbf3175a2f7450e8bbe87db1b4c43642eb806600ec2ec82eb0cfe16ca175c5570de60bac23e874308320f34341867f0d320ebc44789ae87bb01142bd42eb939a155a174c4ed08f90b5e44884d302fa064c677414f81ae2b4205ac1971a31029e71b86a51c21028e0cc819b1a2900ee019803b013b19fc591403b8de605442a8854f0066169433f8699139a028c053814f09da13ac270847d05d2264c3638d8d1a4e00ec39082c3206226048cf81c711320ed404e80b504930f74462414f814e028c4e686f302a215442a785e100661694290869921f20f4c1e6814f10961c742a785510cfe0924186824507e109262a8854f12ba1bcc2d2867f0a4218fc319865307da11ec447414f8d321bcc39088d30c5e2a2425840a7806619fc0a790f881471bcc17582d7139a092401980a30de605442f0867f038e0ed41e983cd014e03941fd84ed09d611f2053c71d018e01c437985a50cfe137c27580591a62363416186670a6a029c05ac99d0d0a1d4443e83931dca447c7308ea5016a3d9a43ecb650eaa2d6a3a8c69922521ff415084b5154d1a1651f8a768a6b36b44ce8b1f1af1137e38e80710a9e1bcc33f84df014e14d433d8e050c7e144c80d84dd0ca701d44ce463f9576108426e902c8a6b1a6433d8a2e89bf19fc1fdc88f13390b5e37982eb00661bcc3908535139a0924051805f00e205442f08699038e0f4c67e918b221a109c26f80e50572368404e864505ae0fea29ac5511325137e03881c70de60f4c0a88cfd0b4a1484258c53507db380c65942498de60924175c1c30e85092601980a30cfe071c0a7c3cd0d060eba051c6f3014503be7be83ed019a371a070cac7173100f66b68751174500ee072905900c600ea019c5cd007a00cc2ec85b10e7200f42ec85570de6054434c8fff122e038415f80550c7d038601e85ff1009026e695819d1df901d63e886a5008f0384175403d8d3200f401985d90b9a01d46a08047012b1a042da40758b9a00f408990ff0bb21a64019804709d616d433c80750a6a266a023c739164500f6077871d0aa2153c2a586f3099200cc34c85e10bb2054401e814f132a092415c926b01961ce412d8047211e070c1e9809b2272260404a81c912863c547ab8ed31f2623d474341c999fe3744780409b8196223c04d40478d3219f4852403d8de605442ec85e101de1c742a7854b0066148401e84eb09ba16d433c89cd0d021d0c8fc92a7079a011c327851310fa40b421040478d3228bc34280af111d00f62a585e10de605442ec80ef0e3a15442a780330e72011c17481c9211e12c43279139038a0f4c1e6807b1302031c04a83ed007a250a0e4c04705d200cc2ec85e101de152c379852109b2072434242e9a3f203da0e4c7390a961a642f086f302a21c742a780f105d233fc19581c707ba0f4c1e681c90cba08fc1f6803d92aa00f48eb83971a7107262a582e907ba1ce438e8653044619f45a183ec808f00cc39c854b0bc21bcc0a885d901de1c742a8854f09922aec4fa908f0962193c3198649036e070c0e283d300f60cc44c088db018e137c50b8943008e38dc0e48ed293eb176429084d911b61a121f6cd7f1ef903be2a8854f0a961bcc39080ef211e18bc11e83ed09ba497c94c90b48a6b075c49d853514350fb607786f30e4215444c992970a9e178455d40ef8de6152c34c80ef07da26562ec81510b6a1a0415c4993a27225a617b805887db00cc39c85510a9e03bc3798721048e25a434c854b0a4217842ec8151084e416493583ed09c226541e9914705ee1b1a1f6c3ed0d0903be2a580330a4203bc27586f30bc217640a885b5127627340eb868113ea286c4a189931c36268250dc17b02ee38a24fac5e10d0a14d634f805c81df152c01987390bb2273c2bd403381de00cc2e68534939305e40be8d72932b071c07b92bf264d03be2e689c901de00cc2ab86810cf225dc0ad855f22c217848fc89f5036a07148fa815b16d2155c275857b1276075c0be8a1901ee37b4290921707831a641e08947132927d6077803323f203dc08989f4943330743508a3c93eb378c87f8741038d273e0788a168a6b1a6413b8d4081df03bc39b80ef006617f459140ef8066286c2e680331bda044c34c89f51432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b483141f58bbe07d433983dc88bf0abc158807a87bb0fb40fa438787722cd20fac3dd070e174c0fa42178bbe085a228cb9913ca2eb455c8b0314da2fac1f8c44f0c61085e2e982170a160fc4339853f14110fc610b8673042e14fc1c585210cea24841f88b9917e62f7436984ad0e6a228c41b867109aa0fbc5f543f1842e117c28583f10cea005426090610e922ce45f38ba315860ef422844c18e922eda1f8c53f0716130423f83f08983142c22f8015042e130428484ae898337f4260939b212a214c3a48b39180a2c343758607058a2112285c53f1796230422f85210a160e8c5fa89f117d21454587450b8716304c50e8be889bf22fc40588a488cb0d6c03d445f842e10b633983ed8cee0eba1bdc1352559085e2e983dd070e14fc002852103ea0e8c00a8bc517c627ac5f78b09166a145410b8bb3077a418455f41f58a7e1bdc02a800503661a040fa8bc516c22f8c4f58bef09862cd41dc837a87bb001460641f58dee04d40fa4387800a0e1a1e0cb6107762afa1c3d1d5194107d61aa86bf03ea4ab21bfc285182d0dee2568926869f3f941b942e984a61a4c22f4093914a024c97b42ab858e0fb2002c5dd0bbe0012003c75713d9001600382ab0a1601541a7800525f619fc174436384ae1dea1a7c73705550ca68d6837b038d0ba613a83fd01c211da11fd35317e9004600887810c8d014e11f8053092e3082155c5df167d073e0e787550e9e31aa0e7cc5f0e8e3172002c1cf000908fe24e8052800b001439b823e84f73b2c6b1817f1c5508fe09d8004841f173c80b834e839f177c003414582fe24ea09dc5d30b6503b616d833a81d3166c84040d78e5a4532053c681128102760a28362812f04ec94d408581ae03b203cc0d913f501d6360832880bb1a3c1c3405398be12446214005800a014c17f93150a7e01e2029c053000a01d406f927280a70214002805322920bcc8174053800a1c7403a8053065619fc02e4053800a1c742bd89f903ae063c2ee85d300a501d603a8085800a14fc25b807905e6489c003407986c200540d94075800a01d403c917b24e501e600280750f9e1c7403c805d8ba6017203cc57b0556119433f809680eb01d404e800502c21584223917b00f2022c0424079800a05842b080790d0a12f42838324813b01d404e85d306fe40ba04ec0050e3a174c342805d0cfe09ec0579393205d01d6002816100ea083c2b083c1088e11f42bd80978bba025a03ac0050a12174c38e82ab091a014e38e857b00ba119433f8096800b142c6f185df000a49a4029807507f9001632c8004800f14fc42492570d6d00160748053000a02742a085d303aa01c406f8007139e029a003c53f0a7a150425b86990cf213dc8e884410c7e0f744fc8943000e142c286862d128e3a2204ec09d000903a62ef80e8832b27b43a589f081d3014c16b83fc813b14fc04e406b80d62b2c2c48ae280d716542bf8ac8800b177400280530ba608fc002806b00a61a0c05ec1c5022d001602986990cf2119423e80e900d6014c2a3800501be0752002c68108ca11f433c85d305ae001405e8579032a27dc55689db1002277a035c06b039e2c8a11fc921014f029c4ce41cf8dee01ac02981cf09b22cfa0e7c2d7133901ae02986990cf2119423e806b01d33c441ee857b012f10b44a182e880d7014c2e9806b08ca19e437b8721011e1a6487f805f145e141c28481b7205e0f9414c82db0a2501ae232847d0cf21a6416b80e912860014788857b085a01ac350823e800b119423e82d71286073c33c86990a8a151c37b84df0e42335c4ae809700091a8e34c889f0e9e29fa0caca7f03291a1628681c680a706f42e980530cb3142c6f1405380a6196433f86790a7a12dc27b840100da142c8d6465980a614fc59140538bbe174c02986588cc32fc440787888cb32124265cbf1083a1e22029c5dd037606ac37b85470a8a141c0df805306fe4a9c39040539a3e1a640748b3f0e4219e433f868112ba0a6419b8097235a132c02941f5879e0b440fa90b880a7250c18f8053133e26aa2e1c57f0b2a164461244438886108a2c1ccdf033235ea0b6c08702d90c4e18a83131cbd15761418d3689bf130c4ef446b93c615f44f740a7814e2844352889485570aac2bd44658cf219fc888442d93f211ac50c42ab93f2066450c42a9879e0a620cdc58308ca10b20c4c2ab055201ea079c4df033603cc6f9817b1bc103ce07981891ba9066e26f819b031a1b9226fc4df1bd203cc71344df83363c040bb8ec6813737fc468809a81c334ec07044d383b6275a16bc4d305ae137c68781991ba9137e0c3818319e111de23b8dcb1bdd132e40189f3125e241c15084cb01de0c7c2bf85951679132e497849d15462b3c1dc8aa887fb27c43a789e4878327cc1e086a307fa11de6e1818b031e35ca1fec9f307821a8c4e983fd033234aa0cec19d03123442101ce05040511866c28ced02fe367a051c18301450fee011889887bb15ec50c818712750f065138f1b1afa37d2174c23f0d423dca13bc0d3189508fe7bc86a51f8906ce40c83ac829f053c419411d8922277201ec03d1bbe384c749403d807a384c0bc8cfa807b363c6f740338066132c01e84b10b9a06cc045939d0226021201ec03d0066132c9ce815b07f60ba4317855c807b00cc1fd803d247e1734089403d8066) (ReplayFast.packedGroup 6 0x62433f8bdd16b62e642598681082a1624229884d14da1dac581885510a6216404c87dd21a6208441f87a7034611cc0d0869f00f213fc0a183db039a473c1fa880d0f5d0626374868702ca19fc49e8bdd173212cc7f9845324fa2ae442a8859211a0a643cb818914d9014e5f7817316b604440b985d70ae206ec0df806b1432285c33f8a2500a6026c23b8de30cf21a0437a87170a16109c6ba4a259436059462d8a238e7219e40d98bad17321a045f592ad089e29b430293510aa528660888a1b14322fd250dc393249928662eb8c5b02e606f40df81650cfe19e45d68beb17321a0414c8605089e29b42888552942f039433f923e94133f941ba4145979e2fd45ee8b990dd212cc0a2828e94032e644ad8a6c93f72f3c5fa8bdd16b608fc42b47e3979e2fd45ee885716b507762a890ef0dea497c0ee87e293f3022444741d79276075c0bc8a18828b450483a406ba5d601ac38e92fb0d56045487f8fff24d24bec035871d0e3606ac0a2494d8d8a0e220a2c6ab13ea2fbc4a68de30289253639c84eb028b05144f2406b836e01aa1e5c0410795241e16484b48013033400447b985b24bc2288cb5b17ea0eec55c44e981c22fba20dc6df1fe5104618386c30e410fb6207898e868f10447ae40c19d82387c0bf8d5480d701ac0d581b5036243fc97d807300e2031c089834707da1c5c06086730e86192c14c85e30a22241c33b9127020a13a2060c0c1022b00cc5f740c1a1fe044c1f68717068e3ffc038807324d24bec03581ab036a06c42f181110e7219e434084eb0cba2534498841b070a03043dc811513ca27e44978a0e87db43fc0899275035601ac97d926921fe0fb47ff49f9850229fc57544e9925e456c4fc43ed8d56044439c84eb07da27921a3d0ff1ffe044c063807125f601ac0d581b5036217644bb84e90e2e274c32583850532241c1a3892f13f219dc40c49f99e923d747c18e6d001236da4e9c977022113a64bb89f4884f32a465543e59ace061476742df9a9638540bf8eb480d701ac0d582df0e6e0f921f6c14517dd0f962da8683022d0b7e03589d325f606ac0da856f0bae43fc934805f02263ffc27485a713f21c8436381110c96109c1f283ed05be023c6a449f98e2e27d63558110828b27e40a28a1880d701ac97d81b5053101ae03589d3035627d42f189f780ea15d24fac1ab24d201ac20c847d13a627dc87f8113036a06ac2eb89d325f619e43398de313ca253434086c30df21bd438b8389204624bc4fa857b05162baa4fac33b14fe4d547b8433b9932162461f406b93a606ac03585e321fe4ed47ff406ba4d2274c97d81ab036a06c42eb90ff02263ffc4fa89f70cf219cc31f894d24920e244f292370e4228bc314833b125e144c0358281141d27de0888677022d27d6341867f022d274e87f89cd0225085e5918216822b258407640c9819204524e8c0e1135f2ecc2478b9e8a6314c42958bd693574aac279494997462f9c8968bd883fb090c0fe48499292125c424452f935614ba4a4cbc50a462f52297cc230a5e30ca1a3c347044524ce4a4852d126509162fb89ae8407091410144119f423cac5698d54854f08d4153435788220d5a424cba70a462ea2069c0d3019a032468840d39b26034c66e45118c9614422bcc219109215e24e5c5e9263525767dd8f311f36358c1328fb2889311244ae4509909214224d9c7190d8d26be2f98e92935714b42918c2a90eb0c5443a49a38bf23b424cac9951961041608289a3073e0e5c52d49a3952a0e4c5c4499f952e29441dc8a5a932b326c6488b891692264e0b5916e857734940c38e8e820b289408289a2828305044c94241848209cc18882e70575264e0a68e4a9303052409e8e6892ab37246e385f51b51251e36084f0928312e42d2922a92431ba437589ca921b12e4279486580e62192483c6f9068d1d463a88d2e91eb053452948db827e3952469c8d30a5e148c56f48d395b614b456c48d1873e2912462cbeb217e2efa460c6e90dd62d0244cc1931df111e62598478912b1d3c5ea489194ce29bc1f78a6290db26cc2ca857f172d1e6639787988dcb1b945dd852f17ad10ce9038433148d1a863a78b088c8f1a843234869871e2bea428cbd50e9e2f6a425c5910b2a2e4a422c6f9257920ce25587b08dcb14b42918bc6842b1b9410a481997e627941cf8a6c901f2fcc4f2839d1605201645f867117d511961ae8464900310ac4f78a7707322c321cac3950ca629541cf8b64872b27544d0839513dd1e2600b871e8f030f5c0e34233846624323b8c52d16c51d462fa8d728dcb17b42f885e91e25163e2c785970b222f222c7c58f13dd1ade42892608d4317a42f88efe8cb342a48b78b388c8f3ebc2fb8f008c5b1bac59545358a6a27922c9ca5901322daa2bcc6730a111586597877116b515766048b8f0ee22d3a2a0c6750b6914f65b0816b17c514d65ee858b17e514666c18da88a2b051c5ac8b2d03c62f92289ce2f1d9e05fc6b3450b9886026454b42838afe165461c42818506142c140828519c1142e2ae8ce88507142c0bf828305020a146c842839b320a0c74f450b949a38041418d808a13146460444d58a6a15f42c98b968983056c22384ed0ac10ca622586aa842f07e460541f5978a2fe41f78b9e8093085c2a386f70a8a01240fa92fb0a0e1434194902e87bb)) (q (ReplayFast.packedGroup 6 0x2f3c5ee8165076a15dc113442f82e647c212ecbef02221a04581825d0cfe2f3c5ee84b314da2e642a0828f0d3e215486991cf24b5097608881150d0229b458181730cfe25dc5cc8bbf200e496a0a2c3c50ae6476208acb5b17ea05143398114828b2f3c0a2825d083a2fc212ec1150cfe051408a80530dc22efc21791bd17de2cbc5cc8a6d234e166c1c9825301321fdc7fd87c51fc6097492d442f828a1b845df81150e5e292458182c7021e1b6c1d486e9065219e42bb8861198a231421746e18d0204520a2c14516b51566853905c828b045433981448aaf162442b450b89660cbc43f4447858e1b3c1974145828a1522197c72f250d079e0b589c082ab12cc93e4145822a051408a867317ea04540aa823f065e079c0298739065219e433f92c707c213cc07b85d712ee316c0b281bf14450cbe2bb85a70fc50ca60d9873883cf2f3c597899317b9055608a80530df219fc8de872302aa2fd45e78b0317322f74163858908ea094c926415592ee169c812890c822b2d6c10c8bf30222014c08a8bf5237a2cbc0aa86712145055636886770cea29b45cc859f219904565fa805302222c0c5e782c7022a08fc1948b030cee29b498485d71759045658186f922361c7c3918677214618d41a181e714d901ae102905c80a727940298673022a1562029c5590dc205541e691270ab205541e686e10f9200cc029811300d60e141c486c31bc62fbc34185b50a1505562ac815507a60ed43e4832e82ab1f2437085590066014c2ab811317e201ac3d787b1075e05542af84471136223c27581c908fa273a0aac15502b627e40e347b180a62fc42ac80330f9219dc3d7cb87193205ac3d746e18ab2014c5f8852102ca20141e685d9101a1784426908f0dc22f3c5ee87b117e5213633b8114901b47e42ac4805837e15648fc855900a61f2438a8ded037a20148478221053920161978b5b0fa32ae41db8b2e8f9317642ac47b189661b242c5856710a61d9441f88a709fe0ce44948a908f5f323c6568b8719321b241cb858b096618742b38c3f0eca4b9c3418a928c5f19cc10c43f1952a310462e8b1b15da0fc465345598ab219cc02982188ab3014c2a4cbf124ae2fba228c80f138a20621edc62f02b6157a029c0530066492c1ed444b975a2f745e78b5b1572115c25987c887b7014c2ec90f923f20ed41e6832f865227920eed0f907aa47e487784af0a9207740158917216907762a784bb03b90ca65ee8bf316b6241c597405380a62792174c9c91a55049678a8ed302f235ca029cbf5024a19cc174812500a601ac197844b1ffe245c1ed845105ae056c2ac811f09160adc1944451824a0cbc2258fff1135112e092867508a20cbc092805300d6112c33893b5139e07241c5855197ba2f3c5f98b9925aa2faa2a0cbdd14022f3a225c9410112201c056844b0bc5114619782e9024a014c22885a50a81114633884eb09ba15dc2a8806b0b6a175c228888f23b223041d982d324364824447838b022e0ed439f88af0ec22fcc45f8bea88a31cac0358089100e02b43558023004232e438e92b7026e071c1e4920908a20b4c184450b83960b5a174c1250ce6049433a806b00a6049417485e30a820cbc4e783af0392201c04480ad0897123435580250c96218a174c1250ce6014c03582e9065e0ebc4fb80f285d30ba409283db8cea16e2174c053276a014c09289770b4a175c03584eb0ce20cbc1d7888f015e201c35580710e3a38145d68bf316b62e645368b0305d22faa197c677024b014c03581251ffe245c19785e3089604441ed8681058241843cb87d105d611ec2d8444b865e049448b8fff00a601ac088868105823fbc33f8739015e06cc16b8bef00ea0be495381d6865f0cbc33f8110869f0eec1a7888c865f049448b8fff00a601ac19781110d0202bc16083db05d6496401e43dba3e247fa197c1250bae245c7ff872b00a601ac290811107b602bc160832f02b647fc2ac844b0cf21afc0eb8c8f19022e1c61f8ca5168e1ba4255859b05921ec2197c4e900790496029832f022204941c5867f028a438c28541458d022d6c1c98a6c824b044433f812502220cbc2a88053028a0f24285c68123e21eba0a2c06b028a142c20a87af97de2f745e78b99157229b458184b30f3e4654147450b8efa47ac4b986c3254105161d28384824b044433f832f00a601ac2908bdd028a2e642858589024a25cc1e789fa8a172f745e78b5b20a22ae2197c05313a5062634391e280a727945fa818900a619dc33981651032109a029c1890bc6014c68f89171ffe01ac197850b07b602fc160906113e61e5e53f8bee8a170cbc0298d1f1ffe06ec0df806b07b602fc4eb880307524ab411f43db8d020442197c18900a63fbc197418980a6347c7ff806b0ae2175c0b981890ce619dc44d8de68313347c7ff81110cfe48fc274847680a72fd4029867300a606242858819037606f40df9097101e4ab496e892f07b62652285c18900a60594213cbdd179e2fcc29a887f0eca229c402418982e606241facbf307b70e5c5ad418982e62d6c0b9857100a606245f983af0cea29b43b58b990b3e3faa0c4c1730bae014c0de81bf02ca425c5d68bcf1572144403cca092365014e5f78bf50222014c50d81bf16b61a0420a907a80a72f3c08880530a9e154426481bd037e059403585210dd2) (ReplayFast.packedGroup 6 0x9662e0825916b22d5c2c5835916a519663388b5c84b3196412c8bdb17721f6c3b292e7259d112e22588be8cb348e412cc2590b1619645d4892d0eca4b9c33b8a688cb305ac2c5839710fe1d9445392e7117e19dc3388a6e8ae719dc53242598b822eac12c8bcd06ea46cc45787f3165a469c26fc67714d50dd61dc8b2c84b3170412c84b506e70f3c1aa92ad0d7e1be461893410ca219dc47e4259975612d488e8be10c0e09641b7c675172d09663498b01209a19dc452916d14d5074e0e98b6503a604542e08c1304b22f643748bb703ce1d9445a8373158509666458ae70dd20dcc45790670a81074e08a81070b82074c12c84df06dd0a2682e8289235d09661ba857304b22f6a2b5c6b90d661aec197856a84b3162c1cb8259177115ce91c8375872e15cc2c5816b0e8a402c1ba8ac08ae7170425ac74517c9074e08a81d3020d0dbe5c28b8116f2162c3ed8765114e440445f86711719074e0e98b5703a617045a98b590b160d663ed8765114e19c45ae88bf06af19dc1ca41d38b82074c5ed8bb9072e2fa42c5825983ce1d9445392e7117e0dba0e9c5c103a609645e6862d072e3fcc55a425986ae096455b4357872e162c2e7885684b31ba41cb8ff306e622bc3f990cb1659074e1cb85c103a609645d482dd979a2ad45dd8457095a1fc212cc5730cea22e434986e9072e16dc31e844f04b21afc32582dd04ae0eec7e9917e84b322e41cb83ad096a334c977906b156d074e37c854b237a3f4488d81d306ae2ea45e68ab5172a2f4c0b5845704b10d5e2b986e9072e196431e41d38df230c41ac91b50caa152c8de85a92266074c0db913906ae13ca32cc3970cb20eec55b8a9f25dd1966227859f072e3f4c8bf887104ae2ada31ecb971fe62aba2b9c3970aab1ba45d58ff31561154659c88c7180914168778211082e3f442aa88d508be449226fc74516c50dbe5ff867d14f10b7634983970b3e2acc55e86d30c0e1cd445288a3113a1c4489e88ab06de46ca12cc3970c0e096416e4079877601e224cc74517690f4616383d0892b103c44242598d6240020c4cac50e8a2b02083c1150b9a041a0a9cbcd17a62ea455a8b2b02d6115c16482dc820f041c5ed810717b2041c15540d7881e1a3c37686070966115c0f3885510a620ac437883f0912121424c840b09fe141424a863d03da202c06b878304b202ca083c189182604540838189181a319439485c11772301c30386ed081e2fa42c587db07e2054c42a41898312302c08a810703122d9463285c10a82301464e8bb717ce215422b882b10de4aa21bcc6f9237a18045bb4189831203121a7c37920b9062626f8107022a0e5c2e081890e8e2f8c2c5838710ad06263a38bb30d2615441a783cf17c612cc3ed8853178a300489e840f058e0624584434f872e2f8c60084b3069d154637c854b17c61f6c42a8c0110de4c4c38f441397c2104c580434f881e1ba41e08abf23660d3c32f88848827103c0c44107820e2f6c5ec82ab8e8e2f52083c115020e304c09791010dea2ee42e08be90b161f6c50e87651796229c2a588bf0e3e19245ff4107822a0aac083821b91ee302a083cb650ae6170490f86e9176e4a3445c8be70a82196422a8853076a0eec561810704362ff420985508ae72d942e0854b0dea30c438f86490ae518767fc81e68ae71ba49468be70a822ff432c84b310a60d542a8c799161915065db81e717cd0aae15584df8e8e2d82155c0c5072e04541558747178a2ecc50e85c117c511460838bc08557045415583970a9617043a391bd17c614f459a84b30b160b241dc923085570e5c37484510b821d1c5f18b0905562f1225ac6d30daa2bf2228c5c108a20b241dc84b50e8e2f8a228c5c10e8e2cd4584853d17c6114416383c1108511462a586f50c4a3f54618802907c60c9c979444b913a213c45187290966162c6d54447896605ac22381e6884f0e3c1a743d1821e42821c6c60509bd062637684130f224ab208ac9e500a7062433980530bc20f445f88053031204542ec83cd211e19fc5ee8bef175a2f3c5f68c7d01c20e321e8c0530c7204560c48673022a17840294115979e2d6c029844b07a204545ee842717e22fbc0b584b317da2eb422b8540884f1bcc0a8842687a32f3c029844b07a211422a0c56d218a4a02228c5d917ba2d6c5d68bed157212cc0b5845704ae15b406b885488972f3c02985e100a6176422583d307aa109a225d08f00a5109e5ad8bdd175a2cbc55c816b0966115c905834487eb181430a418980a617845e7805303121bcc5f885d90dba0fd429a8bdd17da2eb4228840f084d062602982e300a61784225818900a50fd602986fb05c60fd2228cbcf25c62eb21fac0530bc2112c02986fb03130fd408a815103122d6a225d1f900a510be25986e3081e4214213c98f10aa21bc386840a83131f4422541158bb2014e4f28bf5031219cc0298189022a206433a86710aa104560298189022a109c22889c50cea2fcc5e78bdd160622f45cc4427a5ba0594407842687e3115c82b92e284bb1b5430e4053831219cc0c48675022a062402985d704ba0b4c90d8219237a3f4455c8bcf175a2cbc4638bec84bb04540b985d703121cac33b83b321c6156c90488c10ce20fc455c8b0317322cbc82683bd122222720c4c11504ba04441d18815031210bc8f884150e72))) (q (q (ReplayFast.packedGroup 6 0x5ac2c28c83044e215442983b5077220fc0f38293149e0e4c12987c722d90a4e8de92ad0a4214020f3cb9f06e62c920b3c167177646cc30e8bbc82cf0ee45e283731651035e2e080790026035c340855d0cfe1d2c0b392791742140c5f240d78cfe1a0406b927903cd035e0f382ed01ae0e4c1498bcd12be2e52149c25307260e0c1e7895f20ca2cb440d8ffb05250f3e5cb8b25059211d21c1c4ab07261a1c17283cf237a1afc0f185210c6a104c474895f1739035e3438a6b14d223740b5822701ae0ee453881e3149d0bb65d58a650a062e420f3c687174e2eec5de8c7d14ce05ac20641678e9629d2086c0990b3635aa03cc1e70b82043403c920d02ce315463a8c97191a2c648c786430b0a320c0878853106e1f6426b870b05d901e60f385c1021a0e0c03c8bbb179a05ac2568c8315fe111c36f8bd6888f0e3c16386db065d0e0e00981e70b8204342238afd160205ac2c2887f0892214c41f838316163884204840f1faa2c1a223c1e70b8204341c782c7088e1b6c11586e902d616142854447871e1ba45d38bbd088e2f1a1e8c2532269043633f83290aee04341e88c5518ea32342aa8b1887a304341e8867316390f46086920f0ffe0f4422884950ce6327a1e8c673190d043608683d115fe2ea45e68555871e12b424a43d1a39a0434255838f08921254115c67317c5079e0f385c10aaa059c62a8c75191a1a240b58c8308ae08ac3408a8a82cf48342e78167161e1cbc1c78be902d6115c2c2856b07a230422e7cb17191231fc626859d871e173a2aac67f0ffe155462a8c75191a2c648c784948aab2f2c58787ff241e11445f484958db60b1c0b584951905114662c8b15184205ac3d182c70db611440aa41e7802617042aa81e70d0e1574388816b1906115c115874b0d0229d22aec74b178d155600985c103ce155a03ccc471626314c03c8c4e8a070e4c4af41e78cfe0ca42bb81e717762bfc5e68b950db60e3c163816b095a3bec24ac7a308a31b7419741e788921a6434083a9086619e443081e715fa291c580895f15f1079e3438451021e331436d84ab058e1ba4397888911161dd445788530fae1cfc0f386f906e9114616386e9177a24ac0b588570a16035c1dc86d917861144594444990d22e9c57d8bab12a62ea2106cba715f629945c89007175d05a608a80b1002619cc0b4820d18ce325408386810892157454c81e3197a181c34785c1193e115c0f389150eca311495c867b196d083633986810cfe17045d9869314e649fc5f18835173d05a608a80b102d217045dc86890419112633985ab0cfe19e41e08738881b08ac0f341698162045433985ab002617040b486810cfe19e49bb874b07822f945da8ba114ea12443ee84b317ad0f062a592c707c213cc17c811b05fe07c439386f5145e1124514860285bb1d2c5eb41e39faa18941f1898682d30454058810783664dda009c1070c7a17040098ac5156619fc55b8ab10d2619cc56683c10cbe2b72009c5c1020e004c33f816882cf31540b38c5882d3095c5dc86970ffe1b4a0b3cc69162a1b8c32140138cfe004a03cc6df0c85004e2e0863d020e004c33c8c2900f216142cd8673187101e603c8589172501e61dd8c2518da31e44c691b28027041c31e85c100260e4c33c8079021a059c3408a6882cf0eec37484ab236611544598b9723962f7a086c673178901e63408a64802701e42aa82dd00261a541dd82570dd212ac8d98857084e22cc45787f3209e44c40868c3b0d0245b4547410d877646cc4598695021a45b43398a8c821b22c441f86e918722cf4588890f06aa125461b40798776095c2ce8079184631b4227816b0ff6401203cc3bb10ae2ef2009c6cd0dbe078c1dd84ab00f2149c8d9816902ce22c44578837107e478466490431c4231cc28182cd021a1034009459d877631242ce8c468c7b19fc31e47118e962f92386c68114dd1b863cf906920c918f62e087c3020e18f43ff870d15ae2b845678ae90922483c370470d84ae1b4e5d28be9179605ac3ea463d8c7a2adc5578ab1156612b424887dd0d02290231ec7c3077618f41c9868114c6299c535865f14d118f61dd82570aaa0b7437491b30c7a22bc8f2917e8aab15545d445578e962ed2083c67f0ce6041c8e285c1181a0f043698add159a155c57246d397662f5429e8078820f19fc083420d97722f6c5f4816b08ae079c340815390aa21641068a78820f16ac08385c1185a054c3698ad715c22b3c574849109661b863ee868114851b4e3e18257174a19e45f48bff0c0a1dea2e7c6e3088d054e3e1874b0d0219e45fd8a75174220d45f241078f8619cc2d585c10a9619e419487390d0246f41c592c705720f8427982f905fe07c439386dd0dea4b240368107113e2e945f4816b0b123ac2083c5cf0e7e22bc0a9863d20ce15540aa81068d631ab42b5465f8dd21c22329c5cb0229193e7cf8d55030e3b02305c38f0726292a108c2110c9e43b22cec16b119902c608a85cb016115662ce859f17250c2e272830a88cb1194391435984a6182c63742598dbe2d120e9c6e90dda301a058c1150b9a02c2083cab7165a2f841058559219502c608381150b82074c12c8c1306b22d92035c40f0966421498b8855016221bc035829c86b32f9c5ec816b176e1a4c0f38859211a19dc53b865304a60ddc35d89151fd1) (ReplayFast.packedGroup 6 0x3fa2155c00d04b2097433b8bb725c62154561828788ae1cb453b82698b1a484a083c6cf021e07d2006c25904ba2b540068229176e115c89482b9181612cc4008ac307661cb4663810714ee215430a81870ad908a62c4819f8d062e8a006c25904ba2b54396800d033e115c971885522520ae4605810787661f14561880114ee041c1148cc72479067e12e8bb6801b1ba412c84b304ba2b540b48115176e1154586821b001a1e3c041cac3077a2ce2006d2e310b21e9c429883710aa115c37484b308aa1cb40b283b504b62b0c60583bd16724b7c1c5826917460c745e4810f0db6262c26b81a3033e14a429280d1039a1eac3bb8809013e0034041907907e509a64158491090e0a1c83c867d17f9097612c8169022a09a412e82ab17b620541c583c91386162c5dc87db10aa1d9441088a7117e0d3c1b78a7906721b243388cba86df0f2433889970a0a0bb465a434f902a0e2c2c588bf0792270c2c58a7917fe3034832867b17490aae0b482d30efa059440a838b0b160d3c5d4930f05561d9445388bf0ce22f421a7c16905a61df40b2881507160f242c584b30dd21d1443f885510a61d9441f88a7117e0d3c22b869306de0e0c1b9867117f50dce487867117ed0dbe0b482d30efa162c40a838b02ca21fc3b288a7117e0d3c42c87a710aa20843a383c9138603141b98bf90cf605a41e489c314e604542a584c9128a0b4c3be817102ca20541c582e50b162e7c3b580990b0e47a40d181a109260f9c0848143039a25d427a87ab037a06ec17e82bd09761e2c63b8429012e12021a7c40d079d097612c83c102d209a41e482590b160d3c893842b02ca097498787470eca229c45f836f233629bc3388a7286df2c143388b0884bb0f3c33a8afb04ba2e421a7c34f06de19dc155439f904e1d84826436f8b161f6c3b287470cee0f721a7c25b0ae60f3a134c25902d20fd4134834f17b62b145dc87db0eca229c1b78a78869f4b740b442698b1609a45d4834f156a29a41cf836f88ae162c396833906de1abc42a9084873f115c39688a5113a213c2b286b9206a29a21a7c9c30742271482983b502ca4c3c3b288b50c5a4982134c58b0e5a12cc37487450e8e09a422b87db08aa21544298765076a20fc45389c3069e2b041b78a74869f21bc1da86e905260e7c55f8aa1121e0d3c55e439f877a0dbc52742698966162c5588499079e09a4532839f07ee22fc206c671175d0fde34a86e91146227441f88ab0e7e0ed41de8293164d09a64e189c5076a059413443f584b20fd41e0cbdb161e162c5dc87db0eca0f021fac25902d204541fa83f717522bfc55a840d0cea2e52206c39d0e8a2f5c826825d11da22740b28bbb1156152c3c78fd116560ef448043f78b1612cc37483f708aa103454e83bd15e619dc7ec440d8fb61d942c583c087ef2bec1ce86d525de19d45c843f584b20aac2c583cf0fb61d943a383dd914e455c58443cf8e8e2eca144c40f05110f06453915686df0dbc19c434f881e0d3a1b7c6ad2069096608a82590b822f9a18ec5a90a96440a12cc115247209640b481150b821d1c5d584b5179a2f8c1b7859f089e0f045de831d07ee137a18ec4ab0dd22294451889d10de20fc455890f23662f841da840f20ba0a4c18e8b2c87831a4c2a591bd1fa22cb45f088c7156e0f2440a838b0706229445f867117bd0e0e207882b10de122491d905c86e72f141fb8a7284b3045491c8169022a1d1c2e08bab16022f345f18259076a46cc4578761209a0dba12cc675160209645cb859f089e413445288a710421e9433b83b30c2629ac89383810132059436281a308e6357c2fe810907ce13d42db42ed8d1e01aa134cba9119a2ac212cc39d0b822c02115c6eb04b107d629383dc83e302b40578089004232e4037899083cf1a1c32f4169822a172c009416784a631bc3e0884f1ff622820aac25302d605542c4845301321a72086c453122a0e4c35840d789922e7c0fa810d14e502c603692e080f30a8455a405da00e2f7a009c1150b9a02c4009890500260454058805d0cfe2d4c5a88b550922166c2e08b5910be215441091050cf22d7202ec013016219cc5b081150162004c5a9805d00f219fc3408b670e96035a083c2a1049e09a203cc5c116b101765a986730b5617042a5867f020e19e439c8681258e0e2c1e083e100f213cc17c82ff03e21c9c36e86f50c6a2d7c5ab8457081e102c02e886b0922419c0b38aa881af2dfc5b980d714b9059e22b872d09664b8c147856d030e295c1fa8b6e80f32e145558b6b0b262e0c52c872b089e0fd2009c1150b9a02c408a81690026170433f807902a719cc60640798ffe1a0403c868902ce2fa40b58c8308ae054a0b3cc7f18ea2a1c61780d7896625fa03ccc59189a3084540858512bd004e2e080790026035c0b381e717762ea434986810cfe2f340b5858508ae29a45eb83731729079e00980790b82035c0b386e918521a4c0f384ab0d0219fc11585851906115c22a8853077220fc17686730b0a05ac6048a7306e71b341c9856b12290bb65d08b251c42078c863422b8cfe1a043978be5172e1454535844f03c6094c5f0840f1eea210471041e78d261a0433f8bbd1726299c2c4839304a6245435d847482cf1a04614816703ce2f346418859211a2f545348373234e2caa0f3c6930d0219fc37484ab0456)) (q (ReplayFast.packedGroup 6 0x2fa439081730f1e0942041c0831825041e2f0810685970e4c12980991fe104c62bf8130852b0e5c468413189660b1c0b5813084db14242f2862e84d3481c2198af484b31ff45f141a18b221654617410b8d160d8a083c1070cea042a0cfc5970afe2f9a085c653020e19fc0854107833e19cc32981070bae09640d0826910021d244a48b6514ee216494682c707a109a640083b30e9217944e785b517ce2e8c4a48a7701321d946af802f076a184a12cc677033d08ae6d98af5072e2c320fac1e30c162bda0f1c399071e0e7452f41a18e922c320cfc1070ca622540cf85d7020e194c35081a10d02481c3a78b6117c629cc0f18b9e8343041c329819f0bae1a8434081a117c629cc5cf8399225a026422988550f8a08ac55f9061053e09b40f581f484571cac34a863103eb19e45fc41e3858e259a0d0c74f0ca5067e329810b8bca0442083c5d7020e194c5ed8be9021619cc259857f0e5a29e458783b31826466c451889d109e4aec51a860902ca05ac0cf855b16cd042e3298bdb0bae2fa4259810714f230344b78ba50cfe042a098c32f146903b6036896102ea04c4076410f9b7e39dc7c58f6700123d3a085c5e51941041e34081070213078c60941078ca6175c2f28c13161e2f6c5f486d525de2e9433a8ca081af0974339825d03ea194c0b481150b821a040a9838b06d619fc06b825918fa0c6c087830f078a32e43c780ad02ca0b2c42a88590f4e0d3c115858902ca1cac04c81071ace33040d181a1161240d40dd81090286042c1df8dcc821f19e40d2810f0b1208ae5cf874b1741043e11586790e560c740838b0917aa49fc14a8b34820f25fc25982dc81af097408a816901ae19fc26486790b820e2c4b5854b07ce0c9c1f084f323b24c9c1788107021e069419c8589220609a219cc72b15f22e545cd8b250dd212cc30286d9108e3f7a134c31d013209a46bb8d6f1a1a13f45ea431d8e562be45ca8b9b164a1ba414ac4b312064b8a134c09912fe34746bb8d6f1a1a12cc2188a0c834b09a4527410f8e562ea457d8b9114ca2ebc59386e9096616240f588f10349041e5d58a6b16022f8c5cb833917be026422788e508dd035e2e0872b0716035c0b2837d265a19e433f820d0692017463e82cb10aa20840838a6317262be45cd927912fa163414a8aae820f162418e405d80ba2e5a06bc6790b82035c083867f021d0d3e53a874b14e50c6e2ab8bb2821f043c93c8b92820f117402e820d18fa16241a7810712fe07c625984ad1775035e33c872b0b8219fc430820d0f1e035c5c98af9172a2e5c5cd8b250ec612b4374890281af083402e858901ae47ec25f81f1076a0f24023849f0635035e16b81b70712284436184911fce035c5e241f58e6e0972087cb9315f22e545cb8ba10db6043c63e81f4869f291c53a8a6914ce0d3c36d81f480bb29ac580805d1779041e5848bd517c62f1460d810718110d3e523810f14cd0d265848be314e62e7c3af8bc486732eac2488b96863b4194448901086372f545f18bb32322238a0a9cbb917b629e45f484b30cfe2e944bf815285e302b41a480ae859731f42b4856d0b1212cc5ca42c385860b2c0c9817d1a210b2e75881791a8d0b0e7458eed030e3482155c87b0556064c0be8d1285570aac74640d584ee03546a742ab830e348a149c81302f60644688428f894e29ea143cd111d52119c75642698dd61cb45238a6914c629bc16284b30c0a1b648a7828e84bb04542e5800c84b31c445f142558e8e2afa115c6e90455094611e910c833f2cec378819e84531bc447841e3873a2c3a0cfcb0f11e22ffa006c1150b9a0974609825d17b200340b4825904ba067c11482d30efa059440a838b0792270c25986e9176e115c349856d10aa214c1c1883f04d230140f18fe90b12115c2b688590f4e2154410876510a61cb44a7894b14ee303c59c80990fba19c40d084730346124c5fe83e90286181486f86cb039a094412a888b05961ea2134c6e9121e3012114cbd905a61df40b88165102a0e2c1e489c30ac61cb425986e9176e115c349856d10aa214c42c876521a620ac437883f0f4e22d48d9821b050e29dc6058b6d05262ce437a89130c920a548c0863517fa31dc30282bd179222e436b860f0c1a222c91e831b0346133c83a419f84ba09640b4800d033e2f6418e86e909660f243968bb725c6214c33b83b307020b0c3388bfd21622c320cfc25d17b2097412c8169001a0f2439684b30dd2067c2c482290766449c1c0816505862edc22b8ba30ada214c58690b10555067e3748259096609740b4800d07921cb40cf8bb725c6214c1d98b0d04360e0416190b104d22e8c155c67b17f909a658692e310aa20ac42986e909661cb4134419f8dd212cc3968bb725c621544298b0d043620ac134819e8527301488492a884d3302c178840922123f548b98b3911e22ff2006c25d04b205a408a800d18260aac5ec8ac325ba09a45db4287878a0a4a134c457096629dc13491b301060a1c3c78855215509a622b872d04d222ca155c2ab17b22b0c2c484b30dd22edc19c8ad51746158c45c8a77049e086c22b86e90e5a152c8de808324c219ec459907917f90ce622b89c3138a0ed40b286b685572f6425986e9176e4b8c22a8853107e0ed437480830526086a006c25d182609745ec825d04b20034155831d8b12) (q (ReplayFast.packedGroup 6 0xd3c0bd818d1bbd0d3e74981811bdd040e29f84b70dee31c40b8810286932744274433b887614da193c4c30eb10c76141833a85e301cc96d41458592051216ec17f1c4d0b662d98e711abe05fc763423d8b9a014a117c28511a508a6038882c8423055c89c420da4e605741af41dd80be30f20ccc17f1c7505162598978820f14bc04c8a8281af018c030836912c1017684892b0801b0174339800c80bb0174006810703322f345d48bd5028a035c33f868103e22e544bf8a68828b003402e814517ae2f540838ba903322f3457f857f03ba1bcc0a88ab50d0229a4370867f17290816163832683bb01744284145828a014c2e6805d17aa1d2c5ed40d780a61734029800d01ae4dda0ccc5d900ba21442e08052828b01743ab8bd4826304c460a849d18a104c624b889281d73f2c71a818f1e25024e2f485f11a5a06646f8405d80ba024c006813101d60514580845703a62154429882b0fbe07743798151153a1a5c3398b09092e00cc24287230812103c1a18b07211e47e431983b5079a2bcc1028af50de20b2419041dd96161d5c8e640eb82620174049800d020e05140ee867f0de60b8c43686f302a227342f2867313a2083439684b303a62154429885910de423411785210e3e18d42058211211e19248fc83b501d62c841148b5c845f074c427885d10b2423442a882108ae23642fd8211211e0ed40df80eb16a22d84238803302f225c2108cb5f173a2af41c782c7045d08363798b5917c62e5c55b872f071e1a24019844f04ae1c7c3268be10c92423c5ef83b520f21fdc44641dd828a04c402e8093001a07741e6820d211e1a0410884b303a6214c41f823d075609b62638ba0847b2e74538848f0fb9083633f800c83bb0514098805d0126003433f886d0ce607743ab8b6317422f941c784c7041907760ee8be2841b2d8c5f28c03058e12cc0b5908f076a48c20eecb610b3a30220a2c5d9026304c4587805d001a1d3c8e6413180ba179408385e3028a003409881a58b4e0ca20a2c05d04da04c4049805d001a041c0d281dd0cfe1a4c37485e510da0834340823d0422074c18d814510a908465cb8a6b104a2f82106c5e513a21a043a78be3173e256c53941dd834a2fa438081d310aa20847fb914a834b05cc4bb41538e9a051a098c05d012600343398130828b103c4108a711fee2e72098c67f0d0205143a78b9f14e604c45e2414597962e9453c81318c3645a47fb40e99c763c640c58d76812701740838afb01d22ed437186cf028a2eac0498b5310d204c2049c00d00ba041c0a28bab15f603a45da86cf01260f34847867f17622e4430383eb21d60b1459341458bb2024a074c093020e2bec02e800d0de6054455885d9175619fc5c8912d10b2423431c8b5310d20b62049c05d020e024c2f285e28127041c02e85e5245a041c57d805d001a024c07485a712ee05cc19440e997721ba43958ba705ba23bc3a784090c0e2ecc2578bb081270b141638b27028a2d4a02ec00d020e045404980d70d0201742e093770cfe19e457d8a4716022bf457c8b0518fa49e484a904901d1024e2e6811480bb024c02e84b3001a035c08a867f26ee05a42e081070d02054c374800d0cf219cc39c857708aa414c1da831d034a0e144bf839902ca0d2202ec00d01ae19e408a867f26ee1704340805c8127003406b8679022a19fc9bb81070d020832006c21115fe08445868107001a0d3c2cb821101262c1c376840f0d1e0bc418d8b008127041c0068211012617943aa875316122c2c0ee8fd0869f041c1088afa864f05ac9589091194508460838211001a2f6419383398ea62f5a193c21117b20e74083800d0b2e024c5d482f1179a1d545ea90f90ce20f341ea8bd116ae0e3455a42f18bb2024a16cc25723090846083800d05e2024c16c82111b662d9416385d9033e2f9c2a0928d09662164918908d076a328c8478ac305da3012108c3cd0bb2423c0cf8be722123014376821085b30bc40498107001a165c36a839d0ea60b641938b6323f22cdc3788131065f17645f243278b2e1d543a982d9073a1bcc0a885d921f20ed419387db10b21d9484688a701d622fc32c8b60864f2adc1c88b5885b30f342ec908f21f22f9416c8c0285e3041c5db839d0daa041c006859701261d543a98bb3176a47e487c8671164e17641e68baf0de20b145d5844b16a5024e0498b0d020e00340498749161d0b663768251881e0846347831a83a715fc9714093820e00342f28219020e00342f2811103a6024c1088749176e2f646028fe921d2209c40e86771fee29da108cbb917b6304c60382d9255d024e2f281110dea192c049874917b22d9437484271586084488e910c812736cc5ed895718262d9c95d8597117e228c41b861b01264b3a0e9c107001a1794088825103a61d245db8bd91926327434982f117ce067c18dc45725c6263c42a85f325890bc60b9878f0aa22b0c1e48677224d074e1288107001a17940888bb902122f6c6098c0703a6165c20782dd17960b645d2867117fe22fc44e884f0fb61f945f442d9873e43a2128c107001a179408884af081208f42c782510e922f645e486e905b908f6257864b21de1bd487e87211fa210840b0823d221a0f8c16c925e85bb186c40b8ffc84a31bd4083800d0bca044432590ef177204245ed8c13257622fc44e884f0fb6) (ReplayFast.packedGroup 6 0x6ac81285dd0b8e174c2ef83b30409000600f81bb0356012c812821b001a17742e385d30bbe01141d480010a7e01744eb8fef04090176025804500021c74006821b003e171c2ef81db0ed619fc4fa4001843609a41d48045003e06ec0df81ab0096409400685dd0b8e174c2ef800113ae081433f816f0b6100061d4871500da02fc0ed808b1e8e01cc02f822911ae0b6c252912100020f1c0f484230d561eec3cb4045803e06f40df804b043600342ee85c70ba6177c022836101ae4cc4999904704d2082402e413b8bf237dc0c540458436012c00685d3003e1c540fe806d035640942e385df008a0d8499883a904d208641b186790276100c265840b1aae17dc20e8de9099e2f1a0f1ce0f0bee379209dc4b709ea19fc22083c6808b4ccc05f401f82760034025801f008a07d400a85c70436078c10682d70e6e0eca0f1c00d0096007c02281f5002a04ec2e3820d111d011600f813b043600342e385d300960d0c11280490a7e10fc0f18044844b04ec10d800d0b8e177c0258225075209a444783dd036a06dc86080c1071e17cc115c2990a210896006801f009607d60ac8964803f00342e3804b2632007a022c04505b1007e006804b057604ec00f888f04360ea200fc04b227e008400f8029001a10e43df8360827700342e3804b0f9e0ad400685c703ea0894024853f087e04ea112c00d0436012c1158015044a08a418c42ad8dee1b1a112c00d056a086c1d985c70ba60892115c00d03ea1bdc15a821b0bba171c15683a9087e19fc38f8679096e08ac4b184f4855b0ad410d800d0b8e174c1d8822581e604ec15685b483eb086c006804b044a0c9415d81f4864b05841b48071063319fc05741f5801a012c0fa813506c107d610d83a9001a012c10d82b5044a02240e383190b8e177c1a78269099617cc0fa4319896e19fc057832506c90aee00a8360856b086c006804b02b246dc4b2836882df1bdc25b822b126d040e0b7810326c508164eb82050b6503ee07d8f4685672b0c562874915710ab625b92f484571c1438f84b70cfe4d8c1ef83c6840b08140884225801a171c224421b8d0200342e385df0cee0442102c2670c961bdc25b93630a7e0c620b1d33f0a29051e2b08bf0825f48b40b181468097012c00685d30b8e04bc37b91150e46012447f405d80ba48b20b1c74d17ca29d45d0930f20923fda02ec05d0a22058c5f48ac5161e08145b341638e9a2d8c1dd8ac080bb48b402e8bf116b62ae45fa841b17b9017602e874d16162f945b1857f06dd01765f48ac5161e2d9c02e888c825f00342e385df0096048e33981218a121522025c04b001a177c2e3850d0a3a1c8c10c404b809600342ef85c7022103b697c8380809700342e3804a81070f5c10788228097020c006844b0dee012c97d8722809700342ee844b0242020c02583b300920ad4159872702c6233c1ac404b8ba6445402285b30dee177c209813b13ae134c0df808b01ca0ab4159842901da005497f821d00960fa439140ed81da083a041c00d0b8e020a084c20f072103ae14d820e818b04bc062821a8107003422591150dee1c1c2ef85d30bba16cc02281110242020c0d581b1036e048c00684fb079e111c7b38e7705763e7a041c00d089617742ef8111024244542e980450b661bdc22881bf037606f40418049075a0ecc393812b18e2005484b864b044a0a2c1e08ab90bf217dc0754083801a112c88a85d3008a16cc22881bf037a06ec2ee85df0222048438384fb0852104c22a822b1002203c0848015212e1d2404144559ece39dc15dc23505751146006844b0bba177c0888121222a174c2d986f701e6048e024872282434454993812123fe048c014872706b201dc3258422842f2c8c10b8bee88970034224c5df0431111e1c2822a8317388c6ad818b1df904ee09d80f2887f19fc4dd8738887b17e42fb8d7102f2268a21cc6c1096e410221bce7d1b823e3c7a980091ed90d6637b812b0a3d0c4e1c983588097012c189891d123d10d60bc8d76886717e42fb81771da110c628f844109e110ae2158185032e3762215ccf50302344a214d07f1f3d109e69a83131cd5104e70e8ef7031a3e2a1bfcf8b1ece36fc6af823506fd063e0c9818f19b1103669f81931dcd0fd67c58ebf030a354a1f9c20f01810e467c183911eb90aee09f82ba85bb357c16e8ec6879f3e2c70e81811d7d0bbe7e58e37099e3f0a15dc31505dd07260e48cff1ac20aea0c1ce91030637aa1e0cda91dc6395c77b80091dd90a5614a83f31f9a10e47e0438387063a2a1a7c34f079d0a5621d83f483eb0f0477f41e383ea078c14a4141829605021cfceff073e3b12205c66f24822f2a1fbcecb030a358a1fac435087a3f1a1f9c437087e3f1219dc43b0942427c19d43ab87563d921b1c3631dfd0fae5978bf517ba44dc5d643e98a8e151403d43e7808601046c543e39df23b040bb8e1e87bb3b146ae817f1c490f4621d84351f450f3e5058efc8783489476243bf9f363b0c739800111be3e1a05ac0b5071d0ef66858e4a816b36c4530818101690d7e7c38e731ec60d7c6dd43ab9f1239d46de80091e990e7e0bc8d5c873b356c76181791df90e660b589a5092e29f21c8cdb71cda00247a4438f9d86388c0bf8d5a870706046f24373830a34aa1b7c4570ed90d8e712818b1ab90d7e0048f4a869f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c32489e883cf277c2e389db13d627544e389e10772079a162c38313e1006e00d867300d5084e2e389e080370e0c00d81f193e207864f5874b13d9006e1c1806b0b5a006c37c89db00d616ac33c83830426277a00dc5ad13b615dc2d585ad03c21a044f885c70b960d6449084530e5a277c4e381f113c227744de885f0e121b6c162861f10aa14e483c89e90036279a0f0c3a323e219e40b2924303c2276c4ef861113cd0e0e0f4800100d60dfe20a81bf23e1084e10989e686df19e438991f086d31bdc39182f31ed10ad637b846480d71734035421f8cee2682035c06b06ca087c15a42e18ed2271a10fc675043d01ae2e6806a85bf46f44e342b586ca27c2035c2b50b8e0b8403583650b4227bc16f837f14750b862e3836513de0d942d0806b13e20cb47e885cb05c21be488d836e85c3278c4f089c713ba27a44ea83b90e6501ae1b2838105c2138c8ec85a106ca15dc2e585c713de27c41968fd113c627844ee89c713d21a4c39988c7076a01ac4d6410d82d60432170c5cd0b8216dc1b283690aee0b841c0c9ef05be27c21bfd101147227fc51092d914290dce34a86e685c30b8425b86f726c644540ac826685c30b847e8867106e628ec4fe8a1f145a28cc50989d90966114c34685650eca4ae433b89a886e70b84338836f86ae0dba170c2e1096e1bdc9b192e922290b864f7867106de0e2c1b980ed0d8a232c170913f21a10dce1b589b101d90dbe4f189e113b64b544f3436986ca173419643658bca171c12e415982b245644d9404d809a19121b1c5e504b902ee40380ba80f301e453443618e32080205dc0ad017602ba0b1c1631b450d663438693140909e613c8806865b087c4f8415587260552093c13d024d08ce01a8232864b15fc493401fa3e2007a16fc74513d90b6e27585b88093150c02442d987fa27aa160c8e112890aee1e685e2856b17042db422589a2278a10fc9eb0e8e27ba10dc55117b107a62f285c702d1059e1c98166831f118c91185b0822718bc08986730bb2177c33a81cb0b6a087a06ec0dd0f01051e021804107ce318c0bd8d86822700ec0a381c9022617643174147828e19cc33a84da801740cc00583370e0648620b1cd7b032e337a0a3c1bf0076051c2ec85e10bbe014c01d81470ce6275c16f80e8828f1ce410c413589d607f2091c8b71132355201dc03b026a177c0db81ab0436048c08b40ef90da0d240774135826a051c01d85e10bb2086c02981b700020b9484782170cfe0b620a9c51304f6179c0c84147826a142402941358436000401d81ab026a039c02d82b7218619cc1d74135807606dc160805b05e2423c0f441138cea19cc2da40bd90960892049c33119d6087201dc1130076024c10d80bd0bbe048a097c6ff2065044e10d803b01260714152908f0bc21764029800105ca045c33f818e8077024c10d80010076070c08986850576147428b85df0bba174c09a86c705f204bc2bc8660825f0ebc33f90710aee04ba089c1130cfe0ad2089c0530076070c10d800105ca0b042ec85e1211e063c074c4d501d100ee01d8093038e086c33f81128077024c0e3821b0002044c0a385d90bbe1d04029803b1bc6054c2d8821480771cdc01d415385f2378c36384e50429051e10d8093038e048c089412f828e04bc0a9816282270ebc1e68218807719e433982d704ea02bc039811310ca26ac01d42bb8a3a145c8c040938126177c09184490127000410d82e5037e0b042ec85e1012619fc8478053031f19cc16c4093858217842ec81bf0126086c15d8053031e0b6c16fc3db04290b6e07880e9a11e03a43a98bb717ce2f642178c04858315e4029409381261cdc16042d981d21d5c5cf8a7312120b2c5f142c181260aee26d82b58cea085a097c12f028d0a4e53c8be916ce0b2c5d24093843600040df82a5037a17642ef85e100a6063c049867f0ce60a4a0c7c21f017d024e1d782d3211e43ac3a1818f16ea024c08984bd056e25ec14e418f831e200c4f98299050a067c5588ab715822ad42178abc854b048c10c4293869211da136c94111e5087e10f8052848b10347b7422f846a0a943e9834a844b118428988ad045e06666bb81991dad067e0cf8534843f044c10a40e997ca2f5c601826d1769024e0498a850dca03a210dc001074e19dc10b420d852620420c7c519031e160a0c5c18b1de10826122897083170c5c77040d7869e44840c586410be6035a102c4671d7107f60999121087a09142f9837283eb223c2b889d68207040c76b84351e3107a694186aa83270cb4980821e83233b346b2817f1c59028e0518cf7030e376a0c5c4330c8105f60be838302f606346eb417d9dca381c0bb8ea4828305044c088db1de905be002803282670e7c3f4819102f6346a081c1031a36064c74a410382fa061c696403b842a00ec09940d783023a5202ec70f0af63022025c0f105b901161bf8f9e802b0fec196400d88560b7a000c04b001a174c2e3821b003e40940d58001002a0d841148103017e011402e8049001a000400a804b06c2011400f821b045202fc37b81bd037e06ac81285c70e3e092c06b867305820a644f982150f2d035e0068001002a012c1b08045003e174c2e390250356040c10d8229017e1cdc02e408b9dd617cc774405d9fde275a022c01f043600340008015009608a405f83610376) (ReplayFast.packedGroup 6 0x13bc11a8f9d07a23fd47cb81f70ede146c5018795105e3e641ec80b9007d01168fd8013000206dc0d5919703d20bc40d88045009639b40608f9b0c9e055c08f85b10052175c2e98421130604c47cc84fd1f39012e0f483f70692175c2d885c307c9011601b8013000206dc0d5919703d2016c41c91fb03620b9402283950e7216c42eb8349016a055c08f92a5004e4ad433c81fe808b00dc0098001036e06ac8cb81e900b620e48fd81b105ca01141a485d70b62170c7638e771ece237c1fa4045816a0efc94a4037802600040db81ab232e07a402d883923f6003417881b1036a057401b92ad008a012c043c299041d012e025830105ee021c33589d30bc5021e08f802907fe0d8430c834912b9012e1a4827a808b06dc00081b1006e4ab40d5919703d2004c02d883923f600340da85d708fe00048cb81110e7219e42d882990c7e083c02283f70be6012c753896d0d460a3a025c181030a33e42758d64808b3fd46aa8ec11b6e3d7425384cc806f00340098508801b004c00081b70356465c0f4805b036206d42ec85df0bc2014c022804b0b6a16c44e680d5069200348c480dd05a21bfc1a081d9110d00364e692eb00b620e48fd919705ca003404380b502ae13bc0ea80c7006e19e44324037852a00dc0748235046e3dfa074c3f701d23dec76888df1d0903a649988fb11ea35a206ec05b01d103564e6805b107247ec06a80dd01d349cc8c489bf05a20c2a06ec3e725d6016c41c82f105ca033c01882770cf2198c1a48fa91f5a23d47c340d5a5d60b9405580d501ba0bec1a480b481bb04bc80d9015075617cc1af40d58d8a139418340ab860201761a4838e8097016c41c91fb232e02ac06a82f50602017436080dd072a012a06ec9cd0cf24624188834081ab016c41c91fb232e1ce41ca80f11f563b1c7b38d5f1e5e24fc1308398815704bc14c809b01dd01160ee805b05e2034c02280e3015642ec93980250046055c09784210cfa0c1c14c82710d861974340872101d1011606981dd00b609f404781fb03e60a6402282bd23f2087402e809501dd01768fc815d06ce1bcc9ca404585e216c44c185c3008a055c18092a503aa0fd4379886500b9034e860903f02ae09cc18640458332212450840138cee004a004c0dd026606147538e411b32002474f402180160874084401380260b6c022815d0042016c1b391f90c5d011600991fb004200040db81ab232e06d416d86990ce60e5406a8157207e034c2da80f100890356010801303560b6c05182dd0b6a034e2ec8218819f016c8fd8d551a0e339c68a8d4b01ea237c43a8d3d0f3640fc07382b70f0a055c13f9357019e0e3a043c05b23f6465c172800d01a606140438ce919b6237c6714087810e03540998d3f046a0cd413f866703b2002c19840d5810e0db406a8b5716c614b46a240d381a6041c68b8cdd1a363404688814d062a0a14117410781a600c40838d9d1b0e364c0a6853100860a9a083c0310082041c1fb8ea71c823b3421d813f054d041e03f819701aa375c757810709de0a1c31d40d5850a08d419a400da3f6003406e80d502ae07540fa81471d7a344c75d8ea3020e098c277820514c5051e0c2814720261e6c142878526ad07d66ca818519c9051e1b681851a0a354407a8771007d04f60a6813f1ce904ce69f8d0919d2002469b40dd9a9a061475b4021802606c40da81ab036e0b6c000867700b6008497d90c1207e055c70283070ca242f2010d1970ce60e548fd805b255a43e414c8021041e35540608ec105ee0c040c386711f3e16d42dc856f09de26cc1a340218042026e198866680430e54084401385b6000408980130cee02bc037837901ba0b6c33980130cee1dac01080f304da03c404d839502663c047d585df0bf208f206ec2db022619cc00986770ed60084079826d01e202bc0388073015a008c012832b100e092404d87070d320aa414c82970ce2070c188822108020e540a3864b1f4a3c0473b8f2f1f6204f41194021802619dc057806f00e201cc0568021004600943b5880701360cac16d81130ce600042da856f0bae174c2ec8845084204dc25780dd04420a5a099c01301360cac1eb80f305b6044c00081c701ee147428b9341261a1b1a04dc00125ba189a009c09b0026048e339835681370004027c2d301d9004e16d8673002616d426d85b90ba607d427581fd00a5004e02782db022619cc00081c91e0206fc0dd89cf024643e495683ad0bae174c1d38012809f0b6c0898001026607244eb81bf037a06ec95683ad009e175c2e9809b00261484323404fa1f203e433980f10e2a05d47cf823f21f2083c4c2829d0d520ac415782210f6a191c02784ae875b40dc00042db8ce60d92099c6730b6a136c2e9809b073a17d4029409b83ea1704339809b0ae20b6c099409b8b82174c02985f901350e9e2cb90b287071a2443b4169870616ac39c8169074600020b4c3830a7617940b443838ce614ec1c186730a9607c21cfc00123e205a212acac304aa2bc43a38ac487232dd415b4383806627aa1bac5fd003508e611c833c86b32fa44768ba4858b0dd45ac41e78dee235c8c0401b803601ac2d1838313c5006e2e6806b0ce60e0c16281e1058a006c1c1806b0b5a16ac0f391bd0df21c7c4ef85c70df212b439689db13aa27844de885f083e1b6c163885313ce)) (q (ReplayFast.packedGroup 6 0x2aa0c7c19f074600044d6824f074a37ec15c81d9031d077606a88ea83b300040e8c5e113e1063e345894d074619fc0e881690b56063c30183890d8608420e8c3a3000227941fe89430bbe332c66689e313ba21b41f889e0833f0e8c00083a513410676006819d23e200040e881d909160f244a6877d0d861cec1fe819f03c107660e88687074a0e2c8f880010e5626b46fd89a1049e26f44f1867f0cf2276c4f38453183107468f881a9800227aa0cfcc31227e063a0ced1f1000227ac8f88001001a1cec9bb83fc801b19cc5e28681001a2f2c0ce85cd177d06760068bcb0c721d5c5e3400d8e9e2efc2ae800d003700044ef400d8cfe1a1c34c8bbd074600341b784150e7247c431382b9004e0ed40d4857702ca006c1138543245201e46798a06833313cc1f084f8832f21f45b04193828e01dc09941839216420c0c141819d2206046f5418f82d245120c5c60507de11b43b941878c961bd48da417f8dee099c050c4b7222a05642cc401d803a028202bc01d00ad057e00e81e6829b007415a4147803a119209ec01d07d104e600e81d0826700743c44131803a117a00bc01d002d04be00e90ba821b007444040a9803a0af2016c01d005901ee00e807a814717ac2f38da480cb0194699818a80cb0ef47274063833e11aa030d0f90075017e51a856908a62e5200ec13d1192000409880a300be00740318061037e019415f81390e8204bc34080a902660834175803b05fe378c475406580c204c41ea810c80c3051c098806100be018c03291a91232176408641479192000409880a302720f3420a812e827b04c40ee413982620432099c0a3058104c6464813100020d940f481bf082904c6464800106ca47c40f4410d821a2514051c1330e6204e405181308273256409c85cd1192018402f81d5022504e687c83b523f2173409988c9008a0f342ec85df0b2e249449a891b12720e5c0a241338ce62542098c9510e9224f2097caef128904364ac874f127904263778622820f44b43968453049e499a082c753166d028605086c681df083c49140eb8e9a27b2074c4b708610376024836881ab14fc01940d38b12043202bc54f0e7a13e402b8c570255033e21d928a8193130402484188163137405840c185ca000205ec001137902e60b58325005e1ad435e8765049a19b43328e16816b05ac2bf8a34815700044f840938dde024a035c06b0c05028e16d88c88137012441d40959ce6382c73b40938d22082c310407f8a8600ca02ec23b0135012e23d8278808b177c08a40378bba171c022803717e2177c02e807f17d618144f28bad08ae316c000816b009604443408a6d0726154a03fc5c722a1017633c811080970ed41bd9350808b171c2ef8bf4807f1cbc82a40378bbe171c01b89e506d600042318560806f382420e8c84804319e43864015873e0972006c3a31029002e01d8012801304fc09c834c8007004c00081b7035606c48cb81e900b6003400181150bba00248fd883900160d248cb82e51f363b0c7b18d5b071e03040c383011f56097c0c7899e8017465c082834907ee1ce40c7823e801300040db81ab232e07a400181150bba003400981b1036a00841a48009218240fc9728157061a081c11f83f68013077402d82f1232e0b9400480e3217649cc0ab92e51b620a64107805d14c1002611583f6800700340098001036e06ac8cb81e903ba016c17881b1036a000c01080150692175c2ee8037053200240ae90bb04fa023c0fd81f3060218fc0058983009616c405e92ad041d002e15e809509ed002614c9197007e42ec13e81f300160cc41078008807f0a648cb815702be0c348e38331041e17cc21b4037807e000200ac0d303ba016c178919705ca00dc02280e32176055c8e38db1002a298405c805d83023b2a022d19705ca09f41fb80b503e60a6405c82fb032500de0ee805b05e2465c0ae90bb07ee0a6410783550a1100860068013000206dc0d5919703d2077402d82f1036206d401b80450042057485d80ab04f9008614c8020808b430481f8157061a081c02e4037801a00040db81ab232e07a40d881b50026175c01b803fa18240fc0738157061a07ec120403783ba016c1789197053200840ae90bb04fa0c04051809505b9008601082d52011000e0098001036e06ac8cb81e900b606c40da82e523f620e401b8045007e024c067827701820d2423f80031eb211346d78ea51cc204fc064400387ce01fc0018e651c7e362c11a817f030e0a141e58dcf1cee13ac09e407f8062035475a8d97046a0c5409f807f03de126c9b540d5806205fc0c388df1c2a0fd46da84eb09de4eac7c483d11f0a1e0c3c3846703da20c426682a3094503067c38ec31ec6237c7394093836e06d40d880010356465c006801303d2016c41c8037007e01141ca89770126178c9728086812700040db81b5036206ac8cb81e9001a004c02d8839007e0e5439c8045006e02e42ee8093091902e619b80ea8127016c41c80b9012500fe0228037002600040db81ab232e07a402d883923f6003417881b1036a00fc1ca83f7001225dc1a485dd091a024c05c83e5063a15fc0ce82990ff9024e00091c70532024a05cc05b10720bc427580b905324db205cc4250c5618a43928508807f13241f38d551cda3b046db80c11eba3e6c3278f83006209dc07a813f09d6) (q (ReplayFast.packedGroup 6 0x4633981a100d606d40d38139048e06842a581870aee19cc33a85c701ce04340ae813300ae1b0c37c894700d203dc8a3901d07f204641808363035603b44f081cb0aee19cc047802d03be22ec13f8677072a06a40d981af012a00446c541af89fa3e9c0d78db8836736f47d481af88d200420d4cd071ab213f46ae413983521aac32a8657027106a60d0854b0aee180a0d3c1a1225e195432b8673027201aa0d0c67303422f240d086750ab2277a0d0c6750ce6461a035c54b00d5067e3a289a68147028c4aa419d8cd60be42cc413d8eaa27aa070c8830d4d03763a989ec8177103c1a8833281571d244f240a1800e000203fc0070e7225dc05581b280330ca4003c019000e1ce41d181e8803319cc4f5867f13b601fc2e580078ce600644f280070ce6006416c89e5033e26e400cc6730e7219fc33c80190072045402486f7002a037438f82f305fe26cc05083e1177e2fbc19385dd01c20bba01cc0450241006639c803b003219cc33f873900721bcc4e685e1037e08546f18349008d00e600c83b50ce61ce41c583a30cfe1a0433c80bb00720b4437c83550d7e21148de807521721d6c0ff831100460cf40dc80ad035e0b5a01cc13d16c20ed40d0819d0071068639781a1166a2e7c5ea8bf9178a0b243758595034d06863978b4f188a32dc64a8c8703420b2437881a78a4620ca09ec3b50e9e2e9459d8a7917fe2d9c5ed82c90596094c1b88be90fea067441b8fd7179502ee06e80390e9e0a4a01ccbe316c202e460640198ce61a0433c801903064ebc09040198ce61ce400c87430de600ec4cd4007800e27aa00cc67305b219cc0908739027a012408a838b074619fc34086790176069c01c82750031069e5fc8a73173e2d8460686050596094c8bf8be30bae2eca05dc6730e720e8c33f8681041e02ec00c815396c20e1c60640198ce6048439c813d0092045400c83a30cfe1a0401c874f053e2cec53c8b67174a0c4c24e809905d104f609e89e50ce6048439c867f0d02045400a835b05fe2fbc01c883904ea11dc2ee8348827b08542f281a90ce61a0433c813d00331a04339805b10720bc433f91fb03521ce41d18679038204840e280390032014436084c509724a544c1814701be0a6410781ab02a5006602d883923f60a0c0d38299041e3dbc2f1828f0c7e00620d3c1a70011071602481c5029907060d48673038204820e2c0df0532083c4e58fb70bda3ef20e0c6810ce6016c41c803913d506a633987390cfe1a0484787430bb247e402286f30076070410a81a900b606d414c8223135a21b414541c182de27aa09ec2d102421be409e88fc83071be40e0413d80b246f201cc73907461a0433f83fd030600e409e82ff002a014a0c1c3fd0d0219fc3b581830e9e2e9453c849d0b2a02646b941838d0219fc39c83a3030606f414c41838ed60ff449786a30356091209ec3fd0e720e8c340867f007204f449786a3030647ec507413d8d0219fc05d829905ae037c02d82f1022a04f40a640398e9e2e945b38a791676165401c800905322b120e0d1bd02b623f20cec1bf276903662fa80d880c71794031407980f22f5202bc07300ad042e08583e281930f3406441818cd21ac20adc15b0c0105e603a8e3082931734022412d9bc636b2093c72d07e103467028651082103260d5838480bb109c0bc400980120224341832a8013071400481b51d2e060400081c905fe3afc0a483031d3608c468e80d105ca3b3c096834b0fda1fac3d681cd0bca070401d8e45255a017419f81270a56026476b8b25019211f2096c3150382391202ec2e5068604fc096879d0fde409c1a5934d1d620674750829100b906761168231046a3a8474d826f1d6100260e2800882f33d542138e7f062e3e42004c0091ace05e40da8f08801300040c081b503920bfc00481958b8e00ec00ac6f700921c8a004c181036a07040e482ff05560b9400a85e500761c1c09285f91cae03d418a8008831b1b0425b924e830306d416b414b9fde16ca06cc14b01b214cc704833a82f7174c08a41558bfe260a085c18102f606346ee4021832a05ac2c4845302160e4c5208021113e185c1dd86b90d5a1acc35d8cbe80430654085839314e629041b58395033a0082085c1950216034c0f0868b0d0e05543448ac500f2176c55841e1832a042c0698abf0d2a1a5c44f85e11765042e2c4845302d61ac4539810b1481067612b868b08a605ac39790790fee0d148fc8a4e832b37ec4f5418b80fe047434c832c823b01fc2e6899c80ff01fc0ca85cd133101fe03f83fd06ea01fc33c89e70c0a1a044d089dd0d12047422e81e1099206742a581990c06055c0c541e193ce11744ef83ef03c2101c7e1858103b1078620b89e90c6e170411241d98b82278a0c5c5c113e2278439c89e30966062c8d981d913aa0ca41dc82de83b30e8c814800c8317278c22788b3115e45b483389d50ada0594006407f939a062c1ba807f0c05062e4e6867913ce1a044d089dd089e1a2408e869913ca067c2bb81d9245e26b46fd824f1dd233340c585f713be03547bd41d9a45e0ae20d4c2b9107208ec514419f939a1ce40b78214833b1bdc05090da831f1cb422b83828157132400640a3814637142f78da6801b19cc006819d003e063c1c280ab074606a2055c3a3000202ac0c7c3cd13e102ae0c7906d0746) (ReplayFast.packedGroup 6 0x29e410480d5029500863408021028a0104352869b0112021415080350265010601c86730d020064006808e806b01fc1c9825300721c1c34080b5000e15dc044809102d6060449d8e931b3600d43fb87f90f8a26243d2826b08b6115c0d180b702861e0c3bf87eb0f52027475d871d0412073201ac04100fe0e4c0b5818104a602441bb86bd059e0b343c9845b08ae116405b85670f0621543ae87c5006a09aa0a2c68100fe19cc00c800d16c229cc5f18bef059619fc5cf4021828a056c010408f84b22f74917808e82b702d439b8006804319cc03f86810032003433f802102b629cc5f18bef05962e7a010c6730d02006412c80211695056e01c86730d020034917815b14da025453c415b8d4a01fc1c9839c828b19cc3408a5516c20a84099caa70ce600345b08b5b00721d3c9178b6682531bdc29f8054824f19cc340803914e50476340831882131a0433f8806820b1bdc024819281d7003400c85e281a701bc03983b5041e04c489240b5800201fe08e89f100fe26d2047c74f17d101fe006801913c601fc4de80b5076a2794003857701a6423c4f486ed01d627b429683ed011d03ae1da90f881a7003403f89bd016a0ed420a89e513e2010c3a780eb01a627aa07ac6810f6d02d600c80b513c5034e34086bf0ca2060a05ac673001a27944f5867f01a6276c8968765005e0742035c4b70dee48cc220800318e20d3a00fc00d0691006605a81050e9e006433985d317a90066339810913d619fc340801f024e042407a80b50dd2041433985d7003226bc5398b9f0b4e113c7fb8bc522d6207c255852300d62fe441f84ff180210248b9401f821219cc4f58173003d049e33985d71766042605a874f020903d633980b50e76030205ac00d016a011407a4105801a05ea07ac00d17ea02d605a85d913e1033686086aa816b19fc2ec8001016a169c00340b5974a175c5e585d317722f6c44b9288812b1d3c8e140938cf2230a03dc6c30e360c1a031c2c517d100fe3a980b5007e018c2ef85e100f6432c3fc876513da2ed45eb81d3065d01ee01f807b0209018e01f8753231900fe05a809300f6095c398867121f217841da85df0bb2018c066803f072e27744f389e10d2e0252066cb2d17be278c1648cae807f00fc0668b27028a277201fcfd30d2e0e3422b803f166103362ef85e1175102d63a4836b0e62440403d87491676024c865908d11521794398867117fe22fc33a923481271d543a48c0d00f61d5459a85e1076e2ecc0498b0923921fe43b285df0bb22f545f1857d25c5024e3aa807b03f217845d98697166a095c04985df0bb22f545f186f10afa0c6c2049173012a2fe2049c2e50eaa01ec0fc827f0bc22ecc34b8b35076e0b2437982570e5230040b086ef012618d4390834306421f843e6886f1eea0a34241810881270edc164875304ae1a44191919d19a2024c10590f5027e08d41a980f510d621cc3f387f30ece1dfc3ca87a121960a340948397019a485443c816c80f701ec39885e523f2044203dd1f900f61d242f2873104322fa42be812717b604cc4f88001016a21141aa86bf237a18d432884e122ce428a099c07b0e920dac5e58731220219d41ac41278e921cc42f2821913e200044228507237901ee3a485e504fe1cc48fc82190df227c4000884524460b441aa86bf237a441c25c86550c96056c7ff807b0612443c11c41218c0e1a3447c40c1801a048203fc2e50002003403f80c113e1047600680c193ca1d3c4dc407f85ca0474093807f003215dc06089d513c60b1c2f0922f13ba26b412b813302d2215442c882b10de42341b883b5211e177c4f4828913c105a62f089b713b904ce3408268824f047417281a50002175433f800d13ca27744ed80d313be27ac2e8867113c2225c4f3407f80fe0b9400089ec823b01fc1728001018b0f3487c89ec811f17844ee407f8ce61c1c01c80c113d5006e01c8b9e801b19fc0d0800d0002276a006c0c50342003400d867900fe00044f389ed22c6084a006c68126ee06841d480c50ac613242d581692206003203fc1a10cf219fc04785ab02d2066430185ab0b7601fa070c689031e0382047c67f023a023c4ed411d811e277c33c808f13ce03140d0808f0d0226f409989a081a7062c4ed40c5834200040ec4099849612f201cc69901321d5c01c80c501a6049c04785c90239049e0628699011e07c2069c099018a049c06981a186ea001a093c75724c9034e06280010cfe276a04cc69901a604840d080c503e2000400386810cfe15dc2d585a314ea2e845e38be509220264256850e81a7068406289ed0d121a0453a81271806423c2ec83cd17ca19fc5b180d31741049e00080070aee049c2ef83d517ae17641768be4824f181c000868114ea001c2bb8ac1049e177c2ec8bd7024e2f920d0c1a70d3204842e581a0834f17845da41a18aae31a2062c699042e1734062418785fa462c0ef4161a2562cd20aec1610e3a2da203cc259113e11e403c41398132162422987dd08e212cc40d8b7d109e3fec1c988e6826707ac43341198bc60aec87c404393e2010c4e340ed85c227c2050c4e502b102563028126811f0dd4050406b895643a42078523105101a6180915c80cb1b1c270872480bb39346818e511cb20994723405780ca0c7c2f7805c80870ee44ea4017802e1aaa016c04318f5)))) (q (q (ReplayFast.packedGroup 6 0x1d4c03080c902260102030c061008102de06e8040816b1bf405a85cd179d02d637986fd06721bf40174051816a01cc0ab80510bfe157a028c0b9016e13840ab90390422211409b80bb016e138405a84eb01c613b423e854b254e1c7405c8de301ce04b40bc82d5011a014426c800680a3037c073864b00a2445c03e810e817702e405a872112d208a205cc0b501ce1c5c35580b70de6152c00340b7816a01cc0aa40b58bfe4cf2033cb9900ce1d245d2404d8bbe0a92013c14b25ea006a011c023004e0132059c03500be018c199802e81631ca48d14005800a065a053c00504a902860029098813b00141b24097800a0e0204ac0050659024e00282b28123001410b408f800a0972046c0050729022e00281ce810f001464e4085800a21f2041c005133901fe002811680fb00144e7407b800a03c203cc005167d01c6002912880db00145fe406b800a0eba033c0051745018e0028b3880bf0014561405d800a2fca020c00513dd00de0028c04806b00145db402f800a2f62010c0051815007e0028be6803b00142dc401b800a16d200cc005181d0036006801905a6486a00cc2d322161bd4991866b000a169408a85d7056600643a4821b176d00665ed8ba517722cec603848f089e1a5c05d400d800a16d400286750221001e0888005816a0dfc00281b7016a0074003867300fe0034002805b0d0220e400d85df01824ab40d58019003e054c29e8ea6803f0084003867300fe0034002805b0d0220e400d85df003e17740d58019005e2ee45f4849702d63ab2017c021000e02d400e867300fe0034002805b0d0220e400d85df01824ab400f85dd003200d47b580b921c10086339801b0bbe007c5b0874f16cd007e00d800d0ce6007a003c01b001a19cc003801f806e2d6a003c05d0082001400d807f0bbe001c2ee86730d02006444f82590afe02e40178aa70eca007c15684a9210a2d4a00fc0b5003a001400d800d00fe001c95686f7036a06ac02d82f10d8a0b5410e8021028e007c071828080bb001400681b50ce6016c340883905310106339800d000a016c3408839036a006c2ef80b5003a001c9568086806b19cc3a78152803b06c4002401b800a006c4e6807f001a0454339805b0d0220e417880b5003206ac0d881b70bc64ab400e92690cfe00d4020820f00ba283c0338f6e808319cc006800500b61a0441c8930803b001400d89cd001a00642f1847f016a06c40db92ad036a06ac383867300b61a0441c801d00be010403f800d02ae0754063805b05e204bc3398681107202d41728dc11d9a3db46b28e7d242a06143c18f9d0fd60bfc7c7813f2361017e02f800d000a016c00d81b7139a00642f181150ce61a0441c867f00c624c402e40638ce60034002805b0d0220e42f98f6a80bb001400d89cd00fe003408a80350ce61a0400c889f00f21d3c29e401d800a0074002800d00fe06dc0d5811500ba017c2f9827a80bf02d4002800d0362006c0db92ad139a00642f1867300b61a0441c804080bb02d4002800d00fe06c400d81b7255a273400c85e3035619cc02d868110720644020c931041d0076071811c800f003403f803b0cfe000a002c005003606fc87c80b5003a001a01ac01910d9007639b8005003a03e4914801b00321c5405a8681001a052c272801f0d8600d40498304806b006c00e800501f248a400c80b5001a052c272801f0dea46f40ba808d00821c5498381bf12460a74107401f8e3e0564391401d8082006c00c80050e2a1a04006801f003a02243b581db017e03ec2d780710df21bd47ff8221037e0a6c077401d803e006c00c800500da19cc39b808301d6030c00e81bf126203d424682e7260a109200ec005003e01ac05a807f003201b400d873700f6007404680410106032c03e86c716ee03fc290827f0aee05941728681001a330c33c867f088206fc2d880a710460b9c26480632042017c42d884f10ba04ec0b1805d0bf602cc34f8783006a1e3404b8de880d70064058401f8e6e19fc2ee8085003201fc00d8673001a16c400f866b0cf201aa041c01b016a01fc5bb8082810b008400d40418036003403f8019000a014c37b806d016a001c010871f0e46010433f866b014248cc33c92c8808302d400680190296001a010c0b5000e0064006853f0295006e04285e1001a011433f85df0ce601fc00c8039024e006c5f189af02710016002815b0042003403f8085008a19cc02080f5016a001c9a1804b03f9021633980c0804300140ad8021008202d403f8019001a0424003813502950086002815b00821a04339865b016a0214010812905ee232a042c00d0229010605a867300fe1a044478c1f080900860c682ac800b021401080b500fe00e400280410de6023c04888eb23be025417f81e302ee022a04ac0b5000e01fc00c800d02fa02840a540918de601fc006816f01aa01540be408f9d1617dc75785df0065010604280050e9e008403f801917d22d9c0b58040800b02d40038577010a008403f8681003200345368b5b17ba094c0b3839302d606045cc8e8b1d4a16bc5df84ad011e2fd4343879300a6115c27d80051d5e0364756408f801a0112042c0210ce601fc00c800d0a7a2fbc020ce8b0bf23ab201ac67300fe1a045b0839314e500860a280390d0201fc05a80070ce600640068041004229b452a809502d6) (ReplayFast.packedGroup 6 0x27402d80010012007c01b91a101723812007c00d02960074008803c8017002401b83d7011a0fca004c00906ea007c05e80010012007c00d800b002600742ec800d01d5002600c8009013a003a00cc09d003e02f400f80290032008c004802d0066178c0008013004a007c061402585fe0be400f88f3015a02bc018802500e610942464033806615d42d286c100ea0302019c009003e030c13640238012008c195402d803e0372014c01f01ba000437b817f00de493a00cc01f0032009e06180bd00d6004a004c0090047007c05e4009813a008c0e4802d0052000417f8009006e00ec01980272682071c1eb83a1184e493c37b8115016a0852013c0010046072417f803b004e00ce3d988ea8063032437a8064804f008c00081c9004e007c016803b033a0bfc08a80e70e4e049420c802f8bf2066c0334027804e17042ec85d3022a1654033402d805e0274011800103920bfc15582c3046a00241818037007600cc08a80f7005a00d40a08030806b072402f80348063040c0a781250132028c21d80cf0bea00c4040876f0efe0f0c74b8779242a123c04f4033804600040e482ff0329008e04e80228053000400f80328047055c01c8009003e002c0db81b1002643e405c8023023e00a42f18051007e424c24640298dee0124074402380020bfc0d8801f005203f401f85dd0dee012404d854d0192008a01fc00105fe007c0db90f90bc60144178848d084a4e2c064872480734ed40804009801200be01385c1276a0242013c09d00f9007e04e803900f2273400f804502de08542ec803f003e01ac341801a8047110c21184450e49007e0208023004e007c01782f7008601e437986c700b2080427286470089010e0138023005e0bdc00f8079010a1bcc363805904020e5c272821500b9009e03c80230de623ac0ee8054803f008c00f802700f1007e03c802302ae40fc178805b025e00dc034827d003d009e37981dd2549008e03c804300c2176401f802f0046052c06a89cd004e12c444740278036052c01380a50151008e015802280c301e401f86f30bb2273407980fb13ad010e03c801f803e43e201bc09d006d010601f8078806f010401b800100760d548de80150175010602083c5000200dc01d83550f7247640dd894c808303ac01bc00100822ddc04e80368083027400180010df246ec69891bc800700e406e803b017a000a01bc2a5006e4eba019d0c301d500462e981150bb2175c05e84970115001e020806101561704008800713c5004603689e0800f00cc0368043000e00444d092dd137a1b5405e80610dd212cc4ed90b725de214c1c5883f20a6271c0588086802301b4021806100c6067a003c077006601b40218011017a020c12d85c113c2278c4ed89c7216e02e41e2876513ce060c4538007117d021e06689e88107170403b8033017a0184375830f00da010c39d80b913c2278c4ed89e7096642dc36888530eca4bbc41f88b50716001c40a80cd135a03b41b9407793da1d14030406d80c2171c055406193e201dc4f8806113ca1d4c0624033806601b402140718192029a036c03f0129018e96e8001016e025c030c5e50291017e38b8de2806b075c05340338106171404a402f8002010c2ef85c700c1007e00f802f0bca01e2017c01f00f202542e3808e803f007c3aa8148803f0f4c1ea814900e2018c01f808700be095c2f08035092e00e437985df0bb200cc00f802f0e3e192431a806d0c0a0382002c0b3000900fe34c803e8017002c00240d381a60012078c10500090046008800481df0b6c0024017802e0012068c0d10009021e34c808681d710b400240138026001204ac6990129039e354800481bb044c00240db9fa2001206cc13100090336487800480e31a6403840cb8ca20012064c64b0009031e1588004818719dc00240bd8cea001205cc6710009029e35580048127029c2f280b90c72024a053c9ad014e0b6c55c40b9817e017c2e68188816719d400540a7807e029a04cc7511aed024642580da807f18e401c8004806f02e4048400b813a002a010c71d0131001600285cd013a0252003c39b0179001600285df000d00160108115006e001c08a802101663024379800502a200fa059c7530041021e2f28004806f17940fc8639000d00be01b830f0dde007c0438035005e079405940c1840204aa05fc2a500330064171404d8bfe02fc06085df009a151408686ab000d013602680c1817e033400380c10e361362060cded23f2462205fc71d02ba06dc0d682a4817700cc03c403f807e2afa034c24300d102d67ff80b4817302dc0db8112816f02dc4f240438086278205ac917056d010e03b809500ee010c4ea86771342094c04b807713c627c40208675016a276c37a90b713d2048442a406193e202ac020404380ee27c402080ab00ee025403b89f113aa02e433a80b513b61be437a804313d2181c34685bd13ba46cc03088b28173025c03bc077008204f40a44077817227b40a48753008101be03b806f0a8e053205cc6f3016b275405c89ad016a279401f80408173010405a89e50e9205444f840b58b9619d44ed804113ba171c4f0801113aa19c44f386050da2048c977873513c622942df89f10d2601868b6821e8033173437e81150e82018437980190df6300c05a86dd0bb217845f28bb50afa0942030c6f30122)) (q (ReplayFast.packedGroup 4 0x24005801f013a000c0b980bd0036023c10a80090016007c002809d000605cc0278119017a1dac00d81bb037a023c1be8037017218fc0068179270a347c08d86f5091a153c43180d90056024c2738057149e2cac5998b2d020e2c92006c009013a00bc23b40058c720012005c01f004d00260d58003803e030c004801f0006002c006800101de01ac31c8011001e0b5a008c01100050036001800d002306dc03f400d8022002c001800d0c7201aa008c0010006002407280a105a61df41c8400d8016000c0088015001a004c0058001000601ac00886f7230212a42e982d300fe0ed400f80ef0cd61ef401b85dd07d5004600f800d01de014c0088013803e00dc10a8021014d004600f80ef00a60004001801100d60b4c03f827f001a0024044803706120cc400480470bda17e40e183c080230004001806b2186024a006c0030016007c077800100d618e400680bd0039002e00f80048007027400180090016223c07980890002467c04e801f006e00441ad835d0096029c00b80210192035c54d8045052e034c1eb810a80230024000801f061a10440658202801702740008009003e016c008800b01c649a493983071c0a032c85e400b80222734000919f0016007c008809d00b60004004803701a20134860927301b6037c54d82968023) (q (ReplayFast.packedGroup 1 0x13c1be800502be03c400a804901b6061c0639124800b002c00f8003009e0df404e8173006e06f405e801b00f6001414c807101260a2c41e80a6800b) (ReplayFast.packedGroup 0 0xe000400592dd0016027405f800b000605c4169801f006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33580 : (runProg 6 (evenMask 217) (s33580,get4 s33580 0) p33580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h111 h118 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33580 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,(R Z4851 u78 78),Z914,Z914⟩,⟨Z1761,(R (R Z5643 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2493,Z7098,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,Z5147,Z1134,Z1134⟩,⟨Z1984,Z5770,Z1984,Z1984⟩,⟨(R u118 (R u117 Z2788 117) 118),(R Z7266 u104 104),(R u118 (R u117 Z2788 117) 118),(R u118 (R u117 Z2788 117) 118)⟩⟩,⟨⟨(R u65 Z427 65),Z4226,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R (R Z5344 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z6748,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3039 121),Z7449,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z658,Z4606,Z658,Z658⟩,⟨(R (R Z1495 u85 85) u125 125),Z5558,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨Z2353,Z6892,Z2353,Z2353⟩,⟨Z3384,Z7683,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z4882 u78 78),Z967,Z967⟩,⟨Z1813,Z5662,Z1813,Z1813⟩,⟨Z2635,Z7129,Z2635,Z2635⟩⟩,⟨⟨Z254,Z3875,Z254,Z254⟩,⟨Z1186,(R (R Z5209 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2052,Z5837,Z2052,Z2052⟩,⟨(R u64 Z2877 64),Z7328,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z491 u78 78),Z4368,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1363,(R (R Z5418 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,⟨(R (R Z3100 u122 122) u128 128),Z7502,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨Z676,(R (R (R Z4755 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨Z1531,(R (R Z5595 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2375,Z6934,Z2375,Z2375⟩,⟨Z3441,Z7739,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z5691,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z7179,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z322 79),(R Z3984 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1234 u96 96),(R (R Z5244 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),Z6013,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7353,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4450 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2272,Z6821,Z2272,Z2272⟩,⟨(R u111 Z3256 111),Z7580,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4796 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5611 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7004,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3527,(R Z7803 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5114,Z1088,Z1088⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨Z2717,Z7228,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4140 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5284,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,Z6718,Z2166,Z2166⟩,⟨(R u57 Z3001 57),Z7414,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4482,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1442 u96 96),(R (R Z5517 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2294,Z6846,Z2294,Z2294⟩,⟨Z3331,Z7645,Z3331,Z3331⟩⟩,⟨⟨Z864,(R (R (R Z4829 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨(R u65 Z1694 65),(R (R Z5627 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7064,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z4860 u78 78),Z926,Z926⟩,⟨Z1765,(R (R Z5647 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2560,Z7109,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,Z5162,Z1146,Z1146⟩,⟨(R Z2003 u47 47),Z5787,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2809 53),(R Z7281 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R (R Z4262 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1338 u122 122),(R (R Z5348 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 Z2220 111),Z6755,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 Z3057 64),Z7457,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z662,Z4633,Z662,Z662⟩,⟨(R (R Z1499 u85 85) u125 125),Z5570,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨Z2357,Z6902,Z2357,Z2357⟩,⟨Z3412,Z7692,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4890 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z5668,Z1817,Z1817⟩,⟨Z2649,Z7135,Z2649,Z2649⟩⟩,⟨⟨(R Z275 u78 78),Z3879,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1209,Z5223,Z1209,Z1209⟩,⟨Z2083,Z5842,Z2083,Z2083⟩,⟨(R u118 Z2898 118),Z7335,(R u118 Z2898 118),(R u118 Z2898 118)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4426 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1372,(R (R Z5433 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2246,Z6785,Z2246,Z2246⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7510,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4766 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5599 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2385,Z6942,Z2385,Z2385⟩,⟨Z3469,(R Z7754 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5081,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5709,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,Z7189,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),Z5250,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6455,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7362,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4459 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1404,Z5492,Z1404,Z1404⟩,⟨Z2279,Z6827,Z2279,Z2279⟩,⟨(R u64 Z3267 64),Z7588,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4802 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u79 Z1593 79),(R (R Z5615 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2435 111),Z7027,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3534,(R Z7821 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3783,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1100 u54 54),(R (R Z5118 u32 32) u96 96),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1939,Z5751,Z1939,Z1939⟩,⟨(R u53 Z2731 53),Z7243,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z384 u104 104),Z4158,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1302,Z5291,Z1302,Z1302⟩,⟨Z2173,Z6722,Z2173,Z2173⟩,⟨(R u57 Z3011 57),(R Z7428 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z607,Z4498,Z607,Z607⟩,⟨(R Z1446 u96 96),Z5521,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2319 u47 47),(R Z6857 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3341,Z7650,Z3341,Z3341⟩⟩,⟨⟨Z879,(R (R (R Z4833 u32 32) u78 78) u96 96),Z879,Z879⟩,⟨Z1718,(R (R Z5631 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u64 Z2466 64),Z7072,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,(R Z4868 u78 78),Z950,Z950⟩,⟨Z1787,(R (R Z5651 u32 32) u96 96),Z1787,Z1787⟩,⟨(R Z2585 u54 54),Z7114,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z228,Z3854,Z228,Z228⟩,⟨Z1161,Z5173,Z1161,Z1161⟩,⟨Z2033,Z5800,Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z7298,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,Z4282,Z461,Z461⟩,⟨Z1344,Z5355,Z1344,Z1344⟩,⟨Z2224,Z6767,Z2224,Z2224⟩,⟨(R u64 Z3071 64),(R Z7468 u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z666,Z4650,Z666,Z666⟩,⟨Z1507,(R (R Z5587 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2361,Z6919,Z2361,Z2361⟩,⟨Z3418,Z7701,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4895 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z5676,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2663 u113 113),Z7148,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1218,(R (R Z5236 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u57 Z2093 57),Z5852,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2918 57),Z7339,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4434 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1377,(R (R Z5437 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2259,Z6791,Z2259,Z2259⟩,⟨Z3158,(R Z7533 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4773 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R Z1551 u78 78),(R (R Z5603 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2396 u78 78),(R Z6976 u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3475,Z7764,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),Z5095,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1877 53),Z5721,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2703,Z7194,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z345 4),(R Z4021 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),Z5261,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2152,Z6515,Z2152,Z2152⟩,⟨(R u57 Z2951 57),(R Z7383 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4464 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),(R (R Z5509 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2284,Z6834,Z2284,Z2284⟩,⟨(R u64 Z3275 64),(R Z7599 u104 104),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4808 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1597,(R (R Z5619 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u111 Z2439 111),(R Z7047 u104 104),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3545,Z7844,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R (R Z5122 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1948 u54 54),Z5757,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u117 Z2780 117) 118),Z7250,(R u118 (R u117 Z2780 117) 118),(R u118 (R u117 Z2780 117) 118)⟩⟩,⟨⟨(R u1 Z395 1),Z4182,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1314,Z5309,Z1314,Z1314⟩,⟨(R Z2183 u122 122),Z6733,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3015 57),Z7435,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4554,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1469,Z5528,Z1469,Z1469⟩,⟨(R u111 Z2325 111),(R Z6869 u104 104),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3355,Z7658,Z3355,Z3355⟩⟩,⟨⟨Z890,(R (R (R Z4837 u32 32) u78 78) u96 96),Z890,Z890⟩,⟨Z1734,(R (R Z5635 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u64 Z2470 64),Z7077,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z4877 u78 78),Z958,Z958⟩,⟨Z1797,Z5657,Z1797,Z1797⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7122 u104 104),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨Z248,Z3866,Z248,Z248⟩,⟨(R (R Z1179 u85 85) u119 119),Z5189,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z2040,Z5819,Z2040,Z2040⟩,⟨Z2859,Z7305,Z2859,Z2859⟩⟩,⟨⟨Z476,(R (R Z4318 u32 32) u96 96),Z476,Z476⟩,⟨Z1351,Z5389,Z1351,Z1351⟩,⟨(R u111 Z2232 111),(R Z6773 u104 104),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3087,Z7479,Z3087,Z3087⟩⟩,⟨⟨Z670,Z4694,Z670,Z670⟩,⟨Z1517,(R (R Z5591 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2365,Z6923,Z2365,Z2365⟩,⟨Z3425,Z7734,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3712,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z4902 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5683,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R Z7161 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R Z306 u15 15),Z3887,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1230 u96 96),(R (R Z5240 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2115 121),Z5860,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2926 57),Z7345,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,(R (R Z4440 u32 32) u96 96),Z546,Z546⟩,⟨Z1389,(R (R Z5441 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2268,Z6810,Z2268,Z2268⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7568,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4779 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1566,(R (R Z5607 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2400 u78 78),Z6994,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3495,(R Z7783 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),Z5107,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),Z5731,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2713,Z7200,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z352 4),Z4122,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),Z5268,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2161,Z6713,Z2161,Z2161⟩,⟨(R u57 Z2955 57),Z7393,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4468 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1430,(R (R Z5513 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2290,Z6841,Z2290,Z2290⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7633,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4824 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R (R Z5623 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7057,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u118 Z1118 118),(R (R Z5126 u32 32) u96 96),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u118 Z1969 118),Z5762,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u117 Z2784 117) 118),Z7255,(R u118 (R u117 Z2784 117) 118),(R u118 (R u117 Z2784 117) 118)⟩⟩,⟨⟨(R u65 Z418 65),Z4206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,(R (R Z5340 u32 32) u96 96),Z1320,Z1320⟩,⟨(R Z2188 u122 122),Z6739,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3029 121),Z7444,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z654,Z4578,Z654,Z654⟩,⟨Z1473,Z5541,Z1473,Z1473⟩,⟨Z2349,Z6879,Z2349,Z2349⟩,⟨Z3375,Z7665,Z3375,Z3375⟩⟩,⟨⟨Z905,(R Z4842 u78 78),Z905,Z905⟩,⟨Z1740,(R (R Z5639 u32 32) u96 96),Z1740,Z1740⟩,⟨(R u64 Z2474 64),Z7085,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z916,(R Z4852 u78 78),Z916,Z916⟩,⟨Z1762,(R (R Z5644 u32 32) u96 96),Z1762,Z1762⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7101 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z181 1),Z3826,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1135,Z5148,Z1135,Z1135⟩,⟨Z1990,Z5772,Z1990,Z1990⟩,⟨(R u118 (R u117 Z2789 117) 118),(R Z7272 u104 104),(R u118 (R u117 Z2789 117) 118),(R u118 (R u117 Z2789 117) 118)⟩⟩,⟨⟨(R u65 Z428 65),Z4238,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R (R Z5345 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2213,Z6749,Z2213,Z2213⟩,⟨(R u121 Z3040 121),Z7451,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z659,Z4626,Z659,Z659⟩,⟨(R Z1496 u125 125),Z5560,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2354,(R Z6895 u104 104),Z2354,Z2354⟩,⟨Z3385,Z7688,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,(R Z4885 u78 78),Z968,Z968⟩,⟨Z1814,Z5663,Z1814,Z1814⟩,⟨Z2639,(R Z7131 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z257,Z3876,Z257,Z257⟩,⟨Z1195,Z5210,Z1195,Z1195⟩,⟨Z2053,Z5838,Z2053,Z2053⟩,⟨Z2878,Z7332,Z2878,Z2878⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4370 u32 32) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1367,Z5424,Z1367,Z1367⟩,⟨Z2243,Z6782,Z2243,Z2243⟩,⟨(R (R Z3101 u122 122) u128 128),Z7504,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z677,(R Z4761 u78 78),Z677,Z677⟩,⟨Z1533,(R (R Z5596 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2377,Z6936,Z2377,Z2377⟩,⟨Z3451,Z7743,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5072,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5692,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,(R Z7182 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z327 79),(R Z3986 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1235,(R (R Z5245 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6125,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z7356 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4454 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z5476,Z1394,Z1394⟩,⟨Z2274,(R Z6823 u104 104),Z2274,Z2274⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7582 u104 104),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4797 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1590,(R (R Z5612 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u111 Z2432 111),Z7005,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3530,(R Z7804 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,(R (R Z5115 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1933,Z5745,Z1933,Z1933⟩,⟨Z2718,(R Z7232 u104 104),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z371 68),Z4142,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1282,Z5285,Z1282,Z1282⟩,⟨Z2167,Z6719,Z2167,Z2167⟩,⟨(R u57 Z3002 57),Z7419,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,Z4486,Z595,Z595⟩,⟨(R Z1443 u96 96),(R (R Z5518 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2295,(R Z6850 u104 104),Z2295,Z2295⟩,⟨Z3333,(R Z7646 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z871,(R (R (R Z4830 u32 32) u78 78) u96 96),Z871,Z871⟩,⟨(R u65 Z1700 65),(R (R Z5628 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2448 111),Z7066,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z4861 u78 78),Z935,Z935⟩,⟨Z1770,(R (R Z5648 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2576,Z7110,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3837,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,Z5164,Z1151,Z1151⟩,⟨(R u111 Z2021 111),Z5794,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2810 53),Z7295,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z446,Z4266,Z446,Z446⟩,⟨(R Z1339 u122 122),(R (R Z5349 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u111 Z2221 111),Z6757,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3062,Z7461,Z3062,Z3062⟩⟩,⟨⟨Z663,Z4634,Z663,Z663⟩,⟨Z1500,Z5571,Z1500,Z1500⟩,⟨Z2358,Z6907,Z2358,Z2358⟩,⟨Z3413,Z7693,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4891 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5669,Z1818,Z1818⟩,⟨Z2659,(R Z7139 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R Z276 u78 78),Z3880,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1211,Z5227,Z1211,Z1211⟩,⟨(R u57 Z2086 57),Z5846,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2910 u104 104) u119 119) u128 128),Z7336,(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z517,(R (R Z4429 u32 32) u96 96),Z517,Z517⟩,⟨Z1374,(R (R Z5434 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2247,(R Z6787 u104 104),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7522,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4769 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R Z1548 u96 96),(R (R Z5600 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2386,Z6961,Z2386,Z2386⟩,⟨Z3470,(R Z7755 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5086,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z5715,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2697,Z7191,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z339 4),(R Z4002 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1251 57),Z5251,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2140,(R Z6469 u104 104),Z2140,Z2140⟩,⟨(R u57 Z2948 57),(R Z7364 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4461 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),Z5493,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2280,Z6829,Z2280,Z2280⟩,⟨(R u64 Z3269 64),(R Z7591 u104 104),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4804 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1594,(R (R Z5616 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7038,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3539,(R Z7833 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1101 u54 54),(R (R Z5119 u32 32) u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1942,Z5752,Z1942,Z1942⟩,⟨(R u53 Z2732 53),Z7244,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z4162,Z387,Z387⟩,⟨Z1310,Z5294,Z1310,Z1310⟩,⟨Z2175,(R Z6725 u104 104),Z2175,Z2175⟩,⟨(R u57 Z3012 57),Z7429,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z609,Z4502,Z609,Z609⟩,⟨Z1447,Z5524,Z1447,Z1447⟩,⟨Z2320,Z6859,Z2320,Z2320⟩,⟨Z3351,(R Z7654 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z882,(R (R (R Z4834 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨Z1724,(R (R Z5632 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2467,Z7073,Z2467,Z2467⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,(R Z4874 u78 78),Z952,Z952⟩,⟨Z1788,(R (R Z5652 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u118 Z2598 118),Z7116,(R u118 Z2598 118),(R u118 Z2598 118)⟩⟩,⟨⟨Z237,Z3860,Z237,Z237⟩,⟨Z1172,Z5174,Z1172,Z1172⟩,⟨Z2034,Z5809,Z2034,Z2034⟩,⟨(R u53 Z2820 53),(R Z7301 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z462,Z4286,Z462,Z462⟩,⟨Z1346,Z5364,Z1346,Z1346⟩,⟨Z2225,Z6768,Z2225,Z2225⟩,⟨Z3072,(R Z7474 u104 104),Z3072,Z3072⟩⟩,⟨⟨Z667,Z4658,Z667,Z667⟩,⟨Z1508,(R (R Z5588 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2362,Z6920,Z2362,Z2362⟩,⟨Z3420,(R Z7719 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3707,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4896 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),Z5677,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2665 u113 113) u119 119),Z7150,(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩⟩,⟨⟨(R Z302 u15 15),Z3884,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1221,(R (R Z5237 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z5855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z7341,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z535,(R (R Z4435 u32 32) u96 96),Z535,Z535⟩,⟨Z1378,(R (R Z5438 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2264,Z6794,Z2264,Z2264⟩,⟨(R u64 Z3170 64),Z7535,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4775 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5604 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2397 u78 78),Z6978,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3489,(R Z7770 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),Z5101,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),Z5722,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2707,(R Z7196 u104 104),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z346 4),(R Z4026 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5263,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,Z6553,Z2154,Z2154⟩,⟨(R u57 Z2952 57),(R Z7384 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4465 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2285,Z6835,Z2285,Z2285⟩,⟨(R u64 Z3276 64),Z7600,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4809 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u79 Z1598 79),(R (R Z5620 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7049,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3792,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u118 Z1115 118),(R (R Z5123 u32 32) u96 96),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R Z1949 u54 54),Z5758,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u118 (R u117 Z2781 117) 118),(R Z7251 u104 104),(R u118 (R u117 Z2781 117) 118),(R u118 (R u117 Z2781 117) 118)⟩⟩,⟨⟨(R u1 Z396 1),Z4190,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1315,(R (R Z5314 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2185 u122 122),Z6736,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3026 121),(R Z7438 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4566,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1470,Z5529,Z1470,Z1470⟩,⟨(R u111 Z2334 111),(R Z6870 u104 104),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3357,(R Z7661 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z895,(R Z4838 u78 78),Z895,Z895⟩,⟨Z1735,(R (R Z5636 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u64 Z2471 64),Z7078,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z4878 u78 78),Z961,Z961⟩,⟨Z1803,Z5659,Z1803,Z1803⟩,⟨Z2613,Z7123,Z2613,Z2613⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨(R Z1180 u119 119),Z5191,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2042,Z5821,Z2042,Z2042⟩,⟨(R u64 Z2868 64),Z7316,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z482,(R (R Z4320 u32 32) u96 96),Z482,Z482⟩,⟨Z1353,Z5401,Z1353,Z1353⟩,⟨(R u111 Z2233 111),Z6774,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3088,Z7484,Z3088,Z3088⟩⟩,⟨⟨Z671,Z4714,Z671,Z671⟩,⟨Z1518,(R (R Z5592 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2366,(R Z6926 u104 104),Z2366,Z2366⟩,⟨Z3427,(R Z7735 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3713,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4903 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z5684,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z7163,Z2671,Z2671⟩⟩,⟨⟨Z310,(R (R Z3923 u32 32) u96 96),Z310,Z310⟩,⟨Z1231,(R (R Z5241 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2117 121),Z5861,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2927 57),(R Z7347 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4442 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,(R (R Z5442 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2269,Z6818,Z2269,Z2269⟩,⟨Z3211,Z7570,Z3211,Z3211⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4780 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1568,(R (R Z5608 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u111 Z2428 111),(R Z6995 u104 104),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3498,(R Z7785 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,Z5108,Z1076,Z1076⟩,⟨(R u53 Z1891 53),Z5734,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2714,Z7205,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z353 4),Z4126,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),Z5274,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2162,Z6714,Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R Z7405 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4470,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,(R (R Z5514 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2291,(R Z6842 u104 104),Z2291,Z2291⟩,⟨Z3317,(R Z7637 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5624 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2444 111),Z7058,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u118 Z1122 118),Z5134,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u118 Z1970 118),Z5764,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R u117 Z2785 117) 118),(R Z7259 u104 104),(R u118 (R u117 Z2785 117) 118),(R u118 (R u117 Z2785 117) 118)⟩⟩,⟨⟨(R u65 Z421 65),Z4214,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R (R Z5341 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2189,(R Z6742 u104 104),Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z7445,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z655,Z4586,Z655,Z655⟩,⟨Z1474,Z5544,Z1474,Z1474⟩,⟨Z2350,Z6886,Z2350,Z2350⟩,⟨Z3376,(R Z7673 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z908,(R Z4845 u78 78),Z908,Z908⟩,⟨Z1743,(R (R Z5640 u32 32) u96 96),Z1743,Z1743⟩,⟨(R Z2476 u47 47),Z7086,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3625,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z4855 u78 78),Z917,Z917⟩,⟨Z1763,(R (R Z5645 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7107,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z182 1),Z3830,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1137,Z5154,Z1137,Z1137⟩,⟨(R Z1998 u47 47),Z5773,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2807 53),(R Z7278 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u122 122),(R (R Z5346 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2215 u47 47),Z6753,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3041 121),(R Z7455 u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z660,Z4628,Z660,Z660⟩,⟨(R (R Z1497 u85 85) u125 125),Z5565,(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨Z2355,Z6897,Z2355,Z2355⟩,⟨Z3386,Z7689,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z4887 u78 78),Z969,Z969⟩,⟨Z1815,Z5664,Z1815,Z1815⟩,⟨Z2647,Z7132,Z2647,Z2647⟩⟩,⟨⟨Z264,Z3877,Z264,Z264⟩,⟨(R Z1207 u32 32),Z5215,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨(R u64 Z2879 64),Z7333,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z493,(R (R Z4372 u32 32) u96 96),Z493,Z493⟩,⟨Z1368,(R (R Z5431 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2244,Z6783,Z2244,Z2244⟩,⟨(R Z3102 u122 122),(R Z7506 u104 104),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z678,(R Z4764 u78 78),Z678,Z678⟩,⟨Z1535,(R (R Z5597 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2379,(R Z6940 u104 104),Z2379,Z2379⟩,⟨Z3456,Z7744,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5074,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z5704,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z7184,Z2690,Z2690⟩⟩,⟨⟨Z330,(R Z3988 u78 78),Z330,Z330⟩,⟨(R u57 Z1239 57),(R (R Z5246 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6129,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7357,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4456 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z5478,Z1396,Z1396⟩,⟨Z2276,Z6824,Z2276,Z2276⟩,⟨(R u64 Z3265 64),Z7584,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4798 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u79 Z1591 79),(R (R Z5613 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2433 111),(R Z7022 u104 104),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3531,(R Z7806 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,(R (R Z5116 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1935,Z5746,Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z7238,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4150,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z5288,Z1288,Z1288⟩,⟨Z2169,Z6720,Z2169,Z2169⟩,⟨(R u57 Z3003 57),Z7424,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨Z1444,(R (R Z5519 u32 32) u96 96),Z1444,Z1444⟩,⟨(R Z2316 u47 47),Z6851,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3337,Z7647,Z3337,Z3337⟩⟩,⟨⟨Z873,(R (R (R Z4831 u32 32) u78 78) u96 96),Z873,Z873⟩,⟨(R (R Z1706 u101 101) u113 113),(R (R Z5629 u32 32) u96 96),(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨Z2454,Z7070,Z2454,Z2454⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z4864 u78 78),Z938,Z938⟩,⟨Z1776,(R (R Z5649 u32 32) u96 96),Z1776,Z1776⟩,⟨(R Z2581 u54 54),(R Z7112 u104 104),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,Z5168,Z1155,Z1155⟩,⟨(R (R (R Z2026 u101 101) u104 104) u119 119),Z5795,(R (R (R Z2026 u101 101) u104 104) u119 119),(R (R (R Z2026 u101 101) u104 104) u119 119)⟩,⟨(R u53 Z2817 53),Z7296,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z453,Z4274,Z453,Z453⟩,⟨(R Z1340 u122 122),(R (R Z5350 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u111 Z2222 111),Z6760,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3069 64),(R Z7462 u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z664,Z4635,Z664,Z664⟩,⟨Z1505,Z5576,Z1505,Z1505⟩,⟨Z2359,Z6913,Z2359,Z2359⟩,⟨Z3415,(R Z7699 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4892 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5670,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2660 u113 113) u119 119),Z7140,(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩⟩,⟨⟨(R Z279 u78 78),Z3881,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1212,Z5228,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z5848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),(R Z7337 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4430 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1375,(R (R Z5435 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2248,Z6788,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7525 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5601 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2388,Z6967,Z2388,Z2388⟩,⟨Z3471,(R Z7757 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,Z5088,Z1018,Z1018⟩,⟨(R Z1865 u104 104),Z5716,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2700,Z7192,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z340 4),(R Z4010 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),Z5254,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2149,(R Z6471 u104 104),Z2149,Z2149⟩,⟨(R u57 Z2949 57),Z7365,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4462 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1417 u32 32),Z5501,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2281,Z6830,Z2281,Z2281⟩,⟨(R u64 Z3270 64),Z7592,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4805 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1595 79),(R (R Z5617 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7042,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3540,(R Z7835 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1102 u54 54),(R (R Z5120 u32 32) u96 96),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z1945 u54 54),Z5753,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u53 Z2735 53),Z7248,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4166,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,Z5296,Z1311,Z1311⟩,⟨Z2177,Z6727,Z2177,Z2177⟩,⟨(R u57 Z3013 57),Z7430,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4514,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1450,Z5525,Z1450,Z1450⟩,⟨(R Z2321 u47 47),Z6861,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3352,Z7655,Z3352,Z3352⟩⟩,⟨⟨Z885,(R (R (R Z4835 u32 32) u78 78) u96 96),Z885,Z885⟩,⟨Z1726,(R (R Z5633 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u64 Z2468 64),Z7075,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R Z4875 u78 78),Z954,Z954⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R u118 Z2599 118),Z7118,(R u118 Z2599 118),(R u118 Z2599 118)⟩⟩,⟨⟨Z242,Z3861,Z242,Z242⟩,⟨(R (R Z1177 u85 85) u119 119),Z5176,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z2036,Z5813,Z2036,Z2036⟩,⟨(R u53 Z2821 53),Z7302,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,Z4290,Z464,Z464⟩,⟨Z1347,Z5372,Z1347,Z1347⟩,⟨(R u111 Z2226 111),Z6769,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3076,(R Z7475 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z668,Z4682,Z668,Z668⟩,⟨Z1509,(R (R Z5589 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2363,Z6921,Z2363,Z2363⟩,⟨Z3422,(R Z7721 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3708,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4898 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5680,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z7158 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z303 u15 15),Z3885,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1224,(R (R Z5238 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u57 Z2097 57),Z5856,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2921 57),Z7343,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4436 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1387,(R (R Z5439 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2266,(R Z6800 u104 104),Z2266,Z2266⟩,⟨(R Z3183 u54 54),Z7542,(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4776 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1553,(R (R Z5605 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2398 u78 78),Z6982,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3491,Z7772,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1033 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1881 53),Z5724,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2709,Z7197,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z347 4),(R Z4034 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5266,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,(R Z6657 u104 104),Z2157,Z2157⟩,⟨(R u57 Z2953 57),(R Z7386 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4466 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1424,(R (R Z5511 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2287,Z6839,Z2287,Z2287⟩,⟨(R u64 Z3278 64),Z7601,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u79 Z1599 79),(R (R Z5621 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2441 111),Z7053,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,(R (R Z5124 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z1950 u54 54),Z5760,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u117 Z2782 117) 118),Z7252,(R u118 (R u117 Z2782 117) 118),(R u118 (R u117 Z2782 117) 118)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4202 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R Z5327 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2186 u122 122),Z6737,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3027 121),Z7439,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4570,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1471,Z5535,Z1471,Z1471⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z6872 u104 104),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3359,Z7662,Z3359,Z3359⟩⟩,⟨⟨Z899,(R Z4839 u78 78),Z899,Z899⟩,⟨Z1736,(R (R Z5637 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2472,Z7080,Z2472,Z2472⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,(R Z4879 u78 78),Z964,Z964⟩,⟨Z1805,Z5660,Z1805,Z1805⟩,⟨Z2623,Z7124,Z2623,Z2623⟩⟩,⟨⟨Z250,Z3873,Z250,Z250⟩,⟨(R (R Z1181 u85 85) u119 119),(R (R Z5195 u32 32) u96 96),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z2044,Z5824,Z2044,Z2044⟩,⟨Z2869,Z7320,Z2869,Z2869⟩⟩,⟨⟨(R Z487 u78 78),Z4344,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1355,Z5414,Z1355,Z1355⟩,⟨(R u111 Z2234 111),Z6775,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3098,Z7490,Z3098,Z3098⟩⟩,⟨⟨Z672,Z4726,Z672,Z672⟩,⟨Z1519,(R (R Z5593 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2367,Z6927,Z2367,Z2367⟩,⟨Z3428,Z7736,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z5058,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5685,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,Z7168,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z315 79),(R Z3978 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1232 u96 96),(R (R Z5242 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2119 121),Z5865,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2928 57),Z7348,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4444 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,Z5446,Z1391,Z1391⟩,⟨Z2270,Z6819,Z2270,Z2270⟩,⟨(R u64 Z3216 64),(R Z7572 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1571,(R (R Z5609 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u111 Z2429 111),Z6996,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3501,Z7787,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1082,Z5112,Z1082,Z1082⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨Z2715,(R Z7221 u104 104),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4137 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z5281,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2163,Z6715,Z2163,Z2163⟩,⟨Z2999,Z7407,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),Z4474,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,(R (R Z5515 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2292,Z6843,Z2292,Z2292⟩,⟨Z3321,Z7643,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,(R (R Z5625 u32 32) u96 96),Z1680,Z1680⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7059,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3569⟩⟩,⟨⟨⟨Z175,Z3808,Z175,Z175⟩,⟨(R Z1123 u85 85),Z5140,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R Z1972 u101 101) u104 104),Z5766,(R (R Z1972 u101 101) u104 104),(R (R Z1972 u101 101) u104 104)⟩,⟨(R u118 (R u117 Z2786 117) 118),Z7260,(R u118 (R u117 Z2786 117) 118),(R u118 (R u117 Z2786 117) 118)⟩⟩,⟨⟨(R u65 Z422 65),Z4218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,(R (R Z5342 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2198,Z6744,Z2198,Z2198⟩,⟨(R u121 Z3037 121),(R Z7447 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z656,Z4590,Z656,Z656⟩,⟨Z1476,Z5555,Z1476,Z1476⟩,⟨Z2351,Z6888,Z2351,Z2351⟩,⟨Z3380,(R Z7674 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z911,(R Z4847 u78 78),Z911,Z911⟩,⟨Z1755,(R (R Z5641 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u111 Z2481 111),(R Z7089 u104 104),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,(R Z4859 u78 78),Z922,Z922⟩,⟨Z1764,(R (R Z5646 u32 32) u96 96),Z1764,Z1764⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7108,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3833,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1143,Z5156,Z1143,Z1143⟩,⟨(R Z2001 u47 47),Z5785,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2808 53),(R Z7279 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4250,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u122 122),(R (R Z5347 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u111 Z2216 111),Z6754,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3052,Z7456,Z3052,Z3052⟩⟩,⟨⟨Z661,Z4630,Z661,Z661⟩,⟨(R (R Z1498 u85 85) u125 125),Z5568,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨Z2356,Z6901,Z2356,Z2356⟩,⟨Z3390,(R Z7691 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z4889 u78 78),Z970,Z970⟩,⟨Z1816,Z5665,Z1816,Z1816⟩,⟨Z2648,Z7133,Z2648,Z2648⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨(R Z1208 u32 32),(R (R Z5222 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z5841,Z2056,Z2056⟩,⟨(R Z2882 u54 54),Z7334,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4422 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1370,(R (R Z5432 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2245,Z6784,Z2245,Z2245⟩,⟨(R (R Z3104 u122 122) u128 128),Z7508,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4765 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1544,(R (R Z5598 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2380,Z6941,Z2380,Z2380⟩,⟨Z3458,(R Z7748 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5708,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2692,Z7188,Z2692,Z2692⟩⟩,⟨⟨Z334,(R (R (R Z3998 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨(R u57 Z1242 57),Z5247,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6453,Z2131,Z2131⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z7358,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4458 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,Z5490,Z1398,Z1398⟩,⟨Z2278,Z6825,Z2278,Z2278⟩,⟨(R u64 Z3266 64),Z7586,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1592,(R (R Z5614 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z7023 u104 104),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3533,Z7810,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1098 u54 54),(R (R Z5117 u32 32) u96 96),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1937,Z5749,Z1937,Z1937⟩,⟨(R u53 Z2729 53),(R Z7242 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4154,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1296,Z5290,Z1296,Z1296⟩,⟨Z2171,Z6721,Z2171,Z2171⟩,⟨(R u57 Z3010 57),Z7425,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z605,Z4494,Z605,Z605⟩,⟨(R Z1445 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2318 u47 47),Z6852,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3339,Z7648,Z3339,Z3339⟩⟩,⟨⟨Z877,(R (R (R Z4832 u32 32) u78 78) u96 96),Z877,Z877⟩,⟨Z1712,(R (R Z5630 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2465,Z7071,Z2465,Z2465⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R Z4866 u78 78),Z941,Z941⟩,⟨Z1782,(R (R Z5650 u32 32) u96 96),Z1782,Z1782⟩,⟨(R Z2582 u54 54),Z7113,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R (R Z225 u85 85) u101 101),Z3840,(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨Z1160,Z5169,Z1160,Z1160⟩,⟨Z2032,Z5798,Z2032,Z2032⟩,⟨(R u53 Z2818 53),Z7297,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨Z1341,(R (R Z5351 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2223,Z6764,Z2223,Z2223⟩,⟨(R u64 Z3070 64),Z7464,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z665,Z4638,Z665,Z665⟩,⟨Z1506,Z5583,Z1506,Z1506⟩,⟨Z2360,Z6917,Z2360,Z2360⟩,⟨Z3417,Z7700,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨(R u4 Z980 4),(R Z4894 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5671,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2661 u113 113) u119 119),Z7141,(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩⟩,⟨⟨(R Z280 u78 78),Z3882,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1215,(R (R Z5235 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u57 Z2091 57),Z5849,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2917 57),Z7338,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4432 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1376,(R (R Z5436 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2254,Z6789,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7527,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4772 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2391,Z6972,Z2391,Z2391⟩,⟨Z3472,Z7759,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5089 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z5717,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,Z7193,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z341 4),(R Z4014 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),Z5257,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,Z6493,Z2151,Z2151⟩,⟨(R u57 Z2950 57),Z7366,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4463 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1418,Z5505,Z1418,Z1418⟩,⟨Z2282,(R Z6833 u104 104),Z2282,Z2282⟩,⟨(R u64 Z3272 64),Z7593,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4806 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u79 Z1596 79),(R (R Z5618 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u111 Z2438 111),Z7043,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3543,(R Z7838 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,(R (R Z5121 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1947 u54 54),Z5755,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R u53 Z2736 53) u54 54),Z7249,(R (R u53 Z2736 53) u54 54),(R (R u53 Z2736 53) u54 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4178,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z5297,Z1313,Z1313⟩,⟨Z2180,Z6732,Z2180,Z2180⟩,⟨(R u57 Z3014 57),Z7432,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4522,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1458,Z5526,Z1458,Z1458⟩,⟨(R u111 Z2322 111),Z6865,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3353,Z7656,Z3353,Z3353⟩⟩,⟨⟨Z888,(R (R (R Z4836 u32 32) u78 78) u96 96),Z888,Z888⟩,⟨Z1729,(R (R Z5634 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2469,(R Z7076 u104 104),Z2469,Z2469⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R Z4876 u78 78),Z956,Z956⟩,⟨Z1790,Z5655,Z1790,Z1790⟩,⟨Z2602,Z7119,Z2602,Z2602⟩⟩,⟨⟨Z243,Z3862,Z243,Z243⟩,⟨(R (R Z1178 u85 85) u119 119),Z5177,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z2038,Z5815,Z2038,Z2038⟩,⟨(R u53 Z2822 53),Z7303,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z466,Z4302,Z466,Z466⟩,⟨Z1349,Z5381,Z1349,Z1349⟩,⟨(R u111 Z2228 111),Z6770,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3086,(R Z7477 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨Z1510,(R (R Z5590 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2364,Z6922,Z2364,Z2364⟩,⟨Z3424,Z7733,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3710,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z4901 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5682,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R Z7159 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨(R Z1229 u96 96),(R (R Z5239 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2112 121),Z5859,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),Z7344,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z543,(R (R Z4438 u32 32) u96 96),Z543,Z543⟩,⟨Z1388,(R (R Z5440 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2267,Z6809,Z2267,Z2267⟩,⟨(R u118 Z3204 118),(R Z7553 u104 104),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4777 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1564,(R (R Z5606 u32 32) u96 96),Z1564,Z1564⟩,⟨(R Z2399 u78 78),Z6992,(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3493,(R Z7782 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5103,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),Z5730,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2710,Z7198,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z351 4),(R Z4038 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5267,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2159,(R Z6659 u104 104),Z2159,Z2159⟩,⟨(R u57 Z2954 57),Z7388,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4467 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1429,(R (R Z5512 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2289,Z6840,Z2289,Z2289⟩,⟨(R u64 Z3281 64),(R Z7619 u104 104),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4819 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1601 u96 96),(R (R Z5622 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7056,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u118 Z1117 118),(R (R Z5125 u32 32) u96 96),(R u118 Z1117 118),(R u118 Z1117 118)⟩,⟨Z1968,Z5761,Z1968,Z1968⟩,⟨(R u118 (R u117 Z2783 117) 118),Z7253,(R u118 (R u117 Z2783 117) 118),(R u118 (R u117 Z2783 117) 118)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4204 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z5338,Z1317,Z1317⟩,⟨(R Z2187 u122 122),Z6738,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3028 121),Z7440,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z653,Z4574,Z653,Z653⟩,⟨Z1472,Z5538,Z1472,Z1472⟩,⟨Z2348,Z6874,Z2348,Z2348⟩,⟨Z3373,Z7663,Z3373,Z3373⟩⟩,⟨⟨Z901,(R Z4841 u78 78),Z901,Z901⟩,⟨Z1738,(R (R Z5638 u32 32) u96 96),Z1738,Z1738⟩,⟨(R u64 Z2473 64),Z7083,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R Z4881 u78 78),Z966,Z966⟩,⟨Z1808,Z5661,Z1808,Z1808⟩,⟨Z2634,Z7128,Z2634,Z2634⟩⟩,⟨⟨Z251,Z3874,Z251,Z251⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨Z2047,Z5834,Z2047,Z2047⟩,⟨(R u64 Z2876 64),Z7323,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4364,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1358,Z5416,Z1358,Z1358⟩,⟨Z2239,Z6779,Z2239,Z2239⟩,⟨(R (R Z3099 u122 122) u128 128),Z7493,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨Z675,(R Z4753 u78 78),Z675,Z675⟩,⟨Z1520,(R (R Z5594 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2368,Z6928,Z2368,Z2368⟩,⟨Z3430,Z7737,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z5059,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5689,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z7178,Z2677,Z2677⟩⟩,⟨⟨Z317,(R Z3982 u78 78),Z317,Z317⟩,⟨(R Z1233 u96 96),(R (R Z5243 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2121 121),Z5866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),Z7349,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4446 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨Z2271,Z6820,Z2271,Z2271⟩,⟨(R Z3237 u47 47),Z7574,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4789 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5610 u32 32) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 Z2430 111),Z6997,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3503,Z7792,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,Z5113,Z1087,Z1087⟩,⟨Z1929,Z5737,Z1929,Z1929⟩,⟨Z2716,Z7223,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4138 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5282,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z6716,Z2164,Z2164⟩,⟨(R u57 Z3000 57),Z7412,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4478,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1441 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2293,Z6844,Z2293,Z2293⟩,⟨Z3323,Z7644,Z3323,Z3323⟩⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R (R Z4828 u32 32) u78 78) u96 96),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨(R u65 Z1689 65),(R (R Z5626 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z7062 u104 104),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,Z5141,Z1129,Z1129⟩,⟨Z1977,Z5767,Z1977,Z1977⟩,⟨(R u118 (R u117 Z2787 117) 118),Z7261,(R u118 (R u117 Z2787 117) 118),(R u118 (R u117 Z2787 117) 118)⟩⟩,⟨⟨(R u65 Z424 65),Z4222,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R (R Z5343 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2210 u47 47),Z6746,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3038 121),Z7448,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z657,Z4598,Z657,Z657⟩,⟨Z1479,Z5556,Z1479,Z1479⟩,⟨Z2352,Z6889,Z2352,Z2352⟩,⟨Z3382,(R Z7676 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z913,(R Z4848 u78 78),Z913,Z913⟩,⟨Z1760,(R (R Z5642 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u111 Z2487 111),Z7091,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33580 ok33580)

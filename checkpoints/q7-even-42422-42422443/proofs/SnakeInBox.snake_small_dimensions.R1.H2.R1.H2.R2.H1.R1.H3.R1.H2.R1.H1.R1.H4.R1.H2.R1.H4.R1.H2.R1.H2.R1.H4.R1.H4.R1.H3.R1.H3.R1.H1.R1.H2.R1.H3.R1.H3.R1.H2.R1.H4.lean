import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s36128 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 1144016568389681180) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1130517865746268182) (lf 1630279) (lf 1630279)) (node (lf 15101272225) (lf 7010456384819777716246) (lf 15101272225) (lf 15101272225))) (node (node (lf 1646745) (lf 3375457) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 1513271052884049936) (lf 6051171644292049518604) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 925805) (lf 6936804518712649908250) (lf 925805) (lf 925805))) (node (node (lf 10134659219) (lf 11678031918) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 9371954890327439704108) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 7969822179145682452492) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007253) (lf 6936804524210208047140) (lf 2007253) (lf 2007253))) (node (node (lf 10404224881745549475850) (lf 954865384510095418) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224227823600260169882) (lf 1008926169741606966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187843141784) (lf 5682272796012252938260) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9408965512754617893054) (lf 7969876248729490063420) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597573) (lf 3309881) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 1144037459110920220) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 1130522264463933472) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 8191102048734865047574) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3457387) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 131955757547606) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (node (lf 2089199) (lf 999920073890840602) (lf 2089199) (lf 2089199))) (node (node (lf 83418980840616371656237060) (lf 14362001415) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638441930803) (lf 7822257252446690033710) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110881943) (lf 6051198666989325418510) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 7969840207837843128358) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477269) (lf 1144040758115811430) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685058221) (lf 8855446063959214129210) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051418) (lf 7674539170375017906196) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 3020251147) (lf 98967723868206) (lf 3020251147) (lf 3020251147)) (node (lf 15638077641) (lf 138003474743352) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 990896381692985366) (lf 1908841) (lf 1908841))) (node (node (lf 1215997189231337478) (lf 3187075) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11879702697) (lf 139654083887216) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610133) (lf 6789095450437302304780) (lf 64327403610133) (lf 64327403610133)) (node (lf 974965) (lf 7969786161343779700768) (lf 974965) (lf 974965))) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119913) (lf 8855473078959908634670) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 990876589946519566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 7231970450385677025328) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2617548835) (lf 94561624227868) (lf 2617548835) (lf 2617548835)) (node (lf 1564861) (lf 8486511197877514797142) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 8560009907512451268628) (lf 15101321431) (lf 15101321431)) (lf 3178773))) (node (node (node (lf 335897) (lf 3490133) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651596) (lf 123157382692916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027382927) (lf 120959030550590) (lf 14027382927) (lf 14027382927)) (node (lf 9150666052579047833768) (lf 7674566195271317061658) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10805715087) (lf 229383) (lf 10805715087) (lf 10805715087)) (node (lf 3691405347) (lf 9150395803058917769260) (lf 3691405347) (lf 3691405347)) (node (lf 119311307415701) (lf 7969714092754625363980) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 7969849211738563002400) (lf 2023635) (lf 2023635))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455804051498) (lf 8265123228703135580212) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764553) (lf 990888684574605326) (lf 119311441764553) (lf 119311441764553)) (node (lf 208914994790460) (lf 7010609525898806263864) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99517413499043) (lf 98959670804508) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 1130506869958737932) (lf 5033746499) (lf 5033746499)) (node (lf 15101321437) (lf 990893083023835156) (lf 15101321437) (lf 15101321437)) (lf 3244321)))) (node (node (node (node (lf 286727) (lf 3244337) (lf 286727) (lf 286727)) (node (lf 1035923583082487942) (lf 1080980466318344220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12027736550504451858438) (lf 1130506870898262042) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811075) (lf 6789122477532624715798) (lf 811075) (lf 811075))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 136351925076026) (lf 34637770711055) (lf 34637770711055)) (node (lf 1843409) (lf 7010402336126691033100) (lf 1843409) (lf 1843409)) (node (lf 7584211047) (lf 7231970438291049119770) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 12080021511) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 7822230230848925761582) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470487) (lf 7969840193544191967244) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523817079) (lf 7969840206738331500580) (lf 8523817079) (lf 8523817079))) (node (node (lf 119857170497674) (lf 1116994971095728186) (lf 119857170497674) (lf 119857170497674)) (node (lf 4094124085) (lf 1117019159478976566) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 6936651393026784149524) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712081633) (lf 7969930291925018607676) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 95669054717996) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 972867686110003236) (lf 7047028805) (lf 7047028805)) (node (lf 135805726957799) (lf 8191147084731138834454) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 24740957888523) (lf 3441009) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 126458467762266) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 6789140497428692369440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 15033475168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 7896161322331974303790) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631495) (lf 7305577264003856629774) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371723990) (lf 7674701309857208188966) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478020865789331144716) (lf 12080021532) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705591) (lf 9371909876321398472788) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 8559982885914686996500) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 990910679236673616) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3227975) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 117659421818926) (lf 12550774955) (lf 12550774955)) (node (lf 1486237360089219082) (lf 1130511271226540092) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 13282160193960348811304) (lf 990906277297782806) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 6862972516317008347180) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974708232082422267924) (lf 7674539165976971395084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 6936804522011184791584) (lf 974947) (lf 974947))) (node (node (lf 117657878806662) (lf 17046757502) (lf 117657878806662) (lf 117657878806662)) (node (lf 11511308765289616048152) (lf 1144013269854765108) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348809) (lf 7674566188674247294990) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641238745) (lf 990895283926171696) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013838499) (lf 981879282806915100) (lf 12013838499) (lf 12013838499)) (node (lf 1564849) (lf 9372062999808240975958) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 990882087907393556) (lf 17114587355) (lf 17114587355)) (lf 3293461))) (node (node (node (lf 1187975) (lf 3211609) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 139650057355316) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845511) (lf 1130517868967493702) (lf 16040845511) (lf 16040845511)) (node (lf 892971) (lf 8560009910810986151962) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 95666571690012) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 8855274919476792344620) (lf 12550824099) (lf 12550824099)) (node (lf 134705007206549) (lf 990882087370522636) (lf 134705007206549) (lf 134705007206549)) (node (lf 1728691) (lf 7969876233336327274528) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 1116988374025961518) (lf 10805780629) (lf 10805780629)) (node (lf 11584834533905444192282) (lf 9371954894725486215220) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136904298930391) (lf 7010609502809062080526) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089087) (lf 7674701319752812838968) (lf 2089087) (lf 2089087))) (node (node (lf 12148088997) (lf 981883680853491740) (lf 12148088997) (lf 12148088997)) (node (lf 115462010077379) (lf 1130525561790906382) (lf 115462010077379) (lf 115462010077379)) (node (lf 123710025179297) (lf 990895282047123476) (lf 123710025179297) (lf 123710025179297)) (lf 3195173)))) (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 1008923970718318620) (lf 3288670247) (lf 3288670247)) (node (lf 14430036163) (lf 1130525562596212762) (lf 14430036163) (lf 14430036163)) (node (lf 15637979301) (lf 990879889018322966) (lf 15637979301) (lf 15637979301))) (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 123159530176596) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948497) (lf 5682263784414951669772) (lf 16174948497) (lf 16174948497)) (node (lf 7449927727) (lf 8191201130125690634266) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 442375) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 8855247898978539700270) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 990896381021896716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 1044956070835716132) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 981902372551442437) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33538661785629) (lf 8855392020763685584954) (lf 33538661785629) (lf 33538661785629)) (node (lf 1558297154224209946) (lf 5903651739295679725588) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 139654621692128) (lf 8191327249606954909756) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 1335443) (lf 3162431) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 116559775957036) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 846773493613166640) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 7010609507207108591638) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 126458870415456) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 6124994649384040972300) (lf 14430134467) (lf 14430134467)) (node (lf 16175194345) (lf 6936723457217891975200) (lf 16175194345) (lf 16175194345))) (node (node (lf 954862087250813060) (lf 15436128358) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307581975) (lf 9150548926545760272430) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 6124994650483552600078) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 990906278371524646) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297054836503805968) (lf 14362001436) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1432213954964701230) (lf 9371954912317672259668) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1826911) (lf 6789122476433113088020) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1044956074325377112) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3342667) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 131953073193006) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 972880880249536572) (lf 14832672909) (lf 14832672909)) (node (lf 16712016103) (lf 999920073622405142) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957263) (lf 3539325) (lf 5435957263) (lf 5435957263)) (node (lf 16174686377) (lf 8264925065921484406828) (lf 16174686377) (lf 16174686377)) (node (lf 119311307530437) (lf 8559982881516640485388) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 7010609512704666730528) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 94566925910060) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280873) (lf 7896161325630509187124) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426865737) (lf 7010501416418004992014) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712016057) (lf 8191210149419573297200) (lf 16712016057) (lf 16712016057))) (node (node (lf 801734203301724323) (lf 810743593928343580) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1548465) (lf 9371981937213971415130) (lf 1548465) (lf 1548465)) (node (lf 53332690018385) (lf 6936768486617095995412) (lf 53332690018385) (lf 53332690018385)) (lf 3227927))) (node (node (node (lf 1187973) (lf 3342681) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 14630469686) (lf 97318390243469) (lf 97318390243469)) (node (lf 130856783577286) (lf 120960775381080) (lf 130856783577286) (lf 130856783577286)) (node (lf 811083) (lf 7010510430214329516058) (lf 811083) (lf 811083))) (node (node (lf 14027202705) (lf 131950321729564) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 9150539918246993887276) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406036) (lf 990883186882166796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131093) (lf 990906277968871456) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563942553) (lf 1080962875541815348) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 1116994970222805046) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762026697) (lf 8191201123528620867598) (lf 136903762026697) (lf 136903762026697)) (node (lf 1720444884026638398) (lf 8191291218610912624696) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 30239724216359) (lf 1144013269854748700) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459212463588810756) (lf 1130517865612050452) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 123709890961617) (lf 990900779605344276) (lf 123709890961617) (lf 123709890961617)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1008926169741606940) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1130511269347491872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15570862244) (lf 7305658333195195957270) (lf 15570862244) (lf 15570862244))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 139652204838996) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 990899680496353306) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 14228168788) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 963865983540707374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 990910674673270796) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 7674674288259443916838) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 1144034160575987717) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658617006051033448476) (lf 8855401027962940342330) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 121510733439131) (lf 6936669407425293664276) (lf 121510733439131) (lf 121510733439131)) (node (lf 3416479) (lf 990906279982137406) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3178821) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 1130525564072607792) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365787996326) (lf 990895282181341206) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11611021453) (lf 3375481) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 131956831289446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 990874390789013516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175145137) (lf 8191102054232423186464) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256777027746147745798) (lf 16107044871) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772813353) (lf 9150566940944269787182) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 5903651735997144842254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 999920074696146982) (lf 16712130777) (lf 16712130777))) (node (node (lf 10625756950164750401552) (lf 16107044892) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325167) (lf 8265123247394833252438) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 7674566191972782178324) (lf 69825364451415) (lf 69825364451415)) (lf 3244303))) (node (node (node (lf 335877) (lf 3293521) (lf 335877) (lf 335877)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 14765555852) (lf 999902478013808700) (lf 14765555852) (lf 14765555852)) (node (lf 16175145161) (lf 6789122479731647971354) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 6862999537914772619308) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 6936696424625011425292) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056437) (lf 7969840204539308245024) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 1144008872278605868) (lf 5972893717) (lf 5972893717)) (node (lf 1116994424494424216) (lf 8265105214304626065460) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048106303450790821912) (lf 6936768483318561112078) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089211) (lf 990910677089189936) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 1008901980485435420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1515681) (lf 9371981940512506298464) (lf 1515681) (lf 1515681)) (node (lf 1585320401457315920) (lf 8191147083631627206676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277083))) (node (node (node (lf 1253521) (lf 3490139) (lf 1253521) (lf 1253521)) (node (lf 792728653582860428) (lf 16643981366) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130856783495310) (lf 138004280344680) (lf 130856783495310) (lf 130856783495310)) (node (lf 2056431) (lf 6936768489915630878746) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 139646432673799) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 9150548925446248644652) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 7674638245168773726220) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 8560289137286418513952) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437539397643) (lf 117656670355510) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150620029098) (lf 1008923970718318646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150593986187843240136) (lf 990910674807488526) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17114783935) (lf 1044956072177893432) (lf 17114783935) (lf 17114783935))) (node (node (lf 88858040197222780681601030) (lf 954865381221548060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295834821) (lf 1130491477466808342) (lf 14295834821) (lf 14295834821)) (node (lf 123709890896033) (lf 1044956069761974292) (lf 123709890896033) (lf 123709890896033)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 783718705347707014) (lf 963886874261880860) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12027664485213765386246) (lf 120956346195990) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101206689) (lf 7969687076654419230742) (lf 15101206689) (lf 15101206689))) (node (node (lf 1646761) (lf 3408225) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 123157785346106) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078722576) (lf 6124958620587021942796) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194605) (lf 7969822186842263846938) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 11677319175) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 9372026947921477763116) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317923927) (lf 990893082486964236) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007221) (lf 7674674287159932289060) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 1008908577555300357) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 1035951066443415606) (lf 1548349) (lf 1548349)) (node (lf 9150593986187708924056) (lf 5903633724897170210836) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2089209) (lf 7969885255928744820796) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1080990361923141660) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 138003474546720) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 6936768487716607623190) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 765696608578928779) (lf 3285391) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 7010555477762724118670) (lf 136353804124246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 7674512144379207122956) (lf 6107586627) (lf 6107586627)) (node (lf 17114718383) (lf 1044956070164627482) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235091) (lf 14362402902) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 8043618181331607306286) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 6124985643284297842702) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 990895283255083046) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537319477261) (lf 1144050653720461432) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916332548268) (lf 9371954898024021098554) (lf 103916332548268) (lf 103916332548268)) (node (lf 1126020867820241050) (lf 7969687075554907602964) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227913) (lf 999920076709412932) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 11677384750) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 1130525564609478712) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 8191210135125922136086) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745239183) (lf 3219847) (lf 11745239183) (lf 11745239183)) (node (lf 11879702673) (lf 139654620758136) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623812) (lf 6936669403027247153164) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 990888685782564896) (lf 958563) (lf 958563))) (node (node (lf 83573018345606) (lf 17046683653) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511025036863824265240) (lf 9372062977818008420398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777753) (lf 6125039686479826386958) (lf 1777753) (lf 1777753)) (node (lf 16712114409) (lf 7305757426680649449520) (lf 16712114409) (lf 16712114409))) (node (node (lf 3422871587) (lf 837764092583575580) (lf 3422871587) (lf 3422871587)) (node (lf 12819308721) (lf 8855446079352376918102) (lf 12819308721) (lf 12819308721)) (node (lf 17114603743) (lf 6936714443421567451156) (lf 17114603743) (lf 17114603743)) (lf 3195157))) (node (node (node (lf 598041) (lf 3424599) (lf 598041) (lf 598041)) (node (lf 90673421238057828838834188) (lf 126455917625396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845521) (lf 138003474792510) (lf 16040845521) (lf 16040845521)) (node (lf 909421) (lf 7969714100451206758426) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 1105948) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771093) (lf 990879888347234316) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023603) (lf 990896382364074016) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 954858787440328750) (lf 10805780631) (lf 10805780631)) (node (lf 11584834534455804051482) (lf 9371927873127721943092) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043093) (lf 8191147080333092323342) (lf 136903762043093) (lf 136903762043093)) (node (lf 25502318652) (lf 7674692312553558081592) (lf 25502318652) (lf 25502318652))) (node (node (lf 11611185315) (lf 837768490630152220) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 138003474382860) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7010609506107596963860) (lf 123710025212065) (lf 123710025212065)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3260721) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 1117009263874179100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512067) (lf 1130507970409906202) (lf 13490512067) (lf 13490512067)) (node (lf 811043) (lf 6936696430122569564182) (lf 811043) (lf 811043))) (node (node (lf 1812045835) (lf 3359079) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 139650460008506) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1974481) (lf 7305550241306580729868) (lf 1974481) (lf 1974481)) (node (lf 8523751535) (lf 7674692296060883664922) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 12080701492) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 8043591159733843034158) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 990895281510252556) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 990895283120865316) (lf 8121147495) (lf 8121147495))) (node (node (lf 119859250946194) (lf 1144016568860000314) (lf 119859250946194) (lf 119859250946194)) (node (lf 33539064438813) (lf 1144050653250650166) (lf 33539064438813) (lf 33539064438813)) (node (lf 50033349713947) (lf 7010438369321756573716) (lf 50033349713947) (lf 50033349713947)) (node (lf 2040049) (lf 990906279847919676) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 98967589650476) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 138003474579492) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777095) (lf 6936804516513626652694) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 24740957921293) (lf 3457393) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 131956025983066) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 8559955859918876213260) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992464) (lf 6936714450018637217824) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954846693886673028) (lf 15033171975) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772698647) (lf 9150539919346505515054) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 990873291411587086) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 990896382766727206) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 442396) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 8855419056655101018196) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853205) (lf 6051252713483388846100) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 999920077514719312) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3260743) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 119858445107246) (lf 11611234443) (lf 11611234443)) (node (lf 14832771269) (lf 891816086956720188) (lf 14832771269) (lf 14832771269)) (node (lf 13282196222757367775272) (lf 8191291199919214952470) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1140973581) (lf 3441021) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 7822203208151649861676) (lf 11879686289) (lf 11879686289)) (node (lf 12544308434414017740820) (lf 7969687071156861091852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 7969822190140798730272) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 783720902088310828) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 8264979113515059462196) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 7969714093854136991758) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 8191201142220318539824) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476983971) (lf 1008900880973791260) (lf 11476983971) (lf 11476983971)) (node (lf 1564833) (lf 8486511200076538052698) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 6936723450620822208532) (lf 17114587351) (lf 17114587351)) (lf 3326229))) (node (node (node (lf 1253511) (lf 3227993) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 12482723894) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 1130522267685158992) (lf 14966907023) (lf 14966907023)) (node (lf 909411) (lf 7969732114849716273178) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3624108037) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 7896161321232462676012) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 6936723446222775697420) (lf 134704470204565) (lf 134704470204565)) (node (lf 1126035163149123762) (lf 990899680899006496) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 12416393365) (lf 1144009971790233646) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 9372026952319524274228) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509721) (lf 7674692289463813898254) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884563640414) (lf 990896383974686776) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12148121765) (lf 1008905279020367900) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1130491477332590612) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 8191201126827155750932) (lf 15101321425) (lf 15101321425)) (lf 3227941)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 1035945568885194780) (lf 3825541159) (lf 3825541159)) (node (lf 15503777987) (lf 1130500274231050272) (lf 15503777987) (lf 15503777987)) (node (lf 16443285669) (lf 8191075027137100775446) (lf 16443285669) (lf 16443285669))) (node (node (lf 5033287691) (lf 3178857) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155303) (lf 126458065109076) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948553) (lf 5903624713299868942348) (lf 16174948553) (lf 16174948553)) (node (lf 8523735087) (lf 8560136011600552755226) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 1105974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9150395804158429397038) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 990899679556829196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 6936768496512700645414) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 981902372551442439) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074925) (lf 9150539925943575281722) (lf 4094074925) (lf 4094074925)) (node (lf 1558295504352788506) (lf 6125012668180596998164) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162371) (lf 999920076172542012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 117659287601196) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 1130506872374657072) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 7305757412386998288406) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887652997286160605188) (lf 3424627) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 6936651388628737638412) (lf 14430134419) (lf 14430134419)) (node (lf 16175194321) (lf 7010510433512864399392) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8265123225404600696878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 6936651389728249266190) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 8191291208715307974694) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10625756950164750401552) (lf 14630469660) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1432213954964668462) (lf 9150666041026793046100) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 53332690034775) (lf 6936696429023057936404) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 1044957174105440350) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 136351119769646) (lf 12550758563) (lf 12550758563)) (node (lf 14765654212) (lf 1130522266342981692) (lf 14765654212) (lf 14765654212)) (node (lf 15638257865) (lf 1044956069896192022) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 8855220876281263800364) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530389) (lf 6125039685380314759180) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 7231970441589584003104) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 837764097616855084) (lf 5972893719) (lf 5972893719)) (node (lf 136901614280857) (lf 8855392017465150701620) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865689) (lf 7305649321597894688782) (lf 66526426865689) (lf 66526426865689)) (node (lf 16711884985) (lf 7969876242132420296752) (lf 16711884985) (lf 16711884985))) (node (node (lf 1351717) (lf 837765192095219740) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 9372026973210245202010) (lf 1548449) (lf 1548449)) (node (lf 53332690018337) (lf 7010555462912068419604) (lf 53332690018337) (lf 53332690018337)) (lf 3277079))) (node (node (node (lf 1253509) (lf 3359067) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 15033172022) (lf 103915728511117) (lf 103915728511117)) (node (lf 122059750949006) (lf 138003475005528) (lf 122059750949006) (lf 122059750949006)) (node (lf 811051) (lf 7969741122048971030554) (lf 811051) (lf 811051))) (node (node (lf 7674638256168252850316) (lf 131950455947292) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 8265105209906579554348) (lf 33538930286613) (lf 33538930286613)) (node (lf 9002984002601856041108) (lf 6789194529629104635916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131061) (lf 990910676015448096) (lf 8121131061) (lf 8121131061))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 1144016568389681206) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762026649) (lf 990896381156114446) (lf 136903762026649) (lf 136903762026649)) (node (lf 14093884494345342271550) (lf 990910677626060856) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 56628540153895) (lf 116553870131228) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295802051) (lf 120956211978260) (lf 14295802051) (lf 14295802051)) (node (lf 15101305049) (lf 990906277163565076) (lf 15101305049) (lf 15101305049)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 1144034160575987740) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1130512368859136032) (lf 1646665) (lf 1646665)) (node (lf 134155989450916) (lf 7674593214670058078230) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904807) (lf 119861129461846) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107603027) (lf 6789068428839538032652) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 990900780007997466) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 14228185172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 981880382318624814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 999920072951316492) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 990893084231794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 1144034160575987719) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107381) (lf 9150548933142830039098) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 7010456383720266088468) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 990910678028714046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 131952938975276) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 846777891659677752) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166769830) (lf 8191201127926667378710) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 774698310208405636) (lf 3408249) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 136354877866086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 5903651734897633214476) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 6789194540624220913696) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 16107233392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 8486511175887282241582) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571222) (lf 6125012664882062114830) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 6936804530807277813808) (lf 16712130745) (lf 16712130745))) (node (node (lf 15100813457) (lf 16643981340) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866543) (lf 8486484176279750525014) (lf 140200551866543) (lf 140200551866543)) (node (lf 1576329145255452758) (lf 7969714097152671875092) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3260687))) (node (node (node (lf 204817) (lf 3342673) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 116560312827956) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960239304844) (lf 1130525564877914172) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175145129) (lf 6936696432321592819738) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 7896017206044386557996) (lf 3959857203) (lf 3959857203)) (node (lf 134705007239381) (lf 7010483400919983849484) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007251) (lf 990895282852429856) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 810743599364210734) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 8855401024664405458996) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 7305703364793423233038) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056411) (lf 8191327243009885143088) (lf 2056411) (lf 2056411))) (node (node (lf 10773096719422698307588) (lf 1035923578652311580) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1450145) (lf 9372063005305799114848) (lf 1450145) (lf 1450145)) (node (lf 1585320401457315872) (lf 6936804515414115024916) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490077))) (node (node (node (lf 1384593) (lf 3539291) (lf 1384593) (lf 1384593)) (node (lf 846773498580123788) (lf 17046683702) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 1130531064717836382) (lf 1712209) (lf 1712209)) (node (lf 1958059) (lf 7010555466210603302938) (lf 1958059) (lf 1958059))) (node (node (lf 3422724115) (lf 11543814188) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 8265123224305089069100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721043) (lf 7969786150348663422988) (lf 52232775721043) (lf 52232775721043)) (node (lf 2040053) (lf 6936723459416915230756) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 126452763508790) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 1035945568885194806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265118743802991411352) (lf 8191327224318187470862) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114718431) (lf 7674701321951836094524) (lf 17114718431) (lf 17114718431))) (node (node (lf 88859811084653856798556166) (lf 963872580610506780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 1130494776001740822) (lf 1646789) (lf 1646789)) (node (lf 15101304993) (lf 5903651740395191353366) (lf 15101304993) (lf 15101304993)) (lf 3326247))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 981901273039798300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 138003474464790) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8302034753247350751392) (lf 990876590483390486) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454317793767374980) (lf 3440993) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 126456320278586) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078722576) (lf 6493893502061884063756) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 892973) (lf 990893083426488346) (lf 892973) (lf 892973))) (node (node (lf 12013707411) (lf 11678048302) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 810743594062610478) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 7010609501709550452748) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 990893084097576996) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073868939) (lf 1008908577555300359) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504365) (lf 1080987063388209206) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 6493929535256949604372) (lf 1794139) (lf 1794139)) (node (lf 2089201) (lf 990900782289698876) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 1144040757645852700) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1130525562998865952) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 7969786155846221561878) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 7969660049559096819724) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 6125057710773940551712) (lf 1958063) (lf 1958063))) (node (node (lf 117110136283283) (lf 14630821978) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796951) (lf 8264979110216524578862) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 6936642382528994508814) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 8191201136722760400934) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537050976269) (lf 11543085084) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 9372026955618059157562) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 990876590349172756) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260681) (lf 990910678565584966) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 102266258800686) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 855787289937690684) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642313) (lf 990900779739562006) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3375485) (lf 11745222795) (lf 11745222795)) (node (lf 16174686383) (lf 6641611587432091074604) (lf 16174686383) (lf 16174686383)) (node (lf 12544182333624451366932) (lf 7010456379322219577356) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 8191147090228696973344) (lf 958547) (lf 958547))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 837768490630168628) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287348821) (lf 6493974567954688507918) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114393) (lf 7674692308155511570480) (lf 16712114393) (lf 16712114393))) (node (node (lf 11208532131) (lf 954857684640038940) (lf 11208532131) (lf 11208532131)) (node (lf 12819308705) (lf 9371954913417183887446) (lf 12819308705) (lf 12819308705)) (node (lf 14967070935) (lf 7231862348601457147924) (lf 14967070935) (lf 14967070935)) (lf 3227925))) (node (node (node (lf 598057) (lf 3490135) (lf 598057) (lf 598057)) (node (lf 97318390292645) (lf 131953475846196) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988943) (lf 1130525565012131902) (lf 14966988943) (lf 14966988943)) (node (lf 893027) (lf 990879889286758426) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 94566925828124) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 1144008871808253996) (lf 12148170915) (lf 12148170915)) (node (lf 134705007206597) (lf 8191075021639542636556) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 8191210140623480274976) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1080959577006932014) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455803985946) (lf 8486511179185817124916) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 119311441764505) (lf 7305739393590442262542) (lf 119311441764505) (lf 119311441764505)) (node (lf 25502253116) (lf 7969840217733447778360) (lf 25502253116) (lf 25502253116))) (node (node (lf 12148056227) (lf 954862082686615580) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 1130525561656688652) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 7674692292762348781588) (lf 123710025179345) (lf 123710025179345)) (lf 3326241)))) (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1144030862041055260) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 1130517866014703642) (lf 14430052551) (lf 14430052551)) (node (lf 16443580613) (lf 7010483406417541988374) (lf 16443580613) (lf 16443580613))) (node (node (lf 2885787659) (lf 3408231) (lf 2885787659) (lf 2885787659)) (node (lf 91277957880799342247591950) (lf 117661971955796) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712273) (lf 7674485122781442850828) (lf 1712273) (lf 1712273)) (node (lf 7584210991) (lf 7969840201240773361690) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 442373) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 8191201122429109239820) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 990896382632509476) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250946186) (lf 1080980467727859796) (lf 119859250946186) (lf 119859250946186)) (node (lf 4094124077) (lf 7896161328929044070458) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154224275530) (lf 7969669061156398088212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2040033) (lf 8191291220809935880252) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 11543167020) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 846767996055027750) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777063) (lf 7674674279463350894614) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 136354072559706) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 5682272791614206427148) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 990882088712699936) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7822230218758660702340) (lf 15033491552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 8265105211006091182126) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 5903633721598635327502) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 8191210143922015158310) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 53328528777241) (lf 12482723868) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216672815) (lf 9150566961834990714964) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 6125039689778361270292) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 1044956073788506192) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3293511) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 123156980039726) (lf 11745452195) (lf 11745452195)) (node (lf 14027366541) (lf 936852083230507068) (lf 14027366541) (lf 14027366541)) (node (lf 13282196226605859799080) (lf 990910675344359446) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 2214731791) (lf 3473789) (lf 2214731791) (lf 2214731791)) (node (lf 16174686381) (lf 7895990184446622285868) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063486509076) (lf 990876589812301836) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 990893083829141536) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 810742499852582956) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 8855274923874838855732) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882121) (lf 990879888481452046) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641107641) (lf 8560136023695180660784) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013854883) (lf 1080958476085461020) (lf 12013854883) (lf 12013854883)) (node (lf 12685090977) (lf 8855446081551400173658) (lf 12685090977) (lf 12685090977)) (node (lf 1144037465621479638) (lf 7010510426915794632724) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162391))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 103915460059277) (lf 14227767350) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040648847) (lf 138003474939984) (lf 16040648847) (lf 16040648847)) (node (lf 909387) (lf 990882088310046746) (lf 909387) (lf 909387))) (node (node (lf 11879587985) (lf 8925921308) (lf 11879587985) (lf 11879587985)) (node (lf 837768498751226002) (lf 8265096202707324796972) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834406084) (lf 7010510422517748121612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 990900780410650656) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 837768495663366196) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 9372062981116543303732) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 7969840194643703595022) (lf 136903762043081) (lf 136903762043081)) (node (lf 1720444884563640382) (lf 8191210153817619808312) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6641602578041397330052) (lf 1035926877187244060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459205866317692932) (lf 846758100450377748) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 123710025113761) (lf 8560136008302017871892) (lf 123710025113761) (lf 123710025113761)) (lf 3260709)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 1080981565829988380) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 846764697520144416) (lf 127008023044291) (lf 127008023044291)) (node (lf 16376463556) (lf 7010501420816051503126) (lf 16376463556) (lf 16376463556))) (node (node (lf 5033385995) (lf 3211625) (lf 5033385995) (lf 5033385995)) (node (lf 97318524477583) (lf 131955623329876) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 6051198665889813790732) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 7969849208440028119066) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 9371756733043346669614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 990900779068473356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800631) (lf 990888686185218086) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 1008923970718318597) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094074909) (lf 8043744288718243676218) (lf 4094074909) (lf 4094074909)) (node (lf 122610379350227) (lf 6493947549655459119124) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195139) (lf 1044956072446328892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 119858310889516) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 972874283179769904) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 7674692293861860409366) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731940491) (lf 3506547) (lf 9731940491) (lf 9731940491)) (node (lf 62125695672337) (lf 136354475212896) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 7010438364923710062604) (lf 14698569923) (lf 14698569923)) (node (lf 16175194289) (lf 7969741125347505913888) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832446984211) (lf 16107044869) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104703966975552176150) (lf 8486484154289517969454) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 7305586271203111387150) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 990910676418101286) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1297089471455658008) (lf 15033171996) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819325103) (lf 9372026969911710318676) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 7010483405318030360596) (lf 69825498701915) (lf 69825498701915)) (lf 3162383))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 139649654702126) (lf 12550758539) (lf 12550758539)) (node (lf 13960249484) (lf 120958896332860) (lf 13960249484) (lf 13960249484)) (node (lf 136905372803303) (lf 6125039693076896153626) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 9150368781461153497132) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330785941) (lf 6493974566855176880140) (lf 121510330785941) (lf 121510330785941)) (node (lf 13651122103079349665842) (lf 7305757417884556427296) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214797333) (lf 954857687928700972) (lf 2214797333) (lf 2214797333)) (node (lf 16711622825) (lf 9150539922645040398388) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 6936723447322287325198) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 990906279042613296) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29140078338083) (lf 954858784151683100) (lf 29140078338083) (lf 29140078338083)) (node (lf 12416589985) (lf 9372063002007264231514) (lf 12416589985) (lf 12416589985)) (node (lf 53332689952801) (lf 7969786154746709934100) (lf 53332689952801) (lf 53332689952801)) (lf 3293463))) (node (node (node (lf 1384581) (lf 3391835) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 15435874358) (lf 103915460010125) (lf 103915460010125)) (node (lf 130855843971214) (lf 1130525566756962392) (lf 130855843971214) (lf 130855843971214)) (node (lf 614443) (lf 990883187821690906) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 139646432673797) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8486466138791496826924) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 6936768482219049484300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958549) (lf 999920074293493792) (lf 958549) (lf 958549))) (node (node (lf 7969822190145161576596) (lf 102263507337270) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 1008922871206674486) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 990906276760911886) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783983) (lf 8191327247407931654200) (lf 17114783983) (lf 17114783983))) (node (node (lf 56628540137507) (lf 123151745204252) (lf 56628540137507) (lf 56628540137507)) (node (lf 1614019) (lf 138003474448404) (lf 1614019) (lf 1614019)) (node (lf 123709890961569) (lf 990910675210141716) (lf 123709890961569) (lf 123709890961569)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 1035951066443415580) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1130517866417356832) (lf 4899528773) (lf 4899528773)) (node (lf 16376168612) (lf 7969741119849947774998) (lf 16376168612) (lf 16376168612))) (node (node (lf 10403045515) (lf 3359083) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933443) (lf 6936642381429482881036) (lf 5704933443) (lf 5704933443)) (node (lf 1958119) (lf 990906277566218266) (lf 1958119) (lf 1958119))) (node (node (lf 83418980732527781374738436) (lf 14362001413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 1008901980485500974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1044956069225103372) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114800375) (lf 7010609516003201613862) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537051025421) (lf 1144037459110920197) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 8265123232001670463546) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051474) (lf 7231817312605183361044) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3383707) (lf 999920076306759742) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3227973) (lf 303109) (lf 303109)) (node (lf 3020251171) (lf 136350985551916) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 1130506872911527992) (lf 15638012101) (lf 15638012101)) (node (lf 1108013067185733798) (lf 7674701301061115166742) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1215980696489771014) (lf 3424633) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11879702701) (lf 139653412798566) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 6125012663782550487052) (lf 48933972369429) (lf 48933972369429)) (node (lf 16174948529) (lf 6936768493214165762080) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256777044238889312262) (lf 16643981317) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 66524279136297) (lf 8855446057362144362542) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076770979996205891734) (lf 6936669404126758780942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 8191183127821809025072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 123156108083344) (lf 17046683676) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044462) (lf 8855419057754612645974) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025195735) (lf 990879888884105236) (lf 123710025195735) (lf 123710025195735)) (lf 3293455))) (node (node (node (lf 335889) (lf 3375445) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 117659824472116) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988999) (lf 1044938474623098940) (lf 14966988999) (lf 14966988999)) (node (lf 16712016073) (lf 7010483408616565243930) (lf 16712016073) (lf 16712016073))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 8264952087519248678956) (lf 3557187619) (lf 3557187619)) (node (lf 121510599237781) (lf 7305631306099873546252) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007219) (lf 8191201133424225517600) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 810743599498428462) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 9150548929844295155764) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297449857048) (lf 7674638246268285353998) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 999920075367235632) (lf 2056379) (lf 2056379))) (node (node (lf 10773132748219717271556) (lf 1080959575597105180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 855787295642878112) (lf 138001326563388) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1585320401457250336) (lf 7674674278363839266836) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178785))) (node (node (node (lf 1646737) (lf 3211615) (lf 1646737) (lf 1646737)) (node (lf 846771849111306380) (lf 116560715481146) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192721) (lf 5534662810227242549260) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056363) (lf 7969786158045244817434) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 8486511174787770613804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 990888684440387596) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114389) (lf 7010510435711887654948) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738707987) (lf 131950321729590) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 1080981565829988406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9150593986187843240088) (lf 999920073085534222) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17114587327) (lf 7969849227131725791292) (lf 17114587327) (lf 17114587327))) (node (node (lf 88859811120682653817520134) (lf 1008908577555300380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295834821) (lf 846759199962005526) (lf 14295834821) (lf 14295834821)) (node (lf 15101272273) (lf 6125012669280108625942) (lf 15101272273) (lf 15101272273)) (lf 3375405))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 1035944469373550620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 846761398985261082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 6125039690877872898070) (lf 843875) (lf 843875))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 131953878499386) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712329) (lf 6936615359831718608908) (lf 1712329) (lf 1712329)) (node (lf 1957999) (lf 7010609509406131847194) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 6862999539014284247086) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 7674692288364302270476) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7674692301558441803812) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 1080966174076698682) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504349) (lf 1144037459110920246) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909905995) (lf 6789077440436839301140) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089185) (lf 8191246184813662093372) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 1144046255204073500) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 846766896543399972) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 990888685111476246) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 15944059559947) (lf 3408241) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781442908838841073806) (lf 123159932829786) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 990873291277369356) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 6493992592248802672672) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 14630838362) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 9150422825756193669166) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 7010429358823966933006) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 8560136018197622521894) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962132) (lf 11677319196) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638576148527) (lf 9372062984415078187066) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890978005) (lf 8191048004439824875540) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293449) (lf 999920076843630662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 116559910174766) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 882808887701962812) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642281) (lf 7969930271034297679894) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783705509597364358) (lf 3391869) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686313) (lf 783720896786710572) (lf 11879686313) (lf 11879686313)) (node (lf 12544308436063486623764) (lf 7305604284502109274124) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958515) (lf 8560081971703559094304) (lf 958515) (lf 958515))) (node (node (lf 117657945956486) (lf 17046683655) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511308765289750265880) (lf 1035926877187260468) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426882133) (lf 6936696425724523053070) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114361) (lf 7969840213335401267248) (lf 16712114361) (lf 16712114361))) (node (node (lf 11476967587) (lf 963864884028997660) (lf 11476967587) (lf 11476967587)) (node (lf 1564857) (lf 9371981935014948159574) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 7674584206371291693076) (lf 140202699612375) (lf 140202699612375)) (lf 3277077))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 136351522422836) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730767) (lf 1130517868833275972) (lf 16040730767) (lf 16040730767)) (node (lf 893003) (lf 8191075029336124031002) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 95666437472284) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 8264979109117012951084) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 8560009903114404757516) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 7674728328156437577760) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 1080959577141149742) (lf 14563877015) (lf 14563877015)) (node (lf 11584825526706189451290) (lf 8855446060660679245876) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509769) (lf 990893082621181966) (lf 123709622509769) (lf 123709622509769)) (node (lf 208914994790460) (lf 990895284463042616) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 11611218085) (lf 963869282075574300) (lf 11611218085) (lf 11611218085)) (node (lf 14161600707) (lf 846754801915494414) (lf 14161600707) (lf 14161600707)) (node (lf 15101321433) (lf 7969840197942238478356) (lf 15101321433) (lf 15101321433)) (lf 3178789)))) (node (node (node (node (lf 286731) (lf 3326257) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 981902372551442460) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 138003474497562) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580581) (lf 7969714098252183502870) (lf 16443580581) (lf 16443580581))) (node (node (lf 5033271307) (lf 3424615) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510375) (lf 119860995244116) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206673) (lf 990869992742436876) (lf 15101206673) (lf 15101206673)) (node (lf 8523735143) (lf 990895282449776666) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 1089590) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 8486313017503677579310) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 8560136003903971360780) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 999920074561929252) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 1144030862511161428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124061) (lf 8265096210403906191418) (lf 4094124061) (lf 4094124061)) (node (lf 1558297154224275482) (lf 990874391325884436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1974497) (lf 990910677894496316) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1597579) (lf 3309885) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 102266124582956) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1130506871703568422) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 990893083158052886) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887580933094851559428) (lf 3359091) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 5903633720499123699724) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 6494001599448057430048) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954862087049461892) (lf 15435874309) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680295) (lf 8855401021365870575662) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068487) (lf 6051207674188580175886) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 7969930279830390702118) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 53328528777233) (lf 14227767324) (lf 53328528777233) (lf 53328528777233)) (node (lf 1432213954964701238) (lf 9371927890719907987540) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123160135155924) (lf 6493974571253223391252) (lf 123160135155924) (lf 123160135155924)) (node (lf 3244301) (lf 999920078051590232) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 126455514972206) (lf 12550791339) (lf 12550791339)) (node (lf 14832771213) (lf 1130517868296405052) (lf 14832771213) (lf 14832771213)) (node (lf 16175145191) (lf 8191327228716233981974) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473615) (lf 3506557) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 8043564137036567134252) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237843) (lf 8191048000041778364428) (lf 121510599237843) (lf 121510599237843)) (node (lf 811091) (lf 8191183119025716002848) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 94561624227845) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 9371783757939645825076) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 8191075022739054264334) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712016089) (lf 990896383437815856) (lf 16712016089) (lf 16712016089))) (node (node (lf 12013887651) (lf 1144008871808172060) (lf 12013887651) (lf 12013887651)) (node (lf 1548473) (lf 9371954915616207143002) (lf 1548473) (lf 1548473)) (node (lf 1843297) (lf 990883187419037716) (lf 1843297) (lf 1843297)) (lf 3211543))) (node (node (node (lf 1646727) (lf 3293529) (lf 1646727) (lf 1646727)) (node (lf 103915728511141) (lf 14362001462) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845455) (lf 1130525566220091472) (lf 16040845455) (lf 16040845455)) (node (lf 909355) (lf 6936723453919357091866) (lf 909355) (lf 909355))) (node (node (lf 14027071633) (lf 116557158711324) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 7969741114352389636108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 991349) (lf 7969930276531855818784) (lf 991349) (lf 991349))) (node (node (lf 12416458905) (lf 954862085975212084) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 1008908577555300406) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043033) (lf 990895281644470286) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884563509310) (lf 990906279579484216) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1368103) (lf 1080962874132037660) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 1130511268542185492) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101321377) (lf 990896381558767636) (lf 15101321377) (lf 15101321377)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 1144031961552699420) (lf 3288670245) (lf 3288670245)) (node (lf 15503909063) (lf 1130506871300915232) (lf 15503909063) (lf 15503909063)) (node (lf 16376463524) (lf 6936723451720333836310) (lf 16376463524) (lf 16376463524))) (node (node (lf 9597722763) (lf 3260777) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 136353669906516) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 990896381961420826) (lf 1974511) (lf 1974511))) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 837765192095285294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110882003) (lf 990906276626694156) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 6936804525309719674918) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477275) (lf 1008923970718318599) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094009373) (lf 8265105217603160948794) (lf 4094009373) (lf 4094009373)) (node (lf 122610379350171) (lf 6789095454835348815892) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 7969930293024530235454) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 123156845821996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 138003474677808) (lf 15638012103) (lf 15638012103)) (node (lf 1108016365787996358) (lf 7969840199041750106134) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11610988683) (lf 3252619) (lf 11610988683) (lf 11610988683)) (node (lf 11215841098488869093392) (lf 139653010145376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 7969669056758351577100) (lf 14698569875) (lf 14698569875)) (node (lf 16175145169) (lf 990883188224344096) (lf 16175145169) (lf 16175145169))) (node (node (lf 10256632912558071889926) (lf 16107217008) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515577) (lf 8855419035764380090414) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 7969669057857863204878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130793) (lf 8191327237512327004198) (lf 16712130793) (lf 16712130793))) (node (node (lf 1297089471455625232) (lf 15435874332) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 9372062998708729348180) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 7305631310497920057364) (lf 69825498701911) (lf 69825498701911)) (lf 3211535))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 12080037940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14765654156) (lf 138003474776124) (lf 14765654156) (lf 14765654156)) (node (lf 16712081641) (lf 6493974574551758274586) (lf 16712081641) (lf 16712081641))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 9371729710346070769708) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 6789122472035066576908) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 7674692299359418548256) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 1008900883591462956) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 9371900851529957670964) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 990883187016384526) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9187586568371679461560) (lf 8191291214212866113584) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 29140078370853) (lf 981880382318559260) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 8855473106447699329120) (lf 1515697) (lf 1515697)) (node (lf 53332287299617) (lf 990888684977258516) (lf 53332287299617) (lf 53332287299617)) (lf 3326231))) (node (node (node (lf 1646725) (lf 3440987) (lf 1646725) (lf 1646725)) (node (lf 846773498580123812) (lf 16107044918) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 130856783577230) (lf 138003609256030) (lf 130856783577230) (lf 130856783577230)) (node (lf 13355938164704931299370) (lf 6789194537325686030362) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1543675923) (lf 139646903238684) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 8855401020266358947884) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 7010555458514021908492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958517) (lf 1044956070567280672) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 116557158711350) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1080980466318344246) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930329) (lf 8191291195521168441358) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783967) (lf 999920075904106552) (lf 17114783967) (lf 17114783967))) (node (node (lf 56628540203047) (lf 126450682740764) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295802051) (lf 1130525562193559572) (lf 14295802051) (lf 14295802051)) (node (lf 15101305041) (lf 999920073488187412) (lf 15101305041) (lf 15101305041)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 1080987063388209180) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 972865487086747680) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 990883187553255446) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3391851) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 126458199326806) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933395) (lf 7010429357724455305228) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 990910675612794906) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 14362386518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 1116988373153005614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 5903624714399380570126) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 7674692302657953431590) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 1144037459110920199) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399665325) (lf 8486511182484352008250) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029675162) (lf 7305604288900155785236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 1044956072580546622) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3260741) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 139649520484396) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 120958627897400) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720617126) (lf 7969849206241004863510) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849709) (lf 136355548954736) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 6493947545257412608012) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367650955440) (lf 7674638256163890004000) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256777044238822162438) (lf 16644087928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136281) (lf 9371954891426951331886) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061472918) (lf 7010456380421731205134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456441) (lf 7010609521500759752752) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1335331) (lf 783720896249823260) (lf 1335331) (lf 1335331)) (node (lf 12819341497) (lf 9371927891819419615318) (lf 12819341497) (lf 12819341497)) (node (lf 15101321435) (lf 8191075026037589147668) (lf 15101321435) (lf 15101321435)) (lf 3326223))) (node (node (node (lf 598033) (lf 3424597) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 119858847760436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730823) (lf 972881979761164350) (lf 16040730823) (lf 16040730823)) (node (lf 16712016041) (lf 7305631313796454940698) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731956877) (lf 229381) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 8855247897879028072492) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771141) (lf 7674566187574735667212) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056439) (lf 8560136014899087638560) (lf 2056439) (lf 2056439))) (node (node (lf 5973155865) (lf 95666437537838) (lf 5973155865) (lf 5973155865)) (node (lf 33539064487963) (lf 9371909858729212428340) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709622509781) (lf 7969786151448175050766) (lf 123709622509781) (lf 123709622509781)) (node (lf 25502318700) (lf 8560289146082511536176) (lf 25502318700) (lf 25502318700))) (node (node (lf 10773132750418941878276) (lf 1116988373152940060) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4765294659) (lf 846753702403866636) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 7969822183543728963604) (lf 123710025212121) (lf 123710025212121)) (lf 3211553))) (node (node (node (lf 1384601) (lf 3318163) (lf 1384601) (lf 1384601)) (node (lf 846773498580074636) (lf 117660227125306) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513262256791027728) (lf 5903597691702104670220) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16779165866) (lf 990888685379911706) (lf 16779165866) (lf 16779165866))) (node (node (lf 3422773267) (lf 11677319173) (lf 3422773267) (lf 3422773267)) (node (lf 93091568025196665124454420) (lf 8855446056262632734764) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 6936804511016068513804) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114357) (lf 6936768495413189017636) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738707979) (lf 139646903238710) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1117010363385823286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9150562459341049888920) (lf 1044956069359321102) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204310388927) (lf 990896384243122236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120685952419553286) (lf 1080966172666970140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1745093) (lf 1130506870629826582) (lf 1745093) (lf 1745093)) (node (lf 123709622460577) (lf 6936669408524805292054) (lf 123709622460577) (lf 123709622460577)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p36128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36b61218fc699a7395466981991b59234e3b0905711a533662dc876a9987208c66c81991cb5208e0c9819f19851d9e3b38822a233090c1d38360a207440c03351178d2a18e288ac6fb0cae1852889c5630a6d1ed62da857c817b012446087b50179444602480bca21f1a3c311510d890606dc42b88a30fc51e8e45b87a300cd1f9642d81b3106a1f92885c48321db43b4033510982ca0212149c2930409232643387cd91821f322bbc577010922c646488b10da9441e0d990f5a1ea1f42882c8690f87230c3e15103a1e61e82435c86b116e06e63f081b8a203203443f87bca1ff03dc09c504d85720d1c40e88088f5b41343d650fd883211e240bc8bf102d22ce45f88b30da920464648810a1f71f7487cc8c10f6943de43590f5916e1f823b9c7110d1e11dc23a85b108021dcc83b8622a1e7230c3d650f182e203b404250ef81de021218fc067063e21b2876d0ed0f451216215815d0bae1574242886b21db22dc42a47eb916e1faa875c0e5010906360b9808483170634015818aa1d30b4c1688084a1cf08fc1c68364a1cb0afc871c69905513ef67de86f521c3199c3af44f7842e0762277c4ef0db613da2d1c5a30cfe12dc25a824b048e00da86fc3e707c613b286ec3a92131218e45f8862a1b703c4042482d906e20b286cc2bd0549435e15e82a8912322b444850638752418a86ac4170c6d234e46988230eda1b341b050d39106176a868cff51189433e25085b30b1943363ae86a30cfd432e388868f0ed541d64439074a1931b7417484ed07e600da863c6a50cfd43161ff8458a1870e5c7bf50c1891611d285fc43d010942f625485ab0b453ee63ae8fb71f7142ee3f190b9863e019a7dbc75d04a609547db50b78fc2207645b881ca16b08bc330482190fe2082859c4a10a2542962af90a4a1631a2c43950af8f3a1daa450c68b0ed519de4508676918f1a6415248758dea2d523ccc799118d1e7646988d70f3a1e64462887520cb4194856c6670ec942ae3ae824f076a0df2854c24f0cfd429e1ff845290e7221c4399074a14b129c29d50a38dba1ba4278505b8eba093c1dd86a306f21b8c3c0487390e61dac3ce86c120b5428646a8872a0eb16442c7866d20e93fb63ae81851fda427e3ae8255030a0dfa84ec07d010206f284dc6972061426638a876e910f234c46b879d0f32231443a90988f371e6c44350998b22163c33386c50ebd425e0848148a12b1a2c38a876a913f1a1444f50938ed21e42848c5450a25423e19b82af07b915f6342907f0ed515e62bc80810af9423625584ad006d14fe3ae83b70f0114e629f86e10a71422e3498715075a1db2844c6970cfd421e3af9085a0d2420e388868f0ed9189e3038626a1031a7420b87270c7d41fe8348764a0fb08a41118616913b1e7444e867690f31e6c43c507b919221d283cc033031141de44788d8a0eb1b2c3b550738d5a229e46388c9114d41c67dd88a4a0df1a2c3b6506d839a082a835c24f055141a682b88d2911f22fc447506784760ac414550658b1a1b143b1506385be0d82830c24305be0da282fc16702854176340875ea0b723143af505990e6415e46a88c4900b22b4402505584061a7c103505380aa080c34f83d48f4b0d1c033881f063f228c3d24315862a1b7418f505180aa089414982028177010413980ba836b055407c811b036a413e3e1904d91861f7a825c0d30361412608381050dd5411e1718378a08b1a6405d82510cfd410e02186fd0dfe04c2820c6e30dd214da28bc5170a3e1baa81fc04302d6021280bc633086e405a81ec703063140ee1c68fc8a07301541228247040940de818867f0eb6064281ac1cb04ad40ce819841908ba0f8c2295033886210cc22950318eba40be124867ea05b05cc2219028a0571a7433f4ea58422085c752501780aa405a814c055044e0212813c1030251409610e8342a047061c810c3750cfd407e081816b025140763ad900b2037091433f501980fa01ec0349017840e00d420c45298a5e14a4375501580ae10dc042501389520622808c7590e461baa807c103061a04a2806c2772017010405d47e991861fa2804c05520110f56111900a879b0f141ea83cd1e7d402e02a81c5040d4026103801f0109001e02a82250411000600880070002019c201879f108b230442247678f3a23143b35007904620ac3ce879b118a21e42c785910d8a199c3b3500586aa0d5c042500388820212800c6f50e2612647ffcfff0ece23143ce8823115e0d8433986d49fff199433486d506c222cc45f88269ffb12a42d38ffb8eb616fc2ce4ff980f215ea7fbc6a508f13fd646a88229fe70b7c38a83691fe33f2c3b64fef9fba17627f6c6e90b493ed67da85a49fd7104401b4fe98eba09241ce837c9fcf0b8c18e4fe58a8a17627f1c7d1116e1ee27f0c75b0b453f7e1a783189fbb3eec4404fdb8eca3f6633483609faf0fd401b4fd58eb612bc2e2859c9fa71d6c25785c50b493f460f58fcf87fe18727e6c6f70d0a0e4c3b04fc99f921e7446287630d821b1c3b783631f97235c412c8c910493f2641188d306c61b343b74fc785b60d821e1c27707860c5a7e2c87310ea1e743cc88c511ae3f0e3af8fc18cc61daa44fc69304761db433b88d71192227a7dfc2df06cd3ef624d858c9f7723544694fb98b461ba41bf4fb78b463ed625a84b7006d) (ReplayFast.packedGroup 6 0x47f616c86f723dd47ee2a38512a3f3151c26151f78a8e42ca7e2cfc520e947d60b08142a3e707ac30b51f1a0ee446a8f7c6070e3222ca8f6c2e306f5221e443876ea3d719d42c851e984aa0df28f3c6410c7147963808fd0a3c7093c8cc51e1872a477e37b8762a3bb19943af51db8292425c085837a97671bbc37a8bb2a3b31e9c46251d7864a1cca85dd0bb036147563d187b8a12312648484fdf8dfe3f7a8e9c2df06c547460b38146a39f039c22a4b4d872a0e3c5a651cd844e08228e5c07b00fe06f28e4c6410c2d2b7e1ca839715bd471e0fb8f1ca38b05bc0de807b06b1470e335876aa3831c0427851bf8a0e3e9a8dec2e3063145668ac8780a377058c0a151b987721e028dbc1eb0c3946d603c8582a3670edc8d44d39895242f42d581851a7146c61248378a35f0b8c37551ad885a0884876d0ed090146ae38486ef230d46a61249198a34f094c8d2c2552119468e04d900aa343078413b519f8936462a8bcc71f22f1467620b8470a3371bd43898545231e176a8ccc39b208d465e3289128a32b0ed48a851879f8a1634333866d230d464e37c88b2a3171bd47de8fc50b1a235c8c55191906e21528c7c88311021e647dd8fc2a31b3eec2c6918b8cda1daa8c4c641080218da8bcc65122f1461e3b5918591ae460e3cc875ea2f318dc31e869f20fa45e410151818a861cba8bfc4a909d945f68348760a2f707240f6486190c2233a8bcc1c50c2d45de2d584a9228a44a41ff84430b0205b427a51758ec243441b1486590ca1b528b9c69b0e4610d42218636a2e3129c276516f842e452a8b6c229040545ae2008470a2d30e543b0516787de210c0335165918611d28b1c889117145861fd8614a2bf0274063515d8f3222ea8adc10902ca050a869c5451f7a434a8acc67b06f9455e15482ab049a081a8aac80d0f41454e0b58128a2a3093c1bc514f87fe13cc8a6d0490251452e3d0880d057145260f58316a28f1a143b05145895216ac1ff84ec9f7b41ec3cc8fbca2871e543db5141827644fe3e68796a27b1c0430a513b8b5a0ffc253855f0e0213b289cc4890b5a429a161c48908e10b0616182c1010944de2d5913589521672899c70122530ffc30a512184860e3c3b090d106c9443e2a785d8a1ff03bc0de50fd8a3a1602866c5a90b390b2e10e87a4858f0b2c1638084a1931bc42a7872ea0cf1e8440682baa0c314e429b84b3028541162a5872ea06708cc330500f87c610627f9c7930f2d3ed62a3872e9a730bac86445a38eb6168a46ac24f2199230e02891329183008c87e41b5832606d245fc041208922f63ad8fb4890b036c24248b780ae40ca45ac3a91fe522be3039128915b1d6c69c48238342208a455c04b21fd228e303910e85270154149489b8e42448227bc03d09ed22663469066912f0e9c830488b82d6403a08dc03b0235188e303862283b700f40ed41dd807a07720ecc03d03b10fb601f83ec87df00fc1f740b1807202c2056c039015902be01c80ae816700e4059413b809604ea09cc04b027104fe025813e827b012c09e4137809604da08fc03b023d02fe02480be8183012406041fb809a07ea0fec04d03f907e602681f8824300ec09043f1807e0fc20efc03d03bd07fe02681fe823b00ec08e4405809e1012203c04f080d100e02784028813013c20446258c0e18923d3c8d50f4d222646a888a8033228c00c483f914620fa3fbc8a30fed1fb645187ec8f63228c3d848579146225a405c8a310151eee45187ba9097228c42b48499146212a41ec8b710791fd645b87f48fa322dc3e847c5916e1f1241bc8b71091205641b8814900320dc400486591122192430c88910c11f6e44487da8cef22b433b487f915a22aa42fc8bf1179204e45f8812906b22fc42f4449906a1122421c835108521c641a889a90b720d44384851906a216a427c835109d20ee43f8898906721fc419482f90fe20ba406c87f10191fe643f87f88fdf21fc3f7479591861e52418c8c310751e4e46087928fe3230441847a991821fc236ac8b50da91e9e45786d48893214422440678f52019a3d0c7a700cd1e7e3d080668f2f1e7c03340198f2e00623cac7950031417e029905ea23f122c88f50e5848a4392836c05520d9414e1119052a0ab015482a40bb81d202ea84bc053212d411e3ae9046a03f010c80f50178452405a813c043204d080e02a8202840b0154102420780aa081a105c0550415106602b84188f031d643c0420980aa08222d0c75b0b41167e3ad859e87031d741c045a58eb616922cec75b0b3904be021812e8257010c0954129808604a20a2c053028905260298148828f014c0a340c780a2031a096c0430259050e02981428263010c09841ed808a07b21bcc75d06f10dee3ae837a86fb1d741be437f8eba0dfa85ec75b21791e4e3c98018a267031c04f867ea263165c0c54dfb88320f9c3754caf995e360c0cc8dfaa25f095412986eb225b12c42598036a2573c4c79d832b1c4544a63478624a24f014402a82a68cab1c8434b865521a943f601790fca24b129c27945779a2237bc0cf8ee28aeb15d42bb51238326067c66651218ade14f288fc69708ed34e637e84a90dd5347e69c8c7f0332347a88ec023004a0622804d0090549446e30386910e3207dc3125057859a09fa7e3c24904f11ffe45687fe9cab395c6d7819919a9)) (q (ReplayFast.packedGroup 6 0x100423d8470a65705940a3532991122312993c8cd10fe1aaa29fc6a10a7d4c962578536a4b3105c393853699b31c4c66c51a58b363ee20dcc7a30371433623d86410d553f3e3808fce8b7b16f4866514985ce412418e4811902222ea894c76d0cde0d8288ac81310be22cc17e84bd0e6522a6398885f11513f4644e87fc96470b643d34b218ca21d5a589c8850bb12c3e11f836095ab190415786ac95a30ffc88a48878dd24c048d2837e87870f0c443868112ba0e3c592875f0dde1e345934acf8dc60c5a4aec6810ec90f0e340895d07852b261718fe7062e05ac09543c3910e1a043b2875f23c20e5c37686ef07862c343c68ac89597184427943c387862b2c3c68ad095970b8c8a449df83d609da1e1c2e307862b52443c681110e277c4df87650ebe0e0c1cb86ed0dde2b2456a8b2705c60f0e12483c295931bbc37b8b1293bf221c340875f0dde277a4ebcfbb0ed925761c18764910f221c340931b12ba2c844df89d493a7114c22c861501d6197c32e808492bb221c4e986810dfa25744eb89bf228a2c8a4ebc6fd13ad26fe1c7876492bb1bf444386810d1616d443987650ebe1bdc4ae83ff137e0e3c1cb8ac892bb3f44583817b13a1221e4e986810d162b2c37e88870eca0e0c3af86c10dee25744ad919707fe4514894865f161e187458586410b6a21cc3b5817711b64c04448887f03da188c3558249080211ec1bf84550dd20bac05b9258910f1a04443876493af45144eb48879596274c340868b0706269c1cb875f0d820b8c37e834f062e4c941d28acf0b6a221a567c1eb228a2b3a443c88702ee0dfc1248a28a64b0dec9178177228a2b3c2da887296131b843ab4acb8d024c6c3b2875f0dda1bdc58482e313aa0e0c1cb8acb22930d3c8a453239f761daa990c6f707121d827eecfdd0ed541c6838876aa63b1a0437b875e93a74c7437e874f225126fe4e891b713a60e344df531f87fe13d298ec6812636291a897c75d225d4c6e37a875ea633042c086927d8e921cf43754141806200ac0a0927ca62f0bd40ec5315a0561062989c1452623043408586eaa61f025c06f900b018e4c36352901a8f7f213c3df483781a202bc3d7883708054c2e01891baa613061c8f180c6a60f137497e52b782ce4ada982c4bf260703dc08f47e581b61f9423f530185d2094c1bf52ff90421f2296cc41d07be047496c83eea5fb05a409552fb8c4207ea97cc85508fd4bde0b2822706b11fee31081fb0812213c3fd52f58072035c3cb52f38c5e148c20c52ef81a600e402580f70f3e1f0c97752f182de038485f52ef833e0472976c0f903260472975c7030c394ba642787d6a5cf12fc972c3df07dd4b1e34d87808fcf4b1c3f352e38cc24b8603f8580a5bf01e42c052dd826e004c0fc52db8d4211da578c6d70dc213c2575caf10a9e152c5754af195e2151457c52d990861f2a96bc1710b014b563e688aaa5a71d5433052d18212417a839c68120e54b3e21187a2a59b0d2c1ee52cb82b203dc283813a89bf16042bd86fd0e3e1baa268c4d109be1baa964c2e706b14b1e3d481faa58b043c37552c381ee0472960c11d24b622aa95fc30902514af63079048a57712242bd52b98446080a95bc52502894ad627c857aa567040c09552b18eaa0d62957c0f903320472956c0a103114aae3f787c8a5530cac0e081fca54f022488880af21e61eda923d247015d4a9608d925b02714a8e04480bea5431374095529f8eda4a767e58360a0e741cc3af529b8b6a221a94cc14f250a03f43dc87d102714a5e0e081dca17f011c85f4015a172019c3e9884f027600542014bef807600fc5f74bfb809a012c5fd52958b7246aa949c70d0a9616cc2884f899f223e242ea8ed8a5231c1484684f2a51f198c3b6528d8f4e22e2945c2df1ffd4a2607e8136a50f033c0668ebea50b0244888528381b603446a24f53885610947a95281807600fc01e8dc496db3b0c7ac85d71ea92d5e5ab8b6d0df22eda5abc6f10de62d5a93fd15d0ec549f6896853aa4f71c4484190771145403e218900ea4f3091c33f52778382076293ac17b224149ce30a9161201d49c63b88fdd0bb949be24c8a14a4db0e5c935c6850ec949a63ae82e30dfe1baa933c16d02614996124837ca4c701f40de52618a8a046492fc499098d49760b18146a4b71f0c3e7525987d200da92bc0990311495604e8188a4a7204c17e525182320bf2927c2d923dd49363778762a4970e5c924c6f5228d491e3d887c6a48b093c1c0523fa17248fa921c7090edd490608884b9005e062291fc86d0ab148f608481448cdb1b2c336858ca4771dc43b786630d821d7a91cc709242948de38286ea835304640d450d58d3a1c9c86a523585b222ca8c5c49b0e12462a919c3891b5948c63498770a45f0e748d8522d8dea1d8a915c70b116548a61c7838913dd47ae8f58366a44f091413d5225848a0aa2911c7030dd548860d583dca43f126c2c7521d83d60c7290dc52908e944be171912f208d48661b786eaa42f1c0c8a452158ebe41a43b7521388a2187242cc80d10b14846897837ea41f1c9c375520d8912467634e919ca4171c0c30a51798df645e2904c6710b19481e320911aa40b1a843c051b98d4646e2901c6850ebd480637b86f516a52d063498b40a3c70ed48f151ff8dde1d7a8b4c6f722d10f0e0f583c306f1) (q (ReplayFast.packedGroup 6 0xac80553d9841a00c461993d91e9a086c10a8eff1e2607b4101905520354f669ec81f11e864d647118065041a00c461992b11e8e141ca3282071e26083c77f86111e820f7ca338dd1097e0fbc41c88450f9a101c0f992caa8cf05ac824873f06b151969ac8e231e8608349588f470a0e019403080f50c3e1024a31c84f0fae4f4aa2fc3c71e7d4ac60b992b0a7b307c47a193591c46019410680310dae219c3a5835902e605ac7a38dd10a0e183c77f820f1e26081c30f860d1e820f7c25f93a1a7b2101a433c20d1e9a0854789820720aa18da0f8c1f10df607c4106803110ce3d3410a8f13040e1c7c101821b1dfe517c6199049274207b430a8245086209ec05c93faa74307c41738fde90cf07c4395820d006230cc39f84370e961d54a3090491e8e3c4c6e8820f1dfe18447a084bf0ca23d1c9ac806500c201740158025003a00c40198c33083213e4896853b0ab21bac2358867021e356487c93a0a8c318cc103545f86ae07c29d0d2851cf107c6a1d93a103e23d1a87bd0f7036d07c6030805d28ba06dc3ee87cd03e151762eb85d31e8a11747a541f1a6b2388c07a81f11e9614149c841f1a6b2388c030805d041a03d4018846b08ba35647a285d7026e06dc3ee90f901820a040f8945b84063c4aa2cc5970b5d4e869ac8e2300c2017410680f5004a00740b98435274202142bf85cf037613e4a2bcebd2722515687a81b6a8a70194a28c3df0805513e2288cf5289b0664a14544b886e1062a24c173088650e4a23d40d0b0150fe0cc845119e950e60b98755088615fa9cad39503614d66085810d041a50fc79d816528720d641ec9358a88b009400e843921dd4d6661983c726b1510e422840709f2051aa20c74d262150fe10680311866084c10c82211e263bfc7a682070c6250caa08d4111ab150f6073900aa87330cca1c8703262150e617781011ba2042473c810b01ea1b5c18c943928770f6475e543980c201740c99437823650d63e187df036150ce3079310a86308343e6884501ea00c4283813b0812187c0f9942f840e3c4aa16c0d7015d50ae3969424a853022c05754278e4a172c902542587b23ceaa11c41f0805508611a8084a83f12a47f0541d82a20884a0dc137068e506641087d4a82f3d14a0ac4611ab1504e04480cb2221504614f8f3ea16f06c485b8346a81f4c3c6ac540d8b5a3d229dcc0f7009600ec75e807b281a047c17781b70fba1f843e687a327720ce41ac8f3aa81b1f0c3ef81b6a81711847a183df0a1a100aa04c22f2029501e254859ea80b25244a28084a807004405754018426083c79d830d1dfd4ffe04c900ca7fb040c95052cf809e4b3a9fdc01d004a02129fcc1c905d94fde00d802301094bfe824812a861f0c3c18086ea82434bfc09053f5809642ea9e6d31127992236458888d0c4d4fce094904320914fc6390871f0831459e02783df22cd4fbe096830306221baa2bac48f0ae94fb634e8638a5db055497653eb813619fa9b4c22326d14fa603f8146a76b00ec9da53e78076056421593b4a7cb0224058523d82ce48f29f1c0df20154f8602080e701094f7e233867ea7bb10741ef93db88064f661f793d79062211a9eac6a5275d0a66236867e85230a4414c867ea5cf106c41c92e6a7a7141c09c53d181f20bd408d53cf84b602c29dbc213276d43de87b8556a79b059c2908144a7971e849e4c8210685441e0a780fd220e04da9e3c21906520d0a950c16d25413fe603e8ff8a78b00b406353c3841e4a5a9e0c4a70ac61bf42794005909242e40028402a09f06cc827811ca00703c480153bf807e109c85c4c91862213a49c14823904632440cb8c9ca77b26f44d683ab134d4a660669298a77705349dcc0f7026d4ede19383428027004c0ec53b5a1724ece3e3811ca763037c9d7c097018d4be63d192f8a5ab4b543cb53ada1721cb440f8348a75705b426e8582a753039c9d3c16903794e960b0810102554e8e3d187b922214e860b984350b054e7e0b48130a73b04e49cdc8c90aad4e66081812ea6e705849b95397a1f202fa9cac7dd27271f3409b5391829e04e29c7c83f0fa54e3606c9066a71700ac09453898cea164a9c3c17b270b16cc250858e91d343cc05648e791ce23a4042538382d604c29c0c06710860fc28aad155056d4dfe028805708f14df646c9082a6f7137493353798d161c243b651f38e0647ca9bbc5b90b6a2e5a5cacb950b6e2e7218fc31f0aad46468c8847ea6eb10841ef84bf080e1564424886ca6e70404094537182ce149421a857ea6df14b429a86eaa6db089c103536b820205840a25369838a07b29b3c0e920154d961448f12a5271284949536385d2094c1bc536182d204a29afc63f22da18da9aec61d045e1852010d0bd0b5600828f4c3f50c3934e60c291e88043008417186e90dba34e41f984f526b705b4813535987ba1cec3a386eaa39f03bc8e75357892a039c22b53558d7a0f727eec54f0e123f742ed535381c2457a9a8c6e90b494d3e129825511794d3638a876ca697122c8ce53498c8243529a3c727225d4d163939236a68713cc22884f0a46f129c91b53418e2612848c3533fa2fa1daa99ec6e90b2a166c7db8380a6771c342a593398ebe4cde8ae872ea66b188c39784010a8614da999c41721aa49642a0863f20be08a4998c03104054cbe2e38780a65b) (ReplayFast.packedGroup 6 0x2140b38f47097e488c9da80d3019a4f6ea078cf4a447013c0268f4328c23c4a3d2c0611c46042473c8dd101b6488c7a3816708861e92911c0db0326055407a9222891f37440308e23021239e40c98155061e03d403e80790192123c7a287a51e8e488e25f85d7209d1ede2358f4a8f4b37440308e23021239e40c98155061e016407a8c3326321e9425d940d276a160402785251e851e960308e2318664c642bf85272865123e064807900fa042473c819302aa016407a8c3301ca356402493b5097612fc7a38f49263217c42c1430f80c2388c085810d006630cc20d87a51e8618447a08427084a3d1c7a281670a4a4fec20c848f09bd01866e880611e8618447a0830f084a3d14a0a814d084e3d1c00e8033084a3d1421b92911d7a1edc80a938f0fa61eec3e792f300be00c4619937519ea117c942867f1cf209ac088810f244607b29bac08926e91ede2128f4500be03940758d5919ea02249ba87b722214dd60cf805f262b43cc057529182e203bc9fd430f80c23d0c21b8dd1029a012c01d8059004a00c4019931525e64a4403c80c90f2e1e8c3e687af061e4dd475e93e101c233d46ac93e504b250040f6430f8056009400e803118661d54a24912d061e0d62948c14d009600ec02c801d202a4e3c3e9929121714e3e0b88ebd02e64dd607a8133272204dc27c901722554a460b89290a62b01847a186111e8237440188f47097e4e3c0f693751e7612fc21b814d009600ec02c80f5006630cc1f888391062210c3e688690f3e1f2c98293db04d64c5427c813b067615629edccf501ae032ca0b5375829a012c01d805926ea4e029c7cdd10c223d0425f814d05de4c143e3883f07e14dd600e80c9202a05bc948cebd01b60334a0b51418056009400e8031252101866e887a500c23d1c8a081f0a6b3035c7a251418a0e0f7c25f93daa20f141c3e081bb908a100a030c7a500c2374422186111e8206ec87bc133004a007401880c9010a05cc0b88f3b22563af41948203019a50420ddc3df0886053402581330076016401887970f46019c42287e110860fbc25d90f727f6441c103912b0eaa160c2e781bb036e3af2883c4430c3e194420384f90afd43de09981732256081c30f84048f4b10740f840619ba20534025803b00b201847a384430c223d041ef90f71e764504883850d1e964d64033884307de12ec7a485df0af21cac3d25359804a0074064808502e23af406d80cd1e8a11946ac52bd889e3d22883c3df01ea441a8a0c3df01ea13e4883c13b0fa6212420150f78886012c02c80f502e61d549fd9449019213e48a04341a5d2101a030c06103e318447a041b5887a4b9c7a0405980ca4d6471181f11e7608847a68059086e110c21e8f431e8e3d040da8dd128060ce403041b583e23cec1108f4d04323bfc1098f13041a00c461981b480b307c479d82211e9a086477f82131e2608340188c3300b206d6a2992bc80b307c479d82131e2608340188059040d018625f83df25964e3c1f7405983e23cec10c8eff04423d343088f411ba2084c78993591c46018430f86331e8601647a394030a0e0d049ba405983e23cec10c8eff04423d3487b86111e82084c78986331e860f7c32886310c3e183c6e893591c46017402c8c3328ae15fc2bc81710b9e3af488386eb022206d2883c1f11e764d64711805d00b2043c0dace790326441c19c81b4a8af4d64711806500c203d427c8407109e1f5c09c543182e24f82a00c2e7207943de012801d006200ac8468dd103e23cec1108f4d04323bfc1098f13041a183c30884f3040e50340f88f3b04323bfc1108f4d0c223d04012801d006200ac84684bb04263c4c0328c330c3e18cc31886511e861bac1ef810f07de39e441c8843108a1f2c20392ed09f24b5c75e462d84d619fa1fdc62d040a1a6433041f187f644cc0f843fb804a0074018802b03e242341068033186643dc6e883fb1e8610dca308f13041e3bfca008705061e4bcc5655401a562183c56550f782d60494a33904306b10fee012801d006200ac0f8908d26b2388c106811507f60bbc9588f470a0e43dc9ecc70109e543de10692b11e8e0454012801d006200ac0f8908d09760194030805d01ea30cc87b872b0dfa1cfc2ac84f10dd621a408787c31cf250fc08e50f7a5623d1c1ac816f1d7a43dc2eb92e59e8a4b262258f4887f704540f884bb26b2388c0328061041a03d408f87c107f63d0496494311e8d4b260b987550c1a4ac4964861106390fee07a806103e212ec08f87c7107e019497241f1a6b2388c030805d041a03d40f88f4327b20bbc17383fb28023744a36831d0c223d04a018f4702e61d54a24844309f2160c9fd85cf0376515aa36c70327b150061fd93d905ce08340188c33020e0c44a0086eb28d73c4ca29c631040d500e2838061260a1f044229452a48f0f14987922490cf17d47a443fb806207c443386d70c2a0fec01881f110ce08347a682151e26081c38f821b1dfe4f640f594030e4e187c1868dd105de3d0c9ac8e2300ca018402e80f50afe3d1c1ec8ebd248e51a667a946388a23d22923c50728c6067c203811b0022491aa01c03103e208347a682151e26081c30f93d926b2086c77f830d1ba20bbc7a18e2300ca018402e80f500f205cc0b78f471d7a141ca328cf5033e046c3e087c7108a1ec4a018406a8cb)))) (q (q (ReplayFast.packedGroup 6 0x4dc2030cdd102ae3cec0aa943a80233744012801100c205540ac8ebd281a3d1a030c011091e06d40308eff1ba200ec02c80f5004a00741fd87a51e8e110ca068ebd252e02149b880c901be03ac27c8d591e8a4e3c4558e230212149473c8f430122107c9d1538f8f9e1f343e187dd023a06cc25d85cf0b054a5e221805901ea00c40b381731c463cec17a811b0f821f1c3e490f90fda20849e38f3f252e4e3c87b820305020a7c0608d58a71f03d4977c11b27261f0294bd2971e251e9600881b51ba203d4a0b811d0f8e20fca318f41084e0fc22f8c16302de44aa1fdc011036a018477f8dd107f65094395805901ea500a1fdc72b036a018477f8dd100b203d408e87c910420fec7a387551e760bd41a443fb80c206d43a1854300221d446e88eff0056009400e80311e760c5417a89e5211a4d0a008cdd1036a123c67a85f100221e947a3815927ce03d408e87c700b24e3c97793fb1e8e056402f80d301ae032c75e8f4507f635629f3c05901ea106c220935927694e3e07a8159023a1f1c247805901924bbe9df860d1e811e96247805901ea009400e84430e9218347a087a51c46053408e87c10f9a4bbc0429371019213e49da84251e8a4a449c88ebca5df053402c8171271e3af47a1841d25dd4dc6a23857e8f4b110c247805901ea009400e8167010a03243d293b5083a3d0c41bc525288e4dc23d2c1091cf2022c00e8443004a059c042806302aa055c75e8f3b25220384a248f451ab213e42928f4307be20da008cdd1186600440a6815902ae388c7a38f3b26321e94988401199ea17c40da8dd101ea009400e811d0022032402f80d301ae032c75e8f451ab2110494880851e8e0fee0b1816f22ce388c22087cb10b61f043e6802b006230cc28392cb0ab244ac39580c707f6441e14e867e802333d42f881b51ba201840088efe8f6313647a44011891e03d402c93b5083604743e387ed0f62009400e8033186602bc00780110116022473c8d59021204440878e230dd6441c7a392f31e86107c7a280e5010a05cc79d92f185ea0772883c0f500b204749f391071e8a459e2308f428be3123c0da80611dfe374401d805901ea00942f88f4702b212fc7a08f4908963d1406b842b21721e7c3d187c721e6215408d80af05ea022479d8d5925e23af42eb847e8be312ec0da80611dfe37447a484431866459c71181672632160c0ec93710b9e17c475e8f431e8a055420f87e4a2cf016407a814d22ce1caca01c7551e760bd408d93058f9220841a45167829a110c01d80f503b23af4069930502360bd479d81730b06459c2e79454a60b012c221805901ea1f043e387cd2172459c9c78f43083a107ca01516783b23af4982857e83b317d40b88582836b018477f8dd11866076425d81170232459ca198cf5033239e47a481090222043c71181b528ae3d1c2fa817124fa160aa2bc04b007601640188c33097e3d042258f450c1a035c21586eb0f3e1fa49e1946aa8670094a0694259e8e505e25f94631e8150362219430a2cf045c25d803b00b203d46198ebd0326067c73c8cf51e920424088810f2772388c025830f1e8e49f42288f41089e3d1421290b90fc61f4c9c884f90af23d4e2e781b6861f12fc2288f4083b3018477f8dd10076016407a830f2446388c0a681d91d7a064c0cf8e7919ea3d24088810f1ea63d1c8b38f43277250342158427280550462258f40a81b0534025803b00b242e43f1945d036d4ee606d844f1e89459e02584210a0e4f4c3e987d72172216c0d785569ea73af40a6803b00b211447a08f5322ce3d0a982c4f92721459e20e844f22ce036c7a24f53986649f40a680f500664bcc37584db1ea64e3c0b987cf1e761f0c17a811e9ea711447a0814d27f6160c06480eb0b9e3d1421293b883b3374418792231c4605340308eff007601646198f531cf204440878f4903b24fec06480ef1e8a4c147a3927d0bea160c2c084db09b21bac7a08523084a459c7a1530581de3d14064814d009600ec02c80f5085642e43e3811f05ea50920eccdd100c20c3c9118e23260a33d47a4814d00963bfc01d805901ea00c40b8816f1e8e3cec17a811f0f8e1fb4a0681d924ee005c789910728c23d0a883c421220d503602c80ab21724efc21594039e8250062258f44a60b053477f805901ea00ac012803127c2039c805816f201a096479d824505ea047c3e387ed24ee516a7a9d2231c46053402c802b004a066467a8f4927c2039c805844f287e05c40b782591e8a3d047a38f3b1ea60bd498287c70fda20fc0ec801707dd488e01281091cf2064c0cc8ebd19ea058c9f0430f883610dc2208443087a3d0c7a28f471e8205640da81f11c4506d62218f47087a3d0421b8f4307be11047a28507036a2114a1141f18076016461981091cf2066467a930f281a3562030cdd1007601640128c3300c2388c0848e79061e07c475e81632446500ca00819919ea3d249f0930f089e50fc21b8d591e8a3d047a1940d81a2459aa01c163186612ec3088f41097e3d1c7a49319088617d42c154019ba201847119223091e07c475e8163061e016407a801d0c224ed47a080c9202a4b647a15223986605640ab8f471e764c64a1987a58a4e5122247c031244507c60f88dd100c2388c0848e7903260554187805901ea009400e80311866123c3d28f450882) (ReplayFast.packedGroup 6 0x10bc0308025003a1f2c42d829b1e8210c4042816502c63cec75e872d28ba157214dc7c7107e00447a680bd1e8e10bc1f841b980223d3405e8f47085e01846e8805901ea388c025829b03723d0425f93b5258214142838f4b1ea63d0a0dcc29b1c4600447a680bd1e8e10bc0308dd101ea12f41968ebd25823d24217804b00760164187844b19ea3d1406985d7037112f6025803b00b203d428285071e963d0c7a9845d0f464ed47a288550a8a11fa196d4690fae3d0c218829b1c46012c0088f4d017a3d1c21780611ba200ec02c832d1e7605bc9fd80c901c21e7c6ac90f30be10cb6217803b00b203d4618872d220a130425e92e50096035c97a87a10f9a20ec09d864b0c9a0c94195832d0d122232882c11d220a15623ebce23009600447a680bd1e8e10bc0308dd100b21f5c96587cd1e92114467a92f528011f5e6e880111e9a018405e8f471c46012c217803b00b200c443293e719ea1f5c6ac844d1e8a0344a01484f909e019a3ebce23277237440088f4d00c2388c14d87d7005600c4619905504060a7c79f83291e76491c80553e7806200447a688651c4602f47a380611ba24f9c101940d01ae032c7a28d59288a0a7c0b78f3f06523ceaa06c04b085e00ec02c94038f2e211420453e79c464ee6789912b06620f32432c61f0c4250ba3ebc03b00b2032407380e1259e33d46ac87af0be30224057429b9c46012c0088f4d017a3d1c21780611ba200ec02c80310fae3d0c28388651d7a17c47a0829b0192039c07092cf0f2e33d46ac87b9108a4a8c20482810c42516a2f8c0bd1e8e141c0088f4d085e01846e884bf07be0fbc41888692856156214dd2e500223d3405e8f4700c237449dc946900223d3405e8f4702de3cec025842f00c2016407a803118664bd43e6813b0be20ca482a82031e7e0a6c33f53b9809610bc01d80591e92114467a80d7217221b40de85cf2856156a432cf4d1e8e10bc43247d79c461f5c21984311e8a3d049d180bd1e8e374425f804b00223d342178061007601649c053a3986643de06b93a290cb00ec02c819f257a33d47a48f4527720c3c2eb831e8faf388c432804b00223d3405e8f47085e01846e8803b00b2009400e87d30fae42e442d80c9010a3d4c7a5850521ee4a9e7a284611ab2032c95a50f7885e036c2e88ebd0ab605bc3968f3a9ea7117423588679e8a03446ac48659c46012c0088f4d017a3d1c21780611ba200ec02c80f5006204e409b85051e9611742358f451ab203443cb90f901820a041018866817b01840088f4d1ba200ec02c80f5006200cc61980bd1d7a3d4c7a1843521ee3d1406d842d10ca488c0cf8e2319ea012c3cb90f90f9a04e409b84f908321a74953820305020304a0752a7a25618e40b9874126e121960088f4d21ee3d1421680bd1d7a036c7a98f430a8601846e8803b00b2219471181091cf24f9c6ac804923ab4754942486581b600ec02c80f51862012c3cb90b9276a1f343e3811b0df24a9c09c813709321c6c28882d910c94a9e06d85d5254d4f9e75e80db1ba200ec02c846b1e96175447081b8a54f012c0dc50f79ea63d0c23080bd00c2004487b8f4ca4c711349538cf4a1ef3af46ac80cd0092374495e80591e9243dc2149410a1ef00ec85d4f5380c200447a68dd1007601647a98f45087e43dc711810902ce39e49fd80c901ca4b3c6ac87b9250943de6e880bd1d7a3d4c7a292bd087e018407a8025003a00c461992630192034c87b80cd010a33d409b8d5902e61f3c79d87c302360bbc17a8eff03da09ac9ef5263817a3af47a98f451ba2498c95ec19f256b4af467a52978e8a1ce49885263809e01640088f4d084601846e8803b017a42ec75e4f53809e01640088f4d084601846e8803b017a3af406d90b90f8e4b3c3d78f5302e63cec9318f41252e067ca345297817a3af406d80611ba203d4018811b05de0bd477f81ed04b202cca3452639ba200ec02780111e9a108c02c806101b61e7c41892629ea7374401d804f00223d34211805900c202f475e80db0f3e20c47a993fb08763d04931c3df07d93d4e02c80111e9a01846e8803b017a3af406d92cf0fc201f47a9804f00b200447a6842300c2374405e8ebd01b603d461992631c46488c9da9291897615ec2c185270e8a4c42931c04f00b200447a6842300c2374401d80bd1d7a036c85c87c70f2e1f3407a92911cf2498c7a5850d27214a4697688ab09764ad2931cdd100c202f475e80111e9a108c06d804f007601643cb87cd021e018407a80311e9244c48ca8203026e04cc433cf132256123e198945e817b01840088f4d00b2009400e8171091e3d1421688671c46012c05e8f4b0bd24a440b89262817b4a5c7a188671c46012c0088f4d091e3d14216817100c2374401d80591866143405e843b1e820f7c201884527b71e5c97a93a381a24f6a05ec50d00960164012801d27c2021467a80c901c24bd400080bd1ab14a5e4338e23009600447a6848f1e8a10b40b8806100b2009400e843525234f840428cf50192038497a8d5921f20224888486782e200cc619810d02164a447a184350a4a106443384dea52300447a6848f1e8a01846e89103809e042473c842d007601649488cf50332022c06b910328594a460b880e71e921e962fa81bc891f10fc94843fb986610d429281b528824dc20dac7410a4e)) (q (ReplayFast.packedGroup 6 0xec0dc8f4501b6018496a41bb8fa622aa0dcc0111cf2040c6e8810f022203d49c8814f257a03d43e988490076012c005807f0106016461981b91ab2033493190b91e82109c2148f471e9a49f49c741b988c23d0c9648f41083a06ea008c0f527221f4c42492991ab200447a281b900be06ec2ba430f838207e20ddc46528163d2a0dcc0111e8a012c0a780f527221f4c94c8d5900b24b247a0803f217210748b340118096053c07a93910fa600443e790f300b2036c7a480bd1e82114418740bd807e109485c401180b200cc0c981951ba233d47a48105020e518c7a0844f007e3d1406d80612171002e02c80f500160404711804b00223af40a780bd1e8a06e46ac80cd0aba3d1c25e80eb19ea00e40dd8f4309be4e443e990b9083a15d69648f4089bf13e42868f4b0bca3fe426e8f488377004475e800b020639e405e8f450aba3d1c0b681bb037235640808e23020e0414012801d006630cc94c84f926e210642ba84de8abb004475e81b91ab2033405e8f4500160404711814f020639e402580591e92112c7a0803f084e47520ddc0111d7a06e46ac80cd017a3d1400581011c46053c025805901ea10cc21f84391e863d1c7a093d3277e1f4a0dcc0bd1e8a039495a800b017a3d1425e8f4703723d040808e2300223af40a781031cf2012c02c80f501a606540dd81b3277e1f4c9e9945d1e8512f6012801d02da10fc04241bb83723d0401f800b0202388c0088ebd029e012c02c87e10fc61e8c9df841b1e8e05b49fd41b9a5ca02f60dc803f1e82016400581031cf2040471180111d7a00cc082810700c202f4a3441b98066002c082810700c2004475e80db0202388c0a781031cf2012c02c879721f206e49428d588373002c0808e2300223af40a7804b00660414083806101b601643cb81b91e86040c73c80bd19ea009400e80df03763d1c0b6829b886a02120ddc0f500b2002c0808e2300223af40198105020e01840a7804b01b61e5c0dc8f430f9a04e428287b68373002c0808e2301ea004475e814f020639e43e690f9108a06e47a68059006604140838061017a33d406d8025003a00c49e988651e8e05b49428d5901be021421d8f4107be10120dcc03300160414083806100223af406d81011c46053c025805901ea30cc0dd87970f9a06e409c8f4309f24f4c7a3816d088649f49b841bb807e00f47a086111dfd06e621b80f500b2002c0818e790202388c0088ebd006604140838061017a33d406d814f004a00c487c87cd026e5184895903f250a037c6ac4061883610b420f8f4d00c23d0a05ec1950072036c057c14f27e90186619842508563d0405e8f468023002c0838105004a00cc619816900223d1403093fb27c233d4057842d084a10ac20f8f4d1e823d1c7a180bd8c1a4bcc37540af820639e40808e2301c2356404580390192012c083810500b230cc88887b91e921e8c0a881531e763d1c64884dd0bea4eac37587211ff102b63a0874d209101860308f4700fa002c0b486010379018620d807d00223d1400581690202388c0308f4308623d0405685051e9606f42f18f48815b00fc0808e2302a6012c02c80f502721f4c9d190b880c3002c0808e23083600447a280310a0e01847a0843d1e9a02b44228865081102b60308f410202388c0a9841b0096016497a946880c30404711850708360f7c0dd803f0202388c0a9804b00b230cc9ed4011801605a40778f490bf206f2005c1b9015e058c05e8f471ba2002c25f8f410022013c0248f431ab210c407093fa802337440dc81091cf202bc05e8f47001612fc7a08f49287e0a6c0088f4d085e018401d80590f3e43cc05680e7061f50a467a40ad9ba203d401581b9021239e405780bd1e8e002c25f8f411e9250fc03080111e9a10bc02c829b007642e43e3811b05de1e7c87987970f5243e40b18025003a00c40428451086233d47a1808b015a09640f68eff05ea075479d91111ab2031c14092fb1e264bdc8bc820680170a6c0dc81091cf200447a680bd1e8e10bc0308dd100760164619800b033233d47a4930f08a235647a080492701002e0dc80af02c60a6c0088f4d017a3d1c21780611ba2016407a8025003a4ed408e804f0092002c3e38f431ab220fc070808508620fbc7a040af853606e40088f4d017a3d1c0308dd11d7a12f47a285d7021239e40c980f5209e3d242eb81091cf2064c217830f19ea022c05787b310a211fa25ecdd10372042473c8ebd03260a6c0088f4d017a3d1c2178061007601642ae8cf5011612f498a879e8abb37440dc81091cf23af40c9829b00223d3405e8f47085e018402c80f5089a3d0425f93b5097b013c02494151e850a6e0dc80bd1e8e374414d84bf1e823d2425e8ebd01a60c3c67a44bd82c6511422884bc85370a6c7a180c9037200447a680bd1e8e10bc0308dd101ea009400e855d010a488c0b281631e763af439680db019a44147a28d590a0211947a5455d8aba020414d8f4300223d3405e8f47085e374401884391e820f7c97388450bda219420345ed817a3d1c14d8f43019214047a584651ab2033475e85ed0379157661990f71e890a6e05e8f471ba20a6c260c4bf1e823d24187844b097b4d6467a429b8372042473c80611ba203d4619829b023a4abc9118cf5261e10cc433432d81a23d1214dc0c9037200447a680bd1e8e) (q (ReplayFast.packedGroup 6 0x3d040dd810d1e8e005c7a1806100b6004471181011ba200ec0848e790016016477f81df09823d242288cf5289a1ebc3e287a327a2013479d82271e25077e09f8f41037604347a380171e86018402d80111c4604046e8803b0016016407a811d220a1f1c3e5872d10b63cec2ab82271e26013485c8f531e96174497241bb8022388c0808dd1021239e40cc9468827f077c0088e23021a3d1c0808dd1097e005c7a1806100b600ec0848e790016016407a822d04463cec789872d009a44142ac8193027e21b475e8d59217206ec19641df87d606d63208618821b005c7a180111c46002c03f8083006630cc292937127e21bec98840618022388c085810d001601fc0418033186601847a281b51e9a10bc2148f471e82149495d937127e213420dac0330022388c086810b00c23d1402d81011ba2002c07a8229045e08d47898eff1e760bd40998f47079a077c08f41338022388c085810d001601fc0418c3324fa20da00bc0111c46042c086800b00fe020c6198017084210742118f471e823d3493e860d26e2149c988401780b6004471181011ba2042473c800b02663c4c1148f4d002e064c0cc8ebd1e9233d4a1f844f1e823d140f884bf22063d1a00bc0111c4604046e8805b001604cc78982231dfe089c79d81091cf24f440088e230202374402c87c70fda1f04422800b02663c4c1138f3b04463bfc17a8403002e077209fc0111c4604046e881091cf230cc11b4133827e3cec0998d5900b6004471181011ba2042473c800b186606d41178eff03fe4f4411bc199261e33d20ffc00b036a08bc77f80111c4604046e8813f1e760bd40efc7c70fda4f0a0dac13f1e7604cc6ac800b00f600ac06386a5050207bc02d80111c4604046e8805901ea3d3411b86210812211c42687c30ff220ec0ff81b5023606e619d864a836b004471181011ba2042473c8199097a33d209fc1331ab200ac005807b018e0a0402c822d046a3bfc7a681c10ff504ce0088e23009e016c0808dd1007601640998017080621143cb80cd01a23af40dd8f448267013c02d80111c4604046e8803b021239e4005807b00b200ac09f8409080618841ef8f4d1e8208bc11a8eff1e7604cc85c87a10f8e1fbc9e881b9033233d2099c0d1019604ca09fc0111c46042473c8091009e016c0808dd10076016407a8847108a1e543cb83df01a2032c7a081339e8a113467a405b8022388c0808dd1021239e4005807f00f6020c02c802b1866018c02d815902ae3d1c79d822707f606d411682351e263d0c9888eff1e9a18840e0874d26e213e40568d59012244443df8408815b031c14087fa8023002c03f80831866004427c8133029a05440a98dd11e763d1c056937082670044005808309f201fc09f8f4726e21ce41f88f3b002213e4005808300fe04fc7a393710e5604cc02c80f51866077c114822f0e9244ac77f90491ba20bd41a28201a72620620efc01109f204fc7a383f11e9a0bdc005803301060c54111820100be137c73c8eff0832187c79d807f26e21cac03d8059005630cc32588950f861fa423690491ba20bd49e881df033209648058cf48403002c041801109f201fc09f8f4726e230cc100848f1cf108060058083002213e47a6813f1e8e01fc100842d08523d147a087b12575080600580330106004427c82f7062a088c77f803d08320804025807b00b200ac3d187b9250a031c6ac42f787e23cec00884f90016020c03f813f1e8e4dc4395805901ea30cc7a1850d1e960bdc1118eff09be11b48248dd10bce0bd42bd84bb260a047a236c01109f2002c041807f027e3d1c9b8813308d9137e005808300fe4dc4619874502210bde0088f4309f2002c041807f027e3d1c9b88c330c7a0bdc247c6fb02210bde7a68f130c420fc400581332256004427c808300fe04fc7a3937105ee11b636d86dd0dfe1bf4098811285ef39e4008850d1e96143c28583f11e7613e4005808300fe04fc7a381330056009400e8031186230cc8248dd10bce15ec846811305ae0b9c5c189f7168e064c17b85db0f361b521f8c01109f2002c041807f027e3d1c3a99370862b4fb420c411182224b1209fc0110096002c02c80f50a0e14147a18f4b1ea611747a2842b027e39e40818dd1007642e43e98137062a089c2478f12862b3cec00885051e96141c7a180330016020c27c845d1e8a10ac02c804b1ea604fc73c81031ba200ec85c87d3021e044420c813301ea30cc09b912b044608a431a8eff062a3d3437582f50e5a1bec533413f802214147a585071e86002c22e8f45085611ac6ac8f53009604cc02c80f5250a1ee43e887a3026e00f477f822d044644aa008c13f00223af40ddc60303750f3625f85748377472c005413f80223af400580f51e8a06ec031814d02a2054c6e88f3b1e8e089c78983f1079a0cc409f43f1801608d41168eff044e3c4c3ea87cf0fde20c42368f4107e24f0c25d82ef273d11b6270939f0622185a0ddd3a3006606ec6e88105020e01840818e790096002c03d805901ea00ac61981390fa61f343dd90b9000a4bd4942803d1e8633d48058d591dfe11b431641bb8076012c005805903761fb49d190b9085a3d34114822f046a3c4c77f8f3b03824bc225ec00b00f600ac619862d201506e617a927704b2402a008c04b00b200cc0a780111cf2044408781031ba2) (ReplayFast.packedGroup 6 0x12649c0545d832639f2a2dc835098548ae303922aa8af151ca27cfb5289350ac2614815902a2342a23c64f23e5511604b8474a6df015c896936f022551069a886ea9fff0b7c37a8ffea87f05ec2c9543b8dea50ce24c87169fff12647ff45038a0622caa17c6fb25312c2636d8b08a85b0664671542b8c820fac30a5425885a11faa0bc157098d505636e86e30ead5046320874c9fff1c6c7ff540f9fea428424d817b279150360c984c6a817015402b863ea5ef1a2497b528b8e1e4a2aa01d40111961d8aa00c70f05b244529fdc703098122660fb8898a7eb071410253ef8d12190c3858624a7db1c949924c3f85b230fa08dc0f902354fa601d803f0995215642a883d07d94f9e321870b0e614f96381861a8e2f181c38b53e3a09204ba9edc251049a00da9eac111030d4f4e35d86be987f30fc88a53d1895e1baa9e7c03507ea4a627dac6f11f694f262c9867506c94b0e37892c2a3f312648fc53978de24e5a9e3c67506cd4efe35284709f6b1c347da53b983263a129d5c8272747164c33888b2a3cf05ec55747178e2e22ca145c80510fe0a2c35681ef23cd4e5e303870b254d4e4e32091f2a71f1a6c3918638a703151c263487b90ee21ec459882d0ce60da288ac6f122294dde022804104fd4dc60f78638a6b300bc0198186a3f71c348fd41918066064291ac11103214876381921ca22f1c3c91a4e7b8e4e445a67bcdd31cf6066467b534f9bd2342c0cf8edaa69b069476d531782d64aca98ac19b1cb14c1612482e3073e0dfa97dc1f722c54bde32186aca5e7093c1be52e7a69e4d441bf4fd78e063f5a972cdd71cfe066467e52e38776491296fc1191bd14b567428ecd032a340a969c68d0d594b2e328871f0c713f5e30a8fd70c2d4b1e9638ebca0f300bc83c52c99cae067466a52c799ea065473c52c58df6194430b52c38e1a151c39952c18c82074c30b52bd9d86375c0c98e7e882b015c20a8036a57703ac09948899112229295cc6a50549459633d9164a56b126c2c95041a082417c2a052b185d2498c1c052afa6ba198430a51638e161a24321862522c61cc2953c49b11614a8e9a7935107013f5e0f28fd6a53318749ae81eca50f447c04b8456959f1b5c56751a1848e4682942c69f054a2b5431c4319a656051c0b08318a50712d42ce43e7806a0f9c42d527d849209da93bd26326012eae5c88a0902f62eaa2dec4af0b79498e016803103113f46158823b1fa20982454c8a90d59200640088d0a2fb45f43b65247a64243449194b0f85b60e14587522386761c3c39849d38df6274a001c04b000548463ae9210a29f1c048a750218eba40823b9c6070ee521263408848907f1a0441f4005884200128fac2192791413e0aa904ea3ab05ac9f74dfb80ae37ea433c71510cd20de3818836802b057c00a51b7829e4f1a086c70902192e569bb8b94828301cc0a051af820247d28d2c44325c5465e2ca91a4a2ef1c048bb50d38b66434a432c2df10c9216e34d885aa2cf1a2c9a642318e4a08c209dc1530275137e02984dea28b055c9e8514181a24a12882c0d5279d440e0689110a1ef03449f250ef84324c5a829c23525a515d62208574a00704948a04ff9846a4ac27f8c22928c13d4e22192f29e9b032c9514f4381a24a1a7a0c0dd25053cee37d91969e271c048a248af8e2222ba455c14d1155228e38888a285270894149488b8086222a77fc0cf05724e5c4034c3381be4f5204bc09727c52d1e0b492b293ef1c8c963489d8e0646da446c1c520a5219e1d48ff120c5219611f83a906c1216e391935e909346149a6455d85ce157241fd17d269920de0f591b708a209f23fdc2bf244d1f8641688d10ec51f5e32c91608f8b224431247b78cc619a494f47b38886160a118c69b258e14c431f418d846206323d8d30106fe093c101431182d604c418892fe8f4710ac06e879689d71c0430d44d789ae13ac375413b8a0e03f409d40158e5a0d1a002c04f0a0e000e00a800500061f4c09d474d8df6185a3a4c6a508e91d060af87a28dff03a409946d581c6457a35dc67b04ed193640587e28c7b1c842a045f18466400a2f6c0a10cfd179e38086168bcb03c411986bb05a915d635d90328abb0b9401b4559838a4ae2287c8bd0a17060c01b44df82c643ba260c75d235d12f688f82918522038c461448f914e1aba236d16905b24762204d0f90f9a44440068136855701f496f42a3855619ec15143fb8c0e1a2444e43f18d460ee412783db05510f36171839b1fbd0d163ad93ea865b12dc2ce42f78e561e4211bc38d13f907fe37d83e30dd60ba401b41f1895e171c2ce41df858a438a0ddc3db0d7d04fe07381338132402a08fc68126410436377933e80c302dc02dc24b0145016612188b4802f0534961401188e6403c34e84768017002c00b84f900224fa4711401780b6004471181011ba200ec005805901ea005c7a18061021a3d34114822f046a04cc7898eff1e763d1c02682f5027e047c3e387cb2172216c7a985571e961744953413f801604347a682291e26013400b8f4302663d1c030805b0022388c0808dd10076042473c80590982505c3cf8cf521e65132086c0171e86018402d80111c4604046e8803b021239e4005805901ea04347a3813f1e8206ec0ef822d04463cec789872d009a4414260879f1e9243cca2741df827e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc41c794b71ffe4a2c46688cb118a265c4ca8bc31782127c24e889110fe217c7fa86810c861a249f786ad0d5651d4397836303e607d419f81790f261e8a4c2ca11143e2874321928c930712bca5285c70b4a05dc45a89f5170a2c743409120916b0b7c8fb88c51fea0d8c44b838f13b11f161af86f1116a1f144c282df0e1e1bc44c1838f1ffe1edc8438bc093071cac25d85791422287483b937c916b27d45c38b83210a52da3e2cab705be1c3c37887c5071e531ca5b47c585be51c4257872b0f220d7c37889cb143a1a3c84188d7104a1e643af8fdb0cd20e0c1c488b513d605dc44e81eb0f8a3f821afc35f13ee171c378898313ea2f2c46594b6930726d41b2c38f1ffe2a721afc72b0f221bc425d83650af2260c4fa8b79170e0e3ca5b84990a8e1c3480088cb118a20d47dd8ff506be530a4c1c365130626165108bc5071e3ffa4c1c2df28e21c3c1b286f115e6260ca43866b0d26536424c8b2c86cb1bc44c289f5170e0e3ca5b8709118a3eec7fa876d0cde52841b249858de21c3c4c28ab693071db44c188d70cd2460a4c2c2df28e21a543ad867f0472260c331934b2429260e4338389071e27aca2389ca8f8b114482b411793fa2dbc43b86f10e561f1408b8b9f29c61e14a078ba0822f1f145cb86f1022e1e144fb869b0e4647dc2d894ba822f21dc25d872b0f8a15e44fe8b970a8e12645b7870f130a260c3ad86f10f222e8c3538695296619fc46588c5106a217c7dd848b098e130c9618fb50eda3e5c08b83eb08520cf434990ed08aa2c94064809b20391f165b7870f13fa21dc378872b21322e7ca718785294a4cbc8fb8ba1164a1a1c466864303ee1f12a71c7911746420c84388db11ae1a14448879915ce4784a438b4b29ca2c9284cd0990b8e27da84cc9fd0f222e8ca5988c51f7642649a5c5b1269552ce92591e115ce511c5a5540f8d022e5c3788b9f0c863ed49f6d18311754e261c9917ca3171a2c42450778de2538a579c72b097615e43788af329662c04579849929b1317e12289de973b2334465889110be2e745c18bcb93ee1a6c39185c729722de25cec6f10c861a247da86230e5e2de420085430b8e4fb25cac72b097615e43038c5f0a8e2f0243bc6f1097616bc6308b95173a126ca07870f1166209c43b88cb17960da4a6c91f70f0a2e8a1b4c17b06d12f2ea6c91f70f0a28821b4d38906d12e765ca84bb0b5e2e7450c8b8128e20e3c57d8f7f07420f3c5b0833b1ed52e5625d85af18c61bc439586cd29d2503c16f8bcb0f22462c5d18b950b6241dc9434bcb8f0a2f2aa07c9f5281e2dbaa74cb9d05be2e02a4ad0dd292a236433588b2a967151c62f5471847e0e34a5990d106c12f2e37882df17421a043af88cb10be2f2c9619427172d2f2e37882df17421a043af88cd11220c8c19293ef173e1c8ca138bcaa31327dc34d87230b624624a3854e7a73204bc175837aa9cb4e4c88d54e38932151c62f88b29f973f2c1b454e18e4e105c92c94dfa5a21502a6ec2290411536e0fb93eea9b322c445988d711964a3aa6bc85f28760c849614b2396462312a6ac6430c45534e38488a099b31a2c66c54d18bda063aa4ac76b11b2525446b54cf882e14e2946c6f109324a32a2bc49928ad50ae42f88350de21334a15872ea89f314460fc3d3183d49263d3885d1172513a264c54709321bc441a885f2492132294fc3ab0d26090c94f5249a8563ed287ac5ed030d439e425847e9efb0e3487392489dc343d409e435fa81a0d7c77083d31ef9533633d827aa997232c41a84c6a51f4a3c3af4415882a53261fa83e8a98f23147dd8ff5225153163af87630d0a2b741ca89caa9871db43378364a9831a3c3134b95972a2e8aa5fc5b91539503e1c7940ea97b05ec51050e1a0f61e6487092b4a5bf0e5496f54bba312232aa5cc5b1231147de3af94b90d022e825e5c8cb17961a6c4fb85b123122a725e5c8cb10c623344488bcb23ee16c490254b98ebe1d8c340838f143d52de1c78762a3131c342a3849910c6217c28891891f6952d637884990a8e1c3462888b2a11f190c9f3908f0d5952ce1c692489b5b0e246d654b1a0b2487aa3ac6f125864f9c5e051f7a3ee4fbca3a8bc0a3ef2f5c5e1870b23ed2f2e5e693ef179552be39286eaa1cf434487354ad860a1baaa55c5b1242952a60c98de6a94f0114021831ca94b1a8c99754a38b924812997c725265d52860bb8fd2a93f105c393869d26bd5276349917ca9371c9c90854998c9e4352a07c763281e2312a4bc1f70c4d5256459907b241141de2d8869709164d2c9868471173e2c9420090830d1e07dc83b54938d2e524624586bea91f16e48cf4b95972a462aa46c6930ed94f6e9ed8fe0a9173eec9bc548989165114a3949d793ae2312a43c75b290541de83b86269b5b1f846d654858d3242a28c5cb9d23162e8a058c089019602c2a41c69920355206023804128dd4f562f693d4a8ff16743708780a8fb298488b8a72a8f74454465547986e219fa943c48b250d51de32786bea8eb151c38690b2a7b712d425b93db0cfd51ce2458456a8e3172c54e546f89161152977c0f7029a4bbaa36d13f027148d62f692349977069465d546b91224fbaa34c3bb22a12c8e3878b22a8cf1a6c31b528d8e1a4a347da54639f6a2d62a30c047008a1872a2dc3eb28b5517e07088c2a703) (ReplayFast.packedGroup 6 0xed459f875b0e1e0f041e38b690e060b8c8de8317242e04542ac8b0124960e5c46688cb11221324a158bc516f22f640fb911b0e5a3c5a1b2cb23022e2c341dc83a50efa26d45418365022e0e94378835f02ee22d2368c6d106bd2cf637890848da31c0c368476784861d9a591c785161b162455b4afb83d62274228827e92af05ec553489f8ed20bda2c4c72b0ed21e443878117074a1bc444f8957076a426c2c44957913e1c3c08b86f109360e944eb82df1505227e44f870f12ae2e7446b87990d2e1bc48189203146d255e44f8117076a293244fc89f0ed20ef408b489f954e045c1d286990eb6406c4ab42fd867604641c382fc8da31d6c5bc85ed05ce061a2c4c49b1f96467c4eb8589146e1b4444f8a4c95e7042c0a447678ece0d824ebd4d90cca19ac4eb875e943b05dc44b483f8d1620fa4cfc69b0e464dc24cac81305f5255e5418a3705be51c208bc11714e507a63789380822f12ec08b85af1329045e4ab899f13ee045c3c281e9073a0e6c1c186f1298a2334465889110be28745b28b6715f6190ca529462943b204c378833b05b2500417e8607023228724cac6f103d2045c1cd839d298a233444888cb12ae267c4fb8af307061e141e7899515f72d945b394db16192bce4ab86a3022e093c0f4839b07061e141e883cf054a26540f78b6527de2d9a4cfc11703d2460c25d85af0b620e741cd83830de20f3ca6288cb118a42844ca8b61093641dc2c649958e1e0cec61f41e992ae045c0f4922f0dc648144ab877b022e40c40f4488b8d46435a260c99720b90f9e19d916283d3045c9b189570e1e1bc425d81e907ce16bca6288cb118a222c5798995133e1e14260817706fa0dec33d82d70dc61e042d8899689831cac25d85792142217c4ab870f0de2487c95a85b10ce227dc88b87a7041613045ac83230a8e3cd24cfcb6116462bea4cacaf31196217c43189570e1e045c378946920b60b5c2d888b3132e31844ca8bb887cf0f9c445916903d2255c37894c5119a232c402885f143e130419d8b0d15ba2d9c5b2899f1131287e2e489f69117509c4ab43e7822e255c2e4905a83d345a408b82e306f605dc823825523c6255c378872b0976287c2d78703294e42640f4888b237a0cdc59e83e70e46130445d879921c2480c57d44c1a58651d45e143e78eba130408883e6967b1d7439281112559287e4ab8117208e19ec997916905c60dec8f186f10976460c4fb87810dae42640f4888b237a0cdc50f868127da51d250fc11726c6478c1058957208e19ec9979169143e2bfc59e8bd7072e492c4cf91c6a30717244ab51698f0a255a25cc67121424ad21f3c4b900520fd41f38fd708a61104957499f9196267ca6b8ab09117040c5a3888b02560f74861c07905a94266171831d02062b2283bc67128f92c8e1c98fcd18aa2c8a4abc9570936161438781170de212ec83b90990b5e28845b491a907362c049b1839724963dfc62a88cb11660c841978f671e460d2c1015099a0ee045c8f18b68a10b0cec16c839524a141de39587910e1e255c8cf85b10b0a12ec2d7811720ee42147f49286a10b1d741bb9088a0ef467c2d8922f250d40063ae90889fb710441f44fcba1c2293446b8b9c9f2f0bac0c1837a98bf04645e59168986b05bc0de4957822e1bc425d8957179e16bc50c8c5f186a2d8262fd1e323520e6c5998afb075a430a57ec6950c9e52424abc72b0f22045c84d872b0f22255c5b48117173e1c3c3788afc92af2adc08b91e3073612ec38182e306f6060c5648559208e19ec69c91a90e1e1bc4381946112ae193c31d80571fad2da63788a2116d230d619d82d923c204641ca8bcba4a6232a57eca4d173a235c3cc94c492af1c0ca308a4d173a236c46b88910f32480c4ab8afd240e3f5a5e0c75d049e431a5cfc75d29092e761d6948c972f151c3789248972b0af462f4b83a9420d9a5bcc4af241d2cee1d482df0b3a3f842d881771f961dba596c23f10cd2bce24d8499177126760188186930b190c387888f10be4fbc1938730930712bc2e294e11fa5045e3788117150626144c18785170a1a043af88cb10be46245c186431f6a509c5bc4983822e2a0c4ce898513060b7c3788aa71566126c340875f119647bc8c48ab0933b1e144c249979196231445990a124112656387854725860ca4289498594e6260c378870f07522f3c4ca849b05be232c46288b3214219c4a5e92b493071bc44c18985133a2de43868785170a2e744cb499d930a260c4ce49d9a81a3efa4cfc8cb10be23344488bc117864fbc1939474933b2a7424c899d1196218c42f94d725862ac419489f70b6247ea4cec6f1296e26d24c2c98514e5265ea5b89f4930b1cac25d89830af20ea45e2879107520e9c59f82c50de226144cad4b714412616353854709320ea44cf899d074e0b7c38786f1119a232c3ff886310be22cc9618fb50ce6199461a8329067e0cf419d86410a2a2da48f984230e062c048a58617071a03540e9826293071bc44c194a5265e1e14343869b130a2e1458e8b830d02190c3af9073119a0a0ca354985874e2cf459d86810ebe1f1646688cb1122217c3e2498394e60ea455b4877a62205223e2d3e7064e4fba1afc4af0b49045e08b88770de20d7c3e2878513062e544c289f516f22e145c194b70a8e1c343219336930b0b7c4c282df0e1e)) (q (ReplayFast.packedGroup 6 0x519c31c84010ab214442d891b885c31a6c39185590c7105f60bf8059097205f20bcc1790f2505f60be817f0de212ec02c870f0e560b7c41482e1206620dc2bc887d296e0e3c46588c5296a20d44598ff50ce60bf460f487d8de227c43818b970c0e1994512931b0c9e232ca2d8614906f1e3c0be42e1905205f40bf86f109760164387872b05be285c1708b5f0f1e15e4a5b838f11961c0c45991ef18e231445e383d1106d20a60be854f0f1e21ea0bec72b02fa1e42368d07b219d16ee381854f0de222c47e5417d82fe01640be84b989322a9217ec38f13b105f60be86f100b21c3c16f85a905fa151c25c88cb106a22cc2618c7107d617f422944b98ebe52dc3408a2685fb05fc02c8aa482fb1bc402c817f02fa2efc50d8547296e0b8446582fd16c505f6378870f00b20b7c25c817d144e151c34090330ebe27c446582fd8e0620d442f88b482ff16ec3c2817f0b76171c39286f106b646e4414838f296e232c46288131fea0bf47ee887d0d361b44520487d90520e3c37894b7118a3fd47ee88cb10be16ec0bf85c70e4a46e4387887d0f0e045c8648643149d21f62e3872523722942414c17f130621f408b85bb02fe171c39291b90e1e20a4340931b1196231442f8ff52192190c1af8a1d13b520a6378887d022e153c81985bb02fe171c39291b905be0d7c51189dd13de05dc1d3889728e220a44e6889129c9431e1d38a50a0c71e1c43d45bb8b76418c02c878f022e153c1708a6920c61e3c08b854f0b7605fc37880590e1e0e3ca5b88cb118a233c42f8ff50f36432432093931fba295451f82c50d3208fc35f8fbf08f605dc2ec85b106bd42163278618a0c71cac43e879096771bc416f94b70f8a45d243ec5bd02fd204603e91b48b7701644de417f8b7605fc378881110fa23e61dc942691eb43447ee487d871e52dc4628ff51fba292a408c9b30b7705fc3c286f10e1e0b7c25c870f0de2126c2dd81170a9e05fc27c84bb0e560b7c2d79033210a181c63889b722e6160c0a5816d02ce2fcc59d8c028b771e1c0bf42e18de21c3c19d82fd10221cca0bfc059155e13e437880590e1e0b7c25c817d0f1e045c86e870320c6181c863417d85be1c3c37884b900b2126c47a88f90e56289c340875f119623144cb88b321420b843388609256a05fc0be879510fa1e442e785baa1bb153c378870f13e20cec39988bb272e431ea4c8a24962b0e9c58a44b982f6126ca5b88cb118a12e4459508fa622050a842c8b30f4e232c42e875f2406130c34083eb14ca227451d50638a9e126c37892a71f9540ce387833b071249fc3994fdd85be44627e5c7a7117621745d5d44921912cee07b92a495f7090c1b04a058e4e418a4f2c69708e9275634586aa93a31d6c34f901a932b0914479c75b218d01668e98059210a0e3c4d2489f8d2a51da41bc6950c9e185422586be80b326543ad889f241e42141c786ef211e0ea4387872b05be16ac02c91f30e0607ac44e8afb106e51848f4843d059a40cc12588f323f63f2c2ae8b7880b3265444f85ab05be0ea438786ef13ae125c45c920f210a0e241c79183211e1da41ad922913ca0b342a78733066e521c4e8869300b205dc2d285b1077a48847ee4995913e42148c185cf0b5e47941c4838f1351227e4ea89950eb64604847870f113e0b344ef823916761ba4370921d0622485a44fd1830b9e227a4ead1e5230126568c09085071e1bbc8c183a90e1e479445c8995140a153c9c9872e932b483c842838f2306423c1d4870f06b64a6c2da89951756437446d889123e62e54320864f13aa446c5035181a10a0e241c786ef23060ea438782df230227a44eb84971676167433494aaa30342141c4838f0dde0ea438785b5132a461c4f288b9092e4602911d18f0bb122e645d88b90f323eec94751818e0244cc1ff8641230213b290fc17307b948562da9214a41f1bbc906c3a9231548260a9939c95ab47cc56a89dea3070ea490692088e0b190489943f98e0a13b427883f923054836377918aa4134824842838f137148263c79085071e26d2903c177217947ee504838f2109474e1c69084932b1c3c37891d2904f265441351f78de6488a2c5c6cf0b1608fc3418676978b20dc0f58afb049647a41eb8bc4a3a70b7c2da849b2929471e77181a31a2146f6a4183bca31310ec27a5183824e02128b4c24504ed458e3529224a22f16c489b50d781b210948a542bf848a1a6415f82a4a11f0e0c842c70f0dde0d923f3c1c10fce07722afc4a70abe496283bc17b2745418e20b854086d31a5c24583d10d7d0bf637882df05f90d9616f83a90f6e1d841b283689f97462c93789d698c333fc76481951d0130fe12282a697b301ec03c8358881f1c9c207853684cb099433f4bd78d5a1aac3d1872e979f1a5431d4bc58aba485a02cc69300b12f0ea4f8a4e9773170490642e18c160b843d34415a25a105401b43f587ea00da5cec98314c52da60f492c3066e045481e4b65849209ea5b0c70323792d668f18a5096471a248474b0d8c86228a1fac3f508a522d6378945690f7045c539458982ee474a1b4c7b722f90d96462866f1fea418a08bc11706ca0edc58643658de2045c1d2870f06ca16241b489b507721e145538a8302f622d21b4cba314422f3c16f849b02f621ec9d5836889930b344ef43658b12045c1b283b71442) (q (ReplayFast.packedGroup 6 0x2a52723c4af0eb61c8471fc6fb0dd5275e1748feb1c49169e2848ac10b4e2a842db8ab28b4f14245438ac10b4e3ff455089d70b5216c40c189371276061494180370e0607941cd909893af16a44dc8a65072a3ff454a8119030604bc24c86f50e262fcc3b188cb11660b6453b45a794ee2b042d885a70e060e6c17194a706fe4b9c33d937e8b4f2a842d885a724021c5449d8937152a2994951849905b20e944eb4e258dc641022d3c5a7280d38768a191109a6f0af413c4509950e0edc543942728fa1e1c2d889f70d42481459d86e10b4a29dc2848d37066238747128e3f08ed389690286e10b4a1a8436b8b3b13ee389423c8e3f91aa457a712d00f08664aba70ecabf1542152c155848d0b6211dc23880e120323ad42ea8f2e9a6f16c43508b3b157e51f43c392050dc21694550854b212e34dc155848d08ee391c07085d51c1d34de28485b10d422cec55f947d0f0e481437085a51542152c4fb8ab9212e29dc71f88d514a2457c0fb8d371c3a0a1c0038e249c7f1a8459d91d68a1316c43508b3b157e51f43c392050dc21694550854b212e142471f91d7a26e15e2284c5b10d422cec55f947d240a2a842a589f7157229dc38386e30a1248bc51d86ef2406232c42f91d70e2d51f63c38ab2a8ef1b84902430386064d12a3ac32b03f90a6e02b829aa8e31c3c38d8aa2a8d711341f18474a8cf0fcc7ed546394f20eb4529545b955a16d4561503385c640caa2bcf7f1a2206946f7538d843a4e32826c21d2099513e2d286e1237151260878188a88f0e3411f83ab11a71a4c46954418d0a0e5c3b04fff87523ffa7e4c38f1f9150de1e8905aa8571a8423c54218e4e1982a0bc2af0545503e381875b095e171c3929440a327126c8c9529d918a1d92469c8d3281e1b1c94e540f8eda1b04469540d871a2192a01c3a922cd50063408760a2531c5489453ed871a1a1411f882b119e05ec3b086c706cd4f46587882d11a23f329dac681248d209e16d923307121bdc41350d9848a43629d5c23506b14e8e38185590406089c18b539da6020dec1be86dd0dc60bac33d825525324d7c1f18036a72f0ba4129838081774fac05d4b95894216e45ca53938df2046417f50d98d4643629c0c39f260a0b8c90e921723ca4c5a859c75b27a12f6e859876097934a3c5ed854517914d1e38182e3294e4d1a974ca7f022e29ba868c703062e0c4418e50b3a1a20d9a288c5112166101419292e9026d4b7638687330e5e0c9496e537d9502045c53853718da6163a822c70d20894d3606e92f88e6b154ca0b8734a69701ec0635341838e095a99ac70b26694cce1cd83bca65f0e6c1bf53298f0a29da96ec51505fb190420082fca563260c52452a780b229b25c7cb8f00b22dd2952ca8f0b722a328c6d0a123194a3e2a7887aa51b057406d910ca5170eb44d55287882211c293fc103030d49be3c789b893f30e5c1c689f8a4bf05ec2da9074a4a7151492f4b279e9235bc1428f22963f2c7c1d48b26a4971c5453c52498932151426152298e26523a910c68b0ee1483e51e91b3151147eea58931aa3d30554a1b51d388264d7a8dac5c90b49461e2e591b886cb1c541b25183875a462a8c0c681263545de34e9332a2eb1a048435119807600fc26650dd88221502829c3b7233219ec3c0503387360dea7e5c699058a1afa638c70b0d02190c99c4c298d024fbc994875e983f1a842384bd7886a10625e3c7210ead2f16166827a977f1104a104bbb8b6e1c4c4504b978952169c2ce4b958e26461a5bcc5b5233d2d8e2da87711f7a235a5afc4a70ac614ea0c7c02d0062063a59dc71d0f01289e3e887f525b909be1379368944b051c0a187212621288e0b49026943b122c2294a15a26e20dc28b8f1294271ad49f547d988261ca20c0c0190fb206024f6c0f72769277625187948fcf083c3f349db8dea52da4ecc42907d9264e3ad901a9323067c9a648b184a64ac2014c75b0cfd00561108014804300a4010487d8b6a4d020a0c06b028120de7fe91768abf17042af46cf87422e52339c75b16f1199638894c08c73110c829446d8dee11b20ffc05703fd02b610a80ac89730af48b4433f8c9e44ca17ec72328cd05fe04b900f28dd05f621d857e82f3122c238411782f20bf424c817f022e29720bcc2fd0d9e1bc419d83892805045e0be87870f0a045c0bc85c9067d12761d08bc4867f0bf424c849702fa05fc378870f05be0d6c2d28177067e52dc1c788cb118a217c7fa90c906c63efc32083a5047e27dc550864323e62bd219fc6f1142a1a043af88cb0e06217c25c90c90c86284a0bcc1170a9e1cac0bf84bb0af20bf424c849b092e05f4378870f0b5e283c4c98991177a52dc1c7817911963e3c5dd885f0e0640448648305239105e637894b71196217c466887f11220e3c17e849d093e1c3c34093e70c861a249f78b3b067e0cf45eb81f502f116ee0e5820a89731d6434d872327a90bf60be817f0de212ec387872b05be16ec31c81170af2153c81988370ce6181c33286090c161d7c46588c5106a218c42f8ff50986432439984290c820cf41f688410fde077461484b9071e0bf4a2744b993ce12e44f648378de222cc46594b70ebe1a043c289ee8b771bc438782df0c72045c2a785bb0cca1d7c465883510be130c86483eb1053190490546398f0e05f225cc69b0e46) (ReplayFast.packedGroup 6 0x11402384c10dae1c7403b807300ea1c8c330861a898348142d894a3284e1e0c48386f700e624dc487891f124a51c416c84a109811bb68ae91f680e71e2c37680730706010c424839d12521e144d1897f12b223dc5ab898f0d0a0b6419d8c5e9093010c4948785131501ce3c5804300e61e144d140738082011482b80430dda1e144ac80430726006c4b58073003e01d4101897f06b20cec78b81f712a62682376c0430f0a25ca30cc19f032632fa0dac7031fcd01c616d929e8087010c0388619003606d44b0920d12bd06d6021884880e31bb4a30404391da006c02188d3036a256c1c98070836b1864476804311a624a4340868b036a25dc4b78715075a25c20dac61911da010c46982b10d16011402386f50369234e49486190d021a2c00d894b12a225544a68715075a1bd469b917c80e324a400d807112c625544b786f711dd01c630c801b00e601c400f804700ea01dc37a9401119623144098fbb11a623bc4af895b11ce2cf4a17896891df18643458045008e0ac40dac1b520e5234e00d88d3129523b6020804504920e7413e484992521864424898112ea1bd48c148498c321a041d58243071e24a447786190d161bd442488ec92f71bd48c54979823207a2121c3ab04852596389896491a7422c4a84619a902186402289788487090c46949799f9e26324b8c6f7271125962db876a8c33520430c897c91e30eac9194619803652044b28619157e0164845898711b2010c4098971167a23c2021c043008a1c0c1cd8fe692a701140239084928b228449fd06920b9239602589ec8037006c30cc045008e402200ecfcd07260cec16c947a8037006c49f8945008a011c30c918512a6232c42f801b127e1bbc38489290c821cbc00e854712ee47dc4b7401d92a6232c42f893f0dde006c38486410e5e150c39888c51f76233443f801d11ca1a14039801f23fe0cec4ba897b12f2093c1da864f0e4e25f434594d3250a16c47f89060a3ff241c8c2c045008e4baa4a9c8e50d0a47fc49f401d91ca1a1449f86ef230a2394342893f0dde1d7c00e8045008e06d200ec8cb10be2334448801b127e420c86585b100e61bbc384801d0e621cbc45188af0a861004280832712f2050c29c48e5927e24a400d88e512aa4cec4c0805912ed239649f895323c64cec4a688e523c2232c4098b3d12a134de1ca88e492a7010402294371a6e254aa1bc01b127e0104022805912a234de1228d36a6ef1a2c340933e98e30cec16c82fa928b01644874931a8de1e42494c045008e1c0430e401b803625143c1893f0f0e4ddc253891f0e1a24a42a584a9124a16cc24b8785126e1bbc638905d1262232c4cb886310be4b7448753778086011c9ec87830f0e01cc03b9376a85b152c3868732a7cb36ec67081991cc54dde47c8580a6770e749bb4ea99d520be476451878dae1b8427a401b80361e0c4a250639b7a50b473250098df6187248cc07300e201d403b94048037006c48c898a9b3332746d981951b3125b60ad8dde923324fc3c2801b123225b44c3811712f925b648c9063003624644b688cb230125b648c854f0de2217c99d91870c8250dc399885f26761a8c1dc88f912da25ec804897892db0114023811706764f944b654378c821c3c386897b21aa25e28c3c6f121924114383870f230e25e299dc70b0c86432200dc01b128940264fb872329710eee377933a8037402435183bb049e006c1be878707a20aa42e485af008e0104232845aa0131a8c1dd824f00e601c403a807713ee50dc804401b803a006c2e48188931725fc4c789a3022e262aa7cd28f18e14dde15e9376a9ef180474f464d8c9a06daa7ac6a9085a452a9c5c07b00fe4e2c8055055a0aa489410154f3a4ce1c0c97f5395829e4e52269c4d309c61baaa78c26723454f0e2e491368f4b16942d7434182e21e920e0c341115506e60e0805f00ba1fe43f7883b03fa06e49e154ef883e42e214bc0e3052d53b63cf90f328530654a1447ad81ea0512059c7ad016553ae11a90be8c9b193415b54e98a0e0c7aa72c0fd2411538e11a903e9dff022477f49ed829a27b23dec7f90f791d062108740a9c3139c5a344cb8932132aa6cc3292839535e0b881bca98f039c0de54c5850e3bfaa61c16d087e1602a60c4dd0b5d1fde0a8832b29660d1c3fb881ea97b03840de54bb8aae4a3c2ad4297852e457aa5bc0392795289e0608a270f7152d613a8096a967084c19581f8a963064c85d48a78d5a229ca0051e7a3ce26f2a55c229040d529e3ee81b0a94b28045a7838f13e128061ca838914015256a4889ce962b2c545a74b7396920e245b95491871a0e5c500548f81d252169fb900a840b08a4102547d85e60bd47854bb197622ad2897c703294e44baa04cac31582501e3218abca6ff034c0aa819f03614a562b0853c976321ec5d850eb887e43aa900c87b1569475e9478732a2872f2c3b0511589424a52860d135031541063778c70a0331a5c02b805121813cbe34d872328152d6621a843f08e120561ca940085ff0e548f0881505fd275e02294088b4f014c02b85408a13169c2848a87095e16c47e989d729c22ae24ebcac10e2224ec7e98185126e060c4dc84af0b6229dc4eb8e47157e1bbc7978a6516b2235c3cc92031fd74e0451d4b59a1162d62797cabf0c0e16c41ca91e105b20cec4659115226e)))) (q (q (ReplayFast.packedGroup 6 0x4a29f4c7150e221c4c5bd4db5833206546da53db81c602129cec7830b99255e4da895715054cf65b7933d156d4e5634e8474a71f00ac176538980aa08a404252219fde48829b7c0e522be0ed40c5533da97e2a9a4f0c385071627c41d489e0a67703dca6c4b8780fa020c16a4b5f8e422d7a5b7cb6f155e16cc5524b6f8b6e16d454d4ad794ae0eb45204ac7958e2b5a592cb2517462e1c1d38b3e964b4cec59283ad16dd4cee1d583a916394bee9738a6aa5d70ea452a52e787560e9c53d52d38506290a572c71506652b5e57283a715ad2b1e1d583a9158d0e1e37b838906c901c61c38070911f12bc88244fd8e1a223c42f922b0c4613f439746918d22525a965c1030311475e37891d6a5470cec3878732a53f41f41015189a3120f52946c22f046a0c6a49fc93f17754a168c688c4a313193c30a4b41a31213c2096c68f0d162d02083d41f1fc2041c0964b15962a0ea41d68b06a35b0c5c1728202a27f00e406a90b88277012c09d8421227d23260a984210a0e52ea2adc1530ab62324415498f8712263a46ec0db0e661cbc4c391ac8ee30e6c842466d8b6a23743b7877110f219b23cbc03b02aa03643cb5261843e53d2513c211144d4946194813ca48f03f42828138942b1b8c3ad8a1522661cf4789523b849e0ed415448dd91ba233c2da923a86c71b4c1b1523382be4f2a912d11f276251ca5d5c54f1755088e11193f49fc73f8ca0946318c620f52908c2b125a53726094803103d937163ae867f206209549e78036929f00e401e803f0076372464a84511b8923ae4758397129d0bfe37b82fea0ff1a0483f8bba8c43345467886211a3947e637a91f910c24172906c65723e547fe04c8186a3f3126c9f450eb82a20ca486c9419204942a606c90a88037006c87551a780364e7214dc01b0535466e00d92a287f3006c1fc4415803610521fac01b07e9465e00d92e6893b006c24e51858036526a8bec01b27b545de00d936e9faf006c7eb44df8036137a2aec01b0ab9143e00d850e831b006c0c641ff803607fa2f8c01b0be1459600d933ca293006c8d348878036221a4e9c01b13a5451600d9196a25f006c908512d803644b2160c01b05810b1e00d82c6a1e3006c8784fb780363eda2d1c01b0b4543a600d90e89f73006c7dc508d8036423245ec01b117940a600d9028a05b006c81650158036405201bc01b006d021600d8084a2271d743ad818aa213054ca7442a787aa0a9a5b8c27b049609240c34b1f963e0eb41d58b70a20b1d64a5750e18dc21b9436d8876a1b7006c21f90daa1b3054409b50ad88564a326b9c68d1ae5268602789a092c3085c4b0495f82e2257a854c0fd272942660b694f28e83013c3a047f784261fda842c2e3225d38963748e24971f21ec5c74a158e022852811c6972911404e33e91648a170284285500982c606f240ac6f71029401637891f898531bbc6144fe78dea43827edc5b723353f6620e9450873f0b8c1cf4fd18452514a187c20f061d12c625894669f8f1724a154dfb87724362445c3b911150c5e3818316863b1c0c18e4989894e26226d6c2cd073a49f26b9c6831fa102b621180ac9aaf17b481143198e060c6225ec697097934de393917698bf1c0c84c4c338df249425dfc6f71b5900160a98004975b1c0c8a44ac98e062b22445c24511152d5e00d8443046643c2137c31304dd27b630786331bf5268e13886fe9343036ca77499f872e0e4c4f8498f8f32209416d8fd92641263600d83ff211a02dc22c498b8df249824a4c9491316015c02884750d2e24b4491893b1776235c3cc9181214e246a4c5d0a700ae014423a869d1faa252449689271266246c3888b789313015c02985630e4214f24c3c15d02b61cca31ec05700a612bc31e498189120b0c2398c3308ad25fe8c09069177525f69b3889e8a17006c129850a92ef11bc33f431b8e060c6a4bac193228925ce29091d092e300ec06c94b092df25bc9478ab50a8a2a8a4b7ca91151a152c54b496b82ca050c0a38533262125a600d900492c7006c5df496184b6441400781da92bf42742c044d382da134ca79495b807253b24acc3df083a0fba4aac03901ae1e824a9c425007e036c0ad879e92a300e40658796929b02642cb81889297129c3909112926f1d741719344925301f403d8660924b1bbc37a8bac90eb1bbc37b8874923f1cec3a3811092331bf4278491581a650a2487c85f102e1c3c19d91f7066619044cf48c1813a2302483c3471203506409e48fb850e0a1479548f79ac2355c1418d7291df12b4809488d857a4894151888d0d7523b6341823b0562097a473c6e7215106460178190873f1c0c1cf831691a7054c0a88f728b4f006c37186e90b4e3f6c01b48a9956e29cc1d48a8290931c0c173831c9057054c09c44cd84a2031405144c5899a1b1426244c1905620b443c88d1215a164a03bc24f054901d61e3922e80e71a7c96593692589011e32b874c808b006c0299108808706648a2404186524eea00fc67b04f9006e8c280431232006c480804700e6007c15782b111f601040228fc680e7011c483801b12021a044878915074e491a023c073126d007e03989370f061a040238907003601dc4808681074a1bdc923868d0036007c03a83b7040625d419d870f25f622a45428641271d01de1d2801b12d2491c1db8988808f) (ReplayFast.packedGroup 6 0x345285ad0e127e53e566e38581087644f27b4c70109c23d0c30e4f61a5ae487c2c04f4382da412495f84d29e833bdc68e81a31f293ca66f281931d15264679489911b793ca69a781a30342329a4c8c99119c53c6e95e8c7f0d523c1e7788f071d3931fe77b8ea3032637e2612cc2518fd3c663ac93d499cf370467381991cd109a6134867e9e2f134422d4cdf8332337a788c16d22993c1e0c98df29e0b067c6474f0385d600da715ce2b1ec20cc478b4ee1a71e1baa75fc389145d3aae0aa90ba9d5300dc84683e89b8f1d3c62d4dab8e9e361a67cccf91b5636c41788db285f3371c17c8de505ea3c1a6e3c2f905e60bc46e34e3d8baa3e4a716c681264e386e37b94009bbb056c85b42f99e06377417c8f629b0f110c85a4ca1807600fc01c8ca09b07078c01b4c6598ca361a60cc04f183131fe63f8d8302a236c2472c21d11c9386620c8c1e9b1b01340258e0698cb03646324d8798ca037406a8cde992b00ec01e8039192934d621a90fc9a5b34b469a4d5d9aba3da471e832b1e5135766ae8e2d064e386a6aec32906623c626a2c32906623c6a600c09118012e1e5c38fef0b0134c60258d3098d7012c6a24c6781b2319a474c8e918cd30960aa8c6a8363053c77081b091d30374612481b8112412c40d87df056223a26a4c95121f23d326a2c04f009a3862698c04d009234c269acf0504363de2696c21904423c42646c04b1919348e02a8225010933e675482f305ea3aaa507ca0f276133560f28036991b01246964bf184422fc24b6d48112d93216044910298ff055c0aa814d1c1131d602893da98cb319406980db19f1319666a80d71d7d032e6328d4501963352637cc6f18ea31ee06b80d118fd31d666f80cb1a9131be06980db019a3232635c15b029e361a634c05101be0212633cf431e823572632c0d3019a321262dc4430b01229e34086ef114d310e381928d2022198261cc151286d048610e815702420d22612c0cf1a9107360e683d5063930860798084983b05540d84c1b9f5a175c7d84c19809234d2609c0cf01aa31fa608c04b221130361a787909803444487c94a697f3053c0ae8d8c97e310bc9d64beb85060a1c6914be98a620522507c3dd07721e424b3c0fd21d51f0637d86148237283c08d87c1184a30746118c210eb6173c2d784dd17d6259c5fc84d91832109425d875911564f743e98c1b1096015c21a933d0eb2158c2b287910d4e43a424080dd1825283e3e0811b0b9e1d6c6128759141d259e08d87c1184a1d6c2e7875912ce283e27c933c92cf046c3e08c25183a308c610875b0b9e16bc26c8c1909761d649ee8c1b0a4a4cf23e0c75b0eb2173c5f4815517e2174c2ea896718d616bc25d84d918ce444c606819301f24bb496c87c118d21f345fb94531802149450785b5142d2fde2db85b314352fc65f4875b0b9e31dc2d78c6f0976036c3ad875d17e2062c6084bf182aa064ca1a92ec97d31d6c2e78be918de2fdc2eb8c75298231da5f4c75b0b9e174c2ea896718d653045f84be59156496c00b4ad382ce16024b3c5d518d906ee1de83dc823706ec62186e50db20f6c1e583d907a6450462d91b702d2444c9a1811a8377310ca7f94fd0b9e45041ed81bb25ae1d3c63d81710cf230e435f86a907960f4c632896723962b4a4b3c7590cfa19e43ae8917224e4b9c4b34ad398b6319461c867d0cf24f840428be504f6038412e8be905520a1c56941bb8eb219e42b8844303761e42621d4ff29fa19e42e795010ba2540c0b88c42aa071d6c2d78c72aa03173c3ad85af18ed310e5ac857a82372f9461c8c4318222fdc632825d05e6055c08d54ffa36e1b9436f816302e214ea8dbc679236d53f663791418eb61d6437286df0cf22dbc8a0853b02e246de23b85cf297945062e78163297a19e423b50fb8eb21d6c2e650e1860e134a610cc250ba23082731d1410f7e3f62670cce1033a398a828c70306121baa417c1c520a1206e0d890fb017d1f269f5900a8a5714ac8704399852a0894101401384320ca48db881910361f343f48013026d046e0cd811b06ba1f244178398a9f70534194804129eb50641a154f385d63892900d2011521430e8618a649047330c0d18822a9df1d749864ae5867607dc5724d99a4c6527a649c19b033a324a661ccc31b31289e1428a269ab7269c08c8a469917354c6ad825b191553b62da8a0e87e70fcc01b54e983ee30a2a5cd4b1297226f41d489aaa97352c4a5f94b929cb1e144dc54bf934e0e9c4d554b9874a1b8c351878113561e0c4dd870f2972509c4d854b993761bbc2d886e305ae4174a5189b30942265aa58c2e313594cd634486432669258e0b780ef12c544a67fa8fbb05be0ea489454ad8e0652b2a23c685288d219e11f838d10cd47c68f8908aa95f129c2b084f2a4af040c92b401b80a2006aa4dc26b292f071c0f6548981fa10aca72928f0ab54b3e110803b02ae4b3aa40c15902ba057c6d8547b8cf211d2a38c4d50b5d519e04e80a10551518602b843729c52156212885508fd514e07b9390a8a305c42bd4bab8de22eaa861ca7706762afa7f7c07f21853976018802b04ad366e2a28bbb0b6e3fba662cd9b1cba067c6624def9dc637bc0c98e96a71f00b49c74ac7958e28ba0e6c1cd040d50de0ab815b1b0550a60bd8a869433479c5454a11942216e450c53f58062)) (q (ReplayFast.packedGroup 6 0xc9c70f4ee59bee3ddc72880411f39359e7728e131d9e36fc99d8ef8941f359c40d8d0292a30a1467647b9941e304c94680cb0aee087c4a88d151e0a108c14380c11a921ee468192cf194d2546776842312a13cf6870900a9bb31b9c7884b3f9bb23cf2580cb0105622cfa6f8d41f0b992e9e216864a97171c0498f4b43853a40d258fcb1f16862e9c1d38b8a96872c7c5a14d159a2a37c25fbd43718ee4c3a510d2e11d3904760aa811c942f064c60741e783ce179a508ca1114422fdc50b4a1194222fdca764d6381b203346b14f519f263a840cb8ef49c5338a47a88dbd032e36927a8ce2903423d82714cde91db6064c7474dd99c523d446ec933b1ebd51160ad814f1c5d50de68d8ea1032a3bd2a1ad17322461aa47a053dd8652377281dc9ad134a40ec4de53ad98ae065c60752e78ab2082c1728316a5c339fc3548ea2a5b747fc4c852b98dfe2642934c1551bc1374e52292eb148536166c283291ba532369468c130d523234875521f980a31e463194d918813c0e2ae83a3272e3c0a8dbc1e70e9930863a681e704ea3082838c68b27d241c435751a5986e134a647cd2b191e06646a050b7805a072c80650639fd2468c1be4f5581ca457a7a7c2c726cd337e0f1861c98274b8477b40cb9826032a664d1b7032a064c64d4ca3994636846648e609947337c66481951945337e66f8db89e4f525c33f431d8aba0c7278bc2e9006d3c5604c836f030d39560d08df282fb13840be4ded937626bc4d581171359371e0e582029a2f28ac1c68a588c33186472a4c1381b2304a661c88724d1319e0cc819b1a152f5e123827891d3319c47448fb9eaa23ec0678d74970f0d3c18b4b5984263c9a47dd2e71ea923de0cb81931bd918fe0ca8d1689c7138c788457580de01ac2c044eb84d245ea267c21d21750c56117917a84cf099c831428f91f623dc78a8f4e83931a9c0e486a119861e0c3c382ab228242dc18a843f0b0205cc1479137099e062c9319079076e2e1c4fb83d106e22f5c10388c12572031c23c44cf8d4e07243c18787216e0c5426782ab243e1d642758641234a40ac8d193dc899f0a3c3c187870d4e4eb2147c31508ba1ddc3be87830f0e10fc2c081730d4e0aac66190b722821a840e48759099e0f7416a91330aea19fc147863e899f0c5422e87770d4e1e1c3c182ab19861a840e4875909d646947e783ff0cfe18fc8d1936908b2133ca5644eba266330a18ac7870f061a8418a816d0b022d643c3831502da330c6e384e30eb21ddc2754315862a1e1c3c182ab0d421d6496d84711e2e0ee4063802f013e40ac5eb4f178f0e1e0c18a8cc30d4e3c5a9f0c4a90b494eb666183c11e2f27dc8d29132862b330c3c3878305561a840e487590b921ddc18a8133031644749318f170dba043c1718dc49e2f3c5c26d84cf0dd50c5685b87870f060aac35081c90eb20c549d686410f924f7641193dba7c21a144d253ad99864f748538cc2862b330c3c38783228207243538315234a1c0485384cf20223f3c182917a862b0f449d680810eee1df466187870f06450415586a103924f6c18a93dd89b6136430a431588d6115c8d1900b05520c529edccc30392429c26c93daa75b1e0c3c3858108760aac8a0829b1b8e330c35081c927ba4eb29f0c9bb136a0eec4d853dba7b64f7626d8614a7b71a849d6d44508b54e3e4d689af1efa269218ac02f005a0c529afcef1191b37cc0cf8d1692a3323477b8ecd1c2235346718221065210244a851239e92448c761534fa50641e2993c55906354b9e7248f6f1e6235d4881c151144d36ae6d58fcea1fb43f48818d0b032a3a3a881c19722054b866fc819f1a3913ae2708f4309d54a369468ec2a43f17f4a614cd1a28232ea655c18b10452e1e1db905b170e0f7264cccab19a236a230cd21f0c32065464c4cd1833e3342687ce931bda066468752bf945a0ac45214cc98326067c6644f059e0a34aa946ccfd033e375a1f9c3f31d51496e12a8036a2e73bc47c581a31a2d448e0d18cfca213259c7a44f1585123c527cac24711793d860cd8e649b23157481e4cc38f061e1c2bc4b7b8e1a1c3c3858b7a99270a146ba4a278656289a60cc3c10f0107263c381c8977f05b49594a0f809630623bcc2e5063507260e487830af10c56101831484cf448c6d28195194d07263508c932212072492d85f30f06450426e844f0eb219fc3168267141e1b8c3bc831d177e32ee0b98358941f1a9c3c083cb078e283c96d4bbfa4b642dc1ee41c9a212136c3ac8f950e46496c64989f7039204441e48b7083933e5464989f7074a496c88485f322e61e0c96b82ab099e136c808869b1e5e1c8c26e8759104646e41db83c9118609fc03081c926be104c2ae89a7135a2efc4d44c93a2123e5464984db0d3613643ac82650c39324e3be925b221217cc7ca91730f063d82411c8231986324c65d8d90a4b744247ca869b09b2136c3ac82690c39487e30c8d94a36f33040cf8d96a283020c970513da97e26b2655c193032a32aa7cad1090be644f404085711f2944f688484d909b61a9c3c192ae9e23134c1838f10a24f08cc63a51098eb21a84862862d1f9d440e0d18ccca1fb3b6c671819d1cc9363e65c819f1b1d02ce059904a93fb27ac1c489fca1d73bdc76186a91de14386136867e91f723ec47b50b78c021e0c4af4d15833e) (q (ReplayFast.packedGroup 6 0x3b8a8a1ce5106623ce25a4cad7162a2d225f8ca8d25d22a8a310c0390c4224ba595c15f17e1284e509854f0a8a2cc2509cb2b0a962ca20efc24f076a077a45bc75b0916125422b9143116d25f65099366916f1a5c81193eb12fa22da8a1c75b0916115c24a930f059a1a5c23a889f116d446644f8728a2034ef47cc49f9869a0d2c24949c593f2271286bc7090a9e488a85ac43908660fa2858c3170dd23f82856c67f27d64d0256cc39715b13e667cd8f990bae3b8a7d5c6ef24712f262098ea897531c041fb917e91a72f245d4854b0a8a2eda1a9d44511a638421a8c35306a13dc67c78edb0ba63e4a799cf8f1db6175c7c54495892a3ccc2e985d51f5112567798ef50ba23bc2249c495092602127abc247006d3cce7d585d71f5d167e2548df10b3d3c1608190f49dff1d6c8444e6783c24342600c0cd1801392e77a81a31ea204cc68d42c9824a049c01b82c9234136fe5618a8b14f6045c54c4da7948e290c08b8a4481e712540794d8f984606545f14d778b5e1364a374d3f9b1e3842513cd771eae3dc47998a271c9534ee05b83f299cb3c146a644e389c6499a654cca91b7e33940cc8e66991301645394c839a7625464a88283050e320a4a8c951191134ee5f58199199f333c14182871a75333e69f82851ce12fae5f58dcd050a349a654cccf1b4e06546544ccf833e064c6674d8584aa114c22c849520153086089939724b60e025ebc6b30cfd0bb61768c2117ad2e163428b849723110c21f86be970b08fc5ed4b778d2e11e25b3cb671d8603546714b6781b2034c67e4b5382da10ec270858295f7014402b847295df0db484442cf95f60d8411f8a2885930b24167808486730f4419c435186a202124cec6510f810ce63c1878b06711d161438efe8c3700b44ce43398ade158c39080b10a860f3c3a2874f07a60f048588aef0eba426454a839b070648b44658835102626e419c8b67170a046416c84c527260fac0e9861a86730e0c1cd875d06b629dc37a922d119620d488c88cf0f3623147dd88130e2a422c5128b7914ca24e46128aab023242b428484c51b0a0ce42ed90d70bb12bbe858856301620e0c5a983a1216a28245778b7717212d4e858856301620e0c5a98383216202c485ad22d118a2a1c8948a76a16302c456050ad85b230ca5bbc685137e23148948b7696a72d4c5c886f706ca2dda5dac5b515552e965d28bb51efa2c0a821c411006d40d62b0856527ed3f8e34090b0891f1a04247895c81630f440584f9f8d161a2455e4f79a19629d27b7cd67075a29127b0c41f038102c635380b10a313d7e1ef841d080d3086a5693f88ea70d7c2d740b18e9e02c43a94c138fbe4dfa058c3d3016115b607e9390816302c42b185af0e421d14257875b1ebe3f4c609856d074652b430b456d8b8a18f4390875b1fa604442578c130ade15b40c3809d18413d7e05885631ebe51642d7875b0e8a1c842578c1327aa0444859845f1c493d7e05885631e2b3f4c2d747f79c923dbc3fb8f309df321ec5484df9882e4e526ecc9bb137a26b402c89aa9a2b1a9c3c84c8d9bb2134a058c0b10ea71a9c28cc3c1284e1e42058cfd50e9e158c2b78721016243543c1894907820f4c3a287530e5613e428c8c8d1a2a3c6c04c9263225a3d7a68ad2ff02564e9468a4c8d8a3237e46464ee58bae42b26ecc6dd1bb137768e692e692db05544b64d67874e4baa6b0c15d248d352634192109687083c954409f813e2d0a0a6c14d260534760878f1497f305545fc4c7b81b631ea0bcc69702f12ec632f91b68a231b4c288428b8d1a0a2a59fc6d325b91cd601891768de31bc439a495b81a6256a50bc6f129f1283e06e92608f731bdc8a1449d8e0612720ffc75b22f9050e3ae81fe816302c42b78563176243543c183d30e8a3f5439081430a364e9428c8f5f04ce4c3c3cbcbf5142e308a28cc9b3136e26f44d787bb1ec1050e2b18fd50ade02c400d820d08c211943c183d307822ec43a987210e56150437284b321324c3c0a1925504cd050e3dd851881631ee42b7856317621d140a18f790161146659f8d671ca23ddc7ce80d927b9050e2b785251c4e4a5c0a140b18ac615bc5d88d1d07a6032c2b18fd50f721e0c3a283c10ade2ec43a9872109f2352477c8d6101621eec3cb82670a32304a3ddc9b3137a16d44da40b189f2158c7ea87530ade2ec41e083d30f0611ec3958543184a032c0c58d4901621eec133821f141e26b44de8ee5075237723dcc56f0ac62ec43a287b91ef3113430a4f618e22467a3dcc56f0ac62ec486a8fd51a3a148428e85b10f060f4c1e0856f0ac62ec43a987b9136626dc4de89af13561c648cf47b9984a1ee27afcc1303153cf69f58f3c9dcb26cc4da89bd0b6a26d491089bc9ca71a843c84e278cf211e26fcc72b02da4e94933812b2086376417780f5234a42d46028c4102a204e410e9419069135fe3b286f5299534763a292670626185a5d8c74f0f652e3e55a8b8f17610ade06780c122020ada058cd1d1ca635fc6fc8f791f3e02c40204d619a3635f40588ee49a9333f47138dd71a92358277ccd4d1b7a38446718d499fc622aa68ac0f5243d304e3ae92188f7736f46718d4d1c2222ac058c7cf0fa643cc3dd80b105623d323cbc577251a304c7828d15043e01241438423018243e43cb8ca71bc2056c6a44e1f8652) (ReplayFast.packedGroup 6 0x2bc3fb8b6f1ea20c447508ef51ca226f41ae90a9135a0eb497989a6815f0ddc059808f078e0c445b78f511dea3ebc7288f771362237c06c8549043a02ba0d8d3ad184504862eb8c728167425c047812106ee3dc424a925706aa1fdc1c293550f220b1c05981a316de3bd2059c3530e5628447288ef51f5e31dc7bb80d306524f7405981b10442086410982590a0e3ecc7878f391f4e110439b89ed29724da21c2d01f13f230321aacf71058e125408183c707924dbc1a98b670622444c5b792ad1dea35f45eb81a3103626e2090c08f06ee04844c882c71422394477a8faf1bee053c82587dd0fbe1f343e188ab0a8a005a090c377092a023c2268355092a3dc41e383c926de04845b7891882430c4450881211ca23bd47d78df71eee358c2a7855511c90dde04785cc86af35d42eb8d4c86ab125424583550f220f5c0ba89d286ab122c1ab83dc86233d747ac85d31d850b1e68d8d190ba6338a059c0d3016504867ae8faf1eee37dc7d182f3097e0482047c08f116e1d6c163879106aa38a485e8fe10db61ba4370831127c61d5c24390d086ab22dc16387911e660d540478fb9292a0d141bb8385181a42c47f08b09090f18442294385938a1bd449f89fb138e0e144f34377858e023c1bb434593fe0e344e642c786aa023c3ad941f1fc2168436d86e1058e38a497f807908c60d1487e4357890e1e421a2c34520150d5604788b706aa38a42d18357181a4e0a1abc5a3116e023c1aa8e2906ae1e443ad8fe108a61b6c3708b0927c6184485845a3811e0d5c1bbcdf109290d5e2d084630b450d560478fb9116e1d6c1638f330f220d541eb8c0d0e761d1c3a8835716da27bc60d931327e6087c3548a2121d639246f98fa917f2012c217897086ab0b1c45b8791011e3f845848fb90eb6114c98685a30c221aec1e49100858f023c45b941f08f626c44dc89bd1b3626ba047c08f116e1d6c2f28f330f220f5c1e38c0d0ea20d545b6901f18360b1c4c88e55261e27bc56f888d26c6080c147839516210b1e2f284950b361d6c45b8791011e1cec3a386eb078e3e641aa8751181a0f5c799865f058e4d8c1bb89e10d4a0a94835820708d618da163c9c1058d197e2f2875b011e0f1c7cc930d13c1179604788b70cbe4aec4e185e513c645f2243c48d090d278e0c18185078e4d8c01b84b5216a12344b449c39322303480f45e58cbe023c45b85e51ee20f1c60694950fee27064e189c08bcb22dc0478791069e166c3ad85e4923f1bd486b465f811e197c48f859d0dd201d248fc4632061197e45b808f0cbe1e441a7901f132203ac243c48712d1246677a81a11bed197e04783c70cbe45f23fbcf9b1f39197e1a7875b0cbe2784446809d123e061a32fc75b1f363e742cd85e5923e1cec3a38ee1030d023e45b808f0bca1e4432f83dd1f321fdc0c2818326c6425c01b8ba912323fbc4f092b3257124661ee915123c650549cc865d02ea0b023fbc08f0cbe179445b87910df63e641ee84950b363ccc3ad93590fee1a9448c89e325722b3c9598749010210649f88b2093c71fdc35294951382270ca5c8f05207927864d3928b1379270e4f0839313c527064e183a913812c5e1cb838f15d11fde58b9491158d197e45b85e50f221cac24a859b011e1d6c1e490970cbe06140c183b506e61d0c60d8b6d1c7e1c7c5a78b730d5250d4099809707ea01ec0df820919261fda5b9cf331fae2b7a5a7c9a713720ac44d2465f916e023c2f28791092a0f241d2859b0b623ccc0bb875b077a4d6435289192076197c5678749169e040c95991ff010250d43288418969f1bec9ac92db169e043c039874324e52d3e96d802b1b212b3e987809d24fe264232fcba51f920e5c57445e5916e197c3c883dd011e1d6c567859d0dd212dc58485e50d4a454487a4acf916e197c3c883dd011e2b3c5e0845d22f2118c157847b0eb62d3c78292b8969f16c44dc89bd0d0241c25a2ccef158124663ad8f0512312b3e22e859b0f220f7407881770bca0b547f7941504560c5c81392b922fe2b3c0c2818326c6532401b4acfa27a4e3a32fc08f257622dc3c88acf2506167425b8b090ca2197ca258b45076a061c04e8ff6968b16743749283077a08240c283750a1e07443088458959f0e9404792bb02ee1d6c2318acf076a3c4c9c789910206355a567c46320420ef2163c99f139d023e5d883dd057a0b1c7998f990eb6023c0c2818326c60fd2047c08f169207ac5678bad21ea47fc00f4b0596e60e545a283ab16090b1e45b8bb10f220f7484b82c7169e17c478981750b3a4e643749216969f2c242ce42c78eb60b1a500ca01071e2d3a5a2c39516890b1e84b8463090e40c487a82c7020605d25d8c75b17620f2498683bd030a060c93e81e307e9324e5b686a919263cc23a1c7430e6e1baa72ad0eb0d5239526c1c38f169b0e5452c49ef969a27bc1c489fe976322dc3c883c90df62ec47898d8302064e645b8844d1139360e3ad91a52506167425b8b71089a02646c1861ca34b118c243848d1aae02140848174a2ff12a448c517d916e1e42680d3e90ed5023e5008f6f0712023a677ca7707522a1a58bcac71ede0e34047d2fb162d0236047808d0ced306e60d8ef6881310243ee4cb79a0232dc1958ceea2ef3d94790832b1c6d357e8bb80d9019a357a8bbcec1019e352a7cdcf9b0ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa246b74d59a6e64dec29d4d4b809e01246b24d1b9d02376c0c98ec8828304c409792670281345e2e985d11dad34366f382f51e11341625484f099ff3e442838e3a99eb4d946ac4cf39d2237ac0cc8d0c99df03a4a78867e99b706646f44acba6864fac565943c999305a48a64cc59ba233d40cc8e78997f08bc7934acba4f24232281c27b04fe071c8468aca89f713ec2814c9f8a964a8a64ed399025e12dc7f046d19f1a175c76e43bba08a0eec45d86670da1324e3c28abe98ef0ac42474b9b894216cc4cb4b318de64a8a4e2c9c51fb92b8638486ef12892b661cb8ae09397272c250928491e3217c46e4751871e2b62038d1e11196231442f8ff511e21c2439790c9142601c43a848f1973623c45984c6d8d0227f260dc6930af92fe689990cd214d2c1e1ca838f160d2b8e38985b70d261dac46b879923c1272e4e590ae933f267c1ca8ae2978b1bec32e91608a0314042868e369763305c6048c53032a175c5f0844f189d2eb66b78e391ece2ea67a489191e452e96016802b13f204ba5c9cec31cfe065467e4b399d9a4ee46f04b379bc23b340cf8d0296374b240cb81a3197d2c2e6798e77032a3aea508cb3516362cdc5858a11167122263218888971b025c88f4b81806a10625a7c713169d2dfe377905c96e70e541cb8ada96bb074ca084b5581ae4be25a8c683056208ec1304b4f8e121c545bf4b4b8dc213ca590c6ef0e5d2c4637a86ef17252b3e377870d05b62b3c8f04b099f0e3e0c2828e329603235c3cc924c95bf0ea438a8ade95cf07ac9624adf85be0e3c3db4add871e1a0483782430787235c3cc83c2959f231485088cb094241da3dbd1290f6e4a72564c5050a023912487c2d9121d27ee7fa90a113f60d8e0bd8363279116460bd89fd0cce1642444d4db1112352227ed3e7064613f2508c64323ed27fe8cc914927f527f63b088c5214205ec2c8858f0cea1b4c5ed49fb96663f745c0446d8e3611b24fcc3ff0e024a620bfc89d09ce48720bcd11f02fe05e24fac641114527b632188a693d719048f849db8dea12648ec89da80ef1a8c03b49c1999227024f3c6ef266e49324f1c6150c3a1ac479349d393a6065c0cd8dc093a736a40d08e6891ef3a4c47b8ede939b05b469a463f9de218fc74e49cb8cc61d924e3c3ff13a5271641688d112b9270e6628db519b6064c64f49c19b62335c0cc8e5883a3094c17481d092e33db44b88e4292a32fac0cf89508fef1ba43fb497186563cb248cc0cf220523967438de303323412464ccff1bb60664740438187020e8a460ca810712297a45bc95d245a2a5240dc70310ed1fde8a483808f8700ec01c8c9c8eaf08b40f642f999f2175c17c47519726152c5c6454f8ea2153c2a28b5c8ea32d442a58b5483232d840c88d908e97369c52947478cb61964042473f8122531239dc08f1a2d18de21e93888bcb10bc2158fac8b473d2c6b882851e491686141821122a9167e227811b0cfd13fe16286d488131d2c39f86ea873f533435f41e18cf61afa066c75b1f2a4222049c32921b1023e1c98ebe803f033499e808f0126007c06684090eba0d6c0c28183250600dc1749363226a16748ca83a524021b844da81e127324acc3c58e6700f23fbc284900b22462c04539897b152107867ef8a9125be2982066c093011e033400f8093011e3bd427f859f073e13fc0818f93030a4a0c89b936b006e2b2498b92b31ca207840e28f7700f23ce4725832b13e9167e9cc913724ae43121cfcf9324ae346c0d189b483c307846d68c0d073d13fe7c9891913690d7631b835c88df09245e243778eba0af4a66901a803f024c00f83770813168499e4377811e007c04980cd9ea226d200fc18b012605dc047801f218222a451b8a911efa2a0a00fc0cd01264a0c04790c10f2210241a7837723e6485c0f586510cba157400f88c08813023c04990c10b3a12dc9cc84fe819b023c066878b240103360499134818305ec74740938b9a023c04980cd01821d6c98790fd136903367dc85cc8183024c04785cd0b3e3f8425b8149156e2a745418a910b463ffc2044093a12e023c237809308d611940608f8f1db638e47c58f850856036c46490e710d903062f289b48127425c237808f136a2a7451b83971f1e3b6c62a8e391ade05740668507036e3e143ee845d21f23e2ca0980c122223b940498d728c6f0e541cb8adc8bcb0e5c51b4237846e0e5c1c78ae689ff4b6c4da446f89fe11bc047903122262b3c4da44ffa12e023c2d885e52702426c31b8f8f18aa38e42048ab7136a2a745308ab30e2a13fc32fc68108d918de4da839514c117960bb808f11522adc4da8fc91505168e4da838f150510267c78edb02ba3b6c71c8d6f019a10240db454993fa0e3c1ca8b4a890f0b541ee43859fde0f7211bc23713950dde8ff810f02063f7c5c7435d93d60e4c4e5431195062adc51b944714990bce37b82db17b502ce0a980b281f303ac3e440b382be3822057cd5f1d82352c7658e0f22063ad2047c08f016602bc1bb80f907920f5c3fb8f7116de4dac7a88ea11eee37dc1ae82f3135a40cc4d440f981660ddc04780af26562dbc7a8936b1ee20c447508ef51bee3ddc06c80f905e647a21abc3571af102be059808f015e0ddc1e483d70fee2dbc7a88e511eee0ca44d54355984604860908c6c815f02cc04783771ee2) (ReplayFast.packedGroup 6 0x3d49008c7306aa4382240c0df0b5e062c71488fb025e15941668a1d2926122c308860d19ea09dc33e904881bf062c06f8481079e14ba240c0df031612041e8852fa1fa208c273946f0ac9120606f84f90316120496a90fd04ce0e8c9b982590a3235043538db48903062c06f82a70746096428c86a71aee51bc24584e718ca270465286191946087421582bb10b21202153c82307ba139c3be893081bf062c15383cf01be14bc2b2c5cb0f2114be15383cf07ae14bc1ff8a1c8a5f062c36c84a7089e524c2978cf50a7a518466042a7854e0e8c13a8fce854f062c15380df8b9615842b2851d0f221a5c80c90e913a6037c075847493a7406404289d31c52138450e49d38d2e113ca498475045e025c8b493b0854f172c0c585b10f220a9c35e82cd058a1d444fd8f33176225f2153c18b0f221b6425383dd074a0a9c03d807901be03aca4986410a5e38a4094803113a614f420084171cc23ccc3808957181245324e9c18b0e4e081c4e9452f81d6037c03c818b0db2129c05c89e50ea214bc5ff914e8db3129c9b985311c52113c9a189e50db24c3a153c3dd074a1e443538697094e062ca4986410d6e33d429e840108d6103420b8e61054e3ccc4ab8e5b1d1a3b9474542a787ba129c1534bff89f22ffa153c451077a0a9c0ba8daf271230fc80542a788a213a41538229187e4e2a153ce63054e3f3a67ac6970dbe14bc9878474962b2c5467a4951853614ea0d7c287050625420d6c1af035a51b2675cda71a35339e12491a2998f36f47158e3106563c72660c3ff27b132ce6638d9f033e397a652cca527c932b6104820b00fe4fd264ccc9919cd02a663e80a904b653146974c7d98fa1cfc6564ba3998a36246d481991966321c48c8cea964b2c9417a8d511c2a246477e4b259b16349c48c8dcc93f72c9455a8de7118a3eec4fd924317452d661108b5898f7377c6ac4b1d9a5a45cc63d842d040634c44758f7f1e660a246de8b1c91d7471c6cb8e1f198223ac85c4d979d9a068c6814cc18fa6207c70f8015027a393264dcc9b033a06946cb4c9b9936066c6604dbd9c560ca41938e16989f139c22a4bff976230245ff8c532912313a102c6330409364e4c8901f07b923ee098812f00f251921abc8fb06ae364a6a2cd451c3e38ba6a1c74528ad32ee1e783d913211d167b38f491ade342c10e874496db2db40ad926896db3b340ab8dbc92a325446a1435796da0d5c2eb8e4d1e6a24647b94c738d6e31cc5eb4b5f9ff232ec11693d2844f089c82a41418e424dcc5af81409cef3d9c742819d1a0539ce3a39132960b2c147304e6f8f2e4222734c6b301f1399e87291a321c536d65c9821d16ce384c15d88090fa236d472cce11197206547024d41879631e61e090fc93a739646a089d28c9b03643264c73980a31cc6318c7918820ca4396941c9a8335040cb8d929cb33d9c76681971d092e2638487151711377e253814099af377c72c8cd69bbf065c0d18cc09b973b2c74181931bbd36266c48dcb1a4a24646e84da79b4e068498a4e59833a39626cecdf7084a065c0d08d9c9cc7526c30e4e49894e14f2721d14b01aa033c6434de7a49a2ad26bacb251bce177258fd0570c22115258ac2831ae92c1658f8b15160935a678e8f3f050a35a215fc2a3057e025a6f3ce490dde2c7a6d7c4f30db24faa58ac33b162935b60af81571bcd35ae06780dd1ad5357e0ab8e429a2f05ac9d54cfb9cfa065467d46d19f12345c3684d47a2da156485b40b391d235b46af80b3085636bc8868d4697df253c5f7862c87030f041c04e61940249ec1c78a849caf01247224e558bae109420f8fa09c971d74a3c420f9d4a3abc1078ea69c93220c3cc87629c8b0a1c8a54e4382a23622483c151120d334e7a783dc992f325c6694e3b806e44b486e4e3795f6410c2394e35851e2c1a66dcd0b19b63a3a719cf671bc2066c74245e58bca10b47d84d419c0a350473f89191ce92e263888b88920f0ca44834e139d2e382677181951a21380e74f8df59a3206547794de58bae368e6fa81931d3d364e6a68eb71c223b3448c8ec29a9f384c7628ecf1d7224646a74cbd879e2f64831813304924ffa652ccbd194a06546d14cbd833e064c6654c97997a325c0ca8d92997b067c0c98cbc9ae735cc72b4ba9975237926fbcdf71dde109c7734df7885610947744dbb9d821cb4763496d92da52046dd4deba14a05026edcddb1db1370e01d803d1b851d461ca8750816705740594dad9db236b474642ed85da1baa6ddcecb02ae056c6dd4d53a1de354a6b6cd6d1e8d358e6b18ed89bc7012c0248d329b673b4474381931bc534267468d090332379a0accdeb1b66056476c4df3885610947c04d55809a01246aa4deb82ba05546f34de59e523b5a6edd4a91d1932de65b81951d2a39cc1988e029b8336246ff8199196536e61ec93831045357e7b18e351e8a357c6b54db582a249426d8c72d163d36be2eb8d469adb3d9471b8d6d12323c826d6c1951a1136a66ff8d3d123239ba6d3cd97032e36c26d0c3a31e0630826bed1550b4235d61438d549a0f3a2c6f281991a0d35ce0cd8dae9a8f396c6a38ed31cc63b526b8c1c5216d359611781ec9a1b0be46864d639bce067c6844d5f92323c7a5d4cba9032e06846d04ba99cc2066c6dc49d39ade2ea471c48f793a623da144cf231efe)) (q (ReplayFast.packedGroup 6 0x321c0cc8d3c84ff09dc0fc800b001e06ec232875121fe05c468486d9213a472c26f8d5f198a08743e186a71bc60f2c35b8d0f085e09fc1408e4284ef07e413b8b1f073d09de00781f90ff6002c0d581bb0b6211ec87f817104ee1adc13f8a010a922c1c349927107562d3213fc6d911ca34246d88d0e84ef1fec1de400b84fe003c09f80610eb6002c1359088801701843ad800f04fe04fc8ff91cb03760f4ca41930f298e052c07390090b2e09dc1e5848b00162c1c147889f2071002e12c80e729ae1a9c0058de31b8635ac57e90671f1610ac7c7427f80c2165c22b800f03f209fc03085970ea211940dd86a70796350a13fc0610b36165c00791cb03761d6ca41935305760f4c1cf8b7104fe1844307933109ea0f2c49842bb801e01843ad94830b2e06ac0dd85b108f607e41e594571aea0e545a441f987a6003e3c88061001e07e42cb947283f30184007879123fe00942cb85c503f204cc15583a3003d07e634b875b21c21a5c8ff80250132165c2e283dd003e0aac80e83bc801f1e440dd82f1104601841d186971382208c2e2875b04d2520c77f824b048e122c64a82590d2e1a9c30c821d1046319465186bf05760f044048807101e1fd487c8851001e11ac06382ab194a10ac3a084831966175c3a28cdc801f270c10e89e5040a325c641832703f20c3c00780bf1a3e32040cf8d2085e31e44245869700c206ec178875b1c5243841d142f18d2e1a9c03085c503761d6c178809707461d4447489e519d61fac5d4821d217a1144a498cbf0af2370c4b68df321da405c6aa42f18d2e01843ad82f121c20f72178c75b2379065e67c8ceb1a1a0be40cb82f11cd5134628f84d097631ac431647eb976235cc0cb81a11b29002615d906710121fac02780490012352c6a98d28979339546fb4bb19d7a37440c98e789697175ca2e8dd493c7139c27489e295fb087410b8f00959f078431789e484db04a40358bc9006d06ee13680610eb61e440dd85970206115c35990f4837709b403090bd273e499c0dd83a312be018485e85c512dd06ee03090bd273e1e4457e8791290e42f42d881bb07062d2a136c061160a2c943c88acf160a2c941368efe86af0a3c1ab8a4c969736fc3a588750ec623147dd90cb211629d2592d0bd11f52c1608191fe959f4ea41ee8acf13a20ef2567c75b217a32740978131089e00cc04085c508324c3c4f24acb9a7616ba0f3c1e7151102c605881c893f703b49d349d3996e3b2a4afcdad19c2068c0cb8cca919314bc2d7488b99ee2c946418a408e8b06646db46399cba04ba281ca2f147e28b402c8a3c88271b5c5a542eda11a330215bc61104fd09f62468c4f08ad079e0bd8aac839f039c61a40df8c723302030c18b01be173487d87770ef601841e991cb039e079c13e80e1056e406c461427d831601841e983d9039e037c87d85cd0f0a1ddc3be83db03ce1b648e5877b04fa0ade3a88cdb21f616bc7938fce84fb257c84e818b04b2016c13e9457191e4b94143821d056d09f62d7870122660ffc9578f2f0a05079e9cf87011991073e03080df0b9a1dec87d81cf27d650f20e7c06101be0f6c1e985cd0efa1dec0e785cd275243ec0739009261e222c4af91cb016e18b4806824704fa51ac27781e684fb02dc07381bd00d64ea48e5818b0226079e46489d2839f018406f85cd0ef64ea487d80e7037a01ac4af85af0e022b2a030c1e707a2037c2e6877b0eee43ec0c582ed21fa208c2d784e700c2119422a40618316208c87e84d509ce13a4030914d0dd601fc8bd8fce80c301848a690490dd6099413e845500d6073c22e8ea885db079c06f85cd0ef643ec6774289974a402a0f3c0df0b9a1e140f381c9157e0a2455041e78826037c2e681e707461dec87d818b05da4dcc3a248598d52328a176c0df0b9a079c1d184130ef643ec0c5874501be17343bb877d03ce0f3c20990fb03160bb496a8e131cb20ca45378a5714f229ac5678a708e8b099c2d782691f9d0bb61d185af09d2135482482ec8827079c06f85cd0ef60e8c13690fb0cfd079e06f85cd0efa1ddc87d818b07ba079c87e88231b7213a40b5914c83cf037c2e6877b21f6079c04b901b2761079e06f85cd0efa0f7499580df0b9a1df41ee877b0eee43ec0c581e71e5e1d1471485af089e19fc9ca93eb0826044c0e38fce8227423401b93430dba044a3a2d0fb270605ac380914c83cf062c0f38e290b5e113c23a8cc1226612aca25428994ca2a1c5678aaa83cf0f749c18289046a079c9c5428987ba05ac1ac40df8b96037c14494d701c203bc073851d07b20f2c1ed83d310b21e443538d770ea21d147bf42898b960a224e9c5af12630a3c3a548c99ae24152445c88b05520944a1e4859a99a11d236ccc9b11910a263c882890aca16bca39456587fe51ba297d46f09ce51ca144c79101be0f641e583db07a6122c07393a92396062c29785af1c6615949878e67051115965fa8c0f0336315a144d4931bf22794320820908022c14144874a8a5f129c66045198a3e138a240c74b1b7e0eb41d58a6a86ab2afc53b8ac100b22a1a06fc4f9031616c406f85af06aa350487e82671c260e0c1e783d107464dcc96a82591cb20ca46da8a6d14d6295c53886f918d90d56240851901be16bc24083cf07460f040c5869706aa1e5c87043558d2e09b49b9812f24ce) (q (ReplayFast.packedGroup 6 0x80c95f868113a615d426a84e90dd60b5c3dc8a2b056229022a4d3730a92153c03f820306da290c53c92bf0d1a229c320872d19f636ea1b6c36d06520c9c6588dfd032a381a1b6c36d065633b475981951ce115d64b785c70b5d153e09884e9229915265c98e131cb20ca495f420f94ee28ec53290c30d0a083a28fc10700161e443bd83cf07a2028415d9397138218644e190c30a32239c97145198a32325c19392d28a33082c8b6885b1932117442c42bb8016041c15d44f596364b1a1bec6611e5e469a1aec5c90b5d041e3c2810685e329e42a58a6e820f002c050810726021d7423790ab06ba472c1e591c507b6080c0f6837b06fa1b7437182eb0cf63324a2f86d92376222c5d182f1133d0d7608380a1104643f41ae84db9fa623221aec1070142208c87e937b12be4dcc00590ab08de4c042d885cd09b6539c69c8f9709ce454c1368cad035e0d7466383f089b7041c050882321fa4dec4af800b08de4c041e484db12de139c94c435d86ba2dcc2a5839515b1136e26d949289cb335c630448382a2057c70743af9222242419d894086db383465a81951c0106be0d7870f0e2a2b0a0d7ca790e1229ea083c1af26e60f3c1e883c100160e741e983830d4e02843ae835b0b62041c27c8fd311922e4c28c92d5043a384c1a98e5916ce0ca4483813d0faa203441982b9075e0a04384837107e20cec1d68a6885f32b5c53441078b9a002c05081af0d2e1d7433f810706da2e7c1e8839d06d2173435b848308d6134417c84db8c1a51ba268cacf0e51120e809807b00f2278c09843f1948629ec60d8a2c820f3edc0358106835f0f4c050826700160f043ae81af1fa616bca379019094e12c42728aef184214cc37541af8d2e0f3c1e980a113820f4430c83c11386002c9cb839d0d4e1d745cf8483028e25cc03f80790296329410188c307e2325c06581af064e2c642a5904c8907002c2e686970eba19fc1b68255173e0f4c05082670b2a0f4430c83cf138208741e089c3272e0e743538c25090632941f884d118ca1afc6518d6522da175c2158c95192e3634141914a89a3270c35b8c990e5a518c56144838aea15e46d084db09b21bac3ec83e887e3186410e86a7156a1cb464c86b71aca328c64a842b18ca24ac885439f97222b4a1b8ca531586306c51e42f98dd612a49f140a1814209dc3c8877b28b2165c931800b206227e215dc3b70f21089e2e6848b28de089c4f24277a8de0ffca2c41d98eba0dd484440a183b209dc15d83db00160f2c3c880a126a602748a885c9289102868e5800b07964d8c51187910ef640c40f6877707b20fc417c80a128ae0e7c101828f0906216c23a817706e217242e592408907117422b439f9ece3d246f48d0b1ade3c2ca3e825b050e2b12050c00b1446428c1bc80a111de47021b8c35d239642740d585b108f6137c22e85dd0a7a1724442888316e6217c83d938514210be63c883cb213a509c96b42bb84ee0f6c15d827703b2002c5e082f886b30e541cb8a2a85f34d4c005878507b211bc3538a231a86267ca2b82f1872a2b5a15dc3cb04ef002c0ec899104ee0aec4c890a727310aee9b1902700d64e64081845d08c60fcc8188ba484ef09dc3be879084ef07644c89027029601ac03f935b203e4dcc005846f0f0a007c27c82771b264d8c9aa82c50d7213fc0f68b1d1e8109de4c8875d04ed09768918f41043e10b40658621141e419c593839104ba365c5958d1884ff1ac46ab427782061a5c6ab42358d66355a113c4e50a51083e16c87b883b301843c8877b1c96002a0e7c0b114a1018600583712001011606385c50555003e125908880170184005800f039e01143ad86b905a20b1435a867f292e179c31c41cf80160b3403080458b921e42007c00b07b601842e480610016003c02287910eb60566166897c808b208c2cb8990801f0f44005c0610016003c0e78045203e42f49c14045801e002c030875b0b6207645ec8045234642f43a8867f0d0e1dec086c5031b7e1a142be810d2495011603085c90f2201840ec800b079e38a43f583c704b2089c5ec800f0eb61a9ca4193b1089e2ea4474815927a623dc1168559043e10b41ac8045029634c4833803b17d623fa0acc75b29064ec44748ba916be1a9c71487eb04b2089c5ec86b1046a2ec46a38359008a052c6988451217a2fbc0ac8d9d0e96419c0fc820e844f0204041835882b34a0406e8db302b237cc6aa8d7d0b42085c77d41f9999e064c5f541d980c217243c8800f00162f6409983c7079e186c03085970eb6122c9879483044e2d7c71a8f7f1e6622a20ddc2ab09a22042007c00b001e407c1ec83cf21fa4e0c2738c911a2e1852038cf7b1dca3b42007c3cf07b232ec8988822801701842e48791001e01840dd80e70016468c77f400b80c2002c007848b0eb606ac2d885c50d2e1afc3209483217a2e3c0ec8a1311a6153c37b8ae300e107662ed874b1b7e22043498b4f264506ee00586a7001e06ec03081f90db209dc3a88cc50f86087413f8d0701ba0764070900929ae357c684842b05760a048a5804b1b810aee34b875b118507663a88cc51a0e037436c821d0f861a9c15d81d9009235b4684842b1c8a0f2c47241d98ea20aec66d8cc51a0e037436c821d0f861a9c84e92d703b2148426c8d5f1bc60f2c4728e450e7e109474442bb9a4a) (ReplayFast.packedGroup 6 0x4afc53b41cb8cfa002c38186eb0142412402a81cb0572094401b83e508b10ae60e5800b0e064a7a0cbc67b0cfa3c12065c19519e102c61e8800b0736041c004819722620a444e1876905de186415c83cf1382032c04f8c9705060c9c53b80b112da4edc40c87f10765032e005839b0012065c89887770cfa1c0c06593110a560524a56940f06933f3c2d740f3957e152c55040cb8196002c1cd81070012065c898829105720f3c4e087770c32270c33e870305de0d24140824d04a20a8c02a80f3016232942ba908d09e61bac0fcc3f71e0503ce4e0821d03f203ca1a4c9c305764afc28c81cb06d90aee53b90c7150d0ae63c2800885231df400442278ef2095a0cbc67b00161c0c13387771e31002633d867d00160e6c381819700120c1c05086eb044e0a443c8913108ca08c626d9118844f002c381867d032e002418380a10dd60e6c1e887912262136c24584d083ff3dbc6b38a8a83db13742bc41df82b6120a004c00b0736065c898867b020e0bbc3c886a70782270c1e783d11382186410e8009013e325c14180a90572202440e93b7187225b4290839e81531194632400980160e6c0cb913107820f4430c83cf138208744e187910d4e19f417780cb01520a04126825105460ae402a8809103a03cc0ef80090b2a44b42e641df8c32270410e867b00160bbc2998fd1073e3264652896d0e5a0d22004c2ef0c32207407980cb138208741cd8703295a206c9e68c95115214c4652896d0e820d2465985550e7e322c00440f3938208746129025065232bc63e8195033e3602054c00b0736065c89883c107a218641e789c113861e44353867d020e16c40ef85cd0b5e03cc2458227094e404c37185310151077e005839b032e44c41e7867d020e077c0f686e30a660c6c9a0802b029107e640f880b057107b67e9881a83bf065c2ca800b073644c41e083d10c320f3c4e089c30f221a9c33e8107070616c405486e30e0e0c6c1b88fd30b2a002c38181df194a25bc39684f30c2232620efd0bd0af102a610e839b070652b40d78ac707e20ca405441978cfa002c1cd870305de065c133830b060e46bc96a81df0b9a13e428b8e5906a60f041e88e1317260ca4480902483bf19f4133867b1fc2507c37092ff00fe01ac03c81ff11860f041e88dc71261065e33d867d00160e6c08387030bda186c0c3825701ea0b9c084810302220a043c886a7058a4a341e08577079e2cdc18d8c25043a065c232809f03c24d7c63286110c9e22a465087290a52145c5e48c6b2295065e946821d0aee032c15c88090fa2024c69f41078742002a057c6e125fd02862ca947080c31b9c08794d0801702bc03080a100160da405780610016028408387912602426c4fc88fa820f1e4408380a1015e018400593010eba25f40ef819701ce0f2c83141df878e1d5c65e41978462041c05080af00c2002c3ae897d089e16c4987930103da48041ee83a529261ac465f81df201620440cb8a691456299c3428faa83db113c3ae90bd13ca406484485cd0a3a14c412a837c820f041c3c841df8d624faa057c061001602bc05082310eba1dec79e800b073a0edc9cb807b03da3f3c1ae40af84620284227806100161d74987839d0f2202bc59288fb0b9a13a44f28aef0a5102be005875d0f22422400580a10462113c3c8875d261e339c03c82bb0462028422783cf00c2002c1e093970f221d7498781df07a207848b685b1073a0f4c6738079070606bc1f88d5d06e201a412a89e51a6a0df42d792011fa625bc6e580af06762d2c0fc8a4086fb42f408984110b990aee0a3853113c908c611880610142002c15d8369876e418c03e806900f202d40738bd919a50aee11880610142002c3ae879121122874673935700f238a41ff813084630184050800b0eba4c3c1ce82bb076e4e5c1e98785079e1dec3bb83d101f241ac1be937316720da403d807903da25cc101814712da08c449492bd043a3c1c4748def129e3c6c2f28c7f1cae2afc3968d7886d3002c05082bb0ef60da21bec75d261e0edc835839d01f24e5c1b4807b04060df4271835686fb2ce486180b106ad0da63ae839d0f910aee005839d00c202843ae87911cd225242298369204642245778fb70b9a1834294426d8a3a2792107c75d205e4aea030c00b0142018409f839d01ce339c04c820f076e46c4087877b206d083e3c8800b014201840738ce720010186050800b00c21e441db877b20621bfc0998bd91c960f72030c0a10016018408386ff02662f640ec83dc820f426c00540a1820e028400582bb1fd2083c84e91cb04da42ac3c8837b0dba4e5c0f6837d0c2d09b61e9820f8142002c15d8fe9020e1d7410790ab10460dec36e86e305d645348a98384841f028400582bb272e041c3ae87910eee0f441e7877b0a3e083c12792e3054a1b74175914d27c601fc10383af04da4b521d7c20f020e002c3c883d105761dec835875d0a3e1ddc05092e30dba45349cb9373049e0a9403f820702964f8c175828109c61da41d783b104db139c266826c87630f441ad8b93043a11947098b671cb218fc70183b1065210ac419890d0f41083e08380a100160aec7f483830a3e04543c883cf041e1ddc3ae84e307a24e5c2a48b0b020e002c3c883cf0a3e4dcc05082bb272e1d743bb8fe907060f442718115041e152496a854f00fe)))) (q (q (ReplayFast.packedGroup 6 0x122c0cb8245048e279410283bd1261027e00f80450012002c381809f0eba0b8c982837f261e19ec85e80f90345027e022800b0146027c05890fb089e044637280e90e060b34168809726ce51ec81a840d2686049ca4740b1813e056402240a1a346422204fc0a3008a0024005809f0dbe1b9437390fb2032113ca49845101420d2c1a680b118d211ac94a40b18dca1c0ca3d851d26860c3430e40a1896240f418b8125024e137429e89d7016a3352017c02f2895027e02280a3013e002c381930f0162422422880a08163002c80c849c813f002c0588703008a4c3c05183bd089e520c45f8069016a1d24258809e8163007c85e85cc8147007c02280090362056400f800903620024005801f1be238a4022930f01620ef41ee92cd0606082405140b19be202c4a41819681631a6498680f8803f0114058800b01320024088801f18be4acc03c81eb2015007e005804501620444381801f020625343ae82e30a2e45c422690a6803f0444081894d0eba4c3c00486972032083c0e5801e82231d74987800b05c61c0c088844f0b2e068e2e6852913c90446004800b036a268c5b082e3078e01d482392bb1b0a18440f040bb8012406405d40b1808a0264004800b0e06444c898818b030e4d649878b050b36009417388491b2208b405880bb0ce607341e380a304e24ae2051c2bf014502ee2bc801e816313c45a081730221027e2ae852880e3062c9569046808b1e1402283d70012071c04f90fd09b6002404f800b038e06ec9aa80b112be01142729033059a0b14038855906da0bc418840718012027c00581c703764d54058895f008a139481982cd058a0b4435391ad06da0bc403840b196a6115204fc1c7039e027c6279458813f01141eb800900161c0c02282cd058a06ec0d181cf22e613fc63781c702061ad435c80bb1e820c5c2168559013e18540ec80b11e660d4c27c8d311b2e088447540b1803e015c0358bcf0e5202c20ecc3170ab22ad443d913316ea2bb41cb8cc6813f002c3818f430a2e027a05dc5ed05ca0b8c12b80ba839f1af402241bb879201160e3800900161c0c02290fd03760f74966816b0f0a073c2d7812b0eb6009482484930461073e00481bb00160f7402290fd038e1c0c18684e70c3901c6454823700e106ee0048045038e43f40dd85af091611545a9895f0eb61e141d285b1039e18440f09088839f415c26d920111a62bac5a7876f072e41a493541bb808a0f1c00482a721f901160e38009008a0f7429793168347308c62b81a317c5028e1478a43148a295402c8a52808b071c081800900161c0c35381bb22261e141e3823504fe45cc4a480a305c6478c18b8559008a072c00f85291cf6073a022c009013a495402285c5003d073e698835304b9072e4e689e48147071c0c585c50145071e004899104ee208a0ddc1d9226100261e98008832f1c0c4a4869720464fac29484110ab9044e2578fe0813f027c39441078b36490205dc02929a1028e0cb80a88013041c005800901460c4c05d875b0692002c3ac879107a20f0433c830b21f6524c2458a1d08ae408c5a980970a62105c15494dd06ad02ee004908901761e42088c5170b010436168849281470024051875901771dec33f40a387a2028a054d0fb2111028e1e781070146025c004800b07360e0c38187910152113c05d85af0b9a129c1369342817744c42d88029217a1a1c08640a98f220024737800b07821e4400481070146025c871839b02664aec8ff8d1d2226114c03d8109266206ec1ab40a38016041c00483c1073602a405d8791079e0f443bd877701461d644bb40a3a26218644e087590e060aa408885af0146044c029852b26222fa437582e507e5044e4e089c30576146495f82e5264e0db2088c7592262270c38185950dd60b9428c82ba817702a405d875b0aca16ba05dc009211102a6004800b07361c0c133818b22260f042bb83d1251a02a43c8877b0eee04440c3809d28ce3394143874b039e3412054c2672226422204fc16d1a6a316c31d40098cf619f4005839b020e1c0c004809701f2468c03c809f060e0c4c58292130cfa114c05480af0eee02c626b92fe815f19ec33e921b0b9902a633e8fe1283e02ba04fc00b0012041c33d867d013e02a48d1806927d602ec1e78777016102ee228800b0e060c1430e40b18cfa1c0c18d86eb038e165484685ae8153027c083800900160f0433d867d08a2025c05d839b0e061e44050c61d0cf619f485691890545027e0838009234601e433e867b0176002c38180a1013e1ddc847409f820e002c33e867b00124fac8d1809f01f2114c05d80a1015202c403483cf0eee044c17282e707e9044e33d867d01f23c1c22991a300d24fac38186eb06360f940e38113225a48044b78de51de502c6034881103f206ea054c67b0cfa4fac1cd83bf077242b411340a18cf619f407c8453234601a404b93eb00161c0c23a946b0aba14a4807889f0f21027e0838009234601ec33d867d01f2025c05d93eb00160e6c381861b030e095c088867b07820a8c8ab8635272900261e8800b073602c40cb8291001219f48d783070616041c38182ef0f0a1ddc78886eb01424b545c9821d03be072c04f80a906da0d0c4108e591c26012c4b38a7314f224343d085551d3d072e33e91af032e002c38186eb01422e4c0e582a306da) (ReplayFast.packedGroup 6 0x13d655a89b52702298437983950ec623147dd8b9f09e913c6559850109e113f651b89b5072e1bbc27e914689e328dc4da8397156a1bbc8a388c51f7613c427ac4f5149913c62788b9f150514063c58ab289ff0e6c1718b8689fb23147dd84f5a11629ca278ca37136a0e2c5398865105a234493544e994e622a441f8ab689c7118c33f444d820211340a244dba73604f226bc42b25e9134618693688963141409e449d8656053c9444493886e08143198b80890707147f8446f834247a2226c5270a3647521fac44127110fc608491ba848f165c12343e5842648fa145c23b05620a2a1efc69d210219fc83e8dc687bb29e40fb8a52877f2a140bd89b687671d4467943b19576045c54943af871e0e344d2439fa622417a1a4c22506910e1620f91911fb10df68559195057a0ed4a33944884bf1a148a3880104bd0dde86588a30b6245aa1b8c72121650da634489ec86bb01d43024357871e401c11f93ed06ce21e49b84355875a1c54a4e43538e421bf425386ea869b3c4c7b48b8a86971ba426a903c869315648d6411f85b61bdc1c48bcb023d0ce63de8f4c81830e3c060431b84963d5a18cc6ef26710c0e08a82a685e74a1c01b42bba69247da146c68d18ed08c6390912d27f5083e584850119fd07f6a4588a480eb17dc03a41c78d02275203ac075038e16a44d941c78f0e1e3c3c685e100ea16b40fe89bd041e26e4340919d038d083e91489b083fb28345058a090e121bbc88a905d1406232c4628fbb233a41bc503898513e5077e4e78fcd13e101d63c38074825b217c34086f50d124bdc614904127ce190c9158211009a1544355832302590766556937d151d07360fe828c80eb1e3c2d682bb041e1e3403a81cd11ae1e640ec8abf17664934a20838f13de127457441cd8b820d545dc8b8903b241bc46688cb1122073435282c3080206f43778b0d03f20bca096c0dd246501d62d682bb041e1e342d48bc1025a235c3cc91e1116e0e5c0ef8a6500ea28ea0efc1df20ba1bbc118412d97722e240968303062329448458a7686071db434094630dde417446688cb10fe0e94458830305e6422c5e1430390be0e9497b8b23130a0e7495f42f3977229d2172c3df080d083e2d6878d05ca0aec2d4878f05e6233443f820f175e2f545e98681133626642e78bb917a21a24321904118524bdc35585530605083e3c6820f05750c1e1c789fc841f16b4172878f05e6232c42f8835119a21fc2e78bb91286251c5618a9915822af4a048f9f041e126c340904125ee1aac3788303842215449a6407587360b8c818807523524c1415383c924ae5332179d44120ba4784581849d16d50aee3c685cf0b5216b43c78311057624945558aad151e2a6c82e88cb106a217c80289791f6a0fac4148a5e85772d3c18182f3254a16e424d86f51546417446688cb118a1ffc43f883510be42847dd906f074a0aec26184c716420fac08c86412416297215dc813154647e437a849b0aa6154418392b502ee05ec53f903305762972183caa30d162d3c33888b305ae2fc4490922f14660c1c5e08a4886230b945618aa515322b0482e88cb106a217c4bc88b50e0629a2183c681072e35241588b510c8e1abc05592f886072afc88a8aa085e72d3c8cf8a8d222a2a5a172c6ef0dea2eda15fcaa9155609dc55642bb967a29ba15cca7f00b229ba154c3ad14dd0a9e1cd8b6085230e5c14842a3936216e44d94291871e28ba147c397147d0a1e093817484ff29c41d68a4a84fb12944ee42778dde4174465885f0d12190c27e8c2884bb1c2c11a4257856213d2123c10324a908de3ae93fb229907ce0f98624844f226451f41c7937626dc0e386ef210e089c46542358d125352118ca9714f208c44bd91e30379027604e930884632a5c53c946312f508b69538a7c83b325740ec905c844f26ac4c289b6841f2b0c6148abc8413501c56141f9a806261454241df90ea41720ecc38f1621073e8cb83c12335073624081af20dd072e5348ac3067629ea0e3d05d0dea1bbc50541bd95120ea453c41bb9fda0ba42d341b587120bca088c2d90221004e0a7801283472bcc18c4197817209f20acc39d06ed051e1ce846e82771b3428841138d8e2cfa088c3ad15c903c60a9813a8167108460840b1a57238a2057c06b00d206f2054c0f1087e0632051c5690671027e2988146803f007c004800b0e06027c3ae91af12d62d8204fc01f00a60024005809f014602bc3ad90fb036202a4290853109161144a3d81112006025c8d08aca815f00240058703003e25ac8d7903d05ce2fa404f80a31c524c3c22789e4814704248ff409f813e46bc411409fa26246bc4c8401f8f0a007a022c02500d604aa00fc01f008a1a9c004800b0e06027c054930f01460b8c982837f06f619ec04d8ce7049e03e49b3807b00d2204435f8641015e114405884f90a5246143d883c70166044c1cb8a2882270e5c05dca3f147247c451640b180164c1400482e306fe026c9b3867b01f24c3c2e6859509a24fea057c009015219ec07c930f00161c0c05d8113015d02a63ad85af0361028e0228159013e028c2d785c501460114004800b0e06027c227930f003e15e405480b1234601e44b7850309a20e5c97f8dda8163524c98789e5290602e41de83dd259a0d3480a40a3808a0564022809f0176002c98790892926)) (q (ReplayFast.packedGroup 6 0x943c18a790dde1a043af88cf0f36231485088cb10be218c38685b10b86172403b8a71208a152c5cd90cf270a190c32285db0e6603fc2228987027500964d586a1004a29d40228050804b0094028c78314f100960288a4313ee0e940128a710d021bbc1db927514d5014639191b8808b1bbc340875f119a21fc44880298e1600a2012c7830d0217243508a790dde1d7c465883510be014402293e10b4a3f4c53686e90dc229bc961897903d200943c0405194f251fc0f8859d226a29bc3748a6d258625e40f48025866e295c08a8024808b05dc3408a790dde1d7c465885f119a22442e48599008a1c944c1933514e901163408a790dde1d7c466887f112217243508a6f0e1a00a453a89f7074a0edc1dc8a6b2242290a014c6890c8608d499686aa804f1a0c145402380a2015c014847300a601144718023004e01dc4919019127601ac034806d00de50142e6907f0b2e0e3c1ca83970a62245a029c77b00521482022c027005225243bd8520804f00a4035806900da01bc01385272809009e01391391235009e0118923005214a491489268047008c014852a804b0f0481e4023804e238c0298989008a02bc80c806b00d20154012802300da01bc49d891b030e0624493849b041e3cbc46a8933120a244c303871903ee325ca4293050cbe242a107c0290b5e25220c3c0530b8a18f2013c053131200a40128023004e25240c38f14804f172c01480250046009c0288e3680a700a402985cb15f5014e80c87908053122480c893b00d201bc029820f005211ec471806b00aa01440369405122e1a04345838f0486123ca0b8904841f4064471805700a2145c7e385cb127601dc48b892712461a049c39059137d014e80c847b11c6014c46a86a112762414818828d11f9014e23d805307064064471806b00d20144036806f073a24eca0288fd0d160a342478905055e0e7a029d01900d200a403680af00a646a48f18c0d090d014e80c88e300d601a402a805100a601b4037890b1276501448986f7072a1a04663835507ae0e7c4824029a032095c034806f041e11ec035805700a2014c036893b223a01dc7e39405005244dc2a4891b0a72366c4914029841e44740128023030e0dd4231802884af01ac036806900de00941078023030e0edca028913203224ec88e83a512f63ff448d420f879601ac012820f02521572107c257122e01ac01288e3041e0e842a7812b071e0f1c1e4853d09ce2272107c55d078201ac01288e3025601a4011900b04ae43f495088e3122e23f41c5820f0b6216ac493835782f60d5a107c05700a614e4107892284af4064471806b00d20094011806d12760ed4482855d02524c141cd900b11fa0b5412b455d8782153e4718823089e38a22a4c06b00de160c31e857a8a7b01540288053175914ce39493fa8a6323f4982890a8a5f19043e0452b8b822bea294c5bf15f5149e2e18afa8a43015c0288474881310249d5451f8f1626e2179c7190d210b0e7e98185030617143ad86970cfe2f04285825308220bcc7aa8b76821f043c78b818684ef0b0c86a8443210208a4393869d28160a745028167010a09dc23980c31a6d09de14e8a0502ce435428f87b3210208a400d8e270e0209da28fc74f21a90f7e38789e6853b1b9436d90810d3a11e433f829d07bd0b0e34e82c28a3723d43b145198e061574375451780a2015ca154511882e45e2281d0cd21a913f61c788f5137d13d638d8b9a89e31c0c125831b20923642274d32122ba2cc2146c3970519033637c9432801f1d6c00780cc87cf178c03a439f8d4a48ea17bc21d04421ab213bc39f0a4e474203bca7300ee16c427889b504ee2ad400582f7156e0164a698a8311b6478c4488a4d29b62ac434e903109f90bde4da807704ee002c9008ab514e613c449682f715060edc8d991e313fe28dc526872311122ac217bc277136a01dc55a85b109e21a04377838f13fa172455342778f0629cc03b85b109e226d455b868b0e2a1dac46b88250f3220545308277150622a41c7886515ba1b3c51b427794e62adc38a82770eb626d4278868b00ee16c43b588d70f32205453088db10fe2014340892d23c60e6c1e684ff149a451482883ad0e3e2ac444c8a3704922b5213bc9b509e22adc34580770b621dac46b8799102a298483d892d154e173483a90af233e1c840bb89570706330c548407789e226d403b8a83071e09dc52689c514e509de4da807715060e3c27882f7146e09dc55b868b165a29ca13bc4f10f0646e41dc89f7156a29cc3928ab104ee2a7217bc6cf136a01dc541838f09e2298437b82f7077213a217bca610dee26d403b8a83071e13c453984e90f0637ec4fb8ab503de0f9c55840778eba01dc1ce82f7149a05661da888d261e056217bc4f105ee2adc03b8a73136a422c46b8799102a13d217bc07714e60e7427883b720b61e0c4fb8a4d156a53a4558407789e226d451b839705ee2adc1db878313ee2ad4558868913da30a415782b103de01dc52642f7946e0bdc55a8bc1149a14442818a608a2313c4158823b136a0e5c27f81d311da097c3fe86c114e63eec1d6906e8a0713c4158823b136a0e5c37b881504be23340e9887f0df647246a442f789e21da435382f68a0344dc45889f889eb4e0453044f189e22adc3c28ab289e32acc3c584f115662ad427a8c891505) (q (ReplayFast.packedGroup 6 0x151c4d589e11bb22cc48f189a885bb03fc4de82b7137204444628fbb13764de41d28165136e232c42f8727135637642cc82bb1351059607f89bd056e26e408888c51f76232c841816513761bbc4c289aa82cb03fc4de82b713721a2c0ac89a505ba0bf40b2856901fe26f408888c51f76432c3dd84af01461c8484183a50b624d8c7cb8d390af600dc29294c882cb0bf439080ff137a04444628fbb21060e9486585b1119a224446582e1135a1d742cc89a90dee1bec4d5924f092e14dc29d8e3f080228940b289f528290b7616e89ac85fb03fc4de8111118a3eec86589b1023f16dc08f42e181fe26f415b89b90d1605644d282dd90ce26aa15bc0ff137a0adc4d38111118a3eec17042b7856e26dc24582c5113d0ade07f89bd0d3204444628fbb119a224415b83770c823f2a15bc0ff137a04444628fbb0f1e432c3dd875b0f162f5c1278dd882b304444628fbb01fe26f44d581592116269a0acc9ab01fe26f408888c51f7605644d683a922ce26e46ec82dd048a1e2415b41598eba04444628fbb01fe26f41ce89ab211605644d342f7934e0b8684589aa85bb0b744dd80ff137a04444628fbb1356425428f42dd81fe26f408888c51f761cac384876b0d0e40c46ec42b781fe23cc3dd41818bc217dc2fd85f306b9044607f89bd0222060415b89b90d021a2c8c089af226e257498e905d13661eec1c189a90d8a1b04439918d23ca44cc0bb88a5134a19041c68d49135a42ac4d342b7830201dc088911f0916046c25e930f0f16524ca3789bb0dde49349018383056e26920c0d26f0f1a2dfc4dd4111822226e40c085bf0b8226c407f89bd136648a489c89ae830303fc4de85b103022b844dd418180ee46044d780ff137a1a2c34081810b8a26c45dd88db10fe16ac5fc4181a30226bc07f85cd0e42129c4ae931d07fe26a444e93fb075e26b2088c2f7022226cc2d880ff137a1bbc384919f135e1c0489983ff1f9e0cfc3eb86410cb626dc34790cb11b62364448885f0c461cbc20085430f1e1734a37848b224a480c4f289a518d2078c091854e822304440c0924d13750606568922d135d044617089b70b6203fc4de90cb11b2205c0c089a905ba1a644d389ab02220bde3c589ba83030e0c17089b7030219ec34c89a705ee0e3426489a485ef19ec07f89bd135a52c484f837f1356060c8f8864106e9060638183830eb60bdc4d28685071a26b4a5881f10dd628540c042f781fe40c49068dd885c30cfc34a864f135e1bd491682dd240626a48f989a485bb0e241c989ad206226920c0d31b135d047e3c68076804342f40c28021021d03fe3c28783137226ec34086ef0ebe03fc465881703020b744d6838d023e269216ec1810d4603fc3ac91e313520e4c80d89a483031e144dc89a70d1a06041db88cf0f36232c42f88cd10fe2244340878700ee1e0c4dd88df11c226ac38794db136e27dc2d882dd135e475c864928f0bb2176c0ad82f70c8a11f485d42dd8e4626ac1db8783137615dc4d491f70c820b842cd41818f0603fc4d68389071a26a44d2889d07fe37b207fc18101fe1df41d28335134a1a143c183b7237226ec4d689a713561bbc16f876683031e1c03b8335134a1c743928723137626c44db86ef228e232c42f90450c86539207fc78700ee0cd44d286850eb2528c90285cb136616c44d884a10eca232c46288cf106a42843cd858f01fe26bc2d786f521a6151492992491fca05541f5847b143a116c4dc930f039230046bc40ffa94648142e580ff136e1e0c19a89a50d0a1e1c03b89b30eca232c43189b113764f6c17e929281ff48142e589b1294626cc19a89a50d0a1d9446584a101fe1c5c3778783137503fe90285cb13620cd44d286850f0e01dca5189b30eca16c446290a1219e111c22284a10b1e03fc16f89aa81ff03fc0bb88df11c226b40c0856505ba4fec4d44335866a46cc1dd89a88b3719042f343bb8dee1e143c18787137226ec4d58e1b0e1e0b6419d88cb1026217c17d91f723ae074c32085e7135d0cd64d687850f0626e44dd86810dde1d8446588c5102e3fd408f89a71fba26aa08fc78700ee1e0c4dd8785137237ec0f789ab023e1b3c4d4411f822e1c3c16f8681067613a408f83350a962f92161c6ef0775008e01182c2821f008c087451980461462278c02309e1003e011800e87cf008c1f3459980461dc21aec02306b90c6e011831a8463008c1184075804601d20e7c023039d02a601180a8821b008c08645958046258a176c02305d916060118e728af7008c71d4577804627fa2bac023138d159601187f68abb008c3a3419180460642164c0230591153e0118d3a86a3008c1a845498046364218ec023063914f60118ea887e7008c1f94531804653aa295c0231b8914a6011898c8a17008c28545278046436a290c0232861145e0118b568a1f008ca7144878046466a231c023268d0fe601183f8882b008c20a438b804646121bac0231fad0b06011850e831b008c0c6428b804617c212bc02322c9090e0119084846b008c8a4420f8046221a0f8c0232289062601190be830f008c897413b804644b2057c0230581021601190f080df008c874406d80463ee2035c023211901a601188bc80af008c81f4037804600da02ac0230109014e011896880a31c0c3ac8725111e48dc2d7402580a229bc2e5802480a3) (ReplayFast.packedGroup 6 0x2ff40258bdd0c16182402180f502061e4c04f8c068087010c628930718a902b641c801917fa012c5ee860b0c1203f43c9809f8122022c027cbe7261e2f7a021c03f02d2210c094804318b217bc0274043906221a400c8bfd00c614140218556809f00645fe804b00c64e9c4fd80c91862019c10e821718760c3461340438b9e05a4056401980c62f7430586090032311c021804f18b2027c5f6810126d613e40a28c4b256e14d42968c51084e042c1f7884110621fbc43485570ba23134219936109be0bbc828820d03b9042e04f8bed0202042c02141458086027c5f6936b09f2040400c8c470c0e3d7c423883112b2042e25d92fc813f010c0278c5902c6006462380630c0e497427c809f108e21a47af8c4b0a4a314421384bf0aae173c056c5d121fe313204fc019188e1824418853718a21494625841d07d9013e02181630032311c303809f235e49744b98c4b17da13e4628842105ca4f5c1124043982a46bc5f6804318a24b44603819301fd010e02191af17da00646238063084e12fc1128831108621a43e5855725da13e484b8c06808746bc5f68019188e181c0218c4d010a013c62884270ba612fc1128c591072210c42287cb25da047460380f5212e2fa427c82e51895013e8d78bed0086313404285cf0032311c0318bdd02ce10fc82f91d10a4a03d4625929125b100660568c4d07e2006460a80438bae1754628897318b100661f885cf0312301c8d78bed003230c45ee816324ba46ec085804f18ba10240a28c3b0fda18443e38c270086531c5ef404fa4ba13e40b183f1235e2fb401d8019186202b462680dd0c12181c10f842d0d52013c3248c51112617444228c59080e027c62543f1a35e02b462680191862181c084816324ba46ec08583f110ae1fb40a28c5d043e10b43548648828b2fb45ee8409187608740a243f1821246ec085925d02c6062460391af17da2f743e383f118ba102461d8611184e010c0ad440989661024308884887e321b4084925d09f246bc5f6803b003230c40568c4d01ba018c10f842d009e3144a5d82338bf631520c4d1af17da00ec00c8c31015a313406e806307e2456c9689097182a30ec62884f90bae0874215818910de21b43f7883b134242e428f844d189601346138c5d090630b2056c0ad18a208cc60a85ff0872472c26f442f88c22f9a056c0ad182a08ce8d78bed010a03fa110c085183902b621c80191862018c305860902c6137c1f880ef041a301c92e91bb235e13e401580f502162fb401d8221187614c48148c5d185a10bc02680ad17ce033c0488ff2815b182c23080ad189508865f6802b041a181c1108c5d045e0fd46138c2d05ea1f9c1408285018e2f9a110cbed005613e45ee86090c0e10bc2268893112a21143f484070a3e312c61386130e69006600c8215889631520c4c063297601d462a41458a3e18446134085833e2f7c01ec44f18a900660428c15003200f427c8145235e2fb40cf815b97be05262288c54828b30546268c510bae10ac06d8c51182a018c62a807510d652ea084cc55009301d403b403d810a3054626801918a2175c06d80630c1618249b58bed007605145f38049029203d40848c070326024401e4145a6d62fb40428c15189a0064628842b01b60f5c61d8149007600c40848399180e30b40c9804d04263aaa01ec7930fba06ca00cc085182a0f5c61d8c4d00c62f74305860902ce10ec01e8c5d0466449c0c48be701d201245ef80390112056c91e814526d603d498c8bed1046006425d857e82b7182427c8525189632143df9422807b059c06d80630c161824110842d007a309c115805518ea03a45f38bdf009200e497a8089009e1eb43c9403d844200f4027923d26d6301c5f6851f255625d2042c3d7187610c4628843b0a2e021410a8c5d16b208ac6168c2723a200f4303815b009e06e4426443181da058c1eb8c3b189a018c3058607085610c46918055185a0834119822b009a3174613844d007a224c438883b00ce1ea44aa80d103f62f7c5f38281275d10c621581630c12181c21e843118ba312c2269443112514de21382248a3f182c978444d8c0e1cb4110842f0c95089630484bf07dd08561128084809f1494625804f00c6056c211884e82bb036c06c8c4d18620894293415b8c12181c27c85251896108c203415784220854618851718b9018e0ab8c15029e2ff40aa8bed0202056c61d815d18a2018c0a58bdd0c12181c9b5844d256e13e425d84e118964e84623415787b230ec0ab815117da46bc5fe41dd83ba309a278c75d115106160c2810e89b70edc2bb44c98856141426d44bd82ee4f8225bc4b7006d12d63509030888f19f427844458bf201d21e1d0a11fea4f1c24d943e803300649d943bb8d4a0df61ce837c875f12b417586ea86070cdc1814389884a2d521bbc33f176a2f3219fc5b500ed0cd624d812c853b172c20b829d1a6d0bf62d58fd485ef0f0c5dd42e193062a12160c1850581016652c805914ad0b769b98dea856f1a748e942a3849619fa13bc6cb0b1907c684f84b503e20b020b2c5c102b3105c13b41118232131207fc0ff137a04444628fbb05ee05944db82a302b2269408888c51fea03fc4de89ab281a26b48f18072854703fc4de82b7137204444628fbb1196217c4dd94d326f216c416e89b1054616dc03b8b97135e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c628843b189a00645fe804b0c1618240b88011180e03f40208bdf0072035c04587930f56010c5f380e100aa00f4a268bec808700645fe80fd00b900f6304860b00322ff40088c0701fa01045ef80390096022c3ca87f3189a035c0068c47002e314421d806300f608343cf803d085a3172020c01718a2010462a4011802e31440068c470022136462a4011801a311c00b8c5108762f7402184f928a217d42f48011261e115a021c01917fa0034623801718a2010c5f680f70076012c305860911561f3c3e98795009e021c22b800d188e005c628804317da00ec21d8c4d00322ff4025806317ba1484987820d17ce034485c4087801a311c00c8bfd189a005c628804317da22ac3e790f30faa1fbc3058065085a317428b86111862309c0ed896104b204fc5ef405f8c12181c7b0404f82e217d402f94bd17cd010e2708b46802f013c60a8c4d001a311c00c8bfd0096018c305860900862fb462a94e109ce114497e8c0717be03d401c808b0f2a01743e78be7027200645fe8505002e316202ec0d100322ff40258086808700645fe804b007603dc02e8c590086005c5f380d1010e017c62a40878c16182470e405f801a311c044845117bd010e02e8c5900322ff407b803b08560034623804b0c16182430388ab03821f3c625879518aa11445ef80890085017600c8bfd01ee10ac28285d12412156c119928e809f31342eb81ab0211005e00c8bfd0a0e11ac625400d8c12003400b8c51084e0fb200bc00d0c120fb402e8c4d087e017c60a817101de0154106801717da10a420e804f18ba312c3f9859513ae1fa4042cc3b0a3e309a02fcc550c12003402f8bdf07da1074625805d189a005c5f6846117ce4dd4609405f80ba113c626405d801a182421283ec8083039c1a04017801a182400b89d918b9005e304800d07da0194212841d189a312c217816d051630c4221801917fa005c28793891876246461640178c16181c0758bdf002e30b4142833903f5005e31984910e9e24a2006c841107220c43fc90f90fbe005c60a800d0836019402f8427084a10a46288c4d18ba08845f6803d01ca03ac5f3941317bd00f600c8bfd0c16181c0b6850f271230eca3a8c2c801b005c60a88390f9a21043f7801917fa0034628803d17da05b402080c901b2036c0ae805d186231346168c070152127461d4041807a2fb401f8843001a314400c8bfd0096018c033804118620874108821f042e30ec6168c5d184e1d54816830d17b1010600c8bfd0096018c421803f00ce08340068c51007a2fb40b68527189a0034628803d17da05b400b8c15107a1ebc41c8845007e0104625809f01d22f7c48a8c0700934ff462a40418c12181c202403d807e210c00b8c15001a314441887df10721f34422801917fa012c031860b0c12181c07b8793010e22ac27c803d00ce02140248be7186202245ef80e9008230ec0c68435014d010600c8bfd0432084c0208c27185a20bc622403d802e305406980db17be00f4626408580322ff445584f90096018c0338049186202146228297180e064c60e408581c600645fe93bb01ee024c1988c3b185a0a54816855918ba086c613404997ba0874108821f042e30ec6168c5d184e3fe40e2860f287218c4180806b0dd5003600b8c1510861f2c00c8bfd001a2fb407b84bf023a02146268c550bae0122006c60700322ff441c8845019e312c01f8843002e30540488c070f9a43e4420883b0fde012c03180ad00f205ac61d844d18ba01740338219042608746138c2d18620714319820505260a0414a8c4517ce024c00680be819f141c7af405d8c16017406c80d318622f7c09989a304b2076c61340ad807e20e400b8c150122301c4188869015a12ec0678bdf18aa040c60a801917fa018c2278c4d0bae155c282894d18b1033e00b8c1518aa01d40678c590ba601da067c017007e305441c8091180e43e4123941317cd02b69598c0681231f3400c8bfd0096182c304856d01fa3584283879318b2312c048804388d62f9a00bc8410ff200fc02780170976010c62884bf17da05a495980ad180d010e42087f9009e20f43d78843107200fc00c8bfd0096018c30586090086313406780c901da0384073806718622f9c5ef8157043a085c87b8089185a30ec61382590f26134407b8bec819f010c626817110821fe40278839108a00fc3048607013e029e2028c4a813f210c420801917fa012c0318607086a0a6c106806701a203745f38c31224e348c0c6822b18ba30b461d81b9184d010e0b888410ff2013c00b84bb1072211441d801917fa181c077843f0bfe01542c19451041a1cac27c864b1ebe317462585952712010a027c01917fa181c2138425085210746288c4d18ba312c0b880ef07ea1654021c9d7185a30ec5a18c26802f210c3e5883110a620e4422803f00322ff4025860b0c12181c0218bed01ee005c3c9804f17be02240538be701c21014625846b08c23164626847f0b9e1744a6b8c50809f010c42187cb00322ff45f680170c1200fc41c804b0c1603dc3c9814d009e301c418886900c62f74987813f17ce027c0b78c3b05ea309c1388c31043a033c033409f97ba4c3c5f38609298e173c04f8c510bfe31340688854813f531c2e7801917fa018c2ab850518b2178c62a404f97da2f740cc8091009d010e41c803f0032) (ReplayFast.packedGroup 6 0x84c10c821d1cea39b41378e7e803700546668e6501a600ec8d78e050072006c8a98129025e3a1403c816d0976031c74f80630426087473a82951cfd018e02f8e9d08ca11847508e9b0ba602ca02fc14f009610ac2eb80b3063e3a6c282846b1d41006e00d846508ad012674d85070709006e01d80f5002a333473280d3235e3a8402480150076499c2708e9921fa303c64680f5235e3814732814f0096333401c87390036017c2e785d51d3a1184a618e9b09f210740d6405f9d32333401c80770bfa0e2474e401b8076499c270816d041a006c22d40499d423814732814f1d3e174c28294551055005600a804918f101760b6817c80930f2c00a402fa8522aaa00ac03b235e00bc00a803b07a6017c07e8e0900c637d40a98049079e4b5402e83290126338c3ea87cd10421f741a3872b00ca06dc1e88b6680cb173c00482c6809301241e792d480c700bc1e78015005e0f4c01d8d8f00be38241e88b9302da4b544b382ef0252018c150910680c700ac9a5933080bb00bc1e88015005e0f4c01d805f00964b540a880fd1c12024c02481950f9a135c31f803906522d9c07884611dd9012610c821d00c609bc5c9403d88561f4c3e690b909ae036c671402f807643f4070803d1cee46bc024806502a24e7c9d384bb0b9e17bc301860107b6017401783951efe3e4c7c5832909910196177803d002a00bc14a8348807b0f6487e4015807a0f6401d8015007a46bc03282ef07b600be73b8049005e06748848f7e809f013c795406587a600f2027cd451c820cac7b5403d8076005487e830b25aa0c4c031821905de46bc02f836d009e021200ac03b26e600f487e807b00be013407e8065010201fc0a5816d02d637d496a836d042643643ea87d30f9a20841e887dd121a4b545c98b670f4642e41a380150c7e1554395854d00ee06dc537878f0bd63bdca1082dc80cb00ec9b9803d00be03f403d804d21fa04c4094808701920394071863f172608441e792d502a20db409b890d0fa61f3405e87a31bea13840324087807600ac01e90fd26e604540638281079e017c07e807b25aa0db486c8a570faa1fe418794b303860bfa01ec03b26e603840b4939f007a4e9c09484bb0b9e17bc301860107a60f6c1ec802b00ba01240638153244e1d447c98f8b198e1322042c03b1a2246bc720819d1efe0c2c7b5815106263c3410c82ef01fa08041a1407b81963ada032ceeb032a344a031cead032a33a202fccb9032a384202ecd19033a3e3a024c0491971015e2219388809f03f4194815129ea024a024c19d1c7100f60708169206604a401582eb248a031a01dc26700760f4c66d8c67033a329a01dcda5199a045405281a519b60f4c133402f997233f46668d1112ce340a00cc7590f21005e1e883db1045004638083ff226644e400b80110dca13cc221801928de122c32b8b8d012e00ec4f2900b0a3a00ba00cd133002e1c041ff80110dca36ac2794011807a0064040807922661c041ff935d009219841a88011002e15cc660834b0e6e4f041e98877050d0126050946e807b006403c8081002e00442d5870107fe4d7489c91331f9e525c4fc831526d200f47939089005a1a1c352866120160b549e0857308aa4cf466084e327be01249318ca907a64c041d94049892e269c99e804902ee0e04980873b0b45006600b80110b561c041ff935d227244cc7e7804308aa025c00c949b279e27e401e9089005a402c49493c1289617342394049809223140ef8d0111ae41ec2c789c91f9a27a2024d0a11f76163c6808a1a80330ffc899870126ba0064021c441091a015200cc3ff08aa025c89c9133008610dc32e86590031010e1ff84551f9e079400b870126ba44e48998055016a0bb43a7803b88aa025c95782ab04da2e3200bc0110e020ffc9ae913922663f3c26a84dd007651bc24586570d2e2e3404b801708ea16046e480b503ca400c1848037082243ec37587770e5100ee00884dd0b561c041ff935d22663f3c01d8441091a113c330805700aa052c093816102d227e49b480430eba2fec1d1818f0e76314c60b8c3d185e31246048be10426109c4ad40439f9e44cc220870107fe4d742468055024e0c5426a874280833cdc6bd8e4f1eb624647ba403d8eb21a8465f403b8022135438083ff26ba44e48998fcf08aa005c6e48309007624a401e87590e8500f61ff801109ba3f3c380935d08aa005c6e4900303ca44cc89c8309007602d429e8037082224a404b84d50b561d0c33c85cd08ed00ee04b948513ae197400cce5308e9005e03c81270511004638083ff26ba44cc22c8453143a03ac8058441290a00b43308573285e049c277400d8022003410a8c46802300346238bdd0c0e005c628843b002200ec4978bed02da138484c871f0e4e15fa008cc4d0022305406d801718a20034623801917fa018c0208bdf009e31642ea803d17da03dc0cf904f036612ec3ee87df0fc61f343f4884b272213e4024403d808600f2027c01718a2013c2ef8c54809f00f400b8c51001a311c62a84d927fa165c5f6804f273a15e2027c01718a2313400c8bfd09f2147402f8c4a80931f94a12806518ba1844a1c80848087005c0248c50807b301c01e808b17be01060068149188d00f60088c1500322ff407e800d188e012c031860b0c121e543ef815b032a412a008c00d188e)) (q (ReplayFast.packedGroup 6 0x2a241c7836514f103c607f878715860bbc06085bd155903be3b187650d8a1b1c33484c106cd03b658a8d68815b2afc5338a3d0d0202b2074c1730eaa316a073c5b715450396411844f1751038e02190a681bb170406e40e1872206a206ec41702ca527c29c930b06b903661fb83e8818b0954129853c8183299c06c80c5151216140c580e30746060406040c581c628f48f088c51f761bdc5ca8aa3119623341ca87690b0a29e40d782d92116038452983b511620314335868f23260372062c6850dee2e5455185c1018a0abc1ed82c5157e123c23d835d0ace15ac05740c58d4a093c1da8891154624f44a0839f054a03140f7813b00c62aec303924f115e199425284a30b0e108c2018677108e090411e879481c747844628fbb0b0a038c53c908b0776294a071c3951512029c53c40e1972a1e748cf8aa32196037654b855f157503665338769067e002c37b839523c22e543ce90cb118a2a8c55d8063092e06bc8c640d7894e441206ac81301a72cf407f40d1801603fa067c39701fd032e46588d91f8502c642e88351f76232c7e1407d964e01f40d08d4d1d6e0a14761407d9bae373c1428d2a80eb298c5208a6923e2295a037ce511e720cac7bb403983021e4200dd15f1eaa01f470c401787622a12003c78f00ee0f6c3c5878f003e0b3400383d101621af4169811b092a25f40b690fd00de00e45df400787b61e2c05f82c5000e1b5435a86bd08ed001e00d8007002d006e16982cd23460f6c3c580bf0f1e1ad42cf8076800f001c1ed937b00ea01dc3c580bf059a0d6435e83d10da1001e06583db0f1602fc0c08077019e001c9b586bd07b61e2c05f82c5059a046c1e883d7079225f427291ed06920342003c78b07b602fc0658181019e01dc16282cd05a20b4c3a98127024a1354037840f021a046c8d783d107ae0f244be801b000e0dec27280d18da20db401e40cf83da0d7ca6040cba2260f6c03a807707b64ff4081878b017e0b341e886b50d721af436885ed06ea0d6205fc3e7003d02f612b93fa815302a485340b389521d6c50a834c815b08fc0da40a981f21162053c3a905be1c543db40a38e26272a050cf3b0021027e37788f111b1008601088ac812715d42b98f1281231e1c03b408b81b2133a044c17b0785021e37481f0810b2c5c1a240398e0200e203fc6f318e100d601a82b680f71c640f94057860a015a032c75d075d018e0ac925880bf43548408229082e056434e8479053e080c393906100f24f1202ec38f0b210076387801c80af1b9c275404f9d92382c1958eb0809315c42b98054807b29ac1c68a2c80730ff42ae861480633514027402da3623fa469c810e80371ba437189511c4900566c180fe800b1c241d58b012919000e00d83d3000a000c04b801b04e64c3c61b94b51856085c9d882810eb61d6412c879718464dac602814f0c9a173c5b785cd17ed0016001930f181e1d743ad801b000a11942e089570012028c09083d318450016001930f0eb2001400d8c630dca1b7c016854107a611843cb801502360b74278402d80064c3c04b801b07420f4c9b98796802b0bbc0018097003609cc3cb830b181e005461b401b8006025c0029265261e4ec46078c6318ae0af425c819b186e0e545fa8d83235e0c3400acc0512ce3102009c0830ac20fe2002c003261e0f2c1e081b08007000c1e580150076000c0028e75002639fc8d78e051d2e0cc4141801b099a290a00dc015002639fc01d8003000a39d474b8283235e38141988211199a03540708169274e031c35282a5049a00b474e801b25fa04a401b87030bde180486f8470803746bc702801b02a20f64742401b820a03d4019804b0072303c00d8a0f0856107c7518e9f1d363d4c269402d8bfe118403d8e9e8037012c89f87d3026d004e1ed8002800b038401680e1274e3334a7b8039235e38140708169274e39fc06a86031d3a173c0258153085600149c48637086e012474c40059d3a39fc7518a21043e442a001c03d002a00ec87e801b06163a141898e6d04320bbc7328c0f235e381466680031d3a00c40028e9f191a004c73f80e3005b0a54063802d0731004e10c80d3029e012c01c825b2796004c20f842d1d2e3a6c751829f0a46124a018c01500063a7401e803b21fa006c1858e85062639b410c82ef199a399406991af1c0a053c025803906523a5c14f8057005a00c40df80c700f2038c0958b930976096c02f84f71d3e1fa427089531d31015e00a8e9d1cca333401c839922da2e4c7518a2104b610b49c64003807a005401d90fd00360c2c74283131cda08648d78e0501ca118400183291d2e0a7c063802d0416216c99940039c0a119475084611d3614340728ccd1cca034c0a7800500063a7c211816d00ae3a8a01ec015007643f400d830b1d0a0c4c73682ef199a399460791af1c0a053c0258e75065600f474f8c8d00ba3a7423284611d423a6c286813d23ea1f5202ec0630836107c2128e9b1d32148c1f193f100b9018e10c80d3296d00f67028e7506560864002cccd1cca034c702814f009600e40028e9b08c211ac74e8ea1007a12c200dc015199a399406990fd007646bc7028039003600ac8a98129025e3a140b684bb1d3e018c03f8e750656019203fc03b003600ac094807f005a1334101407b800a3a6a032c05f000a3a742308e9a80c7) (q (ReplayFast.packedGroup 6 0x6c29f40ada0f61e648324091860e03fa041c0ab157d01c61c780fe806302b455f401b8f0e01dc018801b0e461c7453c8a7520824ca2018c01b0e3a1c94178401b876e006c391871d0e4a1b8403887770f0a024484b934f0b3a22c4018936d010616cc15f4083a2863e72018c031040e020c8a08419026502461db878500e21b8c00d87230e3a1c94971837b272e082c1e983cf01fe00c406f91af23a2368c77940718eee1b8c04883b70dc201c41cd80ed272e27e43d240ed80e21dd47254071876e1e14371809100361c8c38e8725232a0de41bd91db0b7601c407683d9198e03ce1ac80fe81db03fc06f8359198e33445ec901f2346358a038c7230dc646541db83790cf61c941bd87850e3a1b8436b807101da11c4807840b255d03b67aa90b508f2403c95740df8a9602ac079407186f209541bd850b0b5e4b2c03880df226502461db922e80370244391871d0e4a1b8c1db922f0f0a006c5168af915ea2bdc37786810c8653a4566946923c60e0c56d86ed0ec1006e3918725153e04f407f926d119a21fc37183b7245e173c3918725027e006c3218a171a920044594401b827e04f437780ff0f0a49b44658813119a22441cb83b70e461c9437086d716fa2cbc11d82f322361004320861703a6088c03f825f16b60abc1cd9033299203b43bb801a827f04f43c286e3076e1c94351824f28d20f4415281ef18522a8209ec71d0e4a2a8a06ed1e5002102ce05980dc827716d44a241398dde41743e2918a826f1b3c8f989eb148904ce0998e4d15923942099c1331f5e14347d24133959246fa081c4fd01fd01c60c5807102060a9a098c75b096e1462097d08b14d504ae5248a4714aa25fc52841299e66165c3684121877e2aa208ec3b90e95045e0558c92802f005c53a410f94d20e4c51f410d878e0642085d381147d02ce20b85c1277d02562d580b280cf217c4488685047e2f6c344870b0c860da41fd922b04ba4f9c39782b3056a0f8404a858b0842057c224806682132abc083ca81014e29c2082c09906d62d92080c8dd221d03e682493f90dd503960728e2881ef07dc54240938b56024a07acfbb23861e9a056c0ad14ed030e34581fd0d55030642f881323ee4b0403f40ad950e045c54a40058d4e001455780ad1ffa1e42056c0ab14f62a646df80ff0dde1a043af88cb10be204c41a88cd11222cf4534870305c6478c52a94db157a19cc55281e906064b0a01dc39501fd001605586ef0d021d7c4628fbb26f20e94a6985b11196204c07f8005007609fc53891e3130a297c5548b3d0d3e2a3c1be8500807702ac37786810ebe23147dd94d30b624de41d2848701fe232c42f8813106a06bc01d9097015a478c0608a6f14ba47dc59e864122662a32060c85f106a1bbc2db80771ffa030c4bc8a6d16620b6427d85050181030e42f86ef14b6295c24c92c306420ca445980c18302300a056c0ad21160aa42db80771ffa29b44bc81e925860c0c56b40ad949216dc03b8ffd148e25e40f492c30606290201dc5bd1a29001607f80ab0dde1a043af88c51f76534c2d893791196217c4318835015a00ec4c181f914d629d41c78005008a02763528a4280771d6c07f85b1035e02ac15c85b700ee3ff4116848112f207a47da854709324b0c3528059022a191ca7d851508023fdc238930f0186111401d832d013902b6540940314e102ae05580ff015a002c00480c10eee1df407a8a892066090c9fd8577020d03d607b8a3d01fe02b4060877d0eee16c41ab80f481ef02ac07f80ad001603043be8a790d0246a454484fd0d9e294a07ad4a3155903060558d14815b03fc34080ad01822b0c53c81af212a251446b86f70f32299c4df926d15124e0451e40c181fe030451e926d119a22443408a7901ea294c14684fd08f62a2460f83b7080227dc1798aba81eb29e407f80c1147a49b44628ff5072e02b48dc87070e461c9455d8aa30c0e03d453391e315120b7c11f835713b63efc55684bd152d03d68dc872515461c1c53c80ff01562ad40608a3d24da232c41a86f705b2262c5cd8a97226e2ab2060c759015a03fc34080c101e31a8c80d40c194f2294c27e8a8923660edc1ce91b114ce27dc836839515760f7479240ad81822b0c07f8a7901e202b454483b7284e29e40788a6701fe205446580c1158602b454483b7106a02ac55a8aa30b66262c5568a970d4216aca3f40ad8eb21a040558ab50d4e13f452991b90d461b843928aa30b662ab42d28177203602b2078ca7901822b0c07f868101e225744628ff501ea0e841cd8a3d151208fc27e8fbf14a605dca2781e681eb02ac55a80ff01822b0c078895d119629e434080f515120b7c27e8a5323721c8c3928abb154650ec2d98a9727862ab207ac0f101562ad48d991e3076e414c51e8a5313ee1c941468abb1bba07242e883dd1e4103c61cb838f241d030605586a7212502ae05586f522722a5a055c0ff0f0e1a040c08ac3127a250407a80f707060f3c1e883d307360e74a008a67018228f446588cf155a20d43ed85bf01e2073c551817703063ff47fd8a97025e125c070811909962db45f98dd708da131c0558de1084e0b2a07bc0f50f0e2b0c53c80f723c6518c8c540f78f0e03d40d78a7901fe1a040c08ac30d16299c0608395155a20fc99f806d074a16c49b1934f058103d607f87871586) (ReplayFast.packedGroup 6 0x29dc3c18abf00624a3c38783b7030a03b4a1385b115562a848698fbd110622ec080401381fe01dc25d80130f1a00c2009c0770f1a01dc3c386f5157e004c532839523be232c4098b3d14ed004e56091e30622235c3cc94411fd50026017913900123f3c899822f0026004434e80188027004c0178837227200ac7e79133045e1c040f180390102198434e903101fe00cc31682a304d20bb496b8caa80671b94373803280733f3c0f19139226608bc1ff8c5b00860bb405b8454805f00ac0098fcf226608bc1ff8701178a028401c857308263304372803f10ee00ba01fc07900a500e602a804301721152017cfcf03c615cc66082ed02ea12b425580b707b60f4c0c4402b8012004c7e79133045e0ffc38084bb227200ac9b980390e563cec04980a103c6065c024850f00aa052c0b48123007e115413a827104d6153c92b804113de03fc0178e5b1d1a1214745404183c61cac3ae852b096a0a6423483d5267a23a46a78041090a289a01fc03901423f3c899822f032e01240a284d500560154091850f03c6024c79d800926e644e408a801303a60ffc380803f03161d74124852b178212d4271845f07aa29dc99e853d00ae25c44f0873700a1015e1e4810480a329dc3ae86eb05ae0dcc17f897115ae2daa01fc03901423f3c899822f032e01240a2844f0056015409181690296143c0f1809300124dcc1ff8051206203fc017803e80a3117c233805b0a7900fe4f7803f04d20f043ac8b45181500fe12c895f1d12396c6ff8e81181200fc213804b04ca4e3473c4039a2663f3c117802b0cc21a7400988372272002400c9031031600e200cc0191e4d00e600491331f9e08bc01586610d3a004c41b91390e02065c818805513de03fc0b6800b028a00bc26a803300ae3a440ae8076806740443c8402ba27200241ff91331f9e1c0404084410cba194c22a8011204e00ac00c914c80571b7c13a862d01fe1e44005877f213a063a004cfcf23ca00cc01c85ad00121354828875901421e42004c02b23ca00e404285ad0b5603fc00991330c82002402880970142004434e84770b6201845e68ba106ae2bfa030cabf0dde493446588c510be42848228bbd00ba2e62028c3ff08a9002601c9133088211ec2d685ab23ca03fc015801307fe3f3c38080a100221a7400484f325ae03a4030830500a1018681e806101c900268f280110d3a028401c913308f616b42d580ff006600ac38086e5246a00241a5859501c900260048c190f2100e67e781e5226608bc1ff8039171613bc372806b214e1164075809b009240ac6c340399f9e44cc117812701c500ce8f283ff0dbe00e433d80a900721b84371802b23ca0ffc899808500ca00cc2d691e507fe44cc380879120224abc49484412346313a032c7070c82104c2a1873d13ce2afa028cc430f2100e636f867f226618a406e40338e6e44ca015d1e501421d748998039005618bc31593fb046a19fa015c01322660ffc380839b00a200cc0158065024a400c2a491870b5a03a2028c3ff00721d74062902a80730b8c7e781e5226608bc1ff86611b0e110421b900308aa03141f98099265d004e009803923ca013649b80108073004c3ae84a707fe1c0401c872127820d4c9f9814100ca4dcc174889b08d214aa01cc013094e3f3c899822f07fe1c0401c84f3009a1b8c3938661010237248138249073a0dfa026c3ff094e1c0401c84f326e61d74899914f00ca1bac724808105d24abc315852a80731d742538fcf22661c046c3872700ca1bac174869d0a55004e02691331f9e1c041ff80130072150c4f78abf0c820f7c53b4039894e45c427980390eb21c9407c404d8026129c899864107fe3f3c38087210ac64f0479d917126e631ec07c8e490cf21d6455c8b4508ba11ac3b98ac08027129c1ff8fcf009a004c39090512781004e05a913b094e3f3c899822f07fe1c043308929295e004c18480510f2102d60268fcf03ca129c899822f07fe1c9c9a294ad20a202541738cc1082a03fc81a91cf016a32aa026d1e522760ffc3ac8085009a26743c8404da2761d647e783d50f2213e47e79133045e0ffc25d872b0ac64f045e28127061a0c4c02a8c3d1892314c61780c9007e057c213804d07c906462e5805e831f1e140c9818f0321064e00d91588323481438e8117240a1c74a138185027a1e1c03b878515562a8401887050585063e35086810f0e01dc4fb8b3b0f02020c3838725027a0094377905d119a232c43f885f16462a145548a9f05be2e6a003c00701fd063615383bc82b34cf40ac94ce83130c6c13d4185803648120c1c1ff25f6374a0bec41129e505ee53d907f14dd05ce1bb8ac082e3295417b8a4882df06149a8416b9a66385c1428e22821b051c98291a90132495c0864167871a2e12098c24d04a204c20b2c81512ba49b4534838f147e4e0454540d78eba1c0c171835301ae00120b1cadf01fd058614880fe82bb2a842d98aaa82b7235c3cc91e101fd055e3b187650d823f02077c17b24be41640774037806e04942a44153a3e622740f589df0cb20fdc12582c90639046e987848b0235028e2dc80a2829f1b0c8ee414d90fe224435088f90b960a740148a848293104471241458e020ffc66f852909d903b62e480ec827f0edc00d800b240904f62e49477236902f605e9241206504ce00d905281db)))) (q (q (ReplayFast.packedGroup 6 0x1e6009802b002a01e4540838714e101e63ad8041002a03fc8f088c51f76420c0158769261a060a020c02b002a2a141c38a74802701dc00a802b0dee0cfc009875f118a3eec3368041037a0cfc8d5849700ee0054015833f008200ec37b80130ebe23147dd90cb214241d443e858501fe0484077800b00c629fa020c03b0082016607780fe80831bdc009875f118a3eec865887d14fe2a14041909514d500e657080aa8027198c333803b002500ae01580150dee01dc3b480ff23c2232c462885f1f7601e48458039267a42540208a9b193e01ac55640418eba01dc43e8059149100e603b801501fe47844628fbb00f2422c38a90a11196217c015875d0dee00e4020833f20ea19b409d8177074a4e5c5e18059849e026a020caa921aa105c32091f722f22ab201cc077002a03fc8f088c51f7601e484588cb005601643ae91fd2106432c24b83a5067e0104458824f0d4a00e439086fb1c7e0bac2954039a3c223147dd908b2196010484183a50c3e232c40987690072516c00380e3167a4da4a5585e7151d01e60158a71002a01dc07f91e1118a3eec85086f7067e21f483a866d219605dc1d293970eba29bc53a949f049e40aa02cc02b002a1bdc03b839d00b229c419f887d14de03fc93b94ef072a1e74a4f8f7880b31c54124875d002a1bdc02c80ff072a4ddc04d40598056005403b94ef0082056c845402b802a1bdc03b80ff072a47844628fbb005653bc02c8715211602a403ac05526ed0166a778a430d2625945378079073a420c86583a50b6200b48d88f97029100ae00a807701fe47844628fbb119a21fc3ff83950ed201d402c85b10b6e2f0404a808d21060e940158a491466025c47682b11a92074c1b486410e9a039a04bc5b101d100ae01184af090e16143ae80050e4200ac71f4095930629ba02cc059049e23ca046ca6f00f3260c53a4059802a01dc07f91e1118a3eec8658075119a21fc40287ff072a1bdc03c86810d1641fc9bb8ae10d92016404a828d16a223b41588d49047611f404681d703aa2e9c44990f90f5244440e640959472260c519407980f2005407f91e1118a3eec86580590d2648c43b5870900d6518a03cc01500ee03fc8f088c51f7601d44b28693148501d600a807701fe47844628fbb1196217c1ca86f70e2a422c03a807926ee01ac01180b728c6327c524407980ee005407f91e1118a3eec84585b71782292402a802280eb01dc00a80ff23c223147dd908b0e2a1dbc84185b7178201669588a4e802b01d452f809500ee025c00a807514be0164079876905f2041408680a880eb025c03b876905f22904349876916c6296c52b91330e2a190403a865100f2015c09d4015802a0162086c93f22ea2e7452e409780b2005402c80ff29de0d6202cc07700b2299c52b809702c6296204bca570e2a025c035868b29de28ac3da8a5f20fe15f452e85b11c8e05f40b740979482025c340876914ae0d540828f3b2266190403a409794ae422c46b8799245a025c52d405980b2295c92688c51f76422c5e08a40820b1bdc37a8a5a819b29bc66c8a70817f2af455280cd1531023e16d808f06cd01b603681cf017e03fa080c64101b101563538054807f1a9c01f4009821a002207dc11b0011037e35380de81f3054c00440ed8d4e04aa075c48b001102fe05f8008801f003c00440e982f20022011c02300110396912800881c7231c0044007800e002200fc01f0011037635388b681b3078400440c9828e0022062d20d0011030ea498008808f011c00440bda932002205cc89f001102de5cf8008816b520c00440a9a136002204dd0890011025e5688008810b4d5c00440838caa0022040d0e5001101e6327800880d71e2c00440658d2e0022030c7850011016e3c7800880af1bbc37b8a6680ab002402a805700ca018402d911700822cca030c00900aa018402b40658012015402b806500d63be40208983148e285c527406b80ca1bbc340805b0b7a01ac59a827f22e901ae05990d508f609fc32080c280cb0194523406180b60182032c68100b61a2c0308a4b14a601dc2578fd30e424c6c9fd89a702ee232c4678a41106a1f6c6ad8395034e174c2ea81111c5a0fac29740618b7a292a02dc5b5067e23fc48186812272291c37a849b20ba23145dc8a4f0c0e1c4484387a7074a0b5c9178a2900b61e34055405b8dea4174465885f119a21fc34090411852190c97b93e70aa2154c10981c7056a4be2015c36f0055015600d8a551492047c2d8801b00b6161499e818100a9016e004801b0009015e00d8a5480ab12244c08457276211dc34e900f08a501062da8a4a807316d4002401b81fe010400d93fb076e04cc01c85990179014e25580d880a31a6c60c404b8f1e020a024c093106d010e02581ac80831e1c3c1813e807f158c37e8c0d178d004e2da91df015a231446b90a104ee1daa004c01300122a5201cc01b09b500ce09b8ae7150900c642e88350f4e232c0a7402f8a8a4bbc07d909123d2218c06d8b128033032c07a88b3118a053a009c01300322b040b18a7680271bd4543801311ae1e649018a3b270203fc8f08a6480270064560801314ee1c545bc8aab0b9e00bc37a80b1150e432c1888ab923c6299407f898313162a82017c50902e500ae1758721095e17147128fed028606ea00cc0130b9e1bd425d8939126a) (q (ReplayFast.packedGroup 6 0x3fc0b284fd02e223148509387155e1b3c07f800f02ca23147fa838f14f628fc11f92071f7d004e00780110f0629ec552871b069e01dc17191e307360f3427f8a55022a15643468015213e004c54c88ad01fe1c7c0b28abd119a07dc4488627080207940298036802b0f3408a839b03461e0c00791e314aa2a941a780770e064cf42e6806f00262a64093834b09ba03fc11b81650e3e233455e889103ee0bcc71085071e6d004e37a918110c2494a008c78300221c843408703001e2a2c53d875d05c6478c1cd83cd0b32061c91b90b314aa495c8d783a5079205dc54c8aaf23f63f9c2d8815910062d941138abc8023003c00880130dea4604465878314f62abc16f849b23de144455e40138f0600440078a7b155e2a6416f803f094e03fc8f3864102ca0e3c46688c5112242847fa91eb06ce16c4337867500c6252c2c98abd08021b2c3114011801e1e0c53d801105fa2a62008c70306e20b5c3c1800f0dea46044628ff51fa605dc0b38a3f0d9e225c52a400f80ee1da40078703002600541ad801100321bd48c0897f118a3eeca01802b14de0b5c4c18fd314ea05dc8ba816703061b3c5164019802a01c4009801905fa00540538a6c803301dc00a801120fe03fc56f8a6e80230054009800f05de01dc0118011007200cc1ad8a6d12222434537803d145a1bd438985b70a8a3f6c24c922d0d0a511c11f918f0162130c2ec8d7f0032233421280db005e05540cf87ff04c245bc131403380ee003c0098015004600441ad875b006500e6536835b0eb61c0c3b48033007a28b4916823f1196231441a885f1fea01ac0d78a7917561b4c5c1403394da1bd43b491f3018a02d432081af14f2060c45c90c88023001c0078033007202f40084039874203e2019c0490025008e0b18015802a004c01185850ed2024c002402380d6003c0098015095203fc89b85ab003e472c04294d707f1005600a8a6b0026003c381807705c629b4015806b14f24a3c01191e314861c0c171802b00d629e43b481af0d2624344888a6f0b6e3f6c4b2809f123d00ae2c28769000a25fc1b88a6e802b003c00a802b00664e040678a30806701dc00791e30ed21bd40198039230603b201cc06b0066004c00783830ed203ac00391e3017214cc6ee808703ca0742019c013001e0b8c2c287030ed20dc4002802280570054009800f00ee29f437a802b0b6e29fc4c18a85006623147dd908b148a1a9407f8993052100ae37a82ef005629fc17090cb11ae1e64019d203026e28ba015c7150dea032c43180b1231e42447ed8fe524a604d406d846e802b005453e8033000e01dc91688cb10be1c54035802b151100ce03b922d118a3eec8458a45119a224437a871500261614007876920fe00149bb883f14fe1c842d883a513063f4c542808d082204c404a40158e2a003c03b91e3002a232c462885f1f76422c52386f500ea478c8458a470e2a001c0358a530057432432080c2802b48b406e924d00d62a5a009c02b002a003c03b8033067e028c056801311ae231433690cb21420e9483a8177206629ac53f8a85212a02f2019ca8114e2478c525908b11ae1e649c08a3524da03fa015c02b02c629c2015c01500b201da00ac071001e00540158a6b01fe00cc148402b801e478c00a84ff0ab20f348d782e300560cfc1a7872b07061da40358fe302ee40cc982930106fe0f2412a82310b9a00e479c8e511eba3ddc037821102a203f4a0d4039814216ba015c00f002a0d3c1c18769150229c417191e3079a13fc52591af0ab2422c03588d70d021e6498d8a8f01ae03fc99e85cd072e01bc0bf8a34802b003c00a8a8114e22ab48f18a4b2116235c3cc86ef2702480c51a40158706003c03b833f002a00ac544911514fd00ae3b481af23c600ac0bb8fc525361bbca31402b8ed206bc020803901d6001c5bc80b9005614cc377820f152d00563b481af002a00ec020d305235205dc1d2929a8077478c3b481af16f201345368a4714622a5c1d686850dde4852015c0eb23c60b8c00387691f8a05dc819837f074a036490a86410d0a02ec514401580721da40d78b79070629f40b0800701f1004e19f80ad11ae055a007c7690056004c00788c10211003e03b80150056010401d80690dee1d8c465885f001e29ac4c18a7f193e01ac544400f802a0b6c03b83870056010401d800f00d21bdc3b188c51fea3eec4c18a6f0e2616dc4b280f50cde125c04781770b4a03fc035800a80d31da483f898314fe0e1c0bd400f802a01dc01d80410ed201a41c3800f130605ea007c04113060054034838714de01ac03b801500d20b6c37b803b0ec623147fa8fbb12ca19bc1b3817701a2003a034c02b002a1bdc01d8763118a3eec02089d1025e291201dc03b0029010601580790e76010400a86f70ed21d8c4628fbb2106060c03b8041002a1bdc01580790e761d8c4628fbb01061d6c34789650d4a01a433f40958d4a1c4434787690802103431381ef054a0ab400383d107b602bc2308d150ade1b42034c6f70ec623147dd9083219616c47fa88cb1026233444887110d1e08e4126825100d205dc0478a7f012a1004313862314d60c9c197864101fe0bec61981d30bce29f204ac6f70ec623147dd90cb0b6209341288069119629ac04686d70e420304544408d895e537c9924083805601e439d8013020d) (ReplayFast.packedGroup 6 0xee41d286ef0036500446588c510be3fd400491f705b2243c32182cf150900265358b0f1459001e001801b0002001c02b80ff1b06002c03080ab16fe232c004800d001e27dc1d2890f14d64ed4521400f81562dfc465885f10260094055801b00fe47dc0e986410c86185c3808016801b1d64078400996fe2334448801b14ae296428d8a41077237ec4fb81ef27de298a003c7830007003c53d800114d2001c0878a3f1f9a232c409800903a601fc561800305b2024c00840098002003c5348007147e3f344658813000629ec16c86f701fe00247e78a99167a0034561825b008e1d3496286411f3e41ca004c00f14d228fc7e688cf0fb6232c41a8077001e3f3c54c898b01c2528455240078006003c53d800114d2001c00486f7001e03fc1ca80131516146c25c8a54802703fc8f088cd1122232c00794ef14aa09243ad903120561aec55e83c923fa0bcc016849708025322004c0030002003c5348a7b05b2074c4ca80ff05fe045408c8009153202a468a80210b561ce45784011953203fc006c395272500260078a55000229a45458183276a209c03581ca800f000c000800f14d229ec37b8383073a2a2c28d899514a9000e000800f14d229ec16c86f700ee2abc003838307a200241ce8a8b01fe062c50c87630a36231427a8a5521423fd40448aa50d4a09148f58363153216c41d284a700c6458c152800307aa167c13c4009801e01dc53d800114d21bdc16c8aaf147e3f3427a8aa5001e2abc0008a69147e3f3400383831196204c42f800d1a2a144455e8607001100360078a7b000229a40358ac3035e072c03f91f723ae074c32085e71531001e007800114d229ec003806b1586004451f810f1f9a0034465801d01821c0454c4011801e29a437b806520622a2ca52851b00262952003c00f155e29ec0008a69263a34544628ff5000e2a2ca528fdd001a29540088013a61a444c50c8c088023003c53d800114d24c744628ff51fba295446582d90142002403980be801329ec16c80a10a222a6455e87192325001e0078007147e043c0078a69263a233443f87ff00122f0452a400991da2d746a440078eba003c5348aaf263a233444888cb05b2092407f839529de003452a867f0d3a2af438c911b232619048998a9880030044000800f00262a2c0358ac3035e1bbc00a88cb10be0064007801100262a2c00091e300d62b0c3778009002a232c42f8835035e0e6c1718a7b054e0c5c8d78559000e03fc917828f198d0056901810a800f0f2c007800701fe0e5c0854007854e04541cd82e3213e01dc00791e314aa01ac56186ef1286251c003912b009e261c00a8a99251e07a426291d7219245dc2638429067a204424f808b0086031c0b5401580ee0e6c075806d024a04a407f92a1003e38f47c54009801e004400080131516478c52a806b15861bbc0d7839b01d60b8c53d80ff24ee4e8c00a8009147e1a141cb823b24da233446587ff10be00641538317235e074c66382630796029400f8c4f01c900660758007066e0f1c3988101233100560078aaf01fe478c52a806b15860e6c0038a990b5e126c9478015147e4c148d480c920f202649d892570a920f1403e40158dde03ac8f180070d0a480c18c88cb0c8220d442f80d9098e1ccc8cc8115066e0632009c00f002200040358ac30dde0d6c6df8a7b05be001c03b80ff071e493428d88c514aa42847fa8013155e286402e836306ce059c2d883a5047228fc04083a101f609ea009c00f00d62b0c377875b240e059c05a8a3e80230184000c001004a004c00880ab00322dec00080770046037c5bf801b01561bbc465885f1642190c00a8a850d9e0ee416f8a391736059c55481770279008e055801b0eb21bbc3408a7f123a248454f82df29d203fc524838f137e233446588c5261a019c51940198026000400d801101561bbc03b86810046417400c802713ee00942d88029012229fa013c0010046006400880ab0dde41740098077077203fc46290a10036009c535938714dd009e00d86810052009c53f402981561c3c465885f10c61bbc06f81131735009e27e8a488047000400880ff143e1c8c1e385c900a20ee401a802507920e9434d801b01561a045bf88cd118a3fd401184fd004e28bc22389de804717241dc83a50036047452293e1071e162200cc0130002006c00880ab0dde01dc82e8a7103b22a6c465870f01be217c3828b20802b1a0452781031509004e00080130322509a009c001002202ac377905d119a009443f8891003602ac34086a10b9623e40a680290206293a000c01101561bbc03b8681001e29ec4a38943000a06bc5bf88cd1196224443f885f002613e400a8abd04123e7c61493e72082097403d86ab03ea057c191855508fa0004915827d0f3d0056008800f14f600140d7801301562dfc37786810e4e005400c8997092e4fec0488a8a803300440078a7b000a06bc00987270b62017c0318599094e36fa00ac011001e29ec00281af00261a0438182d705be2a2c1cd8463071624dc02f8177153216c48fd4013815601dc5bf88cb10be218c2c286ef001e2a9499e80df09422e6ca1683250a25004603b8703001e00443c18a7b154a1c6c0098a8b05be005454c86f52302151424c8031119647bc2618abd07d6194430a401580221e0c007801315162a9453d80770d02))) (q (ReplayFast.packedGroup 4 0x1a0400080cd001a29d2005c70916fe23147dd906f119a21fc448868102724fbc97b804505060272004c001000e012c37782ef0012002c0028b7f172a233446588c510fe3eec0078139121a0cd4536400f8e12002c83783a51142003c8f1805521160aa453a839b08c5003e345868100020ae400b800d8a0602ca005c05b00010026000800700121614002805a80130bbc54c8aaf09360004003804b00b62dfc466887f1286232c0968abd10be20d43818dbf05c6478c1cd8b69154a36641c540078f1a0002001ca6914b629749148a5e8003000c0008783022d0006001801b0002001c39d80770dde002452b8a5914560b7c8a3823f02ce23140bb8ff506c23f741d28a4111f204f452e84f514bd00263778077000e000c00d80010012002c5358a2d05b63f340b38177284e29bc3868b9b027a29c2005c0010006001c03b800900361cec007800b284e0032005c00b074e28a434284e90a96509c524400f8dde000c00d8001000e1cec3b180030036001c47c80010e561cec465881310be01fc8fb8b3103a619042f3896e801b1bbc007400b8dde006c00588f9001a003e5178a7f1f9a457464f400d8dde263c45d8c9f27a228ca005c2d90dde002c3f082ce80170cec16c870f003629145178fcd1196205c48780f70665002600d873b00c2) (q (ReplayFast.packedGroup 2 0x1c0258003153229a453d8b7f01aa232a001c007000a0004003804b000629b400581391525002e0018a6d0012296c000800700961bbc5bf8b9511962a3442f82ba80071614000800700961c24004919f16fe16c446688cb118a21fc4098fbb0016003400780d30005003e00080ff167a2ee4531400d8d16) (ReplayFast.packedGroup 0 0x10f0e000c89c80008007000402d80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36128 : (runProg 6 (evenMask 217) (s36128,get4 s36128 0) p36128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h79 h91 h96 h102 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u114 (R u102 Z2785 102) 114) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s36128 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R Z4825 u78 78),Z950,Z950⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R u128 Z2499 128),Z7179,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3758,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R (R Z4971 u15 15) u79 79),Z1129,Z1129⟩,⟨(R (R Z2053 u38 38) u39 39),Z6717,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7343,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4054 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z5177,Z1316,Z1316⟩,⟨Z2194,Z6834,Z2194,Z2194⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7512,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4382,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1499,(R Z5481 u91 91),Z1499,Z1499⟩,⟨Z2293,Z7037,Z2293,Z2293⟩,⟨Z3263,Z7743,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z4888 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z6332,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z7224,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3806,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1174,(R (R Z5025 u15 15) u79 79),Z1174,Z1174⟩,⟨(R u57 Z2095 57),Z6740,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7392 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z466,(R (R Z4087 u15 15) u79 79),Z466,Z466⟩,⟨Z1342,Z5225,Z1342,Z1342⟩,⟨Z2222,Z6887,Z2222,Z2222⟩,⟨(R u121 Z3028 121),Z7592,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z664,Z4706,Z664,Z664⟩,⟨(R u96 Z1537 96),Z5568,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2345 u101 101),Z7062,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3352,Z7798,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4921 u15 15) u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1863 68),(R Z6520 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,(R Z7261 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3866,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1213 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2152,Z6768,Z2152,Z2152⟩,⟨(R u57 Z2914 57),Z7429,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z523,(R (R Z4111 u15 15) u79 79),Z523,Z523⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨Z2241,(R Z6928 u46 46),Z2241,Z2241⟩,⟨Z3088,Z7644,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4753 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5797,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u103 Z2432 103),Z7080,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3713,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1100,(R (R Z4945 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u103 Z2010 103),(R Z6585 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2717,Z7301,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),Z5085,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2177,Z6788,Z2177,Z2177⟩,⟨(R u121 Z2937 121),Z7456,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1469 u61 61),Z5390,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2270,(R Z6978 u46 46),Z2270,Z2270⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7688,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z895,(R (R Z4784 u78 78) u91 91),Z895,Z895⟩,⟨(R u1 Z1672 1),Z5992,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2483 128),(R Z7124 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z968 u91 91),(R Z4864 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1790 u39 39),Z6256,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7191,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R (R Z4976 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6722,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u53 Z2807 53),Z7354,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4059 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨Z2202,Z6843,Z2202,Z2202⟩,⟨(R u57 Z3000 57),Z7526,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4410,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u62 Z1507 62),(R Z5500 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2310,Z7043,Z2310,Z2310⟩,⟨(R u128 Z3307 128),Z7754,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R (R Z4904 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z6381,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2644,Z7235,Z2644,Z2644⟩⟩,⟨⟨Z236,Z3828,Z236,Z236⟩,⟨Z1179,(R (R Z5031 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u121 Z2115 121),Z6745,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z7400,Z2878,Z2878⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4094 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,Z5268,Z1347,Z1347⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,⟨(R Z3050 u91 91),Z7599,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1566,Z5760,Z1566,Z1566⟩,⟨(R u102 Z2376 102),Z7066,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3359,(R Z7833 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3645,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4928 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1893 u38 38) u39 39),Z6540,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R Z2689 u50 50),(R Z7279 u46 46),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1221,Z5059,Z1221,Z1221⟩,⟨Z2160,Z6773,Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z7434,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4120 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1420 u32 32),(R Z5326 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2247,Z6940,Z2247,Z2247⟩,⟨Z3092,(R Z7648 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z845 65),(R Z4760 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5815,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2441 103),(R Z7091 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1107,(R (R Z4951 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u103 Z2020 103),Z6632,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2725 53),Z7305,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3984 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z5111,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2181,(R Z6802 u46 46),Z2181,Z2181⟩,⟨(R u121 Z2944 121),Z7463,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4242,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1473 u61 61),Z5402,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2274,Z6992,Z2274,Z2274⟩,⟨Z3211,Z7699,Z3211,Z3211⟩⟩,⟨⟨(R u114 Z905 114),(R Z4791 u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R (R Z1706 u101 101) u113 113),Z6092,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨Z2487,(R Z7133 u46 46),Z2487,Z2487⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z4869 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1802 103),Z6284,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u114 Z2602 114),(R Z7198 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,(R (R Z5014 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u103 Z2066 103),Z6732,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2819 53),Z7359,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,Z5204,Z1330,Z1330⟩,⟨Z2210,(R Z6852 u46 46),Z2210,Z2210⟩,⟨(R u57 Z3010 57),(R Z7562 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4589,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1517,Z5547,Z1517,Z1517⟩,⟨(R (R Z2319 u46 46) u61 61),Z7053,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7760,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R (R Z4911 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z6453,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z7248,Z2648,Z2648⟩⟩,⟨⟨(R Z251 u38 38),Z3835,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1186,(R (R Z5037 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z6751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2890 128),Z7413,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4102 u15 15) u79 79),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1358,Z5282,Z1358,Z1358⟩,⟨Z2233,Z6904,Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R Z7619 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4742 u15 15) u78 78) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5773,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2401,Z7071,Z2401,Z2401⟩,⟨Z3376,(R Z7844 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3670,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4933 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1968 102),Z6549,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u114 Z2694 114),(R Z7287 u46 46),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),Z5066,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2164,Z6777,Z2164,Z2164⟩,⟨(R u57 Z2927 57),Z7444,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4130 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1435,Z5373,Z1435,Z1435⟩,⟨Z2256,Z6950,Z2256,Z2256⟩,⟨(R u128 Z3096 128),Z7657,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z859 u113 113),(R Z4768 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5831,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2459,Z7108,Z2459,Z2459⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1114,Z1114⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z6673 u46 46),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u53 Z2731 53),Z7323,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4034 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z5154,Z1299,Z1299⟩,⟨Z2185,(R Z6814 u46 46),Z2185,Z2185⟩,⟨(R u57 Z2949 57),(R Z7475 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4298,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,(R Z5428 u91 91),Z1481,Z1481⟩,⟨Z2282,Z6998,Z2282,Z2282⟩,⟨(R (R Z3235 u61 61) u64 64),Z7720,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z922,(R Z4798 u78 78),Z922,Z922⟩,⟨(R (R Z1738 u38 38) u50 50),Z6148,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2491,(R Z7154 u46 46),Z2491,Z2491⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R Z4876 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6320,Z1815,Z1815⟩,⟨(R (R u114 (R Z2609 u113 113) 114) u118 118),Z7220,(R (R u114 (R Z2609 u113 113) 114) u118 118),(R (R u114 (R Z2609 u113 113) 114) u118 118)⟩⟩,⟨⟨(R u65 Z206 65),Z3799,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R (R Z5020 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u57 Z2086 57),Z6736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2836 117),(R Z7373 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z459,(R (R Z4082 u15 15) u79 79),Z459,Z459⟩,⟨Z1337,(R Z5213 u91 91),Z1337,Z1337⟩,⟨Z2217,(R Z6874 u46 46),Z2217,Z2217⟩,⟨(R u57 Z3014 57),Z7582,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z657,Z4645,Z657,Z657⟩,⟨(R Z1521 u32 32),Z5555,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2328,Z7058,Z2328,Z2328⟩,⟨Z3331,(R Z7783 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z4916 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z6484,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2661 u113 113),(R Z7253 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u102 Z270 102),Z3858,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1207 u32 32),(R (R Z5047 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,(R Z6760 u46 46),Z2131,Z2131⟩,⟨(R u128 Z2903 128),Z7420,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4107 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1396,Z5289,Z1396,Z1396⟩,⟨Z2237,Z6917,Z2237,Z2237⟩,⟨(R u128 Z3084 128),(R Z7627 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1588 96),Z5789,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2413,Z7076,Z2413,Z2413⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3694,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1076,(R (R Z4938 u15 15) u79 79),Z1076,Z1076⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u118 118),Z6557,(R (R u102 (R Z1975 u101 101) 102) u118 118),(R (R u102 (R Z1975 u101 101) 102) u118 118)⟩,⟨(R u114 Z2704 114),Z7296,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3883,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),Z5074,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2173,Z6783,Z2173,Z2173⟩,⟨(R u121 Z2931 121),Z7448,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4186,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1444 u91 91),Z5383,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2266,Z6972,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7678 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,(R Z4777 u78 78),Z885,Z885⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5846,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7115,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1125 u118 118),(R (R (R Z4963 u15 15) u79 79) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6696 u46 46),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u117 Z2743 117),Z7333,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4047 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,Z5162,Z1305,Z1305⟩,⟨Z2189,Z6823,Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z7486,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z607,(R Z4334 u91 91),Z607,Z607⟩,⟨Z1495,(R Z5474 u91 91),Z1495,Z1495⟩,⟨Z2289,(R Z7027 u46 46),Z2289,Z2289⟩,⟨(R u128 Z3244 128),(R Z7728 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z938,(R Z4816 u78 78),Z938,Z938⟩,⟨(R u102 Z1749 102),Z6176,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2495,(R Z7168 u46 46),Z2495,Z2495⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u91 91),(R Z4859 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1787 u39 39),(R Z6217 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z2500 128),Z7183,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3759,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R (R Z4972 u15 15) u79 79),Z1134,Z1134⟩,⟨(R Z2055 u39 39),Z6718,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2757 53),Z7348,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4055 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5189,Z1317,Z1317⟩,⟨Z2195,(R Z6835 u46 46),Z2195,Z2195⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7516,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z644,Z4393,Z644,Z644⟩,⟨Z1500,(R Z5489 u91 91),Z1500,Z1500⟩,⟨Z2294,Z7038,Z2294,Z2294⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7749,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4894 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R Z6336 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z7228,Z2634,Z2634⟩⟩,⟨⟨(R Z225 u101 101),Z3823,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1176,(R (R Z5026 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u57 Z2100 57),Z6742,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2847 117),(R Z7393 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z470,(R (R Z4088 u15 15) u79 79),Z470,Z470⟩,⟨Z1343,Z5227,Z1343,Z1343⟩,⟨Z2223,Z6888,Z2223,Z2223⟩,⟨(R u121 Z3036 121),(R Z7593 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z666,Z4726,Z666,Z666⟩,⟨(R (R Z1551 u78 78) u126 126),Z5571,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R Z2346 u101 101),Z7063,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3353,(R Z7812 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z6524,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,Z7262,Z2671,Z2671⟩⟩,⟨⟨(R u103 Z317 103),Z3868,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1216 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2157 u46 46),Z6769,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2916 57),(R Z7430 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4117 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),Z5311,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2242,Z6933,Z2242,Z2242⟩,⟨(R u128 Z3089 128),Z7645,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4754 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1637 96),Z5798,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2435 103),Z7085,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1101,(R (R Z4947 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u103 Z2011 103),(R Z6588 u46 46),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2721 53),Z7302,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5087,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2178,(R Z6789 u46 46),Z2178,Z2178⟩,⟨(R u121 Z2938 121),(R Z7457 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4214,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1470 u61 61),Z5396,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2271,Z6979,Z2271,Z2271⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7691,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4785 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1689 65),(R Z6016 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z7128,Z2484,Z2484⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R Z4865 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z1792 103),Z6260,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7192,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R (R Z4978 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6724,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u53 Z2808 53),Z7356,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4060 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5200,Z1326,Z1326⟩,⟨Z2204,(R Z6844 u46 46),Z2204,Z2204⟩,⟨(R u57 Z3001 57),(R Z7527 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4418,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1508,(R Z5507 u91 91),Z1508,Z1508⟩,⟨Z2313,Z7044,Z2313,Z2313⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7755 u46 46),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R Z4905 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z6388 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2645,Z7238,Z2645,Z2645⟩⟩,⟨⟨Z242,Z3829,Z242,Z242⟩,⟨Z1180,(R (R Z5032 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u121 Z2117 121),Z6746,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2880 u64 64),Z7401,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4095 u15 15) u79 79),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1349,Z5274,Z1349,Z1349⟩,⟨Z2228,(R Z6897 u46 46),Z2228,Z2228⟩,⟨Z3052,(R Z7601 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z758,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),Z758,Z758⟩,⟨Z1568,Z5764,Z1568,Z1568⟩,⟨(R u102 Z2379 102),Z7068,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3372,(R Z7837 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4929 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1961 102),Z6541,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2690 u50 50),Z7280,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),Z5063,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2161 u46 46),Z6774,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),Z7439,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,⟨(R u96 Z1431 96),Z5333,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2248,Z6941,Z2248,Z2248⟩,⟨Z3093,Z7649,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z849 65),(R Z4761 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5818,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2444 103),Z7097,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1108,Z1108⟩,⟨(R u103 Z2021 103),Z6656,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2726 53),Z7315,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3989 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z5148,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2182,Z6808,Z2182,Z2182⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7464 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4250,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,Z5414,Z1476,Z1476⟩,⟨Z2275,Z6995,Z2275,Z2275⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7701 u46 46),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4792 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨(R u128 Z2488 128),Z7134,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4871 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1803 103),Z6304,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u114 Z2606 114),Z7199,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u1 Z188 1),Z3793,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1160,(R (R Z5016 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u102 Z2068 102),Z6733,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2821 53),Z7360,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z436,(R (R (R Z4064 u15 15) u79 79) u91 91),Z436,Z436⟩,⟨Z1331,Z5205,Z1331,Z1331⟩,⟨Z2212,(R Z6859 u46 46),Z2212,Z2212⟩,⟨(R u57 Z3011 57),Z7568,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z653,Z4591,Z653,Z653⟩,⟨(R u62 Z1518 62),Z5548,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7055,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3317,(R Z7763 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z4912 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z6456,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z7250,Z2649,Z2649⟩⟩,⟨⟨(R Z254 u38 38),Z3837,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1195,(R (R Z5038 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u121 Z2125 121),Z6754,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2893 128),Z7414,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z493,(R (R Z4104 u15 15) u79 79),Z493,Z493⟩,⟨Z1363,Z5285,Z1363,Z1363⟩,⟨Z2234,Z6907,Z2234,Z2234⟩,⟨(R Z3075 u64 64),Z7620,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4743 u15 15) u78 78) u79 79),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5783,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2402,Z7072,Z2402,Z2402⟩,⟨Z3380,(R Z7849 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4934 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u118 118),Z6552,(R (R u102 (R Z1971 u101 101) 102) u118 118),(R (R u102 (R Z1971 u101 101) 102) u118 118)⟩,⟨(R u114 Z2695 114),(R Z7288 u46 46),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),Z5069,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2166,Z6780,Z2166,Z2166⟩,⟨(R u57 Z2928 57),Z7445,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4134,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1436,Z5378,Z1436,Z1436⟩,⟨Z2258,Z6952,Z2258,Z2258⟩,⟨(R u128 Z3097 128),Z7662,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z864,(R Z4770 u78 78),Z864,Z864⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5834,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2461,Z7109,Z2461,Z2461⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1116,Z1116⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6676 u46 46),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2732 53),Z7327,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z384,(R Z4036 u78 78),Z384,Z384⟩,⟨Z1300,Z5158,Z1300,Z1300⟩,⟨Z2186,Z6818,Z2186,Z2186⟩,⟨(R u57 Z2950 57),(R Z7479 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4310,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R Z5430 u91 91),Z1485,Z1485⟩,⟨Z2284,(R Z7005 u46 46),Z2284,Z2284⟩,⟨(R Z3237 u61 61),(R Z7723 u46 46),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z926,(R (R Z4803 u78 78) u91 91),Z926,Z926⟩,⟨(R u102 Z1743 102),(R Z6153 u46 46),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u128 Z2492 128),(R Z7159 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z4882 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z6324,Z1818,Z1818⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7221,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3800,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1166,(R (R Z5021 u15 15) u79 79),Z1166,Z1166⟩,⟨(R u57 Z2089 57),Z6737,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),(R Z7379 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z461,(R (R Z4084 u15 15) u79 79),Z461,Z461⟩,⟨Z1338,(R Z5214 u91 91),Z1338,Z1338⟩,⟨Z2219,(R Z6878 u46 46),Z2219,Z2219⟩,⟨(R u57 Z3015 57),(R Z7584 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z658,Z4647,Z658,Z658⟩,⟨(R u96 Z1527 96),Z5556,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2334,Z7059,Z2334,Z2334⟩,⟨Z3337,(R Z7787 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4917 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z6493,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2662 u113 113),Z7254,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R Z275 u78 78),Z3859,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5048 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2136,Z6764,Z2136,Z2136⟩,⟨Z2904,Z7423,Z2904,Z2904⟩⟩,⟨⟨Z517,(R (R Z4108 u15 15) u79 79),Z517,Z517⟩,⟨Z1398,Z5293,Z1398,Z1398⟩,⟨Z2238,Z6919,Z2238,Z2238⟩,⟨(R u128 Z3085 128),Z7633,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1594,Z5791,Z1594,Z1594⟩,⟨(R (R Z2426 u15 15) u39 39),Z7077,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z4942 u15 15) u79 79),Z1088,Z1088⟩,⟨(R (R u102 Z1976 102) u118 118),Z6560,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u114 Z2705 114),Z7297,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3884,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5079,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2174,Z6784,Z2174,Z2174⟩,⟨(R u121 Z2933 121),(R Z7449 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4190,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z5386,Z1447,Z1447⟩,⟨Z2267,Z6975,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7679,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z887 u50 50),(R Z4779 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5851,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7118,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1126 u118 118),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z6704,Z2030,Z2030⟩,⟨(R u117 Z2745 117),Z7334,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4050 u15 15) u79 79),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1310,Z5165,Z1310,Z1310⟩,⟨Z2190,Z6824,Z2190,Z2190⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7491,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z609,(R Z4350 u91 91),Z609,Z609⟩,⟨Z1496,(R Z5476 u91 91),Z1496,Z1496⟩,⟨Z2290,Z7028,Z2290,Z2290⟩,⟨(R u128 Z3245 128),Z7735,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z940,(R Z4817 u78 78),Z940,Z940⟩,⟨(R u114 (R u102 Z1750 102) 114),Z6184,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨(R u128 Z2496 128),Z7173,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z966,(R Z4860 u78 78),Z966,Z966⟩,⟨(R Z1788 u39 39),(R Z6220 u46 46),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2502,(R Z7184 u46 46),Z2502,Z2502⟩⟩,⟨⟨(R u68 Z174 68),Z3760,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R (R Z4974 u15 15) u79 79),Z1135,Z1135⟩,⟨(R Z2056 u38 38),Z6719,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7349 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4056 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1319,(R Z5193 u91 91),Z1319,Z1319⟩,⟨Z2196,Z6839,Z2196,Z2196⟩,⟨(R u121 Z2982 121),(R Z7518 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z645,Z4395,Z645,Z645⟩,⟨Z1505,(R Z5490 u91 91),Z1505,Z1505⟩,⟨Z2295,Z7041,Z2295,Z2295⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7750 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z4897 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z6340,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z7233,Z2635,Z2635⟩⟩,⟨⟨Z228,Z3826,Z228,Z228⟩,⟨Z1177,(R (R Z5028 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u57 Z2102 57),Z6743,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7398,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z476,(R (R Z4090 u15 15) u79 79),Z476,Z476⟩,⟨Z1344,Z5228,Z1344,Z1344⟩,⟨Z2224,Z6891,Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z7594,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z669,(R (R (R Z4733 u15 15) u78 78) u79 79),Z669,Z669⟩,⟨Z1553,Z5583,Z1553,Z1553⟩,⟨(R Z2347 u101 101),(R Z7064 u46 46),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3355,(R Z7823 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4923 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),Z6533,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2683,(R Z7274 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u103 Z323 103),Z3873,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1217 96),Z5057,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2158 u46 46),Z6770,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),Z7431,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4118 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1418,(R Z5313 u91 91),Z1418,Z1418⟩,⟨Z2243,Z6934,Z2243,Z2243⟩,⟨(R u128 Z3090 128),Z7646,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4758 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1638 96),Z5801,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2438 103),Z7087,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1103,(R (R Z4948 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u103 Z2012 103),Z6592,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2722 53),(R Z7303 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3978 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z5101 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2179,Z6790,Z2179,Z2179⟩,⟨(R u121 Z2940 121),Z7458,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4238,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u61 61),Z5398,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2272,Z6985,Z2272,Z2272⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7692,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u114 Z899 114),(R Z4789 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u65 Z1694 65),Z6020,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z7131,Z2485,Z2485⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z4867 u78 78),Z970,Z970⟩,⟨(R u103 Z1796 103),Z6272,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u114 Z2600 114),Z7193,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u1 Z181 1),Z3786,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1152,(R (R Z5012 u15 15) u79 79),Z1152,Z1152⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6725,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u53 Z2810 53),Z7357,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5201,Z1328,Z1328⟩,⟨Z2207,Z6845,Z2207,Z2207⟩,⟨(R u57 Z3002 57),(R Z7535 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4574,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u62 Z1509 62),Z5542,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7048,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7756,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z6409,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2646,Z7242,Z2646,Z2646⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨Z1181,(R (R Z5033 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u121 Z2119 121),Z6748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2881 u64 64),(R Z7407 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z490,(R (R Z4096 u15 15) u79 79),Z490,Z490⟩,⟨Z1351,Z5278,Z1351,Z1351⟩,⟨Z2230,Z6902,Z2230,Z2230⟩,⟨Z3072,Z7602,Z3072,Z3072⟩⟩,⟨⟨Z771,(R (R (R Z4737 u15 15) u78 78) u79 79),Z771,Z771⟩,⟨Z1571,Z5765,Z1571,Z1571⟩,⟨(R u102 Z2385 102),Z7069,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3373,(R Z7838 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3649,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4930 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1963 102),Z6545,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2692 u50 50),(R Z7283 u46 46),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1223 96),Z5064,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2162 u46 46),(R Z6775 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),(R Z7440 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4126,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1432 96),Z5336,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2250,(R Z6942 u46 46),Z2250,Z2250⟩,⟨Z3094,Z7650,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z851 65),(R Z4764 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1644 96),Z5819,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2450 u79 79),Z7098,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1110,(R (R (R Z4956 u15 15) u79 79) u91 91),Z1110,Z1110⟩,⟨(R u103 Z2022 103),(R Z6660 u46 46),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2728 53),(R Z7316 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3990 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),Z5150,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2183,Z6809,Z2183,Z2183⟩,⟨Z2946,(R Z7470 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),Z4258,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,Z5416,Z1478,Z1478⟩,⟨Z2276,Z6996,Z2276,Z2276⟩,⟨(R (R Z3233 u61 61) u64 64),Z7702,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z911,(R Z4794 u78 78),Z911,Z911⟩,⟨(R (R Z1735 u38 38) u50 50),Z6129,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2489,Z7135,Z2489,Z2489⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z4872 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z6309,Z1805,Z1805⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u118 118),Z7206,(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩⟩,⟨⟨(R u1 Z193 1),Z3794,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1161,(R (R Z5017 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u102 Z2072 102),Z6734,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2833 117),Z7365,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,(R (R Z4066 u15 15) u79 79),Z440,Z440⟩,⟨Z1335,Z5207,Z1335,Z1335⟩,⟨Z2213,(R Z6865 u46 46),Z2213,Z2213⟩,⟨(R u57 Z3012 57),(R Z7574 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z654,Z4593,Z654,Z654⟩,⟨(R u62 Z1519 62),Z5551,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2322,Z7056,Z2322,Z2322⟩,⟨Z3319,(R Z7764 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R (R Z4913 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z6473,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z7251,Z2659,Z2659⟩⟩,⟨⟨(R u102 Z258 102),Z3840,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1198,(R (R Z5039 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2894 128),Z7418,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z509,(R (R Z4105 u15 15) u79 79),Z509,Z509⟩,⟨Z1365,Z5287,Z1365,Z1365⟩,⟨Z2235,Z6910,Z2235,Z2235⟩,⟨(R Z3078 u64 64),(R Z7623 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4744 u15 15) u78 78) u79 79),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),Z5785,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2404,Z7073,Z2404,Z2404⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4936 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u118 118),(R Z6553 u46 46),(R (R u102 (R Z1973 u101 101) 102) u118 118),(R (R u102 (R Z1973 u101 101) 102) u118 118)⟩,⟨Z2697,Z7294,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z346 4),Z3881,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,Z5070,Z1231,Z1231⟩,⟨Z2169,Z6781,Z2169,Z2169⟩,⟨(R (R u57 Z2929 57) u61 61),Z7446,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z557 4),Z4150,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1438 96),Z5379,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2259,Z6961,Z2259,Z2259⟩,⟨Z3098,(R Z7674 u46 46),Z3098,Z3098⟩⟩,⟨⟨Z869,(R Z4774 u78 78),Z869,Z869⟩,⟨(R u96 Z1649 96),Z5836,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2463,Z7113,Z2463,Z2463⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1119,Z1119⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6680,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2735 53),(R Z7328 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,(R Z4045 u78 78),Z387,Z387⟩,⟨Z1302,Z5160,Z1302,Z1302⟩,⟨Z2187,Z6819,Z2187,Z2187⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7483 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z595,(R Z4314 u91 91),Z595,Z595⟩,⟨Z1487,(R Z5466 u91 91),Z1487,Z1487⟩,⟨Z2285,(R Z7023 u46 46),Z2285,Z2285⟩,⟨(R u128 Z3242 128),Z7724,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z932,(R (R Z4806 u78 78) u91 91),Z932,Z932⟩,⟨(R u114 (R u102 Z1744 102) 114),(R Z6156 u46 46),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨Z2493,(R Z7163 u46 46),Z2493,Z2493⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z4884 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z6328,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u118 118),Z7222,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩⟩,⟨⟨(R u65 Z212 65),Z3801,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,(R (R Z5022 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u57 Z2091 57),Z6738,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7384 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z462,(R (R Z4085 u15 15) u79 79),Z462,Z462⟩,⟨Z1339,(R Z5215 u91 91),Z1339,Z1339⟩,⟨Z2220,(R Z6879 u46 46),Z2220,Z2220⟩,⟨(R u121 Z3026 121),Z7588,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z660,Z4669,Z660,Z660⟩,⟨(R u96 Z1528 96),Z5559,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2342 u101 101),Z7060,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3341,(R Z7791 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4918 u15 15) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),Z6496,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2663 u113 113),Z7259,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3860,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1210 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2140,Z6766,Z2140,Z2140⟩,⟨(R u128 Z2905 128),Z7424,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4109 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1403,Z5294,Z1403,Z1403⟩,⟨Z2239,Z6922,Z2239,Z2239⟩,⟨Z3086,Z7640,Z3086,Z3086⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4750 u15 15) u78 78) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5792,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2428,(R Z7078 u46 46),Z2428,Z2428⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z4943 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u103 Z2008 103),Z6561,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u114 Z2706 114),Z7298,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),Z5081,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2175,Z6786,Z2175,Z2175⟩,⟨(R u121 Z2934 121),Z7450,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4192,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,Z5387,Z1450,Z1450⟩,⟨Z2268,Z6976,Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7682 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4780 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1653 96),Z5914,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7122,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3752,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1127 u118 118),(R (R Z4969 u15 15) u79 79),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2050,Z6714,Z2050,Z2050⟩,⟨(R u117 Z2750 117),Z7338,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4052 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,Z5173,Z1311,Z1311⟩,⟨Z2191,(R Z6825 u46 46),Z2191,Z2191⟩,⟨(R u121 Z2975 121),Z7492,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,(R Z4354 u91 91),Z618,Z618⟩,⟨Z1497,(R Z5477 u91 91),Z1497,Z1497⟩,⟨Z2291,(R Z7031 u46 46),Z2291,Z2291⟩,⟨(R u128 Z3247 128),Z7736,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z941,(R Z4819 u78 78),Z941,Z941⟩,⟨(R u114 Z1752 114),Z6193,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u128 Z2497 128),Z7175,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R Z4863 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,Z6253,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7189,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z1137,(R (R Z4975 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6721,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2806,Z7353,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4058 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1320,Z5194,Z1320,Z1320⟩,⟨Z2198,Z6842,Z2198,Z2198⟩,⟨Z2999,Z7525,Z2999,Z2999⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4406,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1506,(R Z5493 u91 91),Z1506,Z1506⟩,⟨Z2306,Z7042,Z2306,Z2306⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7751,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z4900 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z6361,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,(R Z7234 u46 46),Z2639,Z2639⟩⟩,⟨⟨Z230,Z3827,Z230,Z230⟩,⟨Z1178,(R (R Z5029 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u121 Z2112 121),(R Z6744 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2859,Z7399,Z2859,Z2859⟩⟩,⟨⟨Z482,(R (R Z4092 u15 15) u79 79),Z482,Z482⟩,⟨Z1346,Z5232,Z1346,Z1346⟩,⟨Z2225,Z6892,Z2225,Z2225⟩,⟨(R u121 Z3039 121),Z7595,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4734 u15 15) u78 78) u79 79),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1564,Z5585,Z1564,Z1564⟩,⟨Z2375,Z7065,Z2375,Z2375⟩,⟨Z3357,(R Z7827 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4927 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),Z6537,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2684,Z7278,Z2684,Z2684⟩⟩,⟨⟨(R Z328 u79 79),Z3874,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),(R Z5058 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2159 u46 46),Z6772,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2918 57),Z7432,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4119 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),(R Z5322 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2245,Z6936,Z2245,Z2245⟩,⟨(R u128 Z3091 128),Z7647,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4759 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5810,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2439,Z7089,Z2439,Z2439⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z4949 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u103 Z2013 103),Z6608,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2724 53),Z7304,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3982 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z5108,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z6791,Z2180,Z2180⟩,⟨(R u121 Z2941 121),Z7462,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4240,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u61 61),Z5399,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2273,(R Z6988 u46 46),Z2273,Z2273⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7693 u46 46),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u114 Z903 114),(R Z4790 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1700 65),Z6061,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2486 128),Z7132,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z4868 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z6280 u46 46),Z1799,Z1799⟩,⟨(R u114 Z2601 114),Z7197,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3787,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1156,(R (R Z5013 u15 15) u79 79),Z1156,Z1156⟩,⟨(R u103 Z2065 103),(R Z6727 u46 46),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2817 53),(R Z7358 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,Z5203,Z1329,Z1329⟩,⟨Z2209,Z6846,Z2209,Z2209⟩,⟨(R u57 Z3003 57),(R Z7561 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4586,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u62 Z1510 62),Z5544,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7049 u46 46),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7759 u46 46),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3603,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z4907 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z6412,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,(R Z7244 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R Z250 u38 38),Z3833,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1182,(R (R Z5035 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6749,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2883 u64 64),Z7411,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4101 u15 15) u79 79),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1352,Z5281,Z1352,Z1352⟩,⟨Z2232,Z6903,Z2232,Z2232⟩,⟨(R Z3073 u64 64),Z7618,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z773,(R (R (R Z4741 u15 15) u78 78) u79 79),Z773,Z773⟩,⟨(R (R Z1576 u15 15) u32 32),Z5767,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2397 u78 78) u126 126),Z7070,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3375,(R Z7843 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4932 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1965 102),Z6548,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u114 Z2693 114),Z7284,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1224,Z5065,Z1224,Z1224⟩,⟨Z2163,Z6776,Z2163,Z2163⟩,⟨(R u57 Z2926 57),Z7441,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4129 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1433 96),Z5339,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2254,Z6943,Z2254,Z2254⟩,⟨(R u128 Z3095 128),(R Z7656 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4767 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5822,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2454,(R Z7103 u46 46),Z2454,Z2454⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1113,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1113,Z1113⟩,⟨(R u103 Z2023 103),Z6664,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2729 53),Z7322,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4010 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,Z5153,Z1288,Z1288⟩,⟨Z2184,Z6813,Z2184,Z2184⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7474,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z589 68),Z4274,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R Z5424 u91 91),Z1479,Z1479⟩,⟨Z2278,(R Z6997 u46 46),Z2278,Z2278⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7719 u46 46),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z917,(R Z4795 u78 78),Z917,Z917⟩,⟨(R Z1736 u50 50),Z6140,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u128 Z2490 128),(R Z7141 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R Z4875 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1808 103),Z6312,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u118 118),Z7217,(R (R u114 (R Z2608 u113 113) 114) u118 118),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩⟩,⟨⟨(R u65 Z202 65),Z3797,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R (R Z5018 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7366 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z453,(R (R Z4068 u15 15) u79 79),Z453,Z453⟩,⟨Z1336,(R Z5208 u91 91),Z1336,Z1336⟩,⟨Z2216,(R Z6870 u46 46),Z2216,Z2216⟩,⟨(R u57 Z3013 57),Z7578,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z655,Z4595,Z655,Z655⟩,⟨(R u62 Z1520 62),Z5552,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2325,Z7057,Z2325,Z2325⟩,⟨Z3323,Z7782,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z4914 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u68 Z1854 68),(R Z6480 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2660 u113 113),Z7252,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u102 Z264 102),Z3854,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R Z1203 u32 32),(R (R Z5041 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),Z6759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2902 128),(R Z7419 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4106 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1394,Z5288,Z1394,Z1394⟩,⟨Z2236,Z6912,Z2236,Z2236⟩,⟨(R u128 Z3083 128),Z7624,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4746 u15 15) u78 78) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1583 96),Z5787,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2407,Z7075,Z2407,Z2407⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1070,Z1070⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u118 118),(R Z6556 u46 46),(R (R u102 (R Z1974 u101 101) 102) u118 118),(R (R u102 (R Z1974 u101 101) 102) u118 118)⟩,⟨(R u114 Z2703 114),Z7295,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z5072,Z1235,Z1235⟩,⟨Z2171,Z6782,Z2171,Z2171⟩,⟨(R u121 Z2930 121),Z7447,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4164,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1439 96),Z5381,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2264,(R Z6967 u46 46),Z2264,Z2264⟩,⟨Z3102,Z7675,Z3102,Z3102⟩⟩,⟨⟨Z875,(R Z4776 u78 78),Z875,Z875⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5843,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2472,(R Z7114 u46 46),Z2472,Z2472⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3737,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1124 u118 118),(R (R (R Z4962 u15 15) u79 79) u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z6692 u46 46),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7332,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4046 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1304,Z5161,Z1304,Z1304⟩,⟨Z2188,Z6820,Z2188,Z2188⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7484 u46 46),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z599,(R Z4330 u91 91),Z599,Z599⟩,⟨Z1490,(R Z5469 u91 91),Z1490,Z1490⟩,⟨Z2287,Z7024,Z2287,Z2287⟩,⟨(R u128 Z3243 128),(R Z7727 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z935,(R (R Z4808 u78 78) u91 91),Z935,Z935⟩,⟨(R u114 Z1746 114),Z6160,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u128 Z2494 128),(R Z7167 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4885 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z6329,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,(R Z7223 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R (R Z5024 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u57 Z2093 57),Z6739,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2845 117),(R Z7388 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,(R (R Z4086 u15 15) u79 79),Z464,Z464⟩,⟨Z1340,(R Z5219 u91 91),Z1340,Z1340⟩,⟨Z2221,Z6886,Z2221,Z2221⟩,⟨(R u121 Z3027 121),Z7591,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z663,Z4671,Z663,Z663⟩,⟨Z1531,Z5567,Z1531,Z1531⟩,⟨Z2344,Z7061,Z2344,Z2344⟩,⟨Z3351,(R Z7792 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4920 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z6517 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2665 u113 113),Z7260,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z304 u39 39),Z3861,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1212,(R (R Z5051 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2151,Z6767,Z2151,Z2151⟩,⟨(R Z2908 u118 118),Z7428,(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4110 u15 15) u79 79),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1404,Z5297,Z1404,Z1404⟩,⟨Z2240,Z6923,Z2240,Z2240⟩,⟨Z3087,Z7643,Z3087,Z3087⟩⟩,⟨⟨Z811,(R Z4751 u78 78),Z811,Z811⟩,⟨(R u96 Z1633 96),Z5795,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u103 Z2429 103),Z7079,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R (R Z4944 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u103 Z2009 103),Z6581,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u114 Z2707 114),Z7300,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),Z5084,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2176,Z6787,Z2176,Z2176⟩,⟨(R u121 Z2935 121),Z7451,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4194 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1453,Z5389,Z1453,Z1453⟩,⟨Z2269,Z6977,Z2269,Z2269⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7685,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z890 u50 50),(R Z4781 u78 78),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u1 Z1663 1),Z5989,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z7123,Z2481,Z2481⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1128 u118 118),(R (R Z4970 u15 15) u79 79),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2052 u38 38) u39 39),Z6716,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u118 118),(R Z7339 u46 46),(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u118 118),(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u118 118)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4053 u15 15) u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1313,Z5174,Z1313,Z1313⟩,⟨Z2193,Z6829,Z2193,Z2193⟩,⟨(R u121 Z2976 121),Z7502,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z619,(R Z4366 u91 91),Z619,Z619⟩,⟨Z1498,(R Z5478 u91 91),Z1498,Z1498⟩,⟨Z2292,(R Z7032 u46 46),Z2292,Z2292⟩,⟨Z3255,(R Z7737 u46 46),Z3255,Z3255⟩⟩,⟨⟨Z942,(R Z4822 u78 78),Z942,Z942⟩,⟨(R u114 (R u102 Z1755 102) 114),Z6196,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨Z2498,Z7178,Z2498,Z2498⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36128 ok36128)

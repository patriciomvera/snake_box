import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s20029 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9150548926545760272430) (lf 155659) (lf 155659)) (node (lf 434227) (lf 8560117990604973473806) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 8560136028093227171896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2089087)) (node (node (lf 3288473615) (lf 1022420478901846028) (lf 3288473615) (lf 3288473615)) (node (lf 8389107771) (lf 936830092259754004) (lf 8389107771) (lf 8389107771)) (lf 66528037642343) (lf 3277089)) (node (node (lf 10268893333) (lf 1130517868027969592) (lf 10268893333) (lf 10268893333)) (node (lf 1035941177416278210) (lf 792718202718519322) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 8523735143) (lf 3375473)) (node (node (lf 126455112851618) (lf 8560027917512914272268) (lf 126455112851618) (lf 126455112851618)) (node (lf 122609439662223) (lf 1153049058693939232) (lf 122609439662223) (lf 122609439662223)) (lf 8389566517) (lf 119861129461846))) (node (node (node (lf 598041) (lf 8855473082258443518004) (lf 598041) (lf 598041)) (node (lf 103916265447589) (lf 8559964871516177481748) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418639) (lf 1153035866164822072) (lf 69825364418639) (lf 69825364418639)) (lf 9408965512754617893054)) (node (node (lf 14027071633) (lf 1044959918052671508) (lf 14027071633) (lf 14027071633)) (node (lf 8523341871) (lf 6493974572352735019030) (lf 8523341871) (lf 8523341871)) (lf 136905372803241) (lf 3408183)) (node (node (lf 120409073868947) (lf 140754334236734) (lf 120409073868947) (lf 120409073868947)) (node (lf 15638012103) (lf 140747823841306) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992464) (lf 3391869)) (node (node (lf 12416524455) (lf 1153024868095590412) (lf 12416524455) (lf 12416524455)) (node (lf 14027432137) (lf 1153018272770555942) (lf 14027432137) (lf 14027432137)) (lf 8523800663) (lf 139649654702126))) (node (node (node (lf 11476770955) (lf 9372026966613175435342) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 1153009475469443092) (lf 1515577) (lf 1515577)) (node (lf 17181687968) (lf 8560226102284798001212) (lf 17181687968) (lf 17181687968)) (lf 3227913)) (node (node (lf 14161240211) (lf 1044959918455324698) (lf 14161240211) (lf 14161240211)) (node (lf 1441185969646010416) (lf 7674674279463350894614) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 109412288176133264657432618) (lf 3342661)) (node (node (lf 103364428988556) (lf 127558583386204) (lf 103364428988556) (lf 103364428988556)) (node (lf 1679437) (lf 792721501521838112) (lf 1679437) (lf 1679437)) (lf 9445818464107209818288) (lf 1671244)) (node (node (lf 1433647) (lf 8191020979543525720078) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 828759094365454384) (lf 14698569875) (lf 14698569875)) (lf 141303956299961) (lf 113263388508236))) (node (node (node (lf 1171471) (lf 9372026978707803340900) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665770) (lf 8560081965106489327636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003074085041039229124) (lf 8560226107782356140102) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195157)) (node (node (lf 10201784466) (lf 1022418281489170468) (lf 10201784466) (lf 10201784466)) (node (lf 13490495683) (lf 1044917583902081046) (lf 13490495683) (lf 13490495683)) (lf 7584194661) (lf 3342681)) (node (node (lf 10773348927599102173218) (lf 1153002877862707212) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1062963875027697804) (lf 1153024869437767712) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007251) (lf 138550143057966)) (node (node (lf 8781505959783715651750) (lf 8560009904213916385294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631447) (lf 8560181059691454447664) (lf 122609976631447) (lf 122609976631447)) (lf 2089211) (lf 131956025983066)))) (node (node (node (node (lf 548883) (lf 8855364995867386429492) (lf 548883) (lf 548883)) (node (lf 12148170915) (lf 1153025967741452302) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 855785090444673080) (lf 122610245001371) (lf 122610245001371)) (lf 14093884496544365527102)) (node (node (lf 5435957261) (lf 140752723214348) (lf 5435957261) (lf 5435957261)) (node (lf 16980091061) (lf 1044916484390453268) (lf 16980091061) (lf 16980091061)) (lf 66527500738601) (lf 3260709)) (node (node (lf 12416393365) (lf 1130531062167699512) (lf 12416393365) (lf 12416393365)) (node (lf 1646665) (lf 7010591495007622332442) (lf 1646665) (lf 1646665)) (lf 16175194343) (lf 3482023)) (node (node (lf 2751782949) (lf 7305703363693911605260) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092016033906830) (lf 792723700545093668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2040053) (lf 131956025983066))) (node (node (node (lf 1384593) (lf 9372026952319524274228) (lf 1384593) (lf 1384593)) (node (lf 6936804533563976614036) (lf 7674539170375017906196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114587355) (lf 8560289150480558047288) (lf 17114587355) (lf 17114587355)) (lf 17249067249)) (node (node (lf 1543675923) (lf 1022408384944848918) (lf 1543675923) (lf 1543675923)) (node (lf 17047216314) (lf 7674566193072293806102) (lf 17047216314) (lf 17047216314)) (lf 9150634525732254580904) (lf 3440955)) (node (node (lf 12684894363) (lf 1022439174492110918) (lf 12684894363) (lf 12684894363)) (node (lf 6107537483) (lf 7305649331493499338784) (lf 6107537483) (lf 6107537483)) (lf 141303419363537) (lf 3506557)) (node (node (lf 15637749925) (lf 936825694213242892) (lf 15637749925) (lf 15637749925)) (node (lf 132505178579089) (lf 8560136018197622521894) (lf 132505178579089) (lf 132505178579089)) (lf 974935) (lf 117659824472116))) (node (node (node (lf 13624270987) (lf 9371972927815693402198) (lf 13624270987) (lf 13624270987)) (node (lf 991289) (lf 8560027921910960783380) (lf 991289) (lf 991289)) (node (lf 843875) (lf 1153043563014766652) (lf 843875) (lf 843875)) (lf 3178765)) (node (node (lf 1243022086067363858) (lf 1022418281220735008) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 4765294659) (lf 8560117995003019984918) (lf 4765294659) (lf 4765294659)) (lf 1941707) (lf 3391821)) (node (node (lf 1319065) (lf 5903597691702104670220) (lf 1319065) (lf 1319065)) (node (lf 51132458639373) (lf 6936804522011184791584) (lf 51132458639373) (lf 51132458639373)) (lf 958547) (lf 1867876)) (node (node (lf 34637770711055) (lf 6493929531958414721038) (lf 34637770711055) (lf 34637770711055)) (node (lf 14094467220) (lf 1153022671488221232) (lf 14094467220) (lf 14094467220)) (lf 1153058410315284712) (lf 131955086458956))) (node (node (node (lf 1216014783430656015) (lf 9372026979807314968678) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 105016045559963) (lf 828743701202665492) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 8560289158177139441734) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326229)) (node (node (lf 14362534034) (lf 1044959919126413348) (lf 14362534034) (lf 14362534034)) (node (lf 15369543875) (lf 1153049058022850582) (lf 15369543875) (lf 15369543875)) (lf 16175177957) (lf 3490139)) (node (node (lf 125906229469349) (lf 7305586270103599759372) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523106831) (lf 8191210140623480274976) (lf 44535523106831) (lf 44535523106831)) (lf 2023635) (lf 138550545711156)) (node (node (lf 8781505959233624260750) (lf 7010555459613533536270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 8191291214212866113584) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 68726792364093) (lf 138553766936676)))) (node (node (node (node (lf 1335443) (lf 9298122882434240004148) (lf 1335443) (lf 1335443)) (node (lf 837768498751226002) (lf 5682272796012252938260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1126021967331803290) (lf 8560172056890246201400) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304358887615)) (node (node (lf 9731956877) (lf 1022418280012775438) (lf 9731956877) (lf 9731956877)) (node (lf 4228341807) (lf 1153049057888632852) (lf 4228341807) (lf 4228341807)) (lf 132506789404901) (lf 3309863)) (node (node (lf 50031738707987) (lf 1022425979681292348) (lf 50031738707987) (lf 50031738707987)) (node (lf 7047028807) (lf 8560117997202043240474) (lf 7047028807) (lf 7047028807)) (lf 17114718439) (lf 3539315)) (node (node (lf 3288670245) (lf 8560081960708442816524) (lf 3288670245) (lf 3288670245)) (node (lf 12396576851988690042896) (lf 1153024869706203172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007269) (lf 131956831289446))) (node (node (node (lf 1646761) (lf 9372080998813587701818) (lf 1646761) (lf 1646761)) (node (lf 9002857884217955877012) (lf 6493974571253223391252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245099727) (lf 855787289199493180) (lf 122610245099727) (lf 122610245099727)) (lf 17249018097)) (node (node (lf 10134659219) (lf 124804636803094) (lf 10134659219) (lf 10134659219)) (node (lf 4228358177) (lf 1153009475603660822) (lf 4228358177) (lf 4228358177)) (lf 893027) (lf 3375425)) (node (node (lf 10805747853) (lf 124808529117264) (lf 10805747853) (lf 10805747853)) (node (lf 14698520779) (lf 747685504979615776) (lf 14698520779) (lf 14698520779)) (lf 132507057660081) (lf 3408255)) (node (node (lf 1400875) (lf 140746884317196) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8560226090190170095654) (lf 1728595) (lf 1728595)) (lf 17114783975) (lf 136351522422836))) (node (node (node (lf 1155085) (lf 9150666042126304673878) (lf 1155085) (lf 1155085)) (node (lf 136901614280873) (lf 1153012774004375572) (lf 136901614280873) (lf 136901614280873)) (node (lf 1859747) (lf 140750239760446) (lf 1859747) (lf 1859747)) (lf 3293453)) (node (node (lf 12147925139) (lf 1022431475360464928) (lf 12147925139) (lf 12147925139)) (node (lf 13624729795) (lf 1153024868766679062) (lf 13624729795) (lf 13624729795)) (lf 1958091) (lf 3211601)) (node (node (lf 11208532131) (lf 1152999579327774732) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 828750298272432160) (lf 112713566560397) (lf 112713566560397)) (lf 974899) (lf 2064508)) (node (node (lf 97318524510351) (lf 6493947546356924235790) (lf 97318524510351) (lf 97318524510351)) (node (lf 16376168596) (lf 855780692129726512) (lf 16376168596) (lf 16376168596)) (lf 1153058410315186360) (lf 131955220676686))) (node (node (node (lf 95667176464522) (lf 9372081028500401651824) (lf 95667176464522) (lf 95667176464522)) (node (lf 105015911211163) (lf 8560136008302017871892) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394310) (lf 1044949469739319376) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277079)) (node (node (lf 3825410071) (lf 1044959919260631078) (lf 3825410071) (lf 3825410071)) (node (lf 15369609413) (lf 8560009910810986151962) (lf 15369609413) (lf 15369609413)) (lf 15906676941) (lf 3375461)) (node (node (lf 125356406513826) (lf 6493947545257412608012) (lf 125356406513826) (lf 125356406513826)) (node (lf 100949364644899552838074382) (lf 891800693055733792) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1859795) (lf 139650460008506)) (node (node (lf 7583703057) (lf 8560081961807954444302) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568553853078) (lf 140749300236336) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852565098911132447113276) (lf 136355548954736)))) (node (node (node (node (lf 204817) (lf 8855464075059188760628) (lf 204817) (lf 204817)) (node (lf 31339638464533) (lf 6789077440436839301140) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 1153030368606601272) (lf 1826911) (lf 1826911)) (lf 9445881521099734106334)) (node (node (lf 10805715085) (lf 1044959917650018318) (lf 10805715085) (lf 10805715085)) (node (lf 8523341871) (lf 7674539171474529533974) (lf 8523341871) (lf 8523341871)) (lf 136905372803301) (lf 3260721)) (node (node (lf 14698111123) (lf 1044959920737026108) (lf 14698111123) (lf 14698111123)) (node (lf 7047094345) (lf 936833390794637338) (lf 7047094345) (lf 7047094345)) (lf 17114718383) (lf 3449251)) (node (node (lf 7046832169) (lf 8560117989505461846028) (lf 7046832169) (lf 7046832169)) (node (lf 132505178595533) (lf 6789194543922755797030) (lf 132505178595533) (lf 132505178595533)) (lf 8523817079) (lf 139654083887216))) (node (node (node (lf 1812045835) (lf 8486466157483194499150) (lf 1812045835) (lf 1812045835)) (node (lf 3825524759) (lf 720657310145576980) (lf 3825524759) (lf 3825524759)) (node (lf 17248805025) (lf 1153029269363392572) (lf 17248805025) (lf 17248805025)) (lf 3547567)) (node (node (lf 10403111059) (lf 140754333909014) (lf 10403111059) (lf 10403111059)) (node (lf 4094107697) (lf 792716003695263766) (lf 4094107697) (lf 4094107697)) (lf 909411) (lf 3547567)) (node (node (lf 846764701211852940) (lf 124809468690520) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13893197963) (lf 7010555469509138186272) (lf 13893197963) (lf 13893197963)) (lf 141303419117745) (lf 3539327)) (node (node (lf 12550791339) (lf 5903624714399380570126) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 7010591507102250238000) (lf 1728707) (lf 1728707)) (lf 66527500640313) (lf 125356808634426))) (node (node (node (lf 147339658526733) (lf 9371981937213971415130) (lf 147339658526733) (lf 147339658526733)) (node (lf 136351858458776) (lf 7674638249566820237332) (lf 136351858458776) (lf 136351858458776)) (node (lf 107598678076773038304280612) (lf 8560226106682844512324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244303)) (node (node (lf 12147957909) (lf 1044959918857977888) (lf 12147957909) (lf 12147957909)) (node (lf 1613893) (lf 8560181045397803286550) (lf 1613893) (lf 1613893)) (lf 2056363) (lf 3178841)) (node (node (lf 8338730055520019054755) (lf 6493920523659648335884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 1153022670414479392) (lf 130305886822541) (lf 130305886822541)) (lf 111830139851395718072385586) (lf 113261375242286)) (node (node (lf 131404458762415) (lf 6789122473134578204686) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775720983) (lf 1153025970023153712) (lf 52232775720983) (lf 52232775720983)) (lf 1040507) (lf 131955757547606))) (node (node (node (lf 113261375774858) (lf 1022405085738827788) (lf 113261375774858) (lf 113261375774858)) (node (lf 9224218816401005428890) (lf 891794095985967124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870067985174806694) (lf 140753058463832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244315)) (node (node (lf 5972893717) (lf 140754334122032) (lf 5972893717) (lf 5972893717)) (node (lf 12027664488512367419458) (lf 8560036932408750424090) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 7584211047) (lf 3457383)) (node (node (lf 10847144907794660253730) (lf 7305631306099873546252) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 114912858267791) (lf 1044923081460219936) (lf 114912858267791) (lf 114912858267791)) (lf 8389599349) (lf 119860592590926)) (node (node (lf 1080961229026295952) (lf 7305739393590442262542) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1549304248486395928) (lf 1153043562209460272) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1153060609606975724) (lf 139654889193596))))) (node (node (node (node (node (lf 286731) (lf 8412553066105004310580) (lf 286731) (lf 286731)) (node (lf 3959857203) (lf 1153022669206519822) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 1153024871048380472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14093884496544902529118)) (node (node (lf 5435957263) (lf 1022425976460066828) (lf 5435957263) (lf 5435957263)) (node (lf 8389107765) (lf 8191291198819703324692) (lf 8389107765) (lf 8389107765)) (lf 66528037642341) (lf 3326241)) (node (node (lf 10805780631) (lf 124806918504504) (lf 10805780631) (lf 10805780631)) (node (lf 1035945575462789314) (lf 792718202986954778) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449927759) (lf 3408241)) (node (node (lf 126455515512999) (lf 6789149493632830849036) (lf 126455515512999) (lf 126455515512999)) (node (lf 8781650092566125297862) (lf 8560036937906308562980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852564533) (lf 131955757547606))) (node (node (node (lf 598057) (lf 9150620987438333214772) (lf 598057) (lf 598057)) (node (lf 103916265447573) (lf 1153003977911222292) (lf 103916265447573) (lf 103916265447573)) (node (lf 1576329145188302926) (lf 999900278654959672) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 17249067261)) (node (node (lf 14027202705) (lf 1130531059751780372) (lf 14027202705) (lf 14027202705)) (node (lf 140200551866543) (lf 6789122477532624715798) (lf 140200551866543) (lf 140200551866543)) (lf 9150666052579048063176) (lf 3424567)) (node (node (lf 981886983751221386) (lf 140752723673156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027399365) (lf 1153049058291286042) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510992432) (lf 3416479)) (node (node (lf 15637749927) (lf 891789697939456012) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579145) (lf 7674674288259443916838) (lf 132505178579145) (lf 132505178579145)) (lf 1040503) (lf 102266661453876))) (node (node (node (lf 13624254603) (lf 8486529212276024311894) (lf 13624254603) (lf 13624254603)) (node (lf 466997) (lf 6493992585651732906004) (lf 466997) (lf 466997)) (node (lf 17181573280) (lf 1153035866433257532) (lf 17181573280) (lf 17181573280)) (lf 3260681)) (node (node (lf 1220629) (lf 1022407286104293408) (lf 1220629) (lf 1220629)) (node (lf 1441185969646010400) (lf 828744800714293270) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 1958125) (lf 3162439)) (node (node (lf 103364831641740) (lf 17181925468) (lf 103364831641740) (lf 103364831641740)) (node (lf 51132727140421) (lf 8191147090228696973344) (lf 51132727140421) (lf 51132727140421)) (lf 9445818464106941382832) (lf 1687630)) (node (node (lf 34637904994343) (lf 8559955861018387841038) (lf 34637904994343) (lf 34637904994343)) (node (lf 14161584277) (lf 828759094633889840) (lf 14161584277) (lf 14161584277)) (lf 136905775456441) (lf 117661435084876))) (node (node (node (lf 1215997189231337482) (lf 9298276031209849946212) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 94905178124558541550665754) (lf 1153018271562596372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003074085041039229092) (lf 1044943972181147718) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227925)) (node (node (lf 117657945956498) (lf 1022421580024102948) (lf 117657945956498) (lf 117657945956498)) (node (lf 125907571876035) (lf 140747555405846) (lf 125907571876035) (lf 125907571876035)) (lf 8389533805) (lf 3359067)) (node (node (lf 1315106070263537698) (lf 5903633720499123699724) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1062963875027648652) (lf 7674701306558673305632) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007219) (lf 117659824472116)) (node (node (lf 8781442908838841073806) (lf 8560027918612425900046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068487) (lf 1153030368069730352) (lf 135804653068487) (lf 135804653068487)) (lf 2056411) (lf 138553095848026)))) (node (node (node (node (lf 1204363) (lf 9371873829932193398836) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 8560181040999756775438) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 8191210153817619808312) (lf 120410684874907) (lf 120410684874907)) (lf 115457101795695841518534718)) (node (node (lf 3288604689) (lf 1022399588314824718) (lf 3288604689) (lf 3288604689)) (node (lf 138551150198964) (lf 140747421188116) (lf 138551150198964) (lf 138551150198964)) (lf 66528037642313) (lf 3309861)) (node (node (lf 12416458905) (lf 140752723574840) (lf 12416458905) (lf 12416458905)) (node (lf 4899528773) (lf 7305739400187512029210) (lf 4899528773) (lf 4899528773)) (lf 17114734831) (lf 3359091)) (node (node (lf 3288670247) (lf 7674638245168773726220) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 8560081973902582349860) (lf 1712209) (lf 1712209)) (lf 16980549861) (lf 138553095848026))) (node (node (node (lf 1646737) (lf 9372062981116543303732) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759972) (lf 8559982885914686996500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038159) (lf 1153043562746331192) (lf 14967038159) (lf 14967038159)) (lf 141304224751857)) (node (node (lf 1812111379) (lf 1022418280549646358) (lf 1812111379) (lf 1812111379)) (node (lf 17047216302) (lf 720658409657204758) (lf 17047216302) (lf 17047216302)) (lf 9150666052579047833768) (lf 3473723)) (node (node (lf 10403094669) (lf 1044959921408114758) (lf 10403094669) (lf 10403094669)) (node (lf 6107553867) (lf 738678305724858400) (lf 6107553867) (lf 6107553867)) (lf 132507191877809) (lf 3539325)) (node (node (lf 12416589993) (lf 8560226075896518934540) (lf 12416589993) (lf 12416589993)) (node (lf 16174948553) (lf 1153024869840420902) (lf 16174948553) (lf 16174948553)) (lf 17114800375) (lf 125356405981236))) (node (node (node (lf 11476885643) (lf 8855473100950141190230) (lf 11476885643) (lf 11476885643)) (node (lf 8120639529) (lf 1153011674492731412) (lf 8120639529) (lf 8120639529)) (node (lf 1876195) (lf 1153049060572987452) (lf 1876195) (lf 1876195)) (lf 3195149)) (node (node (lf 151736094466066) (lf 1022420480244023328) (lf 151736094466066) (lf 151736094466066)) (node (lf 13356277955) (lf 1153022669743390742) (lf 13356277955) (lf 13356277955)) (lf 1941675) (lf 3457357)) (node (node (lf 1319057) (lf 6493893502061884063756) (lf 1319057) (lf 1319057)) (node (lf 100344827939109294114947140) (lf 7010591498306157215776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958515) (lf 1884262)) (node (node (lf 91277957943850287122137102) (lf 6789077437138304417806) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16376283284) (lf 8191201142220318539824) (lf 16376283284) (lf 16376283284)) (lf 9445854497302812360888) (lf 136353133035596))) (node (node (node (lf 1216014783430647818) (lf 9298276032309361573990) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 103916399648923) (lf 8560117993903508357140) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563297027211302) (lf 1153049061244076102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162391)) (node (node (lf 1253401) (lf 1022418281623388198) (lf 1253401) (lf 1253401)) (node (lf 13758963909) (lf 6493974574551758274586) (lf 13758963909) (lf 13758963909)) (lf 16980517101) (lf 3342685)) (node (node (lf 98967322140834) (lf 7674521151578461880332) (lf 98967322140834) (lf 98967322140834)) (node (lf 52232238784527) (lf 8560145022098342395936) (lf 52232238784527) (lf 52232238784527)) (lf 2023603) (lf 119859250413626)) (node (node (lf 1450033) (lf 7674638246268285353998) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 8560226095687728234544) (lf 999917328870719638) (lf 999917328870719638)) (lf 14020088513050675347548) (lf 139653278580836)))) (node (node (node (node (lf 1597587) (lf 9371909858729212428340) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 5903633724897170210836) (lf 1482805) (lf 1482805)) (node (lf 1126020317460381850) (lf 7674737348549831868472) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304358756543)) (node (node (lf 10805715087) (lf 1022425976594284558) (lf 10805715087) (lf 10805715087)) (node (lf 8523341883) (lf 6493947550754970746902) (lf 8523341883) (lf 8523341883)) (lf 136904835916005) (lf 3326247)) (node (node (lf 1270046982567772170) (lf 1022431477239513148) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5436416069) (lf 1153022670011826202) (lf 5436416069) (lf 5436416069)) (lf 16040911055) (lf 3252619)) (node (node (lf 3825541157) (lf 1153018271025725452) (lf 3825541157) (lf 3825541157)) (node (lf 12396716465226540187664) (lf 1153025969217847332) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16443547829) (lf 136354877866086))) (node (node (node (lf 109962438312080) (lf 8486484170782192386124) (lf 109962438312080) (lf 109962438312080)) (node (lf 9002857885867424645268) (lf 6789122476433113088020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1144036915530088654) (lf 8191210156016643063868) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 1157564759124410608)) (node (node (lf 10403094675) (lf 1022439171270885398) (lf 10403094675) (lf 10403094675)) (node (lf 4228325425) (lf 1153012774138593302) (lf 4228325425) (lf 4228325425)) (lf 1007725) (lf 3408193)) (node (node (lf 12684894357) (lf 1044959922079203408) (lf 12684894357) (lf 12684894357)) (node (lf 13758980235) (lf 8560036935707285307424) (lf 13758980235) (lf 13758980235)) (lf 141303419314385) (lf 3441023)) (node (node (lf 3959808043) (lf 140746884349964) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 1044926379995103270) (lf 6107619411) (lf 6107619411)) (lf 17114783959) (lf 139650057355316))) (node (node (node (lf 147335631970314) (lf 9372026971011221946454) (lf 147335631970314) (lf 147335631970314)) (node (lf 136901614280857) (lf 6789194534027151147028) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 140750239793214) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 1220755) (lf 124805307891744) (lf 1220755) (lf 1220755)) (node (lf 14161600707) (lf 8560145016600784257046) (lf 14161600707) (lf 14161600707)) (lf 1958059) (lf 3244369)) (node (node (lf 11476967587) (lf 5534689831825006821388) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 828750298540867616) (lf 130306155323589) (lf 130306155323589)) (lf 811091) (lf 2080894)) (node (node (lf 105015240155303) (lf 6789095451536813932558) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 855780692398161968) (lf 1761367) (lf 1761367)) (lf 1153058410180968632) (lf 136353267253326))) (node (node (node (lf 113259362508938) (lf 1022395190134030348) (lf 113259362508938) (lf 113259362508938)) (node (lf 9224227824150620029098) (lf 1153024868632461332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394278) (lf 140751447752784) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326231)) (node (node (lf 5972893719) (lf 140752723427366) (lf 5972893719) (lf 5972893719)) (node (lf 1026932878649893058) (lf 6493992588950267789338) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16980484301) (lf 3424613)) (node (node (lf 125356406538405) (lf 6789095450437302304780) (lf 125356406538405) (lf 125356406538405)) (node (lf 122609573945547) (lf 8560181050895361425440) (lf 122609573945547) (lf 122609573945547)) (lf 1859763) (lf 126457528238156)) (node (node (lf 11216124826914795094032) (lf 1153018271159943182) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549287205854838808) (lf 999895880608481328) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 141304224719037) (lf 138554572243056)))) (node (node (node (node (lf 335889) (lf 9150611980239078457396) (lf 335889) (lf 335889)) (node (lf 93091568025198314593337380) (lf 7305586274501646270484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232909938767) (lf 936849883469054008) (lf 52232909938767) (lf 52232909938767)) (lf 9445881521099734106302)) (node (node (lf 11879456909) (lf 140752723230734) (lf 11879456909) (lf 11879456909)) (node (lf 4228341807) (lf 8559982887014198624278) (lf 4228341807) (lf 4228341807)) (lf 132506789388489) (lf 3375413)) (node (node (lf 12550627467) (lf 140754334220348) (lf 12550627467) (lf 12550627467)) (node (lf 7047159881) (lf 8560226083593100328986) (lf 7047159881) (lf 7047159881)) (lf 16040714415) (lf 3187075)) (node (node (lf 7046897705) (lf 1153022669072302092) (lf 7046897705) (lf 7046897705)) (node (lf 14027448521) (lf 7674638259462424887334) (lf 14027448521) (lf 14027448521)) (lf 8121147495) (lf 119858445107246))) (node (node (node (lf 1812062219) (lf 9150548944137946316878) (lf 1812062219) (lf 1812062219)) (node (lf 4228177943) (lf 720657310414012436) (lf 4228177943) (lf 4228177943)) (node (lf 17248690337) (lf 8560181066288524214332) (lf 17248690337) (lf 17248690337)) (lf 3383707)) (node (node (lf 12013723795) (lf 1022405086678351898) (lf 12013723795) (lf 12013723795)) (node (lf 4094107681) (lf 792716003963699222) (lf 4094107681) (lf 4094107681)) (lf 909387) (lf 3195205)) (node (node (lf 87971266199692) (lf 127558583386200) (lf 87971266199692) (lf 87971266199692)) (node (lf 14698504387) (lf 7305703374689027883040) (lf 14698504387) (lf 14698504387)) (lf 9445818464107210014928) (lf 1425454)) (node (node (lf 11745452171) (lf 6051198666989325418510) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 7231952435987167510576) (lf 1728659) (lf 1728659)) (lf 13872496543863466164280) (lf 126456320278586))) (node (node (node (lf 13758472331) (lf 9372026973210245202010) (lf 13758472331) (lf 13758472331)) (node (lf 136351858360472) (lf 792714904183635988) (lf 136351858360472) (lf 136351858360472)) (node (lf 130307766132933) (lf 140750642413636) (lf 130307766132933) (lf 130307766132933)) (lf 3260687)) (node (node (lf 1482901) (lf 140752723378208) (lf 1482901) (lf 1482901)) (node (lf 1459208065542299714) (lf 936831191771381782) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1663147) (lf 3211609)) (node (node (lf 1351717) (lf 7674512144379207122956) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697860) (lf 7010609512704666730528) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023669) (lf 117659421818926)) (node (node (lf 131403519221903) (lf 7305631307199385174030) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 1153029268558086192) (lf 48934106488855) (lf 48934106488855)) (lf 1007707) (lf 136353804124246))) (node (node (node (lf 1187857) (lf 1022407284762116108) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 8191246162823429537812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 140753058463836) (lf 1908841) (lf 1908841)) (lf 3178785)) (node (node (lf 3825475609) (lf 1022421581366280248) (lf 3825475609) (lf 3825475609)) (node (lf 12027736550504854519879) (lf 6789194537325686030362) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 8523751535) (lf 3228009)) (node (node (lf 127005338427555) (lf 7674566187574735667212) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609573945487) (lf 140748226494496) (lf 122609573945487) (lf 122609573945487)) (lf 8121131109) (lf 131955220676686)) (node (node (lf 131953275027600) (lf 7674674275065304383502) (lf 131953275027600) (lf 131953275027600)) (node (lf 1794139) (lf 1153049059767681072) (lf 1794139) (lf 1794139)) (lf 1153060609606975676) (lf 7896044228741662457902))))) (node (node (node (node (node (lf 548875) (lf 7896125296833490157620) (lf 548875) (lf 548875)) (node (lf 483379) (lf 8191201123528620867598) (lf 483379) (lf 483379)) (node (lf 104576584825607806998102042) (lf 7674701319752812838968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14093884496544902529086)) (node (node (lf 2214731789) (lf 124803965714444) (lf 2214731789) (lf 2214731789)) (node (lf 12685107381) (lf 8560226080294565445652) (lf 12685107381) (lf 12685107381)) (lf 62129454227529) (lf 3195173)) (node (node (lf 12416393367) (lf 124806918537272) (lf 12416393367) (lf 12416393367)) (node (lf 1035945575865450695) (lf 8560081968405024210970) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8523735119) (lf 3441009)) (node (node (lf 126455515504802) (lf 8560036924712169029644) (lf 126455515504802) (lf 126455515504802)) (node (lf 8781587041621250719886) (lf 6789194542823244169252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980582645) (lf 139652339056726))) (node (node (node (lf 1188989886728962064) (lf 9371981916323250487348) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 101716973625493) (lf 5903651739295679725588) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070935) (lf 1044936275599753272) (lf 14967070935) (lf 14967070935)) (lf 141304358969585)) (node (node (lf 7674638256168252850316) (lf 140754333892628) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819316910) (lf 7010483406417541988374) (lf 12819316910) (lf 12819316910)) (lf 9150666052579048063144) (lf 3359035)) (node (node (lf 10805797013) (lf 140754334285892) (lf 10805797013) (lf 10805797013)) (node (lf 15638012101) (lf 6125057710773940551712) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510795824) (lf 3441021)) (node (node (lf 11879653541) (lf 8560181039900245147660) (lf 11879653541) (lf 11879653541)) (node (lf 16174948557) (lf 8560118003799113007142) (lf 16174948557) (lf 16174948557)) (lf 7986798679) (lf 112162266251316))) (node (node (node (lf 10403045515) (lf 9150611998930776129622) (lf 10403045515) (lf 10403045515)) (node (lf 8120639541) (lf 6789140490831622602772) (lf 8120639541) (lf 8120639541)) (node (lf 1859683) (lf 140750105542716) (lf 1859683) (lf 1859683)) (lf 3293449)) (node (node (lf 1243022086067363858) (lf 1022408385615937568) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1441185969645944864) (lf 828744800982728726) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1941731) (lf 3260743)) (node (node (lf 1318945) (lf 140752723886174) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 8560081971703559094304) (lf 44535388872717) (lf 44535388872717)) (lf 9445818463007429755056) (lf 1753174)) (node (node (lf 26941189316623) (lf 1153002877996924942) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443285653) (lf 8191183127821809025072) (lf 16443285653) (lf 16443285653)) (lf 136905641238713) (lf 119860458373196))) (node (node (node (lf 1216014781417381898) (lf 9372063007504822370404) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 94905178124558541550600218) (lf 7010591491709087449108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074083391570215076) (lf 140750776631366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277077)) (node (node (lf 117657945956498) (lf 1022425978070679588) (lf 117657945956498) (lf 117657945956498)) (node (lf 13758931139) (lf 1044917583902113814) (lf 13758931139) (lf 13758931139)) (lf 8389501029) (lf 3391835)) (node (node (lf 1315106070263562277) (lf 6493929530858903093260) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 1695823) (lf 855771896036704288) (lf 1695823) (lf 1695823)) (lf 2056439) (lf 119858847760436)) (node (node (lf 8781505959783715651726) (lf 1153012773601722382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 936845485422542896) (lf 122609976533143) (lf 122609976533143)) (lf 2056379) (lf 126459138850916)))) (node (node (node (node (lf 1335435) (lf 8043744285419708792884) (lf 1335435) (lf 1335435)) (node (lf 12550824099) (lf 8560226076996030562318) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868874) (lf 8560145035292481929272) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304358953183)) (node (node (lf 5436088337) (lf 1022405085873045518) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 1044916484390486036) (lf 1564735) (lf 1564735)) (lf 66528037642281) (lf 3162407)) (node (node (lf 828750302635278484) (lf 140754334187576) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 5436416071) (lf 7674674281662374150170) (lf 5436416071) (lf 5436416071)) (lf 16175194319) (lf 3424627)) (node (node (lf 3825541159) (lf 792710506137124876) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 1153018272636338212) (lf 62127843434573) (lf 62127843434573)) (lf 2072821) (lf 139652607492186))) (node (node (node (lf 1384601) (lf 8043708259921224646714) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759956) (lf 1153006176934510612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587351) (lf 1153049060304551992) (lf 17114587351) (lf 17114587351)) (lf 17249050873)) (node (node (lf 1812127763) (lf 1022421579084578838) (lf 1812127763) (lf 1812127763)) (node (lf 4228358201) (lf 8191075027137100775446) (lf 4228358201) (lf 4228358201)) (lf 9150666052578913616040) (lf 3522875)) (node (node (lf 12684845205) (lf 140752723689542) (lf 12684845205) (lf 12684845205)) (node (lf 13893214411) (lf 8560027928508030550048) (lf 13893214411) (lf 13893214411)) (lf 132507057856689) (lf 3359103)) (node (node (lf 15637815465) (lf 1153035863212032012) (lf 15637815465) (lf 15637815465)) (node (lf 16174948497) (lf 1153025969352065062) (lf 16174948497) (lf 16174948497)) (lf 16712130791) (lf 126455917625396))) (node (node (node (lf 13624369291) (lf 9150621006130030886998) (lf 13624369291) (lf 13624369291)) (node (lf 8120639541) (lf 6494001592850987663380) (lf 8120639541) (lf 8120639541)) (node (lf 1892579) (lf 1153030369009254462) (lf 1892579) (lf 1892579)) (lf 3244301)) (node (node (lf 151736094490645) (lf 1022421579755667488) (lf 151736094490645) (lf 151736094490645)) (node (lf 13624713411) (lf 7674692293861860409366) (lf 13624713411) (lf 13624713411)) (lf 1958115) (lf 3457359)) (node (node (lf 1335331) (lf 6789041407241773760524) (lf 1335331) (lf 1335331)) (node (lf 100344827885064449117683724) (lf 7305739403486046912544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 974947) (lf 1966192)) (node (node (lf 97318524510375) (lf 6936651389728249266190) (lf 97318524510375) (lf 97318524510375)) (node (lf 134154513055892) (lf 1153024870511509552) (lf 134154513055892) (lf 134154513055892)) (lf 1153058410315284664) (lf 139651667968076))) (node (node (node (lf 96216999387275) (lf 9372063008604333998182) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916399583387) (lf 1153022669609173012) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407277777095) (lf 1044949469739286608) (lf 131407277777095) (lf 131407277777095)) (lf 3211543)) (node (node (lf 1677910037) (lf 1022421580158320678) (lf 1677910037) (lf 1677910037)) (node (lf 125907840344261) (lf 6789122479731647971354) (lf 125907840344261) (lf 125907840344261)) (lf 16175177933) (lf 3277151)) (node (node (lf 125355601207458) (lf 8559964867118130970636) (lf 125355601207458) (lf 125355601207458)) (node (lf 52232104501263) (lf 1153025968949411872) (lf 52232104501263) (lf 52232104501263)) (lf 2056419) (lf 131953878499386)) (node (node (lf 7583703087) (lf 792711605648752654) (lf 7583703087) (lf 7583703087)) (node (lf 1108007568553951382) (lf 1153035865627951152) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14020088513050675347516) (lf 131956831289446)))) (node (node (node (node (lf 1597603) (lf 8855419039062914973748) (lf 1597603) (lf 1597603)) (node (lf 33538930286629) (lf 6051207677487115059220) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605901) (lf 891813887195267128) (lf 68725718605901) (lf 68725718605901)) (lf 140204310388959)) (node (node (lf 11879456911) (lf 1022431474152505358) (lf 11879456911) (lf 11879456911)) (node (lf 516143) (lf 6789095455934860443670) (lf 516143) (lf 516143)) (lf 136905372803303) (lf 3457327)) (node (node (lf 1270064574753816586) (lf 124807186939964) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 5973286981) (lf 1153024869035114522) (lf 5973286981) (lf 5973286981)) (lf 16040911023) (lf 3408249)) (node (node (lf 7046766629) (lf 6936804511016068513804) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226405969936) (lf 936838888352776228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007221) (lf 138553901154406))) (node (node (node (lf 1138699) (lf 8855473095452583051340) (lf 1138699) (lf 1138699)) (node (lf 4228325415) (lf 7305631310497920057364) (lf 4228325415) (lf 4228325415)) (node (lf 17248805073) (lf 8560145037491505184828) (lf 17248805073) (lf 17248805073)) (lf 3416479)) (node (node (lf 12013707411) (lf 1044959918186889238) (lf 12013707411) (lf 12013707411)) (node (lf 4228325409) (lf 6789194535126662774806) (lf 4228325409) (lf 4228325409)) (lf 893003) (lf 3473729)) (node (node (lf 12684894349) (lf 140752723771472) (lf 12684894349) (lf 12684894349)) (node (lf 13893198019) (lf 6789194540624220913696) (lf 13893198019) (lf 13893198019)) (lf 141303419314353) (lf 3473791)) (node (node (lf 3959775267) (lf 1153049057351761932) (lf 3959775267) (lf 3959775267)) (node (lf 1761491) (lf 1044926379995136038) (lf 1761491) (lf 1761491)) (lf 16577781975) (lf 112162668904506))) (node (node (node (lf 1207006482650996746) (lf 9372081014206750490710) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 101716906541208) (lf 7010555462912068419604) (lf 101716906541208) (lf 101716906541208)) (node (lf 64328477483045) (lf 1153049060707205182) (lf 64328477483045) (lf 64328477483045)) (lf 3162383)) (node (node (lf 12147957909) (lf 124805307924512) (lf 12147957909) (lf 12147957909)) (node (lf 14161633475) (lf 1153025968278323222) (lf 14161633475) (lf 14161633475)) (lf 1859787) (lf 3260753)) (node (node (lf 11476983971) (lf 5903624713299868942348) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 8191183119025716002848) (lf 114912724033677) (lf 114912724033677)) (lf 811059) (lf 102266258800686)) (node (node (lf 97318524477583) (lf 6051252710184853962766) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106587159) (lf 8191210149419573297200) (lf 48934106587159) (lf 48934106587159)) (lf 2056315) (lf 138552290541646))) (node (node (node (lf 927837190414786698) (lf 1022399588180606988) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9224227824150620029082) (lf 8560145015501272629268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8781695141208057757862) (lf 1153049061915164752) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162395)) (node (node (lf 2214797333) (lf 1022420481317765168) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 8560027925209495666714) (lf 1630279) (lf 1630279)) (lf 1135039063399366860) (lf 3457381)) (node (node (lf 1368103) (lf 6493974566855176880140) (lf 1368103) (lf 1368103)) (node (lf 122609573945543) (lf 936836689329520672) (lf 122609573945543) (lf 122609573945543)) (lf 1728691) (lf 131955086458956)) (node (node (lf 97318457376912) (lf 6936804512115580141582) (lf 97318457376912) (lf 97318457376912)) (node (lf 12691900403601495359512) (lf 1044931877553274928) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304224653501) (lf 139654083887216)))) (node (node (node (node (lf 598033) (lf 9298185932829023305780) (lf 598033) (lf 598033)) (node (lf 93091568025198314593337364) (lf 7674521155976508391444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825364451415) (lf 8191291218610912624696) (lf 69825364451415) (lf 69825364451415)) (lf 9445881521099733975230)) (node (node (lf 14026940557) (lf 140754333843470) (lf 14026940557) (lf 14026940557)) (node (lf 8523341883) (lf 6051252714582900473878) (lf 8523341883) (lf 8523341883)) (lf 136904835899593) (lf 3424565)) (node (node (lf 14698111115) (lf 1022425979815510078) (lf 14698111115) (lf 14698111115)) (node (lf 13490512069) (lf 1153035864151556122) (lf 13490512069) (lf 13490512069)) (lf 1974385) (lf 3219847)) (node (node (lf 11342766245) (lf 7010609501709550452748) (lf 11342766245) (lf 11342766245)) (node (lf 16174948559) (lf 792724800056721446) (lf 16174948559) (lf 16174948559)) (lf 991351) (lf 136351119769646))) (node (node (node (lf 9597722763) (lf 9298185947122674466894) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544570687526) (lf 8191075026037589147668) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 17181688016) (lf 1153030368875036732) (lf 17181688016) (lf 17181688016)) (lf 3178761)) (node (node (lf 14161207443) (lf 1022418280818081818) (lf 14161207443) (lf 14161207443)) (node (lf 4094042145) (lf 1153018271696814102) (lf 4094042145) (lf 4094042145)) (lf 909355) (lf 3227973)) (node (node (lf 103364831690900) (lf 17181728856) (lf 103364831690900) (lf 103364831690900)) (node (lf 14698504331) (lf 7674638256163890004000) (lf 14698504331) (lf 14698504331)) (lf 9445818464107210014896) (lf 1474612)) (node (node (lf 12550758563) (lf 6493920524759159963662) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 7305739412282139934768) (lf 14698602707) (lf 14698602707)) (lf 13872496543863466033208) (lf 131953878499386))) (node (node (node (lf 13758505101) (lf 9372081016405773746266) (lf 13758505101) (lf 13758505101)) (node (lf 1116994424494424216) (lf 792714904452071444) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 128108474179749) (lf 936857580050448454) (lf 128108474179749) (lf 128108474179749)) (lf 3326223)) (node (node (lf 1237015) (lf 140754333990944) (lf 1237015) (lf 1237015)) (node (lf 1459221259681833026) (lf 8560226081394077073430) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 9224444023323630321834) (lf 3227993)) (node (node (lf 1315079681179164706) (lf 666609716570521612) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 936861435992506508) (lf 8191201133424225517600) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056437) (lf 119858445107246)) (node (node (lf 105015105904783) (lf 7674566188674247294990) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641372183) (lf 7674737344151785357360) (lf 52232641372183) (lf 52232641372183)) (lf 1007675) (lf 138552827412566))) (node (node (node (lf 1140973581) (lf 1022413881831981068) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 8560181044298291658772) (lf 1548349) (lf 1548349)) (lf 62129454243941) (lf 3211553)) (node (node (lf 5972959257) (lf 1022425979412856888) (lf 5972959257) (lf 5972959257)) (node (lf 127008023109831) (lf 7010555466210603302938) (lf 127008023109831) (lf 127008023109831)) (lf 7584211023) (lf 3391851)) (node (node (lf 95668787273890) (lf 720652912099065868) (lf 95668787273890) (lf 95668787273890)) (node (lf 122609439695047) (lf 1044923081460252704) (lf 122609439695047) (lf 122609439695047)) (lf 8121131061) (lf 138552290541646)) (node (node (lf 1080961229026295952) (lf 828740402936217614) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52233044189211) (lf 7010609525898806263864) (lf 52233044189211) (lf 52233044189211)) (lf 1153060609606910140) (lf 9371783754641110941742))))) (node (node (node (node (node (lf 286739) (lf 7896134304032744914996) (lf 286739) (lf 286739)) (node (lf 12550840499) (lf 1153024868229808142) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066907) (lf 855785090176237624) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902398014)) (node (node (lf 3288473613) (lf 1044959917515800588) (lf 3288473613) (lf 3288473613)) (node (lf 16980091067) (lf 1153035863748902932) (lf 16980091067) (lf 16980091067)) (lf 62129454227497) (lf 3227941)) (node (node (lf 10805780629) (lf 1044959920468590648) (lf 10805780629) (lf 10805780629)) (node (lf 1035945575865442498) (lf 1153018271965249562) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8523735087) (lf 3457393)) (node (node (lf 1384489) (lf 6789194529629104635916) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 7674638258362913259556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114405) (lf 126458467762266))) (node (node (node (lf 1253521) (lf 9150666023434607001652) (lf 1253521) (lf 1253521)) (node (lf 103915996881045) (lf 6493947549655459119124) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070927) (lf 140749837107256) (lf 14967070927) (lf 14967070927)) (lf 17249067257)) (node (node (lf 1204243) (lf 1022405086409916438) (lf 1204243) (lf 1204243)) (node (lf 139650796044462) (lf 7305631311597431685142) (lf 139650796044462) (lf 139650796044462)) (lf 8855486620552901755048) (lf 3391803)) (node (node (lf 10805797005) (lf 124807858028614) (lf 10805797005) (lf 10805797005)) (node (lf 15638077641) (lf 6493992592248802672672) (lf 15638077641) (lf 15638077641)) (lf 132507192074417) (lf 3473789)) (node (node (lf 12416524453) (lf 1153030365653811212) (lf 12416524453) (lf 12416524453)) (node (lf 14027432081) (lf 1153022670817132582) (lf 14027432081) (lf 14027432081)) (lf 974951) (lf 113261777895476))) (node (node (node (lf 11476787339) (lf 9298185951520720978006) (lf 11476787339) (lf 11476787339)) (node (lf 466969) (lf 7674584206371291693076) (lf 466969) (lf 466969)) (node (lf 827491) (lf 140750105575484) (lf 827491) (lf 827491)) (lf 3326217)) (node (node (lf 151734215417874) (lf 1022413883174158368) (lf 151734215417874) (lf 151734215417874)) (node (lf 1597507) (lf 8191183113528157863958) (lf 1597507) (lf 1597507)) (lf 2056429) (lf 3342663)) (node (node (lf 158331889188880) (lf 140753059471464) (lf 158331889188880) (lf 158331889188880)) (node (lf 51132727140365) (lf 1153018272367902752) (lf 51132727140365) (lf 51132727140365)) (lf 974965) (lf 1785946)) (node (node (lf 34637904994319) (lf 5903633721598635327502) (lf 34637904994319) (lf 34637904994319)) (node (lf 16376283332) (lf 8560118009296671146032) (lf 16376283332) (lf 16376283332)) (lf 141303956185273) (lf 126457528238156))) (node (node (node (lf 9961593105863934074890) (lf 9372081021903331885156) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 94905178124557991190806554) (lf 7674674278363839266836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 140750776664134) (lf 57731273252903) (lf 57731273252903)) (lf 3293461)) (node (node (lf 14362542231) (lf 1022431475628900388) (lf 14362542231) (lf 14362542231)) (node (lf 125907840311491) (lf 140747555438614) (lf 125907840311491) (lf 125907840311491)) (lf 8389501005) (lf 3473755)) (node (node (lf 125906229436579) (lf 6789077436038792790028) (lf 125906229436579) (lf 125906229436579)) (node (lf 52232238784583) (lf 855771896305139744) (lf 52232238784583) (lf 52232238784583)) (lf 2023651) (lf 131953475846196)) (node (node (lf 8781505959783715618958) (lf 6789194530728616263694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653068439) (lf 936845485690978352) (lf 135804653068439) (lf 135804653068439)) (lf 68727329235005) (lf 131956697071716)))) (node (node (node (node (lf 1597579) (lf 8855401024664405458996) (lf 1597579) (lf 1597579)) (node (lf 12550824083) (lf 1044913185855569934) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868826) (lf 1153025970560024632) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304358887647)) (node (node (lf 5436219409) (lf 1022407284896333838) (lf 5436219409) (lf 5436219409)) (node (lf 516155) (lf 8560289130689348747284) (lf 516155) (lf 516155)) (lf 108807751488355205487591464) (lf 3227943)) (node (node (lf 1269787) (lf 1022421581634715708) (lf 1269787) (lf 1269787)) (node (lf 5973286983) (lf 828746999737548826) (lf 5973286983) (lf 5973286983)) (lf 16175194287) (lf 3473779)) (node (node (lf 7046766631) (lf 8191147079233580695564) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418185) (lf 8560118002699601379364) (lf 62127843418185) (lf 62127843418185)) (lf 16980549813) (lf 131956697071716))) (node (node (node (lf 1646745) (lf 9298185936127558189114) (lf 1646745) (lf 1646745)) (node (lf 9002839869819446395028) (lf 6051252713483388846100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587343) (lf 7305766440476973973564) (lf 17114587343) (lf 17114587343)) (lf 17249050865)) (node (node (lf 5570256915) (lf 1022425977131155478) (lf 5570256915) (lf 5570256915)) (node (lf 4228358193) (lf 8560009908611962896406) (lf 4228358193) (lf 4228358193)) (lf 909421) (lf 3350935)) (node (node (lf 12684845197) (lf 140754334302278) (lf 12684845197) (lf 12684845197)) (node (lf 13758980291) (lf 7305658338692754096160) (lf 13758980291) (lf 13758980291)) (lf 141303419347153) (lf 3383707)) (node (node (lf 15637881001) (lf 1044912086343942156) (lf 15637881001) (lf 15637881001)) (node (lf 8855378520966094717072) (lf 8560181054193896308774) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16712130775) (lf 131953475846196))) (node (node (node (lf 7453250302387237781643) (lf 9371981935014948159574) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279119913) (lf 8560036929110215540756) (lf 66524279119913) (lf 66524279119913)) (node (lf 1859779) (lf 1153035866567475262) (lf 1859779) (lf 1859779)) (lf 3260685)) (node (node (lf 10268876947) (lf 1022425977802244128) (lf 10268876947) (lf 10268876947)) (node (lf 14161584323) (lf 8560136009401529499670) (lf 14161584323) (lf 14161584323)) (lf 2056431) (lf 3178833)) (node (node (lf 2617548835) (lf 7674485122781442850828) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 7674674284960909033504) (lf 114912724082829) (lf 114912724082829)) (lf 974931) (lf 2031736)) (node (node (lf 105015240155307) (lf 5903651735997144842254) (lf 105015240155307) (lf 105015240155307)) (node (lf 134154513055892) (lf 7674701315354766327856) (lf 134154513055892) (lf 134154513055892)) (lf 1121531563521933496) (lf 117661569302606))) (node (node (node (lf 113811198697611) (lf 9372081023002843512934) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015911276699) (lf 7674692292762348781588) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608413863) (lf 140751447720016) (lf 128108608413863) (lf 128108608413863)) (lf 3227927)) (node (node (lf 2214797335) (lf 124805710544934) (lf 2214797335) (lf 2214797335)) (node (lf 15369576645) (lf 7674566195271317061658) (lf 15369576645) (lf 15369576645)) (lf 16980484325) (lf 3318163)) (node (node (lf 1026919682362613922) (lf 1153003977374351372) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 100949364644900102929465414) (lf 7674737335355692335136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056403) (lf 138550948364346)) (node (node (lf 7583703081) (lf 792711605917188110) (lf 7583703081) (lf 7583703081)) (node (lf 1108003719927611542) (lf 1044931877553242160) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020088513050138345532) (lf 139653412798566)))) (node (node (node (node (lf 106663500726410) (lf 8486529193584326639668) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538930286613) (lf 6493929535256949604372) (lf 33538930286613) (lf 33538930286613)) (node (lf 191321265094732) (lf 8191246182614638837816) (lf 191321265094732) (lf 191321265094732)) (lf 140204310257855)) (node (node (lf 14026940559) (lf 124804099932174) (lf 14026940559) (lf 14026940559)) (node (lf 1040447) (lf 7010456384819777716246) (lf 1040447) (lf 1040447)) (lf 132506789404841) (lf 3211569)) (node (node (lf 12550627475) (lf 124807186972732) (lf 12550627475) (lf 12550627475)) (node (lf 5973352521) (lf 891797394520850458) (lf 5973352521) (lf 5973352521)) (lf 17114718415) (lf 3424633)) (node (node (lf 3825606697) (lf 7010591487311040937996) (lf 3825606697) (lf 3825606697)) (node (lf 14027448525) (lf 8560226089090658467876) (lf 14027448525) (lf 14027448525)) (lf 2023543) (lf 138554572243056))) (node (node (node (lf 1006739467) (lf 8412679181188222074958) (lf 1006739467) (lf 1006739467)) (node (lf 4228325399) (lf 7674566191972782178324) (lf 4228325399) (lf 4228325399)) (node (lf 14966988961) (lf 1153025970828460092) (lf 14966988961) (lf 14966988961)) (lf 3514795)) (node (node (lf 14161191059) (lf 140752723296278) (lf 14161191059) (lf 14161191059)) (node (lf 4228259873) (lf 7674638250666331865110) (lf 4228259873) (lf 4228259873)) (lf 892971) (lf 3522881)) (node (node (lf 12684796045) (lf 140754334384208) (lf 12684796045) (lf 12684796045)) (node (lf 14698537163) (lf 6936768493214165762080) (lf 14698537163) (lf 14698537163)) (lf 132506789224625) (lf 3506559)) (node (node (lf 11745452195) (lf 5534689832924518449166) (lf 11745452195) (lf 11745452195)) (node (lf 1794259) (lf 6936804530807277813808) (lf 1794259) (lf 1794259)) (lf 2039929) (lf 119859250413626))) (node (node (node (lf 147339658502154) (lf 9371972930014716657754) (lf 147339658502154) (lf 147339658502154)) (node (lf 136351858458792) (lf 7305703368091958116372) (lf 136351858458792) (lf 136351858458792)) (node (lf 107598678076773038304280644) (lf 1153030369411907652) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211535)) (node (node (lf 1253525) (lf 1022439171941974048) (lf 1253525) (lf 1253525)) (node (lf 8338874188302428700867) (lf 891795195497594902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859755) (lf 3342673)) (node (node (lf 12013854883) (lf 6051198665889813790732) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 8560118000500578123808) (lf 130306155323533) (lf 130306155323533)) (lf 679987) (lf 112161863598126)) (node (node (lf 105015240155279) (lf 6493974567954688507918) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775721031) (lf 8560145030894435418160) (lf 52232775721031) (lf 52232775721031)) (lf 1024123) (lf 139651802185806))) (node (node (node (lf 113261375783055) (lf 1022401787203895308) (lf 113261375783055) (lf 113261375783055)) (node (lf 9224227824150619963546) (lf 7674737328758622568468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076843046387410583718) (lf 17180622936) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195163)) (node (node (lf 3825410069) (lf 1044959919931719728) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 6494001596149522546714) (lf 56630687948871) (lf 56630687948871)) (lf 1957999) (lf 3424615)) (node (node (lf 6912598055) (lf 6789122472035066576908) (lf 6912598055) (lf 6912598055)) (node (lf 131405666967751) (lf 8560226086891635212320) (lf 131405666967751) (lf 131405666967751)) (lf 9224480056518695862450) (lf 117661569302606)) (node (node (lf 131953275027624) (lf 7010591488410552565774) (lf 131953275027624) (lf 131953275027624)) (node (lf 12691900403601495359512) (lf 140749300269104) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 139104664527037) (lf 139654620758136)))) (node (node (node (node (lf 335897) (lf 9371972909123995729972) (lf 335897) (lf 335897)) (node (lf 103916265447603) (lf 675621313871790100) (lf 103916265447603) (lf 103916265447603)) (node (lf 69825364451407) (lf 8560226100085774745656) (lf 69825364451407) (lf 69825364451407)) (lf 9445881521099197104318)) (node (node (lf 11879587985) (lf 1022405086275698708) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705583) (lf 6125039690877872898070) (lf 69823216705583) (lf 69823216705583)) (lf 136905372803273) (lf 3473717)) (node (node (lf 14698373275) (lf 1044959920871243838) (lf 14698373275) (lf 14698373275)) (node (lf 14027399367) (lf 1044919782925336602) (lf 14027399367) (lf 14027399367)) (lf 62129454063665) (lf 3375485)) (node (node (lf 11879653543) (lf 8191201122429109239820) (lf 11879653543) (lf 11879653543)) (node (lf 14027448465) (lf 8560081975002093977638) (lf 14027448465) (lf 14027448465)) (lf 8523800679) (lf 138550143057966))) (node (node (node (lf 10403029131) (lf 9298194954321929224270) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570687510) (lf 8560009907512451268628) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 14899871904) (lf 936852082492309564) (lf 14899871904) (lf 14899871904)) (lf 3211529)) (node (node (lf 12013756563) (lf 124804905238554) (lf 12013756563) (lf 12013756563)) (node (lf 3825606689) (lf 7305739397988488773654) (lf 3825606689) (lf 3825606689)) (lf 811051) (lf 3260741)) (node (node (lf 103364831690892) (lf 17181925464) (lf 103364831690892) (lf 103364831690892)) (node (lf 8043708269824413548682) (lf 792721501253402656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8892402629997261095088) (lf 1523770)) (node (node (lf 12550758539) (lf 666610816082149390) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 7674674293757002055728) (lf 14698569923) (lf 14698569923)) (lf 13872496543862660726840) (lf 139650460008506))) (node (node (node (lf 112159850864778) (lf 9371981942711529554020) (lf 112159850864778) (lf 112159850864778)) (node (lf 1531963) (lf 8191147083631627206676) (lf 1531963) (lf 1531963)) (node (lf 130307497435301) (lf 8191291226307494019142) (lf 130307497435301) (lf 130307497435301)) (lf 3178773)) (node (node (lf 1252047977019793426) (lf 1022408385884373028) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1459221259950293061) (lf 1153035863883120662) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 1941613) (lf 3277145)) (node (node (lf 1315106069458231330) (lf 8559955859918876213260) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8707800064226900869260) (lf 8560136014899087638560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267) (lf 126455514972206)) (node (node (lf 105015105872015) (lf 720654011610693646) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976631495) (lf 891809489417191472) (lf 122609976631495) (lf 122609976631495)) (lf 2072827) (lf 126458467762266))) (node (node (node (lf 2214731791) (lf 1022418279878557708) (lf 2214731791) (lf 2214731791)) (node (lf 4094124085) (lf 1153030366190682132) (lf 4094124085) (lf 4094124085)) (lf 66527500755045) (lf 3244321)) (node (node (lf 5973155865) (lf 1022431476971077688) (lf 5973155865) (lf 5973155865)) (node (lf 963883583378350274) (lf 7674638252865355120666) (lf 963883583378350274) (lf 963883583378350274)) (lf 7584210991) (lf 3285391)) (node (node (lf 1035923583082487970) (lf 8560009903114404757516) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 122609439694991) (lf 140748226527264) (lf 122609439694991) (lf 122609439694991)) (lf 8389566565) (lf 139651802185806)) (node (node (lf 131953274978448) (lf 8191183109130111352846) (lf 131953274978448) (lf 131953274978448)) (node (lf 104576584825608357357961290) (lf 8191201146618365050936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1139548161054703804) (lf 8486430111093989425198))))))
set_option maxRecDepth 524288 in
private def p20029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x250e2d58682927f06cc68149378a1214f2200c3b3083a1002366c7090d9924be20e8602924b1cac31c82c091e3175c64785ec91bb134c2a048b9831223c2417cd2b00491bd60128d2b00b11a0e285861a8cab1c2437a46418e36195403244698a0211a22eac7130c8200922aec6d7028e1abc34144cf8726344401243f787ee20bc68784a1099e17542a0851d0ab91a16012868502b922962bf84e5088e08bc116815b04fa11642f686f38de61c64392489d806e01942b2c6550e3619ec0a3455d926e15742b28d3311ba02342db893f062e03f41c986d30dbb1c4c36e83f887ef15742b2882f1a1e128426785d50a8234cc24a851d0b6e0d9449b88dd011a173449f831701fa0fdc182889d125e02540198cb1020a229469888b887ef24dc49f831706ca15bc2b283d307ee1b7438986d3072a249444e83ef012a04140194925997a24941a189429a6720742e64d3181520f6c1fb80df0db31b64335c71b0cd52076085881c913b24dc49783691139175668784a1105e17542b2855d0b9a15bc65883ca8c87190c0124d1f828e347c3374d2f9a5a20c606387b98db6198638e86608bab1ee468788310a6e11ec05085d49a5b0c541fc45d591f2175446e4d2b9a2a18fa2eac57f09ca111c2ea856f0aba0f1c16c84570de61c6439282bd0bd932e605480de8c9732e43254921875a00ca418c9210bc2179414b828f10611a8e38c86a2924317942f082a9124134a62c1870d8e321c342ac4d278e261b72692c03b028e018c33d8d238e361952690c6dd1a3f1c4c33f4d1d85520782368c6d11a2b1c74325481d813e00ca3dcc82f0aca133c2ae881d0f72126429e853b0b9606ac0518032905f15942ae849f0b911fa605080328f7334542f287e912360a043dc481d9a2a15942f2855d1a1e246c2e6849904a63474417827f10393476129849910070a0c14088029a2b34542b2855d0b991a16342863e9a3715bc2ae83ca8c87190c06386ff0cc934661878d1787f232fe0128cbf0dbd34562b785e50aba0f2c111828a9a2334443204d138dba344638986d29a1f15942ae85c89a1b00dc03e806302c21964343c7130d0d32062ef8c8087a306440ae43c9879215841e84d0b85a60b2c1e346e98bc214643744d098bc216c4288861a8a93177414e85489993178c6644d078bbe3322675cceb0c351ae61db840c8d5b1ae435646f98e121be2665c5dd053a332a682cc910e3d340e2ee828f199511ae224846a9a03167c280860299ff02540394cfd89aa15c42094cfb85ee11a267cc563041a0f1c67bc2e5002d33d62528cf383560972678c325006531f61988c7c867b17941e0827918fe0834107833c8ceb1c6c33a4cef8d0233b665f80248783179426d81bd037e0f02675c56b04e533a628586188e4316cc30c46358c6a1c82673c1b909b933962f281b905461464310856b04f5338e178835a99c3158c2ba83ca8e5b17940dc82a30a3209cc2b586208dc71cbc37146098bb21822372c58d0bf518ee285861e8a93168c30344038bae1cb4398863b0c6a1c7c3728403080212d42a485ea99bf0ed41f64cdd817203a21f8c58d079507ee1dc83bb002d07de0fd802903ed0fae1f8856907d50cd619c8335002d323e34a86058bb2167c28086048dd30a8c30d46a7889a11440bf425984b2180a31bc6370dd1151e2738415083e17642a385eb0e3e18ec371872d0d4d151e20f832b0a0a17642a385490c06323c1ff4cdb8e461b9219ec33d0676005a66cc333065e005a647cc8f0dc9335e37b873299ab113c228801699a7168421086028d971c243654cd189f6333e2ec8604999b06e40f246958d2a1cb237bc7190ded11ae17b846a9997081413046038bb2180a664c58d0bf1331e37186958e5e1c7a0e5c5d90c16072c34a87090e69331603c80770016009c0714cc382fa14540c04cc182fa145464c4cbf8dfe190a65ec2cb060108ce0ce815102dd08a611485630465074e0cf81d302f917062e0825a9977198465cc71d0cf902de1de840e816b02dc05a8576996f081c1394cb399662dc41868b74996b32d45bc831916e932d618d831716ed32ce187831716dd32c60848032994f11bc1908ca6995f05440b64cad8b2a08b21bec37d05a20bfa592cb25166606245964b25831e06545924cab831606645994b27833206545934ca9834200ca653c181194b00541814ca3864200ca650c44d0bc216c42bb4c9f824a04a41184c9d826204d41184c9b864e171c29984aa8d0b1c743424c99833a05440c04c97833e060a361c71b0d8532561d0803299270c9c01946a58e3e18ec352870b04c212fc2ac44b1896212dc2ac82610e1a1c64354454b876e109e2f184270a95324639786a4991f18d439846fd840e08c22ffc5df0bfd118622584608d6f036c09e46a78bb2141419586030a9e0ffa162c739058a18e631c86b68863178c1de84310a970cdc206446588960bc423242658bb21bf431d871f04ca1a9c31a87310c0e18242a384af0bd90996131854b04c932363988c8b8e461a9a37ec5d90d4a1cb413185510c0d099613284b70bd9130619284aa84b3130439887230df9095e12c802d04ad32262bc84e70bd9321e1068180990b1cbc3964c8381b608b2640c58d0bfd31fe209857504f131f61db84128783104c1df83c1002d1296013802d03fd128e25180310949) (ReplayFast.packedGroup 6 0x1a4a31ec0890c79386e22d835305e5386605486429bd70c942768dea9c2f144431046c185b61b043294dc3805a370a70ac1fd035606b42e84e1386420c12708c55b0ad20f2a6f9c3fd1be5383e36086689c1b03e46fd4e0b88fa2132320c03b0c81382601881fc9c0f138c2c082830bd938162c785fe9c070d3c1ab84dc9c03003c02f4deb88b60bca65cc0911bd502fe05f85768d1702a40634667815232e2328c45d09590576010801d0046057434586670ca237fe064800100a5001e010801d0006001c0298dfd9b8a031a6fdc0ab018d1bb632d86ec9bf30dd41f282fe997332e43368661018d37d601b8df49bef345432b4dcb8192372c06f4df580ca37d432b4679815a045406f866f0cf137d668a80549be700e402981150cea19222aac03d012201ca2a6c54d0aaa37c66678c8d04c137be2ca80db045a08c40d3816c84370804121821a9bdb03bc6f280ad0cb219bc06f44cf862e02342674deb807a017a6f4c6eb0b751bce37984568aa315441304de7810201fc59e4de5807601926f1c08d0106275a6f0c3171265377e084823091df249c47784671275377634586449bb700bc12d4717863a1c5a6ecc59f0c0a354437587329baf053c0ae4dd583ae02540fa4dd385020a0c3d14d8798a2309c1598bf084eb09e46c382749ba306040f14dcf8206039a6e6c09300ed372e330866c9b9306546764dc784ea09dc2b584d30c353716327866484c7080c13f82629b87009c0fe4dc1837209ea6dfcced0dbe0fd26dec089072a1b4402a4dbb8172038a6dcc2a50c3536de2ca857685fb144c2da82fd08e136d604280589b6716ac2e44db18a320a8c3104d89850a081c6c48da49b5f0a1465b4da5850a36926d6c0db195916f612485bc84d709ac2bb4383872e0cb428983829b57164c23045f189ce17c26d4c5a70b52212a6d3c4490b4e1c326d2c20704e9368e323871e9b4308141314d9f8342060a6cec59501b60f2a6cdc3cb079236662c882f29b2f0ed41e54d958216096a6c9c2070459364608180e09b1f047c19e4d8d8a3613726c5c2070aed362613c8d8783720aaa39bc6370e6e181a6c2c0d71abd360e02380789b0306f46bfc1bf03f535f606d83c89af716d417e83b507d135e6085803287070bf41c14d7786621ae26bac5b10a2218621ffcc8507fe12ec3014c1998320f6c5654d73876e0f1a34ac6950bd935c627a84dc9adf0b2c17f4cf781b6082467b83ce9a0b17b468282629adb04cc1e44d6b8a2216c423c8471034612b26b4c3b5078d359e17983c68d7b1af416f4d6599b60ffa012c2db0d820092176c4f105da11826b1c2410455358602280709abf02c40704d5d8c6a1c526adc1a704b5356605c8d57820a03826aac58518fd354e0d784a69aa315ec23f85ba9a9f06bc2554d4d850a09e20f3c1e503ce06dc0c04d4b837209ca663c04500f12cc6598846716f117c666385f09a930bc41e34d4785e20ed42c883c699c70e5c19684f119c5351602280729a870cc42064cfb8a321c8238ec4f10e3933e62798d0699d713bc68345eb8af2139c20a88a5198e17aa674c09700ed31fe27985f8914b0ecc20a832907fd207628b842f0c311cbe0d684a68e470cac1ff471d8b220bc4230471b8a2e186238cc09500ed1c5e16583028e27083c67c44b38bae22920e5c507039512c625984b08e23169467d470f8bc233aa384c5e518fd11a622484688e0f06ac40e44018bb2100237fc09b03fd115e22384568c0f176430346c98e461b22323c72f0c8d1afe37f86be8d131bfc344464f8dfe193a34cc6ff0d31196e37f865a8dab1bfc36a46c58dfe1b1237dc7130df51af638986bc8d1f1c4c347466f8e2619ba331c7130cc51bbe38487068dd71c6438b469d8e321a72357c6af0dd51b0635786c08dc31abc37046d78d5e1b5a363c6af0d8d1a4637786908d171bbc34546bb8e3a1aea33bc71d0ced1a3638d868c8ab31c442ac470b8e1e1562323c70b0ab1009632380248c8b1914012463f8c7e009231ec63d004909862ee826084cf177413342638bba098a2f5c5d70bd517c62eb85f08bdf175c2f74c898bae3222305c5d90c1510162ed840487ff176c1ff4459888e11624a1c5e112851a0e2f0868287ef177c1fb463b8bc218ea669c5e119d11c862f087209983067466046e58bbe1b922f1c50519a502de2f180b6996f179465b4caf833a32ba653c1a3194d326e0d78c9a8c3b178430e461b8bc2186a30fc5e10c3d18662f086188c43178431044118bc61042207c5e3081d09ee2f2827a881b178c20644138bc6104a35cc5e30d7117ee2ef85fa82b311440ac42d7889e0b5a23cc44d08f1118e225846288ef113423b4475889a11d2239c44d08e511c6226847084e7179413942758bca09d213bc5e504ed09e62f282788bfb177c2fe45f98bbe17e242ec5d710b931f62f18c7c99fb178c67e4d418116023c5a74b81857e2e0269fc30d099d0126038804700921372062c025018a198431f479f8fe607b43cf42d38606113c16985769a7b135c69e4d2f81f234ba69ec4d5009e335269dcb6118060afc5e64d39828604f469bc03f00bd34d62af85670b9134ce02480728933161c24c85c890bb176c2ec885c9a6328240e28bac9a5716bc688c5890b99174e2c483cc8ba317442ad85d29a1f16242e44c8f8afe13942f6c5d70bd9)) (q (ReplayFast.packedGroup 6 0x21435d46c781de051a2a6c0830d8d12e625c854c9b6f13ec6db415d8636057276cc0831db13a760418e9c9d470c747514e9581e63a5273ac0ef1ce93c1e07a80c69beb01f46fa4e21831e38826a8c59b1aa136ce3138db29df7026c77d43c583520f12782c37b19d13bd61908ef49c370c9c70d437786420dda1a9c32306a538161448e048ca306a43284e9f864a3a7a6ebc1891bad38c62708e308e23140c3884df9863e37e26f3c1a502d9378e0418de68b3f023c6f144698b3e11a2781c1ab0dfd3bde0488ef69e0318b46aa44ef8c5e13ba6bfc19d1afd39f60488e7c9c2f16c470b4d6f89e63202263c31d1add0fde26383f6998305446604cbd863a32f2722c29d1c8a332a77fc28303da2494703445f8416117a24dc2490b750bb624d82ec9dfb12bc25b8df088eb145423a4e019c020bca77dc1a503fd3be61938537035a12b2760c31f06ea0c121e2c3251d810f0e1e183c50aed3bde01e85550a3601c26d5c0f30ba905ae0b58dab02d93bd623783009da7025c1bd8d4482bb03fc7694007800e05720afc1c513390086010801d02bd324e0d68c929d43013402584dc88db164475041f9814606b429b81f886ef11b41bb83008d2702743494ef386ca379222fc209002d0d4e1a9845f05e5010e021805e9cb300540b6434b8a1a0cb427684dc8243048400b432989ce0ca420a834a8fd3040c3f442db9cb20b6a6c5c5e51b153bc6141824d191e35746a84eef8236045c66a4eed8ac215a42e6478d889e11342b8856707d21e1618f83008eff1e143bf841b0f1913be2758d06823b13bc08e4eeb899617fa774ccd50b120b2c2bb820d002d3b9e0498d449dcb15e42a2468b81da1a2a771c3e501c53b8668a8eb69d4313a4231469386aa017a181c07300e20d940e0869281830bfc7508302817f030405f4edf868e3b7601b8edc88cb13c42324edd80fa015276dc64b00a93b6601d8e9c9daf0d1c6fa4ed586823ada769c5b907f13b4618f8ecf86f20bfa766c3810aa93b2e6768ec98d02051a763c37b012e01ca360c3450d823af2762c67d028d20c641883f49d870f6c1f94ec188ba12a272cce5907e53afe0c08cc308e1032606481468ddb0c7c1ba82fe8847020c1b583fd00ca1bb42114ebd81120d1402a4ebb81120d1c02a4eb981120d1c75bc03900a93a9607a8ea49a3f03bc68f80de9d6b06bc0194eb3876e104a758c4c907113abe01b807d00c93ab6018825a928718944a14ea581523a1235dcd150d763a92755c3b7081d187e28b861e9d530f747434ea7835e0972752c34905b6001402a4dff9a2a37fa343c2cd05e5057e011800702be1a1c344864d0cca014c00080c69d470b2c38b82ff1d43144c23940438082010c26e4e9f88ba0bca72ac19d1ca93a761b480649d3703e418b86429d3302640194e978a2e18820edc5790bd907460e881db09b9388e0558e229d2b0f6c06f4e93805a00bc23784aa8ca30c943284d21828e34841f94e9181e60c6c6e44e8f815634ce07c80c70f720fca1f0c3e11cb50dfe1bf8d329d1b0e0417f41618312053c0b04e8b835e069c2314e8987023512743c0ed0ccd3a160a38cbb018d3a0e18e83811add324e0518c929bdb0c54676499d8076018a4cac99505760ad44ce4995932a0ac44cb48df87b601fc6f648958172038240dc07f1129206628f88d0902f112c22688171036120440c48b991be22e44744e0b812200f403848518072014a422c44b089a21447058844904f209c4114ddf84ae377c12d48df832a063c46f4685829e1a12740c5d50c7e19346ffc6611bfd39fe11289289cfb00f403a4e7b8ce2037a73cc5371aa52136014802704b9212e017803104b9210e225844d10862134241884a8db3037c36c83f2904f11f44134e7780fa33b273ac085007239ce029864b8c96051a494c44b08a224a2738c0ef01bd39be2b38571089a113c1f783ed06ea0c02736c947127a16e44854e6b86f6155249cc32305e524a60d3816e916724a449c83db116539a60d782549ccf02cc732c03f19a9398e225844d1cc300bc01684a68b170bdc495411d8b1617fa08cc11d0232005a72fc4fb0b32333a65fccbf07e5079626184cb03c908460ab82109cbb0ed472dc3bb01c9396635f86de819319f433080c89caf06840c04e5582a205aa729c20d037a09ca718c57b1c61394604d80a306bd14c60498d608a5714c429584dc9c9f0ecc2024db78b46333a452c3b51b6d17c645284150be1151634a86028a87151426185429c9b13b41d2853a8e2311243884e4b8206038a5b1cb3d16c60acc5a74e49820a039a497c5a1125d0cf6203833c9c8f0b6422b4e458d5a1ce466744658b221192721c1a503e939062128d428d2f0664043805303e6345434b4e3f999e12f41304e3d8b761bac3824e3b8a161c8271cc4290c3138de2b483b90b9238d619282f286df1b341b74e338c46341a6bfc15102f9358e2ba8e251afe09e222cc7350e66195437584590b76056c6b14227844e0f226f4cde90e6538c624184569c5f082c068822c9c5b0edc6ce4e2b823e31f2714c4a10065389e05e80bb0aed1b1e004800106d2019417c86c70cb90d8e05480c886bb0d8c264835c8abb02342ae83909c4b08340de82789c470c2c16480c71c1e0b6a710c46702f1387e006805e9c3b023433f81468d27119c0bc82fb0d8e) (ReplayFast.packedGroup 6 0xecc20d8722844f119417882268be3106c2f8473989da1ce2648c3c907720bca25bc281096d322e14487dc990304443a945ed8af216f438a84b7991618d468184b70bd924fe34c87b2902b1794673454d861a1532407c42b1af5142627485088e1316246d94639850e047c13c85630c721c2222cc57b08b120262b18cf68607063c18147e7805212b23f2c4910e391f8e23f88608fab08146f8893e8e4310b439047ab8b623d2239cc3a50a8105560aa818483e70a240f946b98c4633aa31cc4c90bfd16fe27c85208b1f00ec33c45018c5214022a4c42b1e8514062168e3a853b02a46e541118a0216fc2c7854908320a7472f84ef0222107431c8d7b0fb118e62c785bf09de0a7472f86050fd90446088829d0b1e397c3f045018b7e0a742ce858f09de1402088c5bf0b1e152420c81110d721324640458f8b7e044408e858f0af61d222c7c7e30b7e04442ff84c30bf618bc08e87330d460a74102859d049208f40ba823f0e62322c39c86390dd61a742ee849b0b7a11ec18d818f01e61f543d580db0b1e38443f384731e6a1f923d5c7af1bbe1eaa3f1c58d0b7d1f76275862f0bf91f5613f826305820b0c25c821d015e022c32145bf8ea20a042df476985960bca36cc27f0ed114262848f2c8b1f111c399870d07623672234c47b1c8d099e2c88d48848f03cc36c40d98b2a0f1c1e582eb01b107ce2c785fa836b15f478441b39c620b641e340d981b200ca088c1b508d2152c0d9827d0b7e099c34c81110fba10742a441b584ce097c14541b384fa16fc13387e2822309f43988c8b199606d414e8da10e7218e4102859d097e1bac37b86a30b7e06cc13387e30492091c088823f047a0b04161808b03e51ac6124823e88d309f414e82050b3a12fc37586f70d4616fc0d982670faa09246488505047e08f43588e45199e0b0416181b50e62091c04584688d330ed46ce45b587da16d465e45bf8b3a15e47ad42678512099a280ce5f199e14143e8426789de3d7c2be827d053a08142ce84bf0dd61bdc35181b30b7e0924648823f047a1ac416082c301de022c13384bd036a333c3988469991611a46d042679996391435684fb0a021ce413385488b7f13bc7af857d04fa0a74102859d097e1bac37b86a3036620243988739191618e46d08ccb036a092412382c1058608fc11e808b08d302b40f9c147031619ec340866b0d1a1a640bc81f3090211a474a85be84cf10644108267102a10746bd880e866f0ed41ad4267876e0cdc1334f5d9eba08727afc29d040a092413e8c910d620b04161808b0b3a12fc351823d0dd616f411f80f309720f5424d818f063632fa7aec0c30795202672f8ccf0a0a20227adc2050d2b0a7434a4cd98992134429e44f18b6a1454239438388560e0a199c05b06660d82173c4f119b20b9c00b435b8b6a0fb2173c2e706b53d6605d80e89eaf06ac6584267853a081420684130832043c13386069be305dc35486a304790a7e71380e884cf323413341838346060a0d9c29f0a0e06cc6f84f5580c207a27a9c2e705ad3d46049807282bf02040af426585260992788cc45189616e46014c079846301a77ec4db082504060808f109c7f09ec2b586208e6f124417e44b98bb212e234acefd0d29100620e8737080101a669180688ab3321472f44bf8d5212fa25cc4b90ab21c3435684bf8e6638fa25cc4bf0971339e2878ce69e9f178428c8ce69c1300ac70443c1823e0f02796c4910a7d0e6627683991e593d3610382851e970a8c6a54f498a2211c27a3c093009116f62ce85bc9e8b143c15546a58cc61b4a258c2810bae0a3c10285a909621a942f64f43872e10fa7a0c59317851b4636880549a9b081c6a64f3f848608725e9c5b3085a36c22c9c59317a51b4636883909e7b05440bf4f3b836e056279cc2851b1d3b6e01c80851db52d9e15982bf16cd032605580f501913cde65d81469e6b12042cd85ba9683112479a4593856a2d02176c59305d938161478da089e713cc7024b5f85720afc5af4f358b4a1c32799c5110b6211ca798c42f1d2d3cbe1cb8f2d865a0d82148c76f05221d82795c0bf02453ca6016802703e93c9e0d581f4859b0b3419f4f258052009c12d4dc195f62f141fe8bc284ef06e413b4795881e10442ba84db04f10d663ca81770ec10d461a8835909b92ff61518dc097732ff45dc82bd16953c8e0d5825a9dd73bac13c4f218dae0e420adc47b02b6118a415c249048620aa78ec1ad03fd308e78e82b3056a2cfa60acc2315860f7460a4f1f8902217a78ecbc1056e2d4278dc0a303fd33fe0f08cff03d13c6600780729e2f0ad45184db7812a07fa6b2c2971b6d24be49783b3083a35943984f15820a038a789c1b9196d3c4605880e299f710b467d4c918b4632146488ccf097a340a6efc4830935091e39c86390e661a8c12382c301de08fa19dc3bf0676103224dc59d093532566ef822a874f0e9c64a40d181a204f2787c4831bd337a472f4f0d835e12b234ac2810bda1c7c64882930b46340c25e86949e170c8417f4e41877a3902162c50703da0b143044e3d9c7a148a34ac695199d24861d589209e1309142ce85ba9c53127c71447138aea1c4a16dc31505b5348607e8d20906303e44184e8581ea3a12267c0fd099d39162d18e449a3f02b468f44238076108a772c5991dc93b5e0418ed68d77))) (q (q (ReplayFast.packedGroup 6 0x1fc42b8844b0abe0f1c19189470a6a218c40188f48a6b11fc23e87f088ab0a3c3b842d3847622aa057c2d30f7e135c2b980af051a3bbc13d42d3851e02be22a82d30ace344422a80af0b163d8416985730abe242c479882b047208bc6c288b688ab02bc3f184550a920b4c31885351de2241a22ac56d0de611522a4c80b0a91162e2268451033e060222ac7e30ada115414545498b9618ca22ac0af1ec20b4c43640af8a9211543ea82a90ada02bc2c545cb85a63d7a22ac7e305a611ec7af847b08a902be3f187f90fc60b4c0578f5f08ab115426684c50c6614fc1d5863888ab0b4c2b384cd098a157c2e5853d08a902be2a4847b0faa1e842b6827d04861fdc23d85b70b02175c100856d04fa0b4c225826904861f5c45e89030fd6139464787270e4a195434e8da708ae08740578d2e9027114422780450fdf02cc00b47d5899a135c0f087d5123d1e8610987e3051615b22a4c5490f411f8e2b682890fc61fbc3178f648fdf112c3f5844d0fde0b4c3fa847d120e128c316890a90173d6c78e47e384861eca3eac44d08a2068c0c0456d8ada243c7b482a88adb15b43d9827f1ed21efa233c8a9116a119c457456d85a615cc2af8c828a93113422881c1030a15b4153854911d915b62b687d48faf11343f747d58ae6135c7778279089a11440e0818505a623ac379c2430b170a143d9456d889a15260bb87ee86bf22b411c88fa85a70d7c266844b089e1f341698d3508aa3934432802f05e511563f18946888b00bc75642d38f9a159c26685710ae615b422584c5089a1144227855f126a095c318891305e60f2c67e84451e5e115416987d5007a034c00b445582621522222c9130ace15c4226844f060211146c283ee888b0d7c2268913089e0c042c58923088a112c42e845510be21bc42c884f0402160c7b583b30b52368a22ac35f089a244c22783010b16112c3e6892311120b6422a88531092215423e84e11c0e160c379445588aa24ac17b87d688ab112c405847d08aa210417b88e490172174430886710ae381c10085811559115642e845508fa21c442d8f6b04022ab22c5c44b089a207c41288291016204c23e858a922700bc018825491eb246448b88f51102244c1a3851f1b79248e4918d5104ad248e2628e3c90d3248c4674865899a131469a8f230a791f8e432844b089a1fc43f188689bb7376c18d83191261376e6f0893a993b0c44187893a926b15c46ce4923918a119c46c48899cfe3d52111c10904451f362b8855f078d1ee63dc83f88ba706ac78d435f889611340d78ddb0b8e39e47318d531eb633c419382550ba608941af85730abe3274221435f89aa13141af8935124622241a287cc8ba7376c0d78e791cc63d6c67885710ba53da626b85731ed139e67b68e791bb6171c7b9809f08853dce7b68e791bb6171c714810b08853db6225844f1bb6127c2e384cd0e720bcc2b881af098a15041d68cb10ba539e6225844d064e39e26edc44d035e112c6ed84a89de3112c2268f6d0fd535462b9844b08a20a246f747f7889611343fb87eb0fde35446474d5d910e22d473a88c09aa335746a8459b8b363bc20bfc1a302fd2ab655687249ee304cc1e54f6f91d6119c47e4d6786aa0bca31cc4cd0ae2112c227855f0c72359a7b6c7f708fe1fba7b5cc8f05061eca679c5710abe33cc08483ca924b24946474f699dde09e27b3c131024a34f267ec451089e33f27b2c4c50abe17e27adc44b089a00ac01484a690cb11344324cfd823233f278fc12d01a604dc69e486d8ae6157c7ad486590ca120c23e886c90cb112c2268f1f10c93d8e2b3857108720fa27b0c44b08a2379a40cc8d91032231a7afc5670abe173a7adc0db045d3d562b8855f07953c1e0008f069e9311fc4a34f43876a0fc279ac4cb09a614f2758c42d0c392dfe5fb8c53056e2dfa71ec62d1a0d088e11182549bd316ac3138e38905b130c75845238af2138c27d85990a4620b415682af1c7920b6291857909c613ec2cc8e5f1bd220b439a452389c615e429181da9e5b0d1c1b58df49e5703cc33c4b4182ea3d52558c1051b752ab61d98b408fab0cb41cb83848c170a1435b45a5955a184c55844bd897a182a235c5a508d5101e2b484070c31169e2d387d488e7113422584a885a311e423982d11e1508c60d4816c841b08340de827a845b1654118822d034e3652235c50308d53bfe14a8efe9dfb18a46694e478c521a0a2f6c2810bd916ee0f8863e8a4713ec2cc87270e4a1c7c37786eb190a148c2dd82b31cbd20b63778e468dc70a0441643ff8dc60ffa303c5990c0d182608f8efd1a99181e1408c8f0e3e321414986068aa3182430384bd0aa13c261d284428f2711f43c94eb581460eba2dfc47d0b7d14b629684dc9c8f0ae42914e4589a6188240ac4ed1029180e282841f0c05218e240847d10c538ee2d584989c673a847954e31813e07fa6f8cdc50d15377e02281229b970d541e44db3874a0d72315c3271d690b163168cea836b13ac31581b485330a641624da18c62126266fc5b319bd364e2d986230c32130c719468583121a1210dc03700c506d62c285f882b715f434e86eb0436056c0da4d8d856e303a062c0f90156031231cc4ed074a14fa1e0c3c10c7135ee2ca82309a93090467b4d0381123a6a67bc28519cf036c665c5951b251c8e0dc8d8c88cb) (ReplayFast.packedGroup 6 0x75c0fa40d98ae2112c262844f0abe0bcc1e5833301a63352058c5670ae2112c262844d089e157c65e831d0e2e0e0417983ed07960ccc3d040578f9a11341c98057016203642098299063a128c1fa44139eaa10ec1fa80db12250a6614c843b07e90a6620984511eaa04cc098844b126a05c42b3855f0b9e3da426285ff099a113c18483230a7e0a6410a80d308723d8c00b8101006a1fdc47a88451086374c23f8846882711440498f550266112c49a817108760fd401884131baa07fc2b68629052e02ba209c1330126041c0988935098a157c2ff8cfd09aa11442278031064607d40ff836101a6005c03780e108723d8c31487f7100a201c057880d0a8e204214cc5670abe173c26684c51bb614fc08c893b1282241c49988f7110e03fc0cb808f068e1bd2111c03d008a05020bcc93b1182033c45a4119889a205c32085350906208206cc6cf00ad033e056824681631f3402b854900ae10ec1c940578f9a0e4c08c888d1eaa112c2278057064a0bcc26a84c508a203641b08091007a005c05880cf114e33c40d781a3119208e446240d9889e112c02b88d3064a0bcc1a0844d0ff214cc2518c9b0da221e425388cf1192231c0c3830f01fe1e3202bc2230646025c02b8f551eae1f8c46c40578ae2157c1e587f910f2231c04380d911b21134251844b089e0c8c179834111aa025c461819509aa15c440980571176104c464803902120154654864d118a21a4347814f02f21f7c0e083fd1e0a235a111c8d901b2230c0ca84cd098a113422888d106323d544698223118e206429f880b011e0a646d588a7016233543f68e57089613142278869063a0ccc1794299811e1b4c46a80d3072a33541a3803d10f1088e7aa88d108a2113c3b888c50446022443c803d002e02c445382990472232214ccf55089e11444688223011221e401e80170162229c46980d911861dc4462814f012a236418c81ab19620c7446783db0605088e06c8771118a02547aa881309ae15cc228844f053221e401e80170162229c11d8239119a23240eb81ab0212088c79181fd04f21894154429991a6236446883191186065414c8ced0dbe19140ae88c88c8b236418c88c3032a231414c86450d22053c0d58cb1063a233c71081c103e90a66462814f11a6236407f88c9035632c418e88cf10d20bac45d803900a213542b8844d11aa104c1a3883300aa036c09f83fd19e6189c326827d0c6202bc347883505323882405c8c911b2159c2af85b90b9e202a06cc8891192236406c85670abe234c2e785b91ec2202e26684c5103214fc3f840d98ae2112c2278323012e0bcc3f181a701b224a23f1c05711911e3604386f480af112c227832305e60d043fc88790ae2157c46983cb102622ec01c80570c9a349c0ae439382320e4c46d46e3835e32c2251c37919790e4e3e683930946152619283f487271f342a4843d113634d41c983f508560e0449a884b1a6a1314266853b1cda24b449e8947108a0f6c6e788b68c831134413881687eb13542b8844b098a113c2af83f48a9334d43e685490ae2112c262844d089e157c19187f905e60f2c7978437197a1e3408087f7106e20e47a4883a8a9315c4225844d089e157c1b28cbd0a920c8c17983cb1136204c63e83650ace133421b878d0c3202bc496893d128a0f5c20f87808a930d941c9c4d50ae2112c262844f0abe0e4c1fac2f3079604c41b043939136052c2aa8073006a131426683250a7634d4184803102963d942268f550266036c7b4884b03fe39b447a85491ba621aa08cc7cd02320e4c1fa447392660da4495429d81da0a721fac44d06ca32f4467836911a2112c227832305e60d043fc88791dba19342b8855f0796349c3fc887900fa0c8c225845101b6234c1878641114e0f6c6d580f3030e0fd40b785b7118611cc0ca88d88c83034c06b8061112a34f208cc7cd0896113422781190726233c65e831d05e60e5c225844f063a0bcc1a085710abe234446983170dc60f2c733864111751b8e26a84c506c1046603087cd02321b3c371477d82ba24c2397c0ed1c3119e61fe83dd0cf11b46225844d0da1128e225844f064a0bcc1d2844b064a159c226855f0946354c21d85cc8dc7112c22788d106461fe41798879068237d2368c5370e5d04661c9811911a90e4e03086ce85eb060445c411985ea018418687cd07260464367cf5501a63d9a08cc8bb0232020c43c8037068e1b4208cc4d5099a01841c58385098a157c09785ff02321df232ec5670ae2184c1f7843282331f8c453812b113e1354266806107160e140418451089e046432e84150d161a941c8465d825e232c77786e2872715c426a810f082600ec17a84cd00c20e2c1c2830d0106112c227855f0d9e0d04179832507963a7432e86d707261de420a844b098a11342af8f1f01a617fc7b3883d107e11f446c46cf861a020c1c886cf1a463b622bfc4e50afe23c2320c083089a32f41b283910c821b3a401c3db048d1fe6225844f0646359a3fbc8b30fee0f5c1ec88ae8fef249c1ee88b08fd7040c6dd47e3817239923ebcdf700a51f561ed8d1e8f4302c466a4771833e075435347278072021c02946f383c60a9231cc34700b1172e1e980e68b17000c0294215920e23a410a89188adb238c487821511f5133e4708903112223fc0ca8369099d152618484c51a0e)) (q (ReplayFast.packedGroup 6 0x201e1ed80a910611a3e101827f0b021a3a26bc58909ae13320abc1570301201666484c91d651ffe18b83f889ff025401944fd89fa256c0438a5889fb022404789588347068c01944f989fe13f427c87fe8fbf0e7c1cd80328f8f2c1c58e851f164508f62d1823c8e231f043e387110f851e6e05580a9152d169e3ef85a70f350826104816c8f9b11ec3e64261840609fc13047fb80ae15da373c7fb1b390dbe1b786e6900306a40d7822e8ff70a146b147f984060e4a131c293199e323413147f7810e33b23f6c0891d6d159603e856504351f8e0d2822a8f9b16b42e447a1898618623c6c19d1e790b9e1aa805b05cd1df62d78da08b9b162431385ab0b991dc619183ae8dbf0a1436f47698ad236722f1c71119ae178a312c10f1d65150600a815306a20bca089c0ad022514264178726816303cc0584495824a04a43b8809f0142024c3b4849505560aa4138845103c632bc2848c98892b1da43b8809f0142024c014802b0c4a150c2a0849509961df42288379054a08246e8477d8ed218942a084ed0a8638ec118801505e60f223b8c1290ee216543188e110b911dc62ca8e2904a632b4665856b055218942e647698a163d12026c04d067d1b7e7b486de853f15c42b4856f0ac20a7a391c0f307b60da40304119810a0462358c59d0d61048602581208d9f179439140af8c1a02ba22ac29708a90b4626882d08b4f0a6c2d3457b8af61b3a1bcc595193d0d8e07683628673025c1bc404f8672013a38bc07f13391bf62d98eb0843701f410d46df8b2a362a369c5951c5d08ae2ca822a8da304242e844598b2a1162181c311060512ce2ca84b28b272d9c2c946cf8b323c3a362c6310ba100962b08e36800b0d142ea864d00aa001401241cb811a072a1eec0ed01520f7417c8e7a8d4f1d4434ac2810e7d1a465b082b518051a3e2d086948cbb0a1c08e464b876a1332322c44302620f22090c1bd024108be2ca822e8c8303f40a343e7820a038407383e71c4d125e24b89368bff0c446e4457380fe075a2b6c07f1a49159e4cd89b50b7226c217cc65b0d8a019400282f88abf02a474a42dd85920c2c16e437986f201ca2a4c24d019914fe1da85af07d114d601580290955135e2b485c91dda06bc6bc44d581aa052409d44cf88421e02266c5890795131619183c888ff16bc68741bb83762db41598b5883770afc6c640df82062252037c0f301bd013e0dd806f009d11f62c2847b08fa17242d687ba804b0d14189802488e716ac313881c88cf161431685fa88a3165437e444f81fe32fa226c36d1be9112e2d684950827162431885c887eb14142a24393888e34a21c2c4e30bdd0d7e07d8a6885eb00dc03e87d704350b4e18e876883ab07540fe42a187b2033a14cc3971971046668a8661023109166e28eb683af02ac74241cb861a33b20bcc31119d905c6770863e82df02546a241199e0e015206cc0ab0c85034e0d78cf080c30c5c1c88d1307e5015e3e68061064a015c3fc80d880af15c42af83cb01a6035c07087cd00c20c94225844f05e6131426a83610232015c36881d7068205bc3258058823301843e68325098a112c22782f309aa0d842b8855f0796035c3e683250da221f402b81191e3e0af4440411980ae1f3419286d110fa025c67881af057e21fa030c5710abe0f2c06b80d301c201842b88d9d0896114408c817100ae01fc22687cd064639bc38b817902de1fe40e58887110a21d4441887b07b6065465f41cb8f9a015c03f844b089e0c8c1798341089a114476e864d0baa061c17a4119889a1f3403083231cde1c5c2b8855f0796034c06b8d9d0ff2015c22584510396204c0b8811883971f343fc83230ae2157c1e5844d1cde1c5c0bc82451a7a015c04287cd0646025c019818703950916439888510ea220c40983db019e21da0ebc08b010a21f20e5c16f1d9505e664e8927063624aa0b7c0fd01de22c208cc899112e223c439888b11260c6c07e8195010a02c61ed8cbe80c31f3406c80610ae2367448940af8c263cc42aa40618f9a04640588057028a02bc0308442823300c406c40b18ae2112c2288d9d02dd02be02b80b10232376c057889902f22242057cf5500ae02c408c8ddb03ae072c05788bf1182066c10acced0dbe0572057cddb00ae04640588f5503ae072c057812d042a066c67686df0576057448a41cb91fe241448388bd11c20654095863f10fe345476f411981fa03ec48140af9eaa015c05885670abe173c6ed87cd099a135422584c5089e075c0e5812d025624d41b082f3063a0e1405787a708e604640ca851d19da091436f84cf06d21df2122c911057623f2057c8e7015e23920ebc0571a4a051c0e0868119da061c35388b88397230445e817983363b2a058c08d103502be1b487a680c33d5440987cd01b200c40588cfd00ae15c42268451089e367406980171b0a060401e80611aba1334262853f0ace157c2e7857107de09143fb80af0c26197403782aa80c3051401880611baa02be2b3855f0b9e05e412480ae82f323ac16988fa815f11340578243104502be477846707b608dc48e40618ace15cc2b883ef006200ac2af85cf1bb6135c0eb827b02f210fc20c8061015e072c03782450c5210ca122c119108a210c1228f6e8397382440087fb0c523202057c1eb0382382431480af0b460a841af81ca83af) (q (ReplayFast.packedGroup 6 0x14746ce83c907720c8c263877105e601ec04e84530fee20f442880cd0cca21845968aaf02c625fa430c851033205e45b88855154d1fde1c5885d0332212443087f7086a218a3fbc84f10920664432886912ba1fdc7644869816232fc1ec8a7a90cb285450d85ff1d91217e34c885f009d0bd60e382f490bf041472d8d9c90b70c4439743a1809e1a641d080db10b604ec558871d068216543698221050a084c7168d9d079a0eec42f81f110ca06644348851019a19940bc8b71154e3a445944869833203d406686650e92193c0bc84851b6a1cbc4b4486590d22cb45578b7316f20644432486981ea03340f786650c9e36d4433c9af134a25b4432c30f0e5d217e42f808b010e255242fc85d109206641a0838b10c2213c42f486394fe288c0588a8a90c3077450980b11469217e0918035028e19f43408d1500aa25744ab8e9112a5217651f8a21151229f4524808b109e0c3c1ed8191197d216e06d8dca8f373a1415b879a90b301d479d81fa90af0074429485586361cba22fc45f002e05446bd485390a203343328ced0fee02044a4485181f203b4555484f81de03f450f484986360c4453c4845938600dc4af458799562de45b9830f0b0d20965168a23151629fc46f89c48f3b278404085868da7036c02780d90876042c2ca8e111b3a17242ba8d5b1af5036606d8143027a00fc064c6930791013e2ca80db00ae0364027851f03d61a640648c211202299c3698d9d087215a460d882510162b041ec8e868da7013c28f80d9169e350406d8a6701ea084c3ce40c98d32165406d805701b2013c064843b086e24345368e11184e30ac405831b1596085605483d91a65032606c80db0426147406486d3042a2d64536883d81ea1e7679b80cc842b036428e804f01921b4c06d813b042a0a242ca8057033233dc1098e2d1c2236741e485cf0ade15d41dc8633045e0d4c41e879d108a2d44423c0f906363a02422c0f51bfe3b123ceca33056e1e74532483d92ee0adc4cb879d8c2238ca369c08b010e25da064c21501b6084c09784f316b229b4589808b019113ce14480db0b2a38446ce856f0aea0ee4279822e842b036c10a81428d8f147c0f589ad0e4e1f1a06cc6c701b2013c369879d01ee084c06686690dc20574332864f0a3e36742ba89a91b5a021c094885116311e76363813510811b4e07b8213019a19a4370815d0cca193c21d8d9d0aea36b409a812913621c9c59046c781b203dc10980cd0cd21b8415f804f0a3e05745ba80d901ee084c06686690dc2013c0ae86650c9e0afc06d851d0d8e36741e4897d0aea0ee41918087045e1b4c17981670e2f014c01a81fa8da7021c1a080588d8f036c2ca8215051236742b785750ad20ee41178b7b09e7027402b83c90b9e0d541a986330ee2145c021421581b616546d6813d0aea00fc34983ce83bf13cc08e8e0081b30afc027851f01b607740f880d883bb28e4545843b150103660cc80ff06360852027c0db0426013c0ef8b5714d6022c07a80cd0cc219f40f681ef056e303406c86c71591036606d8a6b01ea084c06686650c9e197c691808b1212241c41e8b110e4e1c5c4cc8a01012200f465c80711dee07741a88e031822307c18980d883bf1b4c027884503da07c406d82bf147e0acc5b58cf716fa077c578868b0cbe348c15f82b316d61e74423823916651e7615385cd04921e720efc68b0cca193c097897f00a6016401a8037068e08e44f08b771666077c04b8070908f07040ef89e101022672422c04f057e20e4557483d8d32337241cc699053e367241bc56d13851b4e02786d316ae0af460046d396be013e06d8213009e29ac42081350252266458880e1810e20da027c0e1032e20e406d8841026a04a436981f10e5e0c246ce85750ad20ee41da822f1982054464c8d7f03f611c402782fe8da7257c5158a8d010e2a44369883b88722a3a369c0ad1be5038667b80db0b2a084c41d80e101ee0334332864f0da604d4094883d108725b43938a9a8da71b4c15c8ace81c3228445180e1144120ee159883d15a520e606d8839107629ac34586650c9e210409a812913321c9c58848419b5a20fe2ba8d9c907720e441d81f1057208e45d481350252261457c8039103d20ee41c80db0472293a41cc0db107220f4510483999ee084c41f8839107520fe0f8821301ee0ae406686650c9e20f45678135025225b44288a9a907b040c41a483b8b2a241c4848c0d1592038608182a901ce03842d98e2690730abc0f88c01026a04a44cc8b11106f2144055864d0cc6032a369c6990da6392a41ac69901cd161e51f872f155d11862c3846090670d0c71142c986260b24360483196aa2d0c15c8b5c905f20bc418819903162e92418c82f1732063c5e3482f831a066c0cb8b9e9057380c02f440989ba102471942dd9c1e0b72414c9cd026e26da413c19f02f920965e28c1d0a3e30a2411c039006e273a410c0ef01da28c240fcdf100a5206e07b86428b170db42c5481993e60da45f1461f885e187a40bc441087a18ae08580a10c55162e03e83dc82c70d8c332864f0d1205940b1801b0b15204e18d819b0b7236fa361c5630aea0f1a31ec0f901fa03fc519448188ba396474f42fb87b603cc044863d1b7e34fc361848105f520460498e8d07023c62406c45d195d0f3617f84c707720f32405ce271c95) (ReplayFast.packedGroup 6 0x2eca2a5c0a9087234cc1ed83d918d111de054872f1d360c3463142e1811e2a6c57080ab05c10f4618e80328743016406d8a21151228ac18b82a11075079e001800701b6084c58d8a850156032c332864f03ce1c9c4d541e783e2001c027806900b22b7409a80990216036c5428d9d1c220f246368575076a35ec0f3872f03162ec41c4cca902a20bbc6f741e786120c3c6548ea318c10166085883480070164001851f00d2013c0858835024e04a400380db1b3a38441e483b907760ed40f8819904260774345872f0cca0c6c188864f135231740298ea3006a117a0eecadb108e25aa02cc0030332147c034804f021620d400381eb01b6049c4ad8a1d09fa04a46ce8e1107922a041dc83bb076a0c6c6d5864d00a600d422f8ea303b9000e027800700d2000c0478389021620d4093812901b6084c6ce839f07720eec332864f03ce02a402c89af05c307bc74d4059811e207c02c8035068e0e3c22f872f03162ed20f3c08f03cd000e1c481270252042c06d8595042626ac6388835010e2b74345881f0cca00d400180370c9e1a241e88a0d00b22e5c0498349034e00cc62c830907960b8439783bb08be062c5d84389824e042c0f580db09fa257c5468a85068e016432686531a4e1b5c41a8a21043f036c6ce83c915120ed4079831707e60e441ed8365098e29f20f3c96d0c722b920efc1a71af5072e02b8e2682c70c740198ddf014905160f8872e80d338b4003804f03d6036c109851d0d32384421f84431b3a0f241dc83bb00d2147c0cc8163156205140a18289050a377c05281df02ca3a8c0ee81cb196a214a0eec84903b9077e0cc81eb04260c2418e81dd0396214a0eec4fd150228740588a7682c736741dd80db079210fc34c813d04423c540cc816303962aa465a8b7515de1cbc747808107b627747418b6e8397084c1d04163946e2a04523884f143a022c7488ec8828b04bc01f8ab108be3a8c0b181450332022c15e8c3f10aa2b320b1ca37057a29ba0a2caa916de32d45ba80a907b634ca034cd9d0776036c1e48007088610fc70886991c5a013c0f582130a3a087c0a2814302760a2414282211562377c05281630396059475181dd00d1072e109831d107a21720b2cca90342165401382530c6610bc3078613079a351423881e71b3d0516003821f1b3a0eec1dc80db0792384434c804f0426051411086b7007e117c7518ab10b0e05941cf80f50cca07bc15e8c41039630ea0b2c2bd14e10566110856f00ae009c12981fb03be18cc0b3860f0a810516003821f1b3a0eec2ba856f01b60f2402b86990a3a35ec144812f028a00ac0178031063a0bbc17580e509ea017c0b28043001a330c0ee41459b3a15d406d8d7b025e0a24003821f07760f24221843f1c221a64027851d028a05640728ea303ba059210fc08b011e2dda0eec213107a161a0b2ca85147e28ac5108a8914fa023c3ea41598a3a036c02780070d32384421f84431b3a15d46bd8289025e05141dd8213195201ec04880e502b220f40b1ccb5165a06443ce4159947e28ac4e1884f03da15b20a2c1eb0b2a084c0168253020a18cc21780af0c1e184c1e6847103ce367c0a2839f0cbe348c0ee819102b20074045879c82b31e6c2c34145947e0adc53a40078da6001c6ce83b501b638441e480a1009e042c1918ca91d460eec0728129026a051410f822107161654109843b086e17240b1816506c6199432781f103320c8c65483b51d4611dc1dd80e50772165428e838902b2152a1b1c0cd06c603e4571454b864614742a5877105e620b4231454b8e3a0e6e3a484830f250e264b7885b134d05961918ca907760ed407282130a3a0e7c332868902ca021c4c08dd71309059610983bb06460ed4072839f0cca193c2ca8ca91d460ee40b28033030e0e240acc39b072e0bcc23184cb02b21c5a1cdc3af10b20d0401a8054871325b44d789a5071202c20b2c39f0cca1a2432f8d2307360d040ee82f30322114c0b2439f819a0d8c07c8ae08737197c3328d230c9e077402c819110cd0e264d7830f134907764f18af502be2e0a0b1c069109207745118a4b12c2294407980870d0901a65108a8912be29245278a7d01e6021c1878684803702040438948800f058c1cd83970a961a6402786d304420a1406d82131b3a0f241dc83bb05e6114c78a838902760e7c03483a1000e006c42b400790a203343328689000e06643fb872f063625f40108b2a8fef059454e406980d228bc5098a3912aa28fc0ca8165063603cc0438ddc873f0eec6ef4069909e022c1b287f706ea0e7c0cc882500d226fc4e0831b07b232fa034c84f0116051c0f680690cf520964278a1f0faf051c18d8cee873f022c4af89c3108a1f5c7574389809e1a640b1839f073636741dd8f150da608842ca80db07920e5c1dc82f308c6132426184531c220d9413e8213025e017c65c8e1f006a0e241d08851019a197c3328d230d1220940cc8829010205944ea482986ca01944ef89c71d222752412caf113c202046f243a1811620f21c4c3891482284c5128a39147e10d4056831b048e0f6451e438986ca022c42783891d4606840be81c107422094764865b8cb6019c4df8e9113752096414856d14210e8641b8a2a87130d941c484351049001e5968aaf12fe0644003872e82c7217c1d08699009e1b4c11080db0426))))) (q (q (q (ReplayFast.packedGroup 6 0xeec71680590006048c02281e48903138c29287030c6a323c3a44397996a275c4ba8b251ced07961a08e11079216541098481087e0e5c1e681e48903084c21a81651d4611dc066865f0cc219ac33e834d028e023403f89ea88ef296c52c84fd142e26f43918a5683cb0794066865f0cc219ac33e834d08bb051c226c08500fe252a1a6cb3f1542157c59d41e594be25644de844d14ad016e5298f1714a9014628e84a5004e00bc1448633050a09f406d83c905b2384402c80030b2a0144097822704820884082805b1972380423184c309be079421f862107160a3416086b50d961bbc29284bb069a1d020f2c4350c26079422e41b794b621244018a5680b71474252863301b60f246ce856f00ae000c1aa805b087e07ec309860f015e0d440db845d8712079c1d0c28f052a1d521cfca17154215cc4e4438995d6289c57f8a930b3e3a920accb4514c227c42b98b0481c336742ba80db0792050c09e8d7b007e038402ec05d00560bac69c405d877200cc0fd805d02ce0bca070c0db027a050c01f8d9d0aea35ec6d680d9079200bc0ac843e80b30164001851d01c2171c0d78253071238c406d864b1b3a0eec07285b704262fc4531836301f219a4370814b07f2328c1878be28713036c02c864b01c2094c6ce83bb01ca0f242e385b70006084c28e83a103ee016407081af0a3a084c06d80030b8e094c1e48d9d07760c942ba856f1c5a015c1cf828507110e865f88b4714c603f41b181dd0cd21b8406987ff012e2fb21c4c4430ba60c041c481dc81c3036c6ce83c90aea0c9440080c501c108c657d8b0115ee289c57f8a9312e206340548d02818b052406240e181b636742ba822f079211741188153001a0c94400851d094e0ee474f83bb0ade38b467b805701c207dc1138033074e017405283899bbe04ea113c0db107204320f3ca55167215cc4f44145856a2bea070c51506a2048c09d4059828a06bc6ca80e1028a016428e8d9d050a036c1c483b9035e0f2422183251c3612b411381e681c3147406d814501c20e260d784c10791038602c82890a3a18cc28882851b3a0edc2b4856f028a06bc2ca80db00ae0f240708325027612b422d8e3280b3147402c414581b614746ce8575028a08ba194ca4d039226f20f8cbc9168e0ad45ec41dd93e62d1c531807f107900865f18a63157a3aa45fc400793e62d1c5318573160d000e0f8800301b6001c1e483250042052c26b4007800e000c0f880db07920e246ce83b5077215c42b78e2d0b86094c0d78241004207cc2ca851d074209f414284810f3e077416c847b08860e2c23b83a709ee144427185210e0a1c0c37b86c90e220ca42d387b689030e841428007000607c406d83c9071236741dc85710ade38b42e18253035e00842ca8519088611de1928e1b060238cc09d43a1800e000c0f880db079236742ba8253035e034c0a18d7b00ba12021cfc32501b6050c6bd845d1aa637bc28a85408713000c00381f11b3a0ed47168253035e008422084430fbe10ca180c09d00650b8619282cb05a6124c18041f18006001c0d78d9501b60f24001851d000e0c94786845b00b2089c14281af0982367401081e781b60f241db85710ad215bc2ca84431e4a1dc42898e33008604ea0eec5171b7101a60f58d3b057a0ae45ac402181b6147400180070b8e01a41448633050a06bc0108e2d0792384419284c11e1a116c288859501b6015c2f08e3309aa04ec062c14b006501a628e800300d2001e00180db0a3a001c06285cd028b19441e440c581b620fc117400790820a2467b800308f607ac06d851d1b3a0f242ba8325045e200422e8caf02da129c0a980070a2a3472003c51d000d0086001851d0042171c06282890c6603862f080db00ae06bc1e4832509823c34288822708b63c9402140c58006008428e80698b8e016606d8d9d079215d43288d7a804321041448020809f07b439d402181b6015c0018d9d079215bc2ba8801045e11ec28e845d064a05b425385410a2a001e3cf84b30e91000e0f580db0426001c00180210f8e013c02c851f150e02ac06586650c9e1b1a02cc213136a0384548404f809e147c06d8021000e2a1c0cc800303d61f1c1098c6f063607c4062404f8426036c00380211522000c0f587c70156032c33486e100d2026409a804f021636741e485751af6069c1e8885f18ea31e46358ae901f20c5c761402180b2079c034804f0006001c06d8213028208846ce83890332147c0ee82e1028a0c6c24289a900422e52170c19903d613f4514895b15020c6c079850883bb066450e896b010e077202cc0db00d2013c02c8099026a079c0cc851f0006042c0038d9d079215d46bd81a707a20b841cf80ed0d1619941d08c5d03e205e21d0c68b0cd21b84076831b08720fcc1ed83d918bd0e7e09a809901b636742ba8d7b034e042c1e483d114522a04424843905422a0a170c0db0332147c0018007143a2a6456d80f90636383433085ba83df34540f7863e83cf0b840f38069009e000c06d8213028208846ce8389011e0e841cf86650c9e210c23b872f03222bd4393898088ef0c5c1c789af0fda2c7a1d0c08f12be2a345108a4915120d1c0c880f3062e1bd21c4c10b1cb90b8602780690006079c1d08059013204d4047810b01b636741e485751af6069c1e882e108ee008c0c5854b0712) (ReplayFast.packedGroup 6 0x77c0a583d1031210e40bc41899dba06245f58ab717ca2fa45ee831b0b1503660ee83c914b6296452e89bd01b20c5c1a38edf063a0f3432983651e41077e4f689eb13e2272418b80f90e5e12343ff406792b226444c5898d00ce06dc18c80f9091a1ee20eec07d011227aa0c4cedf071a0e3c55d8bdf07ba2fca0b2c51d000e0034718815900b2165406d80570006084c09486990292052c6ce83c91c2215bc1e8880b01b206dc332864f02c606244e889eb13de0d1c0b241898cbe19ac03e8189156e2f942af8bdc82c7264c21c8162836f1a2c06680f91571062601b86650c9e015432f8d231dbe0e346f28b02801b001c00680cb006201642ca80db00ae000c34c843b086e3674708856f0aea0ee440581b7045e06740c4413d94b6289c50b8a61027a297a0dbc03103420626060802082c725c44c8898d131e259409ec31b0541032e06d805d907e0172006c13d030e056400380590b2a036c02b8003042614741448285025236741e48e110ade15d41dc83b500ba202c0338189001a1f1c53180ab019619943278178801b061c02e80670062165410984390c66180400681630156032c332864f02ca0d04179816908c608bc26184cb03421bcc31041898b2a09442e7406780ce25620bcc9f317da3b7c5fb41659dba1fb44f54067929626444c589650106019a0b1c9d1160a2a4c57f897100fa019a0acc14f000e026409a80db029236741e4857500660bbc1758e1f1bdd053e0038135027b20fc02840eb81d60214046898a81d725d40448b3c81cb11344eb807d12e9038607080e50112020c4a440e592f601f44ee40e1810a023403f894e80830104529409b977e0ad45e7409187fa105a035cbeb02f22f72033c3190e5d01965e382b517ad010615a8a54807f03bc2b2403d81f603bc50c400d944e297452c89bd0846297a003c0590006147400380db1c2216542e7825104a600fc11082851b3a0ed41dd80e50b9216dc1e48e2d04261c24006803d0276377c072806502c603640a78041164e2d12032c0e5086a01940a78b3f15422d0c1ec829c80cb285c4108484807b0f24035812f007a024465c805b85d600ca01ec2a9071211540f3400d84420a146ce83b5077638b406d821303ee3c6c0ff80951e06070421f807b027610cc0918365006a003441e8cb510a2033432f86691a461b8403383f913bd003606d800d12aa28dc4dc8ed71475003606d884f028e19ec340800d1a46196c03289b6801b1a0436a867f1a4e036c5428a2112be2a341a3821e800f036c6ce8575001a017402883c90006084c01e84430882001c09d8ed303b9001e0978006807b36742ba800d00a20a1414483bb01b638b402c80030a3a18cc01e813b1bbe036c28e800300b200346ce857500a20a24319803d02760174142827d030e00b41da83bb077215bc1e48e2d00ae084c07181230096038421f805b0342026c30886f28137036c00180591b3a15d4006805d0a3a01441448633007a00b41da83bb01c6015c71683c91c2215bc1dc827d050a04ec0918213030e038421f805b04420684751809b005200c4798814f075e21440f2409b8136298202dc38b0a3a18cc02e8213045e05a41a98ea109ee184428c848100b6053c1488b3881c310d421784c70082036652e8a5912b20d1c23b4041829e32d44eb8aa11bc61cba01ec0db07920104057803d0d2610fa020cd9d0aea014409780db00ba0a140168029076a0eec70883c90426056407180d9087e1a4c1aa84f300821dc40d08e970a2e1bca06cc435085e131c1c4839f104202b40db80cb0cbe1984335867d069a051c2b9808d13d501760d281ab045d014606d81df1b5900fe6ce857501b60f240a1813d1af600fc02e400d80a200346ce83bb01b60f2471680030426147422180d900d60a1409d8f1b1bbe0772028c00d0006036c109851d00a212945a38a631326021441e409b949a290c52d8959142e28c452b884903120214058405181b60f24001851d00a204bc252800788861a4c01e800680a303ac6ce85750006036c109851d01b236b46bd81051df62d1c5318bed06c6198c70e400d9b3a0ed41dd80db079238b402c8003042614740708289050a18cc028800d013604ec6ef80db0426000c02c83c91b3a0eec1da851d01c20a243198051001a026c09d8285077215d42b78e111c5a165402b80e30246012c0b2843f014a183c2048033044f0bbc17584f482cb14743198435064600cc03d825b0b2a084c11783531c66184402d814f167e2a845a28b35168621441ec8812829f03d40668cbb08b9026e097806b087e184c21780e3098e02bc0ac838903ce0e7c05681b70196197c11b866b04b62ef42af8bc080d70c8c180400d850a036c6ce83b5077615bc7088e2d0b2a015c0fb8f1b03fe025428c843f0056026c309842f02760f3471981230f56132c006818103d1014628e805901c20a2431982851b3a0ed41dd83b901b638441e48e2d00061654109802f004e03ac25280510276089c110810503ca0bcc22984630986048c01a8045029e10fc31084850ee20a9406683650382197c3308d230cfa01ac22e89d6829f084c21a81650c26053c06686650cc20e5c33e845c829f29345218a5512b226f4194814f03123432242ca611486297c52d8959142e28c40ca831b07b2021465f41e581b604ec28e8d9d076a)) (q (ReplayFast.packedGroup 6 0xc3c058448186860e5223cc3e501cd11de0d4822a88d70c6c6d5445d8ce201ba11bc5270a5901a6034823708b90e2627484ed1bd624e42a1424383f60f2a027c04f0e990776121814c81f72eb40ee8ad481e303ec1c480f116a1044639f875302221d3a1a8c05706a1118e78d80311d69117611d8ba68387070c5ec8ba1039227ca0c2c18502f9116626588dc830b125c0c24455861e0c5462b4319862e0c6461243ed87de0b4c1e3417f88de05fa0b2c165130d0ea60848ea6871b156c2b083ec81ef0ea42378534803f007c31e80f681f703f41c640f796a203dc07d8a38889b0edc1e5435186a20f220a2c14515d9026e04d8bbe860f342c1834361874a13b41b043718a060bdc36686f906e22d04235442389d618bc2fc43d5851e15e410283d50bd905ee28a817b08f10f5625884b707aa1a84358441787623d72204c2431dfd0fc66228ad107b231221eec1b903e90f362d482050e190e1631b872907090aee3488c36832b0aec41841918992134429d405d80ba06545c78191178d0aee15d8bff057e2f2a033caa300ce2a82040c1970102206a1d4c3211d26068a0cac1990329095606b80db04a908ce34582950466197a1d1cc9107e10e7e1a680030f2e0a043b6434d9ba60d321cbc039007625420a2c397056e05121cbcafd057e2c221c7c3c90646366a19ccc0718462d9415f8bd0857b0ce40078ed085770af415d8bc4855b17142e1857683130ab45ad8189169106ce39a8655090611642ba81b2871b03cc1c642cf859e24e21c6c0ff15450e2607d80ef15850e1e5988b7086c715a41e3435f80561f9a078c0f115550d4e2ee87f8869b1b643b7421b84a6086a19ac5610ad2172215cce290b910abe1d483a300650ab615c82af055a2cd215ccbb905722ce2021c09d00850cce294833282d3164c0b48b52866714bc26e4329813a20aa148c4ed06660a4218ec335070d086e128803283b313943a441cf9dba37dc10d41c7839e076426e41c39a62070c0e389e48607271c0e28a9e8467348c10d4195832a066c417823317090c0668a8ebc84d703d4135401f81ea007a177c62d08810ad620f84ce80bb065c02e42b3865e3d4a14ec0f3197d0a462ba880882e302140b8426b810a22720f8c5e51dd106ee0dd81f084b71794135424586223b2a11acd55051508c6044824482c7058c5e28c0b056e2d5202dc05b169d08be15a82b113e905e60d28178845313843a4417982f205ca110c0971ac1087e5c08c2c842717ec2fe855b0f4108261aa877083cf020c04789f281cb021c0448bec8037006c07241e580fe3a9200dc08b0035077e5748abd0a3e2b7a0eec23b0472303a034cad5156608d4565400780d2001a0dbc993136a147c4d6419d94c62a4428f8a8682330464762418985662cda0bcccad041208a20b4cf410b260adc6044165856e0afc4cb4157835a13fa01ec19f02ad003601e800c82c7058c15982bf16d1058e5ea82b5168505660d68db6829b09243d8409b978a2bec4f38423178501ae5b1809b057e0adc602404180d60102075c0eb029900360068a1301e228ca032c065056e0afc606414f80ae1a1c6b840eb811603aa0a6c0eb011e021c4bd413d85622eda06cc36d1825032e046807f13f501ae15f82b714c900f607a803c80cf0acc552405d8326066c5c5405b966a147c5ab405980b229ac0ca8a4480b3064c0cd8a48804336ec5834005868a3af4002864d090e1af200fc63d06bd006618986c0801b03dc07a80ed1545001e5a38bcd05762f22001c019000e00342ca80db00ae000c6ce83c91c2215bc1dc83b506463b3c21d8437018a202c06580208033001c006809300b2165406d80570006147402e8e2d1b3a0f24708856f07760ed400c81f3029210f402d880b06fe264c033803305de0bac27a801f0a623b9c3678dde803f084c53181b70cca193c00f899280cf084c00180db00b2298c0db86650c9e36742ba80510252007e03387c6803336741da83bb077215d42b780db1c220f2402e8007001a024c02c859500ae000c10981490872202c02d806b00660f4418482ef003e088c6d68def00e201cc22f814d03820d9412d85b701b2006452d8a1714c2293452b83db060500660db865f0cca19a434686e1003204f45f58bdd1c422e6a09ec6d507220d1c0b28bf5031e2e7200cc01901120fe45f240d992b226344b288071311007e109812902c604f406c81b70cca193c0a7822102d23adc0ac8165068e007c5fa8dc91711053e10981b70cca193c1178caf105e08c439781791d6d01ae2ca80db00ae36742b78e11076a202c1dc8575079201640018213030e01440948163027a06dc332864f029e06840d38ea301b205a475b806b02f3059455b416995e62c145498e911601059603583471575053e10981b70cca193c018822f033a05a4751823105e6036476a405b81b60f24003800d012632e40a7805a82b32fac5c38ab71d222f9206cc08901b22bfa035c0ed0e5e0e3c03540d9807200640448be7156e2f7433c8be880cf2fb475c8bf680bb001c006809301b6147402e81fe801b001c06d851d001a38c403380d9098a1fa206cc0a101b60f240a4843b086e0f4400180db0041019e28e8007001a38c40ac80590006036c2ca821302ca05046ce83c90aea0ed46d687eb0216019c0ee80d9036e1994334864f0dc2) (q (ReplayFast.packedGroup 6 0x3bac2b580ce81a7034c780842d0221034e06981058b1a35a41da85df0c5a0b82069c42d0ea61cfc1da874f0b1a36742cc827f0e79033e6cb8d85076a0fb2066c59904fd02e66c88dcf0b66072a050c58907960f2419a80d31dd901f62ad836280c3114c16e80c680ab0a0c3a840218ce619ac370835280330c840bf846f1949002607e87d6800b00245f880f9000a298a004c00917e100160028d85157900260028abd001236145314009800a2af400c810500422d1c22084430912120c7428d2101560022010c019000a2af4010881717f60c6c02a83d31d1e35645834055800a392455e4021800a2af400c8105086e2fb418b8021160e172c7474021886e2fb40028abd00322ac402a842b00f900665e480191c1a2c1c030802080fb3b9c0f34061819a085c0948bcc80ab001455e87eb07a6040c05c8bf7086e3b8c2158bed1dce206403083470471008600c8bc9000a2af45a384410886122424180cd028e3b2c33f824f0db90066330867d00322d1c2208489028d00665e48019132619a4370815d17f619943448005157a040c04c805500420c9c3f481a3030e06a45d08b8d043205846f6845317b60d547004021800a2af408186690dc22fb418b802080ab001455e81030cd21b8400e80218b960fca00cc6690dc20574330867d0cca1a2400c8021003a021403e83f3168e27cc1e98437057a2fe41eb8be280432fec0028abd028e2d1c193810301421fa40d181a917422e3410c8dd6803319a437086650c9e2fdc0028abd17da110c18b834702060fcc3f6800987a60082002c12300120a845fb8bf1087a0b7c531800517da0c5c067400597da0c5c0798b0707a60f6c5f181311326039401c834700aa19243298d230dae0b6c1c8839517b60d9400c8005058e3c2c5fd42df85422c1c5fb80ed015a00245f680c70cbe1994691864f17e210f418b8d3307a60f6c5f182db17b60d0c3f6899301323b340f3836705bd0b6e74184c713e6079c77942a18542049453142a197ee00245f682db13e603b405482a085b700245f681271dce264c1b2812501ca298c07680a905b62f8c1868bf7068e0e4435280c685b70024773838108790a8611c82159bfa3b7a004c43717f22fc45fb80f307b208545ed831505422c1c123800905b60d2411cc1271325085621b8bf917e20f6410a84d714c5085610a82cb086e037411c84a3066e3b4211cc43717f22fc41ec80f317ee27cc0928b0707fa163a10ac43717f22fc45f1830f042a298c092843717f22fc45f1830f07b2033e0678b0682472d1c220844304722fc45ed812309d613d45f18a6307b6135a11ccb4701de2fdc5f88315047227cc03f8ea5028e34847658a630cfa19fc1ed818709ca349c5f189931a5a0c7c04e8cb104962f2211cc44117e22d1c769837b160e13cc2aa899283e30ff401c8f2a824710ac21283d311f210dc5a384c5003a0c6c187848317f62f8c55e82cb07c60f7c26b8d1f1dea0ddc70d8a63160e2e8425280b30472048c5e486df03e20ea2262c437168e13244c98555098a27ca264c43709922d1a27ac4f5132604ac58384eb17c60c3c27bc3db019d13d607e808509e6051c583867b1da6348c4f98eaf06ca131c5f1830f07b63482279cbf701fa02140a3867d09ca2f6c330867b0cd638345318d85157a02b468f8e9507a62f8c275c375098d139618a86ba898b01fc6904489811a021403f8bed132639ac4f94483862a0c3c5ed8be3059637e21b5cced0cca120c68b4367805a00bc06242df81da02a439780c7030e19943348ca307a21afc3708bfb17b60b7c2448d2c82e30d1c0b840d981b227fc60e8369182d036606c89f906ce27ea06cc36b01b112ee25d8c14897f36140a144b985d60d721fbc1290e590d863be81910c620fdc2c483b506c20b4c170853e86c316246b441918322127c25083a50c6203142214191897218c41d2819106c2104c0988e10897318c478444178a32186a1e0c3471db50d4e33d83f3003a051a162c1cb01d109fe1498416829b09340a642638f86098c32e827f07660f043e2427f8f86168413f829719a21ccc16280030f490b1610085d907261d2213fc263050e1f743ba42638f6a09fc1318c8b0f9109fe3da800304c71e9414b87c30972098c162874884c706d4101827f0f86168425f835307661f243e287c30b4213ec131810f0c5a201225cc5a10b1a1f2c20bc20304fe12fc34e857d049a105c25c4295852a131226ec30d0ab9131614b84c485f3020c1b482f889af03cc33344bb87b60f6460b42b58efe12ec3bf82b5083a1dda26ac5951929133e7948de71e4608aa254c4a90a7513260428d20898b0a3c3fe4465850a332a1c2c38508c913062ac870089770ad43bc4237861e348202bc057046d12ce02b8f46855b015c156404380ae010a199c0570665071e02b81c68653015c194425b80ae096a258c057101512b602b854087cf015c1f344a780ae2052252c0571d41125e02b8f4e8787015c1e1434b80ae0d2a0e8c05703a102fe02b80be890f015c295447f80ae2292024c057009102d602b80b487df015c26e431d8a2e0c72170c057085616bc695847f07ce0b841f744858d62033c2de4445888a353a210c74508421d0a189c0570b8a0f9a0c2c827030909961408264800b0c4c00242fb861a0bea033c5a500cd120e07a85488163) (ReplayFast.packedGroup 6 0xe46018f11032e06341908bcd17560df400c80f7039a015a01cc023030e042c01c8c4b033212345e6809f07a210dc61c8c430902311a01cc10b00222b440098a73015203b431583211886204474c8a0713420854623402d80222b440098ea514e5007618682f88027004c03f801115a202b4040801d007230e200ec01d188600b40088ad1188a01bc74a83f109d630f201cc0130262268401c8c470102004456880ad003a310c04286490cea00ea042c349003a310c016801115a23b745038c451d2a0af461e40818cda19dc0088ad1015a007462180130262268401c8c47007704541fe8437189100760168081162a007403d8013013e00140498a07188a0c5c01d836500560da461e82ff002a00a4042899d02be07040be8baa810b004c00e8099134200b40408b1500f6027c0028093140e311418b803b06ca0da461e84c718720e5c18086568077004456880ad1bca19643378dab1d2a06640c58c3d1896329c5d5401d988a0c5c0088ad101e6020458a8013020e311c00e89a1068e022475b864d0ca6349c2ea86d7030e0e5401983f307f20f6c2468c3d0642312a016c013005a004401d8c49188a0f4c0098ad1024a2c540f88c46807700445688c4501e60f4c009801d134210dc621831707e61b6c68a803b00fd0206092801280ff049458a403b807210dc6218ebb188d00760988013888200744d08c4716c2004c0088ad101de3114221803b1da62c5468f8edb07a60f6c1a48c3d00c313ac61c403b80222b445b080ef140e00dc739401d88862d84009801115a200ec68f801c80771104622809d00222b441e983db187a13ac18f8c39062a2d84009801115a203bc3208ecb0cfe061c6938cb107f2092c601401d82562c52009c08d1886021403f801313420a6450340139236022c042807f179a26845038cb91cfa0d3c1ab81d08023004c00884408027004c06f8b14802700440098c471892311400e8d8514e500b609889a0803b030c706866903521abc0164013988a004462487eb162a392c0808013017a29cc00e8c471c1a19a4357838f005b0d04048401d887a00460a8802d00222684044829e802300b400e8011187900760a881031d9a3b8c503801301060b12008c01d187205440088c03046e04c458a8a73188a311c07f8833053d00760a88011180608dc0168131162a29cc0558c45003a2f3470686690dc2040c21b8c43010605745038c4b064a055a00eca73003a02040478a071886088c1bd8f50805b31140a8802d134204c411b8b1514e602ac0088c0301fe00ec61e830f0c86065c0c981d3179a2e4461c806102f100ee11b8b150156054404c8011180603fc08182af0c86061c0cd8ca3189500b60088c03188a03fc11b8b1502a2040c0168c3d07ca0abc77181010026029c5398df9188608c41a28c3903a6190a016c0111806311407f830f007633b43328237162a37ec539810107a600b201dc237162a00e40088c0302a2040c0cb819b03a62f3462581d71926310a016cc45061e113c601401182a2040c48d83e70ac600445d5803b005a30da01dce491ab210b4082401187ce16542b1855b07c206846ab84790396004475f402d805a281c11b8b1500760544159891b07ce16542b1810307c207240c780630cb236140e58c4514e6312c07c831b0ba90ace041829f886e310a0c7c15112360f9c2ca8103031e312c1898ea6846f037c0a8402d82a200b46e741d7859230e2016c15101be246c1f38595020610ac2aa8141053e00b412e4151846e39240eb8c3d188a0abc5b08237058e04040a841d7846e0404622830f16c208dc1638a7302a22ac40eb8b1482a329cc0a88c4483a7300c0c982b282a32d8460182bf179a03f41b58c03031a064c5d58b9102a2074c15d42b385662e4211bcb61058e0f4c62283e5046e30f2163c08d010a01fc62189a11cd6281a157c317055e0b166fc8c428567300c0c6819b1756203462541af88da24e2016c1af189600c43838005030e00b40928131162a268404387270c9a357c568846b18890abe1878315187a0b2c61c4231846237ea0d4c3b503510a7e2c483e71a5507d6675874883db131c1e441b3858a361470841a5859a0cfc16a83c6804b0f2c01283c881d3040407480e7053e0f2c1e48013005e36620d1c42d1b25033e0678432830b11643158f3482cf0c5c18d8c608093134c2658097009102fe2ca81b2816707b4002404b8c520a1410385e10166012c2d9847e8167142c39c404b8322081c7a5850b09da012c7128279030a3ca426784db1e46068c11581a503ea0abc72883c50a75012e025859509da142c2f08271094a0d2c1f7832f016616c416880bf01b6117a059c5e10a1613b413883ef065e12941038f4b09da3ca47918cad045602cc0d2801703ea0abc0b3802b0951012e1038f4b0a16250c31d86831a12371c3878e530ad2012c21784cf1e520bb47918305195a0acc3f742ad8a160fba150c0ef01fa2b8a13fc4e10b7d093e096844c847316842004219850e119a10bcc4f06d231320f3c51f1569072e1568ea6835338446cb83c907d2164416941a389223cca0bfc2050502138c2bc83d5096e341435087150936122c24241618852104420784d10ad238e2091c6ab0e6a1542088c3eb071a0ed42da8d68820b09d415440d39e020412067c0d30cba034c2c682871ade)))) (q (q (ReplayFast.packedGroup 6 0x4b403380550791019e172835c809b06245dc82b1056e2eda01ccbd30a3206e406a800b0c52188c5fe820d19ca158c2ba820f086a10bc21480af007200ac014809500da078400b8713078e0154643403997fa3d6407885750ad6158c672825f06fe01cc24b800f006a019c0268db702b200c40c380c101ba00e45858973161a2a545878089016100e601c80ed181230141e0899680732b0c5628967158200e40b840ed822619dc33e823b028e260c0448ba281bb2bb45518b4d196613dc5a84067801e03c420c80dd028a01ac0b4833900620c5c74680e900ce13dc5a640e98782059206ec13b01ae00cc11383c681ab004c313825680ab178416582cd029e1eac22d83ee8027004c14280db08a1004e103800b0b2a004c6508d811b5d004e314800b0026189c6d784cb04da06f406d805481a707dc0278189027a2ee202ac117040e11940a18f25088a069c69b816b05ce03f2009cda50017184c15180130016034c305805480eb18a40fb804f15f62cd4529857313cd015631382570c5207dc311804f0e9a3704755875d0eca10243c5400b80260a8c30886130c52189c2f0814b00ea382c25980710996002c6a68d9104ae01242f082a30966132c02a404983ee013c57d8bc1130e2f145e18049156901d621d80130546184c31486270c02034c37381f704ae01d2069c0130c4e1b9c0ee40bd840e08b204dc1f700eb013c04d40559a9a0772009c62704d209bc0098125045a095c1518531024e10ec3098629017a07dc0278bbf130e2f145e18f2d13cd004e134827102360a8c30886130c52188c31385e103ee01d4009804f0e9a000c12b81dd178206545db8ab500aa0f643b1407580ea0ca421f40a7969e2b0453381e513f501a66c281a901d101360cf81d48087110c003c04d00d2001c34c844100860cf43044069809a081c1d580c501ba03e413c8f35030a11da026c4350d3214e421d804d000e06541ce80a705690136003820704ea0e942998595009a0cec2268d73044a06ba026c5290a5e179425283a5073a16540d283331b023672021c39d0865001e31480db01da01341038cad1e4a35ec7a580070b6215a434c8f270086185c7608cb71ca6136c0df8f35078a0b5c08b8016808701a4220400780d2081c285804b01da179413c84cb01ee3cd40218327000e3c94371813880d3013428580ed040e08b409280d504f2389407b84cb030a3cd407d847701890136103804b0b2a17943fd80ff1ac636041dc862919a6013403484870712034c09283c8809b0dcc02640d381da012c31480d303d6001c79280db1a71034e1038f4b0c52036c6bd80d3000903fe19e83bf19a61e54090852f081601a207ec16d09a903ee0188327064614f40b585c1045503e60928379034e32b207bc207014603741ee40ed81da03ce12980d5199503b6490825119cd03760d587e281a7028c72140839cc216b46884037862e00dc0418edd03de36f2063c4670c5a034c0998440817b090466581dc817307cc42580ad99d633e41d140ab887210dc2e885670a8606dc3f840a7823e1e5203fc2cf079101d606f84be80d3178415640098c6200240348442801300240558631075a0eac29b8f57066a1332034c0ab001206ac318870702160954034403f868e073a004c009014e00fc0558009036a18c41b084130e120cd42a18cd91e6a15ac70883ad07560e7421b821b081a0494099813104f20ad4154834d133e30cc5e582f5140900fe0558009021616243188191012638a415c854300fa0eac1ce80ad1e320bca004c0ab0b6e112c2c481b50c6206441b0844308820eb41d5839d1d82086c056802502121b8c65882b919521c2479a807d05e6003c004850f1d8e078a004c101030e147403a80b9026e04b400d800900a602f403f8be114162b644d2803f175d02f64d78bef141e2b845d9803f838a00fa03fc0fd1a31014e5bc8b7301622aba004c01b001202f40298963016225f2029c01b017a01fc411805280ff2a840588b3e80a7006c188869700a601fc32680b10df60e1c24740bd92f22cec4ed8b2f1046071434b4009817a00244d18ad71cea2c5a05ec31105423b2a05cc1870d26006c09f80b9023e10ca05cc34d052a0a9c61a8b5b185e30c407e8244815b162427484991d1632c470840ab8c6234442e88e11094202ac06b8920815718c42e8849f0886031425086c4814f127c25080c4811f085c5044087811e021c4d640a198f631cc6338ae718ee0bec4d94051850a081c67b80511b2a10fa04fc7530e8e10743a240998b420ecc1ff871f0bde12bc25a892e812318a439c408d85160d340084085838e07da040c45518b60c2c632407f86062a82037c5dd079901a601580a080c3037425d405784160a42024c3d903e100ee2f080b880730c3c0b3402d89b20122011cd1b06a1008603480fa8033303c62885b918a9004e2168cde80230044568801314e603b40548c450032008c5b082c707e200847384023803201ec622801115a2008c1f883db187a00e45038e891d9a00b201cc01100460fc41598018805b004c0a040198032008e0088ad100263a1c5394019988a0044568801314e602a407683d307e20f6c61e80c70cca006474d8ded00c2310a00cc01115a2004c53980a901da031c33486e10cca1b5462283db187a0fc41e9891b00460fe42db802d16c2) (ReplayFast.packedGroup 6 0x33e4221843d1ada0b4c02080b91e8638440568129026a098c258803106120c9406781731c6201740558365014200fc1a387f1184231bc2dc8c748093003c01e8037006a009c37284ef0b1a33e4221843d1ee201040a4813507c20ee41e480ad017238d4018830902e638c402e80ab0f3200fe0ce81df01ca1cba007c58d004e31fc01a800f00fe0f2a007c0270bf600e41fd8133025a1104007837b019d003e01385fb0266110414385f90996130c2118c7f071600f401b8035009207dc2318ef91e360dd40cf847503d20a3400784df0e9e0e6c01f8752801f1fc4007873e8093009c01b803d18fe108c2fc84c3099617ec14380d70266110402482a903750126425884d19ea0ebc654837b03c6011e0278004808b042404186d08083009c09986e4807b009c0fa8041007a009c68384df1e0200d42c280250dca160c02280470b5a01f416c8219026611f43dd82ef08ae10643788c851a021efa023c0271e0200d42c28025006e344468781091cd1011601e8583088e009c6838f01006a161401280c309be1b9413e80370072080c06b80c7008a19540238241043a1a6c0248e691a1d01262ed85970c8e0ecc3a240479a221744234807c808b1a7c79f404189de1fd401381f509de010410c87bc808300f40138f01006a161401284ef0072176c1498203018e1f641d9841d0b420e4c3548733097a098201ec0271a0e137c3728f01006a161401284ef006e086409982ef08861ebc20c827d0f660e2c27d87490f460a4c09186ef0a4209fc01e403980721d1a01fc4fb09821482014c03100520eba01ec7cd0f5900e601386e50b1a093c4024037804e07ca01ac02719d500b60fb80b2804f009c0008752804f18b43a780270c5e1d32013c02d023a1d243168035052e009a01ac02d023a1d241148599052e02fc72f402d851200b40008c80805b18bc01682870f7900b614385f50be609f43d18d650e660a5c126857b02b61d22013c14d0af5007e70983050756150a00dc0010c65005600a801f084a390421d8431067601a400d401f884a007c21f842501be02da00ac01f084a005405b401f88621094088401b884a0ef41ad83eb0f0a10fa00ac0df0881003e3cc80cd0ecd000631386230c52000400787f10fe60a042bc8205051e09242ce83d50bda12dc35086b30e2a08fc16182c10936022c0cc831b0539003e00086270c461d3c00787508003000439f400f851e05fa005c32b05ee106c1b78e4e8003189c00081dd1a920006005800f1b4a0004007862700270a1409280bc801f000421c800b001e36446e780df017616cc722827a801f00043138257001610e421d86290c02003c672809b19ca024c03b80710a2e011c71f400f801e0fdc298400f824a385c08b81291ca60c7400783eb00aa03643bb400f997a0f22000c0d5002600040058629025a005406940018026002c0008e17001e03543148015003e01340b48163025e013c00d8987166a279c529826b06da03d408c8365177a0d2465e8bba803f005431481f6802b002c000800f0c5206e428c8ccd03d2067c78d843e8027000400780d519ca01d40008ce51b0a00b40008ce501aa18a40244001801e035400586290c4e10d4217842d0c1e007c0e081b9199a07a40cf800117fa09dc01e8f59002604dc07080f1041e083436181ff098e00ac06e8d6b028e0ba433d80171a4600d403189fd129a27ec1e089d280271bfc09d4001801e007c0e0842d085e10d406a800116a627645a78b51062e004c6dd8aa3002a00dc5194015825600fc4bb401381aa10b466e80d70219000621680d50002004c66e810c8027035c000c01f038210b400780d5001636ec0788001025604b44ca8565045e27da000c0d50016003c216860f003e06e40f48ccd085218342178435002618a43118627000233846a540019b7603c40cf812f0236045c05381ff1caa032c0a3867b1a4600ac0dc81c1002a0bfc00b817b0a6a0c6476580591d0a3a9400080631395007e2168435001e03540058629004e007c06580391b76016c0228e09009a04b40208ea5009e2ad202dc1f7014a04bc02640459b7603c40658033030e07dc0358339062e3b2a01ccdc3009a00e4096810c807310b466e401f804e10b466e80d5004e18a4005800f086a27645a7801f025628cc5a88317085a10bc55180378152091c1ed81ed1699007e5a88b4b16a610b44bb8347003e0404078803703ee2cd200fcb5312ee0d1c5a8801f146600dc1198b351546370c6dd4027885a10d406a800b0c52009c016c00f01aa002c31480d3026e01d2013c13b03ee013c080806b02d2051459a80f101d1003e06a800b004e00b421a842f085a02bc6628cc700f201dc38c80f1001e00ac746806b02d2051407480dc805b009c0058039087e00b467485171c7d00e60138221087d009e013872d1b62011401c405580c2305456383d7157d01160968e10804f03545e98039085e35140138dbb005200ac21a80af02de03ac0dc800b0a32011467f84290c1a106400986290c46189c035804d002a3a3408b812d00aa005c12d817b076212ac033805b0082019475281e680cf1fc43c887670ef61e243c18da9040211242be85db06560dc438540558016035400986290c46189c08b801702f612ac2c880550fe21e443b387970b361e3a02ac05b0736019200ac0150302)) (q (ReplayFast.packedGroup 6 0x1d3438e87e508f6178c3a5401780261d1c3a280070c02027c006874f001e1d04671832d03b21d24772860709f6141c39f874d094e1cea009c00f0e82004c20c8d768027004c39e8f390e7e003c3a083310c4a0992009c00f0e821d143478e2b0e7d003e3a285a1000e139c00783b71c5a109c39e8743084216041fa400f8e8a18043a3809f082a0262006c5a1083a026420a874103221d3427184fb000615142c0873c80171d1c018800f0a3200c421480011bd2002c390810f080e350c00687c30f960f543da400d800e139c39f8e050d5a1cac0ed874e800f00743a380070ea6003400b86950506008400f8001103a004c77e87a70fa61f3c20c804b0bd61f02006c0070d2a0a0c006841b00321d12006c0070d2a0a0c0068019927e004e280801e801b0a0c39e80170e9e1a5400387450bd61d4c00f804b0e81001e00b86950bae008c087811b000e107c2a385050656004c30187330e62100c35186eb19b617a42f38e4f080a0ec42ab800d00323674026401985061a5400b8019036209f434c87a5052e099c3a4871304e6180415581dd093608f46ec847b02ea13c43d640198f621a643ed40138b321d3a003c00705061cf434a80230236005c13e801301b633dc0a18f25008a017c22180190035001e34a8601002e0074141827d0f4e000c34c87d10866001c02840238c021a546c48024802f1a5400b8009003d005e00e869504fa005c012802300061a6437387e10fea1f6408782970471008e318804300463c4c0dc84951a99005e00b802585061cf200bc009003a1a5413e8017004a36240798cf704a20e9c21f81270972031200bc69504fa005c6c4811b003a179406d8ccb08a2094401485950d3235f4219824305d60bc428d80c5095a050a014c009003a009600187e1082a1f2200bc27d0d2a008c01280170081009608b80d0802f1a540df81bd002e0094174802a804b1a54103827d1bdd008e103814b02923624020811b022e0de407c84cb037a005c019816d093a0b8c230401d8d2a09f46c7401981b60e9402b8d7b0a1a338c1cc8def02a6008a007c2a5000900362a9854f04b1002e0008160800b00140008417001a1da401440058016391c006855b000218ec2148d090dfa014c2f0800f003206cc183801d189a314c5b68ad501de001438c8c97175a00d40128415074a313c04784dc800b0064000801d16da002c723855b0bc218ec37e850b03662b540778c5300a634241838c4d0852003400780050122022c0a38681004a2eb43c68183172617fc62a4025806a10543ab81770ee500760058e47001a0e8200cc00b1c8e156c000803b0c7610dc0298dcd001a342437e8307074228246268c4f15aa0074628400f8ed61e043c3875d0ef20c1c17b829b1899002e3a6801f00020094005814b1c1207f470a8707035a0062005c025001600042208443001e04ec0518e091eae028c70a81f900331d3c1d0801880170004005801f025200f4008400f800200e4221801f026a003a01cc053086e0274104800b007204dc1e440398002371c0088003007d002e00086fd088210a40298d0909f2110c1c5810f00160004016400b8eb61d7c3ae800b0eb1003e0078010804b0004023401f80420004374801e8043000400686170882008400685b31b9e185c02c85b10b5600941ce83ab060a00e414280068073095c0ee8054804b003430b80010879008600682a3003f0004012400d80a600042d585b30ad6007c0e08f4b17fa33740108039025e3d34094812d03ba00345018b590aca266a01ccee702de06ea010c01f0b563d3412b401f8b56007c0108f251e4d00862d8801f192e00042d98f2901ce008200fc5b3000200e40dd8dcf00a601642d885ab1b0e01240dd8dcf03ba001460c801f009d012601081551b5d00e600080050ad6014c02485b10b56095c6cf81c300b6185421480390026369201cc001000a2dfc02780390eba1054048875680b718ec02740598b661d12029c0010c3d01260248cc704f5013614187a8809306e46c1404582560322020c2ab1b5d003e007839e807f003c1a6403d801e1a9a00dc00f003500e60078760806f003c3a8401d87b6007201ac00f06b1007600e854d08b900c6000811f02c100be00180288057165406d81fb079d00a6007808c804f36cc1d28644804b07dc023400f89de1d342c6800f006e10bc01a80250a3a1ae401381f30bbe31fc2fc85fb0986132c1438039005e04cc06b80b5088600a4231825d000a00c41e383b90dda00ac1d7832708e20e6c10f402b8bbe009c00781f30a3a009401b842f18fe17e426184cb0bf60a1c01c86b9006a00bc0998101016a110c01883c707721bb4040802902e6035c12e80f108c600ac03d835f1ad601741cd8ecb00a500c6231800507861dc4108809703c6013a017c027001e07cc35c8025006a17ec28e83cb079202b405c83bb005600bc0188309064a0c8c071817303fe110c0ef8005033a017409a80870e5d00e601385fb18fe003c01b842f004a14740f9861704ae15a47b8844308c606ea01bc00f004e084c2208133006e17e42618e110c3100de013800f042614742ef855b0bee186430e84d10a32021402340358346003a012c027036a003c2d58f010b0a1ae40f980251a221c240228e68801f0124007803d006e00e41fd8035004e177c37284ef0b1a) (q (ReplayFast.packedGroup 3 0x1d140058001076615e464485eb0be21c9420c87430e3635d4010874b0e7e1124037400f801a1d4c007874d000233ec016873a801f00342808752801b001c007874109ce005c00687470a8e10543a185ef00261c7c3a58c85052e1812006c0150019005e0078741001a005c3a18547002a1d1a00bc749001a005c407874a802f001c00c400f801a001c007874307061d2c00b874900330a5c2bf4017801e338c3a14013801a0bf439b847b09261d34291874e801f00342828e410e8e107c34c8d470e7a07642c080070b461512006c601000e1d142d0800f0e82004c3a3809f001a1d3c2bc80170e8614142a284e303b2) (ReplayFast.packedGroup 2 0x1b800d0ea6000c000874d0036007c0174001801a1d4c28580030e9e002c3a0800700020014048828d03d600243a482491249002617880268007002c3a0800d0ea6001c000800900221d3400f80030469002e0078745001a1d4c0058007082a004c3a7800908e61d341c28742802700343a98007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20029 : (runProg 6 (evenMask 217) (s20029,get4 s20029 0) p20029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h64 h78 h79 h86 h91 h96 h106 h108 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4049 u15 15) u22 22) u79 79) u86 86)
  have u66 := (R (R (R (R Z4050 u15 15) u22 22) u79 79) u86 86)
  have u3 := (R (R (R (R Z4051 u15 15) u22 22) u79 79) u86 86)
  have u67 := (R (R (R (R Z4052 u15 15) u22 22) u79 79) u86 86)
  have u27 := (R (R (R (R (R Z4906 u15 15) u22 22) u79 79) u86 86) u91 91)
  have good : Claims4 f s20029 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5282,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6990,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2318,Z7695,Z2318,Z2318⟩,Z3211⟩,⟨⟨(R u4 Z340 4),Z5990,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1504 32),(R Z7158 u108 108),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2671,Z3472⟩,⟨⟨(R u68 Z574 68),Z6512,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1814 u67 67),(R Z7338 u108 108),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2817 53),Z3826⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6804,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z2021,(R Z7488 u64 64),Z2021,Z2021⟩,(R u57 Z2953 57),(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5408,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1325,Z7051,Z1325,Z1325⟩,⟨Z2418,(R Z7722 u64 64),Z2418,Z2418⟩,Z3263⟩,⟨⟨(R u68 Z378 68),Z6162,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1571 27),Z7190,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2710,Z3574⟩,⟨⟨Z644,(R Z6600 u64 64),Z644,Z644⟩,⟨(R u68 Z1854 68),(R (R Z7391 u64 64) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2880 u64 64),Z3874⟩,⟨⟨(R u68 Z1004 68),(R Z6847 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u112 Z2067 112),(R Z7577 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z3011 57),(R (R Z5072 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5749,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1394,(R Z7081 u64 64),Z1394,Z1394⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z7757,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),Z6286,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z7242,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2736 53),Z3641⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z6694 u110 110),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1924,(R Z7430 u110 110),Z1924,Z1924⟩,Z2909,(R (R (R (R Z4909 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1129,Z6898,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7638 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3085,(R (R Z5127 u22 22) u86 86)⟩⟩,⟨⟨⟨Z281,Z5859,Z281,Z281⟩,⟨Z1469,Z7116,Z1469,Z1469⟩,⟨Z2607,Z7821,Z2607,Z2607⟩,Z3413⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6358,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u106 Z1740 106),(R Z7285 u108 108),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u53 Z2754 53),Z3732⟩,⟨⟨(R Z888 u2 2),(R Z6747 u64 64),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1974 u110 110),(R Z7452 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2933 121),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z1177,Z6944,Z1177,Z1177⟩,⟨Z2228,Z7671,Z2228,Z2228⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z5168 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5369,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1270 121),(R Z7008 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,(R Z7701 u110 110),Z2336,Z2336⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z6026 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u78 Z1545 78),(R Z7165 u108 108),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2681,Z3493⟩,⟨⟨(R u68 Z586 68),Z6528,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1818,Z7344,Z1818,Z1818⟩,(R u117 Z2833 117),Z3830⟩,⟨⟨(R u4 Z973 4),Z6822,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2029,(R Z7508 u110 110),Z2029,Z2029⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z5032 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5414,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1335,Z7062,Z1335,Z1335⟩,⟨(R u112 Z2430 112),Z7730,(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u1 Z389 1),Z6182,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z7196,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,Z2716,Z3593⟩,⟨⟨(R u78 Z681 78),Z6642,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u53 Z1879 53),Z7404,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2893,Z3878⟩,⟨⟨(R u68 Z1012 68),(R Z6869 u108 108),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2072,Z7595,Z2072,Z2072⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z5079 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5806,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z7093,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7767 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3372⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z6306,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R u1 Z1663 1),Z7246,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2740 117),Z3672⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6716,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1942,Z7434,Z1942,Z1942⟩,(R u57 Z2917 57),(R (R (R (R Z4915 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1146,Z6905,Z1146,Z1146⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z7642 u64 64),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,(R Z3099 u108 108),(R (R Z5134 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),Z5865,(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨Z1476,(R Z7123 u108 108),Z1476,Z1476⟩,⟨Z2634,Z7830,Z2634,Z2634⟩,Z3420⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z6394,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R u106 Z1746 106),(R Z7292 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2780 117),Z3739⟩,⟨⟨Z905,Z6757,Z905,Z905⟩,⟨Z1984,Z7458,Z1984,Z1984⟩,(R u121 Z2937 121),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨Z1181,Z6973,Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z7675,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3178,(R (R Z5181 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1282 u91 91),Z7037,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2345 u110 110),Z7710,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3246⟩,⟨⟨(R u68 Z361 68),Z6058,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1555 32),(R Z7172 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2693,Z3505⟩,⟨⟨Z618,Z6542,Z618,Z618⟩,⟨(R u4 Z1828 4),Z7351,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2843 117),Z3841⟩,⟨⟨(R u4 Z982 4),Z6827,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2052 u48 48),(R Z7530 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 (R u106 Z2980 106) 121),(R (R Z5047 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5586,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1339,Z7070,Z1339,Z1339⟩,⟨Z2438,(R Z7736 u108 108),Z2438,Z2438⟩,(R u112 Z3307 112)⟩,⟨⟨(R u65 Z415 65),(R Z6214 u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1609 32),(R Z7201 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2722 53),Z3614⟩,⟨⟨(R u78 Z689 78),(R Z6654 u108 108),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 Z1905 117),(R Z7418 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2901,Z3882⟩,⟨⟨Z1023,(R (R Z6877 u64 64) u108 108),Z1023,Z1023⟩,⟨Z2083,Z7621,Z2083,Z2083⟩,(R u121 Z3036 121),(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨Z228,Z5811,Z228,Z228⟩,⟨Z1435,(R Z7106 u64 64),Z1435,Z1435⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7790 u64 64) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3378⟩,⟨⟨(R u78 Z472 78),Z6326,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1698 65),(R Z7256 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2744 117),Z3690⟩,⟨⟨(R u65 Z840 65),(R Z6730 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z7439 u108 108),Z1957,Z1957⟩,(R u57 Z2922 57),(R (R (R (R Z4919 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1158,Z6920,Z1158,Z1158⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z7655 u108 108),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,(R Z3103 u108 108),(R (R Z5144 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z5871,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1487,Z7135,Z1487,Z1487⟩,⟨Z2660,(R Z7838 u110 110),Z2660,Z2660⟩,Z3427⟩,⟨⟨(R u4 Z554 4),Z6442,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u106 Z1755 106),Z7305,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2785 117),Z3775⟩,⟨⟨(R (R Z915 u66 66) u86 86),Z6767,(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨Z2003,(R Z7469 u108 108),Z2003,Z2003⟩,(R u121 Z2942 121),(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R u32 Z1202 32),Z6980,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2240 u108 108),(R (R Z7681 u64 64) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3183,(R (R Z5187 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5404,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1302,Z7042,Z1302,Z1302⟩,⟨Z2401,(R Z7717 u64 64),Z2401,Z2401⟩,Z3258⟩,⟨⟨(R u68 Z371 68),Z6094,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1562 32),Z7182,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2703,Z3548⟩,⟨⟨(R u78 Z632 78),Z6562,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u4 Z1837 4),(R Z7383 u108 108),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2847 117),Z3861⟩,⟨⟨(R u4 Z989 4),Z6837,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2059,Z7567,Z2059,Z2059⟩,(R u57 Z3000 57),(R (R Z5053 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5720,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u27 Z1349 27),(R Z7077 u108 108),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u112 Z2490 112),(R Z7747 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3339⟩,⟨⟨(R u65 Z424 65),(R Z6232 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1617 32),(R Z7233 u108 108),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2726 53),Z3620⟩,⟨⟨(R u78 Z699 78),(R Z6678 u108 108),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u117 Z1913 117),Z7425,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2905,Z3886⟩,⟨⟨(R u117 Z1064 117),Z6886,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7634,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3072,(R (R Z5109 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u22 22),Z5831,(R (R (R Z254 u2 2) u14 14) u22 22),(R (R (R Z254 u2 2) u14 14) u22 22)⟩,⟨(R (R Z1443 u91 91) u96 96),Z7112,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2582,Z7806,Z2582,Z2582⟩,Z3385⟩,⟨⟨(R u106 Z482 106),Z6342,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1712,Z7276,Z1712,Z1712⟩,(R u117 Z2750 117),Z3725⟩,⟨⟨Z859,Z6736,Z859,Z859⟩,⟨Z1969,(R Z7443 u64 64),Z1969,Z1969⟩,(R u57 Z2929 57),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z1164,Z6935,Z1164,Z1164⟩,⟨Z2196,(R Z7659 u64 64),Z2196,Z2196⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z5161 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z5970,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1498,(R Z7153 u108 108),Z1498,Z1498⟩,⟨Z2665,(R (R Z7848 u64 64) u108 108),Z2665,Z2665⟩,Z3445⟩,⟨⟨(R u4 Z561 4),(R Z6492 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1787 u3 3),Z7330,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2807 53),Z3789⟩,⟨⟨(R Z940 u3 3),Z6786,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2010,(R Z7481 u108 108),Z2010,Z2010⟩,(R u57 Z2947 57),(R (R Z5004 u15 15) u79 79)⟩,⟨⟨(R Z1231 u86 86),Z6985,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7686 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3205 u110 110),(R (R Z5192 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5334,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1242 57),(R Z6991 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,(R Z7696 u64 64),Z2319,Z2319⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z341 4),Z6002,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1513 32),Z7160,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2677,Z3475⟩,⟨⟨(R u68 Z577 68),(R Z6514 u108 108),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1815 u67 67),(R Z7339 u110 110),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u53 Z2818 53),Z3827⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6807,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨Z2024,Z7499,Z2024,Z2024⟩,(R u57 Z2955 57),(R (R Z5025 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5409,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1326,(R Z7052 u64 64),Z1326,Z1326⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7724 u108 108),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u68 Z379 68),Z6164,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1594,Z7191,Z1594,Z1594⟩,Z2713,Z3575⟩,⟨⟨(R Z651 u79 79),(R Z6626 u64 64),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u68 Z1857 68),(R Z7397 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2881 u64 64),Z3875⟩,⟨⟨(R u68 Z1006 68),(R Z6864 u108 108),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2068,Z7582,Z2068,Z2068⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z5074 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5802,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z7083,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),(R Z7758 u64 64),(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,Z3355⟩,⟨⟨Z440,Z6294,Z440,Z440⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z7243 u108 108),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u117 Z2737 117),Z3642⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z6700 u64 64) u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1935,Z7431,Z1935,Z1935⟩,Z2910,(R (R (R (R Z4910 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1134,Z6899,Z1134,Z1134⟩,⟨(R u106 Z2171 106),(R Z7639 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3087,(R (R Z5129 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5860,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1470,(R Z7117 u64 64),Z1470,Z1470⟩,⟨Z2608,(R Z7825 u108 108),Z2608,Z2608⟩,Z3415⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6366,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1741,(R (R Z7286 u64 64) u108 108),Z1741,Z1741⟩,(R u53 Z2755 53),Z3733⟩,⟨⟨(R (R Z889 u2 2) u22 22),Z6749,(R (R Z889 u2 2) u22 22),(R (R Z889 u2 2) u22 22)⟩,⟨(R Z1976 u110 110),Z7455,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2934 121),(R (R Z4943 u15 15) u79 79)⟩,⟨⟨Z1178,Z6957,Z1178,Z1178⟩,⟨Z2232,(R Z7672 u64 64),Z2232,Z2232⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5170 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5372,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1271 121),Z7020,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,Z7702,Z2339,Z2339⟩,Z3237⟩,⟨⟨(R u4 Z351 4),Z6034,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z7166 u64 64) u108 108),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2683,Z3495⟩,⟨⟨(R u68 Z589 68),(R Z6530 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1822 4),Z7346,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2834 117),Z3833⟩,⟨⟨(R u4 Z976 4),Z6823,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2030,Z7510,Z2030,Z2030⟩,(R u121 Z2977 121),(R (R Z5034 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5416,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1336,Z7066,Z1336,Z1336⟩,⟨(R u112 Z2432 112),(R Z7731 u64 64),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3301⟩,⟨⟨(R u1 Z392 1),Z6190,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z7197 u108 108),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,Z2717,Z3594⟩,⟨⟨(R u78 Z683 78),Z6646,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u53 Z1885 53),(R Z7406 u108 108),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2895,Z3879⟩,⟨⟨(R u68 Z1013 68),Z6872,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 Z2073 112),(R Z7596 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z3026 121),(R (R Z5082 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5807,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1403 27),(R Z7094 u64 64),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7768 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3373⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u42 42),Z6310,(R (R (R Z465 u2 2) u14 14) u42 42),(R (R (R Z465 u2 2) u14 14) u42 42)⟩,⟨(R u65 Z1689 65),(R Z7247 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2741 117),Z3675⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z6719,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1945,Z7435,Z1945,Z1945⟩,(R u57 Z2918 57),(R (R (R (R Z4916 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1154,Z6906,Z1154,Z1154⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z7649,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,Z3100,(R (R Z5135 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z307 u3 3) u15 15),Z5866,(R (R Z307 u3 3) u15 15),(R (R Z307 u3 3) u15 15)⟩,⟨Z1479,Z7126,Z1479,Z1479⟩,⟨Z2639,(R Z7832 u64 64),Z2639,Z2639⟩,Z3422⟩,⟨⟨Z546,Z6406,Z546,Z546⟩,⟨(R u106 Z1749 106),Z7295,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2781 117),Z3749⟩,⟨⟨(R (R Z911 u66 66) u86 86),Z6758,(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,⟨Z1986,Z7459,Z1986,Z1986⟩,(R u121 Z2938 121),(R (R Z4971 u15 15) u79 79)⟩,⟨⟨Z1182,Z6976,Z1182,Z1182⟩,⟨(R Z2237 u108 108),Z7676,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3179 u64 64),(R (R Z5182 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5389,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,Z7038,Z1288,Z1288⟩,⟨(R Z2346 u110 110),Z7712,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3247⟩,⟨⟨(R u68 Z365 68),Z6074,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1557 32),Z7176,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2694,Z3506⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6546,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u4 Z1831 4),(R Z7352 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2844 117),Z3854⟩,⟨⟨(R u4 Z984 4),(R Z6828 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2055 u48 48),(R Z7538 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2981 121),(R (R Z5048 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5682,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1340,Z7071,Z1340,Z1340⟩,⟨(R Z2453 u79 79),Z7738,(R Z2453 u79 79),(R Z2453 u79 79)⟩,(R Z3312 u96 96)⟩,⟨⟨(R u65 Z418 65),Z6222,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1611 32),(R Z7226 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2723 53),Z3615⟩,⟨⟨(R u78 Z690 78),Z6666,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u117 Z1907 117),Z7421,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2902,Z3883⟩,⟨⟨(R u53 Z1038 53),(R (R Z6880 u64 64) u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z7625 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3037 121),(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u14 14) u22 22),Z5813,(R (R (R Z249 u2 2) u14 14) u22 22),(R (R (R Z249 u2 2) u14 14) u22 22)⟩,⟨Z1436,Z7107,Z1436,Z1436⟩,⟨Z2560,(R (R Z7793 u64 64) u110 110),Z2560,Z2560⟩,Z3380⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z6330 u108 108),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u65 Z1700 65),Z7263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2745 117),Z3691⟩,⟨⟨(R u65 Z843 65),Z6731,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,(R Z7440 u110 110),Z1962,Z1962⟩,(R u57 Z2926 57),(R (R (R (R Z4920 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1160,Z6921,Z1160,Z1160⟩,⟨Z2189,(R Z7656 u110 110),Z2189,Z2189⟩,(R Z3104 u108 108),(R (R Z5145 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z5954,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1495,(R Z7136 u64 64),Z1495,Z1495⟩,⟨Z2661,(R (R Z7839 u64 64) u110 110),Z2661,Z2661⟩,Z3430⟩,⟨⟨(R u4 Z555 4),(R Z6446 u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1761 u66 66),Z7308,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2787 117),Z3778⟩,⟨⟨(R (R Z916 u66 66) u86 86),Z6768,(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,⟨Z2005,Z7472,Z2005,Z2005⟩,(R u121 Z2943 121),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨(R Z1205 u22 22),(R Z6981 u64 64),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7682 u110 110),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3197,(R (R Z5188 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5405,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1310,Z7046,Z1310,Z1310⟩,⟨Z2412,(R Z7718 u108 108),Z2412,Z2412⟩,Z3259⟩,⟨⟨(R u68 Z372 68),(R Z6098 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1564 27),Z7186,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2704,Z3563⟩,⟨⟨(R u78 Z633 78),(R Z6568 u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1838 4),Z7386,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2848 117),Z3866⟩,⟨⟨(R u4 Z990 4),(R Z6838 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u112 Z2061 112),Z7572,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3001 57),(R (R Z5065 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5722,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u27 Z1358 27),(R Z7078 u110 110),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u112 Z2500 112),Z7752,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3341⟩,⟨⟨(R u65 Z427 65),Z6234,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1618 32),(R Z7234 u110 110),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2728 53),Z3633⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z6682 u108 108),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u117 Z1914 117),Z7427,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2906,(R (R (R (R Z4904 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨(R u117 Z1065 117),Z6887,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7635,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3074 u64 64),(R (R Z5110 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z5834,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7113 u108 108),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2598,(R (R Z7811 u64 64) u108 108),Z2598,Z2598⟩,Z3386⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z6346 u64 64),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1734 u2 2) u42 42),(R Z7278 u108 108),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u117 Z2751 117),Z3726⟩,⟨⟨Z864,Z6742,Z864,Z864⟩,⟨(R Z1971 u110 110),Z7444,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2930 121),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z1165,Z6939,Z1165,Z1165⟩,⟨Z2198,(R Z7666 u64 64),Z2198,Z2198⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5162 u22 22) u86 86)⟩⟩,⟨⟨⟨Z334,Z5974,Z334,Z334⟩,⟨Z1499,Z7155,Z1499,Z1499⟩,⟨Z2666,(R (R Z7851 u64 64) u110 110),Z2666,Z2666⟩,Z3469⟩,⟨⟨(R u4 Z563 4),Z6498,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1790 u3 3),Z7332,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u53 Z2808 53),Z3795⟩,⟨⟨Z956,Z6787,Z956,Z956⟩,⟨Z2012,(R (R Z7482 u64 64) u108 108),Z2012,Z2012⟩,(R u57 Z2948 57),(R (R Z5008 u15 15) u79 79)⟩,⟨⟨(R (R Z1232 u86 86) u96 96),Z6986,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2295,(R Z7687 u64 64),Z2295,Z2295⟩,(R Z3207 u110 110),Z5226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5354,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6998,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2321,Z7699,Z2321,Z2321⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z6010 u108 108),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u78 Z1532 78),Z7161,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2678,Z3489⟩,⟨⟨(R u68 Z580 68),(R Z6518 u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1816 u67 67),Z7341,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u53 Z2820 53),Z3828⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6816,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z2026,Z7501,Z2026,Z2026⟩,(R u121 Z2973 121),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5411,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1328,Z7053,Z1328,Z1328⟩,⟨(R u112 Z2428 112),(R Z7725 u108 108),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3295⟩,⟨⟨Z384,(R Z6168 u64 64),Z384,Z384⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z7193,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,Z2714,Z3589⟩,⟨⟨(R u78 Z679 78),(R Z6628 u64 64),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u68 Z1860 68),Z7398,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2883 u64 64),Z3876⟩,⟨⟨(R u68 Z1008 68),Z6867,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 Z2070 112),Z7586,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 Z3013 57),(R (R Z5076 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5804,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u27 Z1398 27),Z7084,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2507,(R (R Z7762 u64 64) u108 108),Z2507,Z2507⟩,Z3357⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6298,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7244 u110 110),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u117 Z2738 117),Z3647⟩,⟨⟨Z758,(R Z6706 u64 64),Z758,Z758⟩,⟨Z1937,Z7432,Z1937,Z1937⟩,Z2911,(R (R (R (R Z4912 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1135,(R Z6900 u64 64),Z1135,Z1135⟩,⟨(R u106 Z2182 106),Z7640,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3093,(R (R Z5130 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z5861,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1471,Z7119,Z1471,Z1471⟩,⟨Z2611,(R (R Z7826 u64 64) u108 108),Z2611,Z2611⟩,Z3417⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6374,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u106 Z1743 106),(R Z7288 u110 110),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2758 53),Z3735⟩,⟨⟨(R (R Z890 u2 2) u22 22),Z6752,(R (R Z890 u2 2) u22 22),(R (R Z890 u2 2) u22 22)⟩,⟨Z1977,(R Z7456 u108 108),Z1977,Z1977⟩,(R u121 Z2935 121),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨Z1179,(R Z6970 u64 64),Z1179,Z1179⟩,⟨Z2233,(R Z7673 u108 108),Z2233,Z2233⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z5178 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1279 121),Z7025,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u110 110),Z7703,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3243⟩,⟨⟨(R u4 Z352 4),Z6042,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1553,(R Z7168 u110 110),Z1553,Z1553⟩,Z2684,Z3498⟩,⟨⟨(R Z595 u108 108),(R Z6532 u64 64),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u4 Z1825 4),Z7347,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2835 117),Z3837⟩,⟨⟨(R u4 Z978 4),(R Z6824 u108 108),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2033,(R Z7511 u64 64),Z2033,Z2033⟩,(R u121 (R u106 Z2978 106) 121),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5534,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1337,(R Z7067 u64 64),Z1337,Z1337⟩,⟨(R u112 Z2433 112),(R Z7732 u64 64),(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R u112 Z3302 112)⟩,⟨⟨(R u1 Z398 1),Z6198,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1607 32),Z7199,(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2718,Z3596⟩,⟨⟨(R u78 Z684 78),(R Z6650 u64 64),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u117 Z1900 117),Z7409,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2898,Z3880⟩,⟨⟨(R u68 Z1015 68),(R Z6873 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 Z2076 112),(R Z7604 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z3027 121),(R (R Z5083 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5808,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1407 32),Z7095,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7781 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3375⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z6314,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R u65 Z1692 65),Z7251,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2742 117),Z3684⟩,⟨⟨Z811,Z6720,Z811,Z811⟩,⟨Z1947,Z7437,Z1947,Z1947⟩,(R u57 Z2920 57),(R (R (R (R Z4917 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1156,Z6907,Z1156,Z1156⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7651 u64 64),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R Z3101 u108 108),(R (R Z5137 u22 22) u86 86)⟩⟩,⟨⟨⟨Z310,Z5867,Z310,Z310⟩,⟨Z1481,(R Z7127 u64 64),Z1481,Z1481⟩,⟨Z2645,(R Z7835 u108 108),Z2645,Z2645⟩,Z3424⟩,⟨⟨(R u4 Z548 4),Z6414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1750,Z7296,Z1750,Z1750⟩,(R u117 Z2782 117),Z3754⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6762,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z1995,(R Z7460 u64 64),Z1995,Z1995⟩,(R u121 Z2939 121),(R (R Z4975 u15 15) u79 79)⟩,⟨⟨(R u32 Z1191 32),(R Z6977 u108 108),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2238 u108 108),(R Z7677 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3180 u64 64),(R (R Z5183 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5393,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1299,Z7039,Z1299,Z1299⟩,⟨Z2356,(R Z7713 u108 108),Z2356,Z2356⟩,Z3254⟩,⟨⟨(R u68 Z366 68),Z6078,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z7177,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,Z2697,Z3540⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z6550 u108 108),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u4 Z1833 4),(R Z7361 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2845 117),Z3859⟩,⟨⟨(R u4 Z986 4),Z6829,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2056 u48 48),(R Z7552 u108 108),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 (R u106 Z2982 106) 121),(R (R Z5049 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z5698,Z175,Z175⟩,⟨(R u27 Z1346 27),Z7075,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u112 Z2488 112),Z7739,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3331⟩,⟨⟨(R u65 Z421 65),Z6226,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1612 32),Z7227,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2724 53),Z3617⟩,⟨⟨(R u78 Z692 78),(R Z6670 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u117 Z1909 117),Z7423,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2903,Z3884⟩,⟨⟨(R u53 Z1041 53),(R Z6883 u64 64),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7628 u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z3039 121),(R (R Z5103 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z5816,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R (R Z1441 u91 91) u96 96),Z7109,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2575,(R Z7796 u64 64),Z2575,Z2575⟩,Z3382⟩,⟨⟨(R u78 Z478 78),(R Z6334 u110 110),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1703 65),(R Z7264 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2747 117),Z3692⟩,⟨⟨(R u65 Z849 65),Z6733,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z7441,Z1963,Z1963⟩,(R u57 Z2927 57),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1161,Z6932,Z1161,Z1161⟩,⟨Z2193,Z7657,Z2193,Z2193⟩,Z3105,(R (R Z5146 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z5962,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1496,Z7143,Z1496,Z1496⟩,⟨Z2662,(R Z7842 u64 64),Z2662,Z2662⟩,Z3441⟩,⟨⟨(R u4 Z557 4),Z6454,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1765,Z7318,Z1765,Z1765⟩,(R Z2805 u86 86),Z3780⟩,⟨⟨Z917,Z6781,Z917,Z917⟩,⟨Z2008,(R Z7474 u108 108),Z2008,Z2008⟩,(R u121 Z2944 121),(R (R Z4998 u15 15) u79 79)⟩,⟨⟨(R (R Z1229 u86 86) u96 96),Z6982,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2266 u42 42),(R Z7683 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3199,(R (R Z5189 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5406,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1311,Z7047,Z1311,Z1311⟩,⟨Z2413,Z7720,Z2413,Z2413⟩,Z3260⟩,⟨⟨(R u68 Z373 68),(R Z6100 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1566 27),Z7188,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2706,Z3566⟩,⟨⟨(R u78 Z634 78),Z6574,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1848 68),(R Z7387 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2859,Z3868⟩,⟨⟨(R u68 Z999 68),Z6839,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u112 Z2064 112),(R Z7574 u110 110),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z5070 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5741,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u27 Z1363 27),Z7079,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),(R Z7753 u64 64),(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,Z3351⟩,⟨⟨(R u65 Z428 65),Z6250,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1620 32),(R Z7237 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2729 53),Z3635⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z6686 u64 64) u108 108),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u117 Z1917 117),Z7428,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2907,(R (R (R (R Z4905 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨(R u117 Z1067 117),Z6889,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),Z7636,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3075 u64 64),(R (R Z5111 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u78 Z269 78),Z5837,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1446 u96 96),(R Z7114 u110 110),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2602,(R Z7818 u108 108),Z2602,Z2602⟩,Z3390⟩,⟨⟨Z493,(R Z6348 u64 64),Z493,Z493⟩,⟨(R (R Z1736 u2 2) u42 42),Z7281,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u117 Z2752 117),Z3727⟩,⟨⟨(R (R Z885 u2 2) u22 22),(R Z6743 u108 108),(R (R Z885 u2 2) u22 22),(R (R Z885 u2 2) u22 22)⟩,⟨(R Z1972 u110 110),Z7450,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2931 121),(R (R Z4929 u15 15) u79 79)⟩,⟨⟨Z1169,Z6940,Z1169,Z1169⟩,⟨Z2207,Z7667,Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5163 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5982,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1500,Z7156,Z1500,Z1500⟩,Z2667,Z3470⟩,⟨⟨(R u4 Z564 4),Z6506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1808,Z7334,Z1808,Z1808⟩,(R u53 Z2809 53),Z3803⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R Z6788 u108 108),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z2014,(R Z7484 u110 110),Z2014,Z2014⟩,(R u57 Z2950 57),(R (R Z5010 u15 15) u79 79)⟩,⟨⟨(R Z1233 u96 96),(R Z6988 u110 110),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2299,Z7688,Z2299,Z2299⟩,(R Z3208 u110 110),Z5234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5364,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1268 121),(R Z7000 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2334,(R Z7700 u108 108),Z2334,Z2334⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z346 4),Z6022,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u78 Z1536 78),(R Z7162 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2679,Z3491⟩,⟨⟨(R u68 Z583 68),Z6526,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1817 u67 67),(R Z7342 u64 64),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u53 Z2821 53),Z3829⟩,⟨⟨Z970,Z6818,Z970,Z970⟩,⟨Z2027,Z7506,Z2027,Z2027⟩,(R u121 Z2974 121),(R (R Z5031 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5412,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1331,Z7056,Z1331,Z1331⟩,⟨(R u112 Z2429 112),(R (R Z7726 u64 64) u108 108),(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R u112 Z3296 112)⟩,⟨⟨Z387,Z6174,Z387,Z387⟩,⟨(R (R Z1601 u91 91) u96 96),Z7195,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2715,Z3591⟩,⟨⟨(R u78 Z680 78),(R Z6634 u108 108),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1863 68),Z7399,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2892,Z3877⟩,⟨⟨(R u68 Z1010 68),(R Z6868 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 Z2071 112),(R Z7587 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5805,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z7089,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7765 u64 64) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3359⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z6302,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1659,Z7245,Z1659,Z1659⟩,(R u117 Z2739 117),Z3651⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z6710 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1939,(R Z7433 u64 64),Z1939,Z1939⟩,(R u57 Z2914 57),(R (R (R (R Z4913 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1137,Z6902,Z1137,Z1137⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z7641,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,Z3096,(R (R Z5133 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z304 u3 3),Z5862,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1473,Z7122,Z1473,Z1473⟩,⟨Z2623,(R (R Z7829 u64 64) u110 110),Z2623,Z2623⟩,Z3418⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6378,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨Z1744,(R (R Z7289 u64 64) u110 110),Z1744,Z1744⟩,(R u53 Z2761 53),Z3738⟩,⟨⟨Z899,Z6753,Z899,Z899⟩,⟨Z1982,(R Z7457 u110 110),Z1982,Z1982⟩,(R u121 Z2936 121),(R (R Z4948 u15 15) u79 79)⟩,⟨⟨Z1180,Z6971,Z1180,Z1180⟩,⟨Z2234,(R Z7674 u110 110),Z2234,Z2234⟩,Z3177,(R (R Z5179 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5386,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1280 121),(R Z7029 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u110 110),(R Z7704 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3245⟩,⟨⟨(R u4 Z353 4),Z6046,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z7170,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,Z2691,Z3501⟩,⟨⟨Z599,Z6534,Z599,Z599⟩,⟨(R u4 Z1827 4),(R Z7348 u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2836 117),Z3839⟩,⟨⟨(R u4 Z980 4),Z6826,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2042,Z7520,Z2042,Z2042⟩,(R u121 Z2979 121),(R (R Z5043 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5575,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1338,Z7068,Z1338,Z1338⟩,⟨(R u112 Z2435 112),Z7734,(R u112 Z2435 112),(R u112 Z2435 112)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u1 Z405 1),Z6206,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1608 32),Z7200,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2721 53),Z3613⟩,⟨⟨(R u78 Z686 78),(R Z6652 u64 64),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u117 Z1903 117),Z7416,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2899,Z3881⟩,⟨⟨(R u68 Z1016 68),(R Z6876 u108 108),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2079,Z7616,Z2079,Z2079⟩,(R u121 Z3028 121),(R (R Z5084 u22 22) u86 86)⟩⟩,⟨⟨⟨Z225,Z5810,Z225,Z225⟩,⟨Z1409,Z7105,Z1409,Z1409⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7786 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3376⟩,⟨⟨(R u106 Z470 106),Z6322,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u65 Z1694 65),Z7255,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2743 117),Z3689⟩,⟨⟨(R u1 Z814 1),Z6725,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z7438,Z1954,Z1954⟩,(R u57 Z2921 57),(R (R (R (R Z4918 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨Z1157,Z6917,Z1157,Z1157⟩,⟨(R (R u106 Z2187 106) u110 110),Z7654,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R Z3102 u108 108),(R (R Z5139 u22 22) u86 86)⟩⟩,⟨⟨⟨Z323,Z5868,Z323,Z323⟩,⟨Z1485,Z7131,Z1485,Z1485⟩,⟨Z2649,(R (R Z7836 u64 64) u108 108),Z2649,Z2649⟩,Z3425⟩,⟨⟨(R u4 Z551 4),(R Z6430 u108 108),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u106 Z1752 106),Z7301,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 Z2784 117),Z3756⟩,⟨⟨(R Z914 u66 66),(R Z6763 u64 64),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1998,Z7468,Z1998,Z1998⟩,(R u121 Z2940 121),(R (R Z4977 u15 15) u79 79)⟩,⟨⟨(R u32 Z1200 32),(R Z6978 u110 110),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2239 u108 108),(R Z7680 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3182 u64 64),(R (R Z5186 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5403,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1300,Z7041,Z1300,Z1300⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7715,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3256⟩,⟨⟨(R u68 Z367 68),(R Z6082 u108 108),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z7179,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,Z2699,Z3546⟩,⟨⟨(R u78 Z631 78),(R Z6554 u110 110),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1836 4),(R Z7378 u108 108),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2846 117),Z3860⟩,⟨⟨(R u4 Z987 4),Z6830,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 Z2058 112),Z7555,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2999,(R (R Z5052 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5719,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u27 Z1347 27),Z7076,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u112 Z2489 112),(R Z7740 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R Z6230 u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1614 32),Z7232,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2725 53),Z3619⟩,⟨⟨(R u78 Z695 78),(R Z6672 u64 64),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u117 Z1911 117),Z7424,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2904,Z3885⟩,⟨⟨(R u117 Z1062 117),Z6884,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7633,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3052,(R (R Z5107 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z253 u2 2) u14 14) u22 22),Z5827,(R (R (R Z253 u2 2) u14 14) u22 22),(R (R (R Z253 u2 2) u14 14) u22 22)⟩,⟨(R (R Z1442 u91 91) u96 96),Z7111,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2581,(R Z7802 u64 64),Z2581,Z2581⟩,Z3384⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z6338,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1706,(R Z7273 u108 108),Z1706,Z1706⟩,(R u117 Z2748 117),Z3696⟩,⟨⟨(R u65 Z851 65),Z6734,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,Z7442,Z1966,Z1966⟩,(R u57 Z2928 57),(R (R Z4925 u15 15) u79 79)⟩,⟨⟨Z1163,Z6934,Z1163,Z1163⟩,⟨Z2194,Z7658,Z2194,Z2194⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z5147 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z5966,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1497,Z7152,Z1497,Z1497⟩,⟨Z2663,(R (R (R Z7845 u64 64) u108 108) u110 110),Z2663,Z2663⟩,Z3443⟩,⟨⟨(R u4 Z560 4),Z6486,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,Z7320,Z1782,Z1782⟩,Z2806,Z3787⟩,⟨⟨(R u27 Z935 27),Z6782,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2009,Z7477,Z2009,Z2009⟩,(R u121 Z2945 121),(R (R Z5003 u15 15) u79 79)⟩,⟨⟨(R (R Z1230 u86 86) u96 96),Z6983,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R Z2267 u48 48),(R (R Z7684 u64 64) u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3202,(R (R Z5191 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z5407,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1315,(R Z7048 u108 108),Z1315,Z1315⟩,⟨Z2415,Z7721,Z2415,Z2415⟩,Z3261⟩,⟨⟨(R u68 Z377 68),Z6110,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1568,Z7189,Z1568,Z1568⟩,Z2709,Z3568⟩,⟨⟨(R u78 Z635 78),Z6594,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1851 68),(R Z7390 u108 108),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2878,Z3873⟩,⟨⟨(R u68 Z1002 68),Z6845,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 Z2065 112),Z7576,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3010 57),(R (R Z5071 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5745,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u27 Z1364 27),Z7080,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z7754 u108 108),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,Z3352⟩,⟨⟨(R u65 Z430 65),(R Z6274 u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1623 32),Z7241,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2732 53),Z3637⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z6688 u64 64) u108 108),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1919,(R Z7429 u108 108),Z1919,Z1919⟩,Z2908,(R (R (R (R Z4907 u15 15) u22 22) u79 79) u86 86)⟩,⟨⟨(R u117 Z1069 117),(R Z6896 u108 108),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),Z7637,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3077 u64 64),(R (R Z5114 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z5856,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1447,Z7115,Z1447,Z1447⟩,⟨Z2605,Z7820,Z2605,Z2605⟩,Z3412⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6350,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R Z1738 u2 2) u42 42),(R Z7282 u64 64),(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,Z2753,Z3729⟩,⟨⟨(R (R Z887 u2 2) u22 22),Z6746,(R (R Z887 u2 2) u22 22),(R (R Z887 u2 2) u22 22)⟩,⟨Z1973,Z7451,Z1973,Z1973⟩,(R u121 Z2932 121),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1172,(R Z6941 u108 108),Z1172,Z1172⟩,⟨Z2226,(R Z7669 u110 110),Z2226,Z2226⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z5167 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5986,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1501 32),(R Z7157 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2668,Z3471⟩,⟨⟨(R u4 Z566 4),Z6510,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1813 u67 67),Z7337,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u53 Z2810 53),Z3823⟩,⟨⟨(R Z966 u67 67),Z6791,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z2018,(R (R Z7485 u64 64) u110 110),Z2018,Z2018⟩,(R u57 Z2951 57),(R (R Z5011 u15 15) u79 79)⟩,⟨⟨(R (R Z1234 u86 86) u96 96),Z6989,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2316,Z7694,Z2316,Z2316⟩,(R Z3209 u110 110),Z5263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20029 ok20029)

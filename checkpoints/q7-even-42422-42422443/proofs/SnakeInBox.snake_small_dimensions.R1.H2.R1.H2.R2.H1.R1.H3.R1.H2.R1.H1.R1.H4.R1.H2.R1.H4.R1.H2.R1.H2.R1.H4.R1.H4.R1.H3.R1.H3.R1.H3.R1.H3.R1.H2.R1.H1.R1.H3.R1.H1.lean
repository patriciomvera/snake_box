import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32199 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 882795692287361060) (lf 90117)) (node (lf 11611234443) (lf 810742496564248620) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 963883578008715342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 6789077437138304417806) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 15033491552) (lf 7305766440476973973564) (lf 13624270987)) (node (lf 33538661834773) (lf 981886979388424238) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881943) (lf 9372081019704308629600) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 8191345238716696985614) (lf 2056403) (lf 2056403))) (node (node (lf 98966248267908) (lf 112161729380396) (lf 98966248267908) (lf 98966248267908)) (node (lf 33539064504365) (lf 1144013269855010868) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553499295948) (lf 1130507970409906202) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089087) (lf 8191048005539336503318) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613441822734) (lf 119860458373196) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 56630151028807) (lf 1144052852273938486) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876195) (lf 1044959920871243838) (lf 1876195) (lf 1876195)) (node (lf 3473719) (lf 7010591495007622332442) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3424627) (lf 855775194034716710) (lf 1597579)) (node (lf 97318390292645) (lf 837764096744439852) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 1144027563506466894) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484325) (lf 8191048001141289992206) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174434898054) (lf 837764097616855084) (lf 8117540273311982485564) (lf 79174434898054)) (node (lf 134702322458773) (lf 117653516222510) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 1022425976460066828) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 6936696429023057936404) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893717) (lf 688174) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 981886979388424246) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 1022418281489170468) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 6936723451720333836310) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 14362001492) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1026922976333430842) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 127558583386192) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195205) (lf 8117540254620284813338) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3441021) (lf 8191210149419573297200) (lf 581639)) (node (lf 34637904994319) (lf 8486466138791496826924) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1144037459110920276) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 8191102044336818536462) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 102263507845178) (lf 8560262132181328658494) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 1144039658134208558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 1022439170734014478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783959) (lf 7010591491709087449108) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107389979) (lf 123157382692916) (lf 6107389979) (lf 6107389979)) (node (lf 12819308721) (lf 1008919572671742006) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621479638) (lf 1022424879364341808) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 8117414151631694954518) (lf 3277077) (lf 3277077))) (node (node (lf 88858040197222780681601030) (lf 125358956118106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 9298194943326812946490) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7010438364923710062604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 8191201133424225517600) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253521) (lf 12080685108) (lf 8191201146618365050936) (lf 1253521)) (node (lf 1450153) (lf 981883680853491758) (lf 1450153) (lf 1450153)) (node (lf 102762974726248130400518164) (lf 9371981935014948159574) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 7231979438893234110478) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 117656670634070) (lf 8560289168072744091736) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 9371783757939645825076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 846759199962005526) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056411) (lf 8191237155624174780436) (lf 2056411) (lf 2056411))) (node (node (lf 6375612431) (lf 16912449590) (lf 6375612431) (lf 6375612431)) (node (lf 13624729795) (lf 1026940568519524406) (lf 13624729795) (lf 13624729795)) (node (lf 6510321697) (lf 1022424880169648188) (lf 6510321697) (lf 6510321697)) (node (lf 3375405) (lf 6493974574551758274586) (lf 3375405) (lf 3375405))) (node (node (lf 11342766245) (lf 139653412798566) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 9298122895628379537484) (lf 44535388921869) (lf 44535388921869)) (node (lf 909411) (lf 8191237151226128269324) (lf 909411) (lf 909411)) (node (lf 3277145) (lf 6789194542823244169252) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3539303) (lf 8191147093527231856678) (lf 548875)) (node (lf 1417261) (lf 810742498980167724) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 8486484171881704013902) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 675618014800035854) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 983045) (lf 8191210156016643063868) (lf 1155085)) (node (lf 33538661720085) (lf 1135009369000722478) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631447) (lf 9372081023002843512934) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 6124994653782087483412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83573018345606) (lf 119858310889516) (lf 83573018345606) (lf 83573018345606)) (node (lf 1423171021246464044) (lf 981883682867068980) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825498701915) (lf 1022438072027676698) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310257855) (lf 7010483406417541988374) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15100813465) (lf 13691191372) (lf 15100813465) (lf 15100813465)) (node (lf 118210990497987) (lf 8043699252721969889338) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 972885279906660420) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 8191183115727181119514) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 8560145025396877279270) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 918828890037256236) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 1035945568885194836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484269) (lf 6936696425724523053070) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 9060384814) (lf 882809985938522174) (lf 1187857)) (node (lf 9002839869819446395028) (lf 981902372551442478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297449857048) (lf 1022439170599796748) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023543) (lf 7010501419716539875348) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 15301640238) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 102262634922038) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 124805576261668) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 8191102048734865047574) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 15435874388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 8412679170193105797178) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 1044959922616074328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 6936714450018637217824) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3359103) (lf 8117450194722365145136) (lf 1630343)) (node (lf 91277957943850287122137102) (lf 981879284820557868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 139646433427540) (lf 14698569875) (lf 14698569875)) (node (lf 15906709681) (lf 7969786151448175050766) (lf 15906709681) (lf 15906709681))) (node (node (lf 11879587985) (lf 113258624122958) (lf 999906875724660804) (lf 11879587985)) (node (lf 1515577) (lf 139646433427502) (lf 1515577) (lf 1515577)) (node (lf 122610379350219) (lf 1022408384810631188) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147481) (lf 7010609506107596963860) (lf 8121147481) (lf 8121147481))) (node (node (lf 119857170497674) (lf 138550545711156) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685090977) (lf 1144027563506122806) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 846777891659677752) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 8117423158830949711894) (lf 3440927) (lf 3440927))) (node (node (lf 126455112851590) (lf 139652607492186) (lf 126455112851590) (lf 126455112851590)) (node (lf 5302214667) (lf 8265069198701746569292) (lf 5302214667) (lf 5302214667)) (node (lf 66527500738601) (lf 7010483400919983849484) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391829) (lf 8191210140623480274976) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646745) (lf 1105974) (lf 8117423177522647384120) (lf 1646745)) (node (lf 3959857203) (lf 5637586990) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 9298167939321234718810) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 8117423154432903200782) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1135030260460388448) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 7896134304032744914996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 1022425977131155478) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566525) (lf 8191327227616722354196) (lf 8389566525) (lf 8389566525))) (node (node (lf 6375563287) (lf 12482936890) (lf 6375563287) (lf 6375563287)) (node (lf 55531042054213) (lf 1144034160575987766) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 1022435875286089788) (lf 6510223393) (lf 6510223393)) (node (lf 3440943) (lf 7231844337501482516506) (lf 3440943) (lf 3440943))) (node (node (lf 11879653541) (lf 810742494416715820) (lf 11879653541) (lf 11879653541)) (node (lf 59928820162573) (lf 9298194953222417596492) (lf 59928820162573) (lf 59928820162573)) (node (lf 811083) (lf 8191345237617185357836) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 6936804524210208047140) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 828753596270444582) (lf 1204357)) (node (lf 33538393350181) (lf 981879282806997036) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 8412724217184495861838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693613) (lf 5903651735997144842254) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 16912449541) (lf 8191237177614407335996) (lf 112711552868493)) (node (lf 103916265447603) (lf 1135019264605519918) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 1022401787203895308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 8191029990041315360788) (lf 8121131093) (lf 8121131093))) (node (node (lf 117657878806662) (lf 11543707692) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916399665325) (lf 9298167918430513791028) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 1022418281220735008) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148555359906676926) (lf 8117288050842128351254) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3422855203) (lf 117661569302606) (lf 3422855203) (lf 3422855203)) (node (lf 118211393151171) (lf 927843783457488954) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076771388835266596) (lf 1044959921273897028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 8191201130125690634266) (lf 3391803) (lf 3391803)))) (node (node (node (lf 565253) (lf 3449251) (lf 7010591507102250238000) (lf 565253)) (node (lf 6936768500368374268044) (lf 7896134299634698403884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 1026940568519524436) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449927759) (lf 7969714093854136991758) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 98964972961844) (lf 891817185193279550) (lf 5435957263)) (node (lf 31339772796967) (lf 1144031961552699438) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008925627905540248) (lf 1022405085873045518) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147447) (lf 6936723450620822208532) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 17046683694) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 981896874993221686) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025162959) (lf 1022420480646676518) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 119861129461846) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094345) (lf 8265123232001670463546) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288199) (lf 6051171644292049518604) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 7231916398394055458848) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187975) (lf 3473791) (lf 972874282441506864) (lf 1187975)) (node (lf 11215841098488869093392) (lf 8486511174787770613804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076869) (lf 9371927891819419615318) (lf 51133264076869) (lf 51133264076869)) (node (lf 15973843120) (lf 7305739393590442262542) (lf 15973843120) (lf 15973843120))) (node (node (lf 1812111379) (lf 1135020364855738446) (lf 8560280149878373056580) (lf 1812111379)) (node (lf 11511308765289750265880) (lf 98964100005940) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610245066907) (lf 1022424877485293588) (lf 122610245066907) (lf 122610245066907)) (node (lf 66527500640313) (lf 8191201126827155750932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813719) (lf 13825065014) (lf 2214813719) (lf 2214813719)) (node (lf 104466222612640) (lf 139646433132598) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510338137) (lf 1130507972423172152) (lf 6510338137) (lf 6510338137)) (node (lf 3211553) (lf 8191237156723686408214) (lf 3211553) (lf 3211553))) (node (node (lf 3288670247) (lf 138553498501216) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 9298086866831360507980) (lf 14698520779) (lf 14698520779)) (node (lf 15638257833) (lf 7010591487311040937996) (lf 15638257833) (lf 15638257833)) (node (lf 3359063) (lf 999887084515360800) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 13691314252) (lf 8117450199120411656248) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 125351036895278) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511405016791359471638) (lf 9371981937213971415130) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 8117450176030667472910) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 126452897874022) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 9298086853637220974644) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718556749) (lf 1022438071759241238) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852565098911132447113276) (lf 6493947550754970746902) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228046863) (lf 125356808634426) (lf 4228046863) (lf 4228046863)) (node (lf 125907840311491) (lf 1035953265466703926) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961569) (lf 1044959920737026108) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309873) (lf 8191075029336124031002) (lf 3309873) (lf 3309873))) (node (node (lf 15637815465) (lf 981879282806931500) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1026933971449708622) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 6936642382528994508814) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 7010609514903689986084) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 7231970444888118886438) (lf 1335431)) (node (lf 59926403915789) (lf 1144008871808253996) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439694991) (lf 1035941172046774350) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941733) (lf 7231817309306648477710) (lf 1941733) (lf 1941733))) (node (node (lf 918828891648401540) (lf 17046683653) (lf 8191246184813662093372) (lf 918828891648401540)) (node (lf 134702859493557) (lf 1008919572671741998) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 1022413881831981068) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 7969687075554907602964) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 442414) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451415) (lf 1022435873407041568) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523817057) (lf 7010501420816051503126) (lf 8523817057) (lf 8523817057))) (node (node (lf 12013838499) (lf 126457662455886) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8412643141396086767674) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 1022439174492110918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 8117423161029972967450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3219847) (lf 7010609521500759752752) (lf 1613957)) (node (lf 8707709974640019669132) (lf 981879282807242796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1026943867054456916) (lf 6107603027) (lf 6107603027)) (node (lf 7449731119) (lf 7010501416418004992014) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 138547391594550) (lf 990896377800818750) (lf 3288604689)) (node (lf 34638307680295) (lf 1135026961187029038) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 1022424877082640398) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 6936768486617095995412) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 113261777895476) (lf 14563942553) (lf 14563942553)) (node (lf 17047216314) (lf 1144026463994478646) (lf 17047216314) (lf 17047216314)) (node (lf 140202699612375) (lf 1022435873809694758) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260685) (lf 8191183113528157863958) (lf 3260685) (lf 3260685))) (node (node (lf 8412526040113556504708) (lf 14362280022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 8486511182484352008250) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 8191020978444014092300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457359) (lf 8191183119025716002848) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187973) (lf 11543814188) (lf 7010609525898806263864) (lf 1187973)) (node (lf 11879686313) (lf 1135001672419835948) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 9298167937122211463254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 7010609502809062080526) (lf 958547) (lf 958547))) (node (node (lf 3422773267) (lf 126452897726548) (lf 990910671452045392) (lf 3422773267)) (node (lf 101716906541208) (lf 8043618184630142189620) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029609626) (lf 1022439171136667668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007707) (lf 8117423157731438084116) (lf 1007707) (lf 1007707))) (node (node (lf 2214780943) (lf 15033172022) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 117655797940278) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 1022435875017654328) (lf 6510321753) (lf 6510321753)) (node (lf 3195173) (lf 8117540252421261557782) (lf 3195173) (lf 3195173))) (node (node (lf 3825541157) (lf 138553766936676) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1026932871938080844) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 7231979437793722482700) (lf 893027) (lf 893027)) (node (lf 3490135) (lf 6789149506826970382372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476770955) (lf 1106004) (lf 8191327247407931654200) (lf 11476770955)) (node (lf 12550824099) (lf 918836583665713198) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 8486529217773582450784) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 8191246159524894654478) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 11543101484) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150619963546) (lf 1008905279020630068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218701) (lf 1022405086678351898) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703836) (lf 7231817313704694988822) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960966120767406094) (lf 139650460008506) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1026930679425286276) (lf 1135033558256894006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709958062240) (lf 1022435875420307518) (lf 123709958062240) (lf 123709958062240)) (node (lf 3473717) (lf 6936768489915630878746) (lf 3473717) (lf 3473717))) (node (node (lf 3959791659) (lf 1144008871808188460) (lf 3959791659) (lf 3959791659)) (node (lf 1062970472097464516) (lf 1144027563506171982) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941675) (lf 8191020979543525720078) (lf 1941675) (lf 1941675)) (node (lf 3424613) (lf 8191201135623248773156) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 7969876235535350530084) (lf 286725)) (node (lf 12550758563) (lf 7896017206044386557996) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097415308) (lf 9298122896727891165262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859787) (lf 6936651389728249266190) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 15301910628) (lf 855787288662622268) (lf 11476885643)) (node (lf 33538930286629) (lf 1008908577555300398) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 9298194966416557129828) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 8560280120191559106574) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 113261241024556) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 8265105214304626065460) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1022424877887946778) (lf 1826911) (lf 1826911)) (node (lf 8523604031) (lf 6493974572352735019030) (lf 8523604031) (lf 8523604031))) (node (node (lf 1318945) (lf 123158993305676) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 7600977394952135344186) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892579) (lf 1022425980218163268) (lf 1892579) (lf 1892579)) (node (lf 3522871) (lf 828746999200677914) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3473779) (lf 7969849215037097885734) (lf 1335443)) (node (lf 97318390292621) (lf 9297996777246626889772) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 9372081009808703979598) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906676941) (lf 6125039686479826386958) (lf 15906676941) (lf 15906676941))) (node (node (lf 927820697673220230) (lf 918828887084204039) (lf 8191327249606954909756) (lf 927820697673220230)) (node (lf 6936804533563976614036) (lf 125351037141038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426865689) (lf 124803965648908) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549813) (lf 7010483405318030360596) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 14362001454) (lf 3825475609) (lf 3825475609)) (node (lf 34638576148527) (lf 1008908577555300406) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 1022420480512458788) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 7010510428015306260502) (lf 3514795) (lf 3514795))) (node (node (lf 55528357437477) (lf 14630469716) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 102262635135034) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 1022438076188426328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 8191327230915257237530) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3473789) (lf 7305793455477668479024) (lf 1171591)) (node (lf 34637770711055) (lf 963864886311043116) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 1144039658134208596) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 7231916388498450808846) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 1144016568860000314) (lf 8191345265104976052286) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1135033558256893998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584816600607743361050) (lf 1022401787740766228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 7231952420594004721684) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308705) (lf 1026933971449659446) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465621479630) (lf 124806381568048) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293461) (lf 8191201127926667378710) (lf 3293461) (lf 3293461))) (node (node (lf 92370185240710) (lf 126458467762266) (lf 92370185240710) (lf 92370185240710)) (node (lf 5302231115) (lf 1135009369001230394) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 8191029985643268849676) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 855771895499833376) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384593) (lf 12080021511) (lf 8560136028093227171896) (lf 1384593)) (node (lf 1450129) (lf 1008905279020367918) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 1135024762164019286) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 7305766415188206534670) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 119855693889626) (lf 8560289170271767347292) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 8043699249423435006004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 1022420479572934678) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056379) (lf 8560172037099036901396) (lf 2056379) (lf 2056379))) (node (node (lf 6375858209) (lf 17046683702) (lf 6375858209) (lf 6375858209)) (node (lf 8338874188302428700867) (lf 1035947767908483126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 1022425979681292348) (lf 6510288977) (lf 6510288977)) (node (lf 3440941) (lf 6789122479731647971354) (lf 3440941) (lf 3440941))) (node (node (lf 11879653543) (lf 16912449656) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 8486484170782192386124) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007727) (lf 972854491232206860) (lf 1007727) (lf 1007727)) (node (lf 3293529) (lf 6936768495413189017636) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286739) (lf 3260777) (lf 6936804525309719674918) (lf 286739)) (node (lf 33538124898341) (lf 9371756731943835041836) (lf 33538124898341) (lf 33538124898341)) (node (lf 61029271347279) (lf 981897976518230094) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941613) (lf 7969669057857863204878) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 1089656) (lf 8560145037491505184828) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 1144016568389681198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1022395190134030348) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 6789077440436839301140) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 123156845821996) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107381) (lf 9298140896832749518900) (lf 12685107381) (lf 12685107381)) (node (lf 6510338139) (lf 1130525562596212762) (lf 6510338139) (lf 6510338139)) (node (lf 1148555360443678942) (lf 7231844335302459260950) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813457) (lf 138552156323916) (lf 15100813457) (lf 15100813457)) (node (lf 118211393167559) (lf 8265060181606887161914) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 1022438074846249028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 7010609509406131847194) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106501) (lf 3375481) (lf 8117450189224807006246) (lf 106501)) (node (lf 103915728511117) (lf 9298077842039919706156) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 117655797940308) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 7010483402019495477262) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 8926461998) (lf 7969876249829001691198) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 1008923970718318638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1044959917515800588) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523817079) (lf 7969732111551181389844) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 15435874350) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 1135009369000722486) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 1022438072698765348) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 7010555464011580047382) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499043) (lf 983124) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 963872582892437562) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 1044959922884509788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375437) (lf 7010501426313609642016) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204817) (lf 3383707) (lf 8191237171017337569328) (lf 204817)) (node (lf 91277957943849737030778894) (lf 9298140892434703007788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 8265123247394833252438) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15973843176) (lf 8191147080333092323342) (lf 15973843176) (lf 15973843176))) (node (node (lf 792721505079378060) (lf 1135020364117164037) (lf 8117540277710028996676) (lf 792721505079378060)) (node (lf 66524279136309) (lf 837768490630168628) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350171) (lf 1022418280415428628) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121032793) (lf 7231970434992514236436) (lf 8121032793) (lf 8121032793))) (node (node (lf 119859250946194) (lf 139650057355316) (lf 119859250946194) (lf 119859250946194)) (node (lf 12685025441) (lf 117653516222518) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051153) (lf 1022420481854636088) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473695) (lf 8191210135125922136086) (lf 3473695) (lf 3473695))) (node (node (lf 126455045701766) (lf 125359358771296) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107521035) (lf 8412643151291691417676) (lf 6107521035) (lf 6107521035)) (node (lf 13282196222757233557544) (lf 8191075021639542636556) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424597) (lf 8117450185926272122912) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646761) (lf 12483338298) (lf 8191210153817619808312) (lf 1646761)) (node (lf 3959873587) (lf 117653515976750) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9371954915616207143002) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 8191210130727875624974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 125353252028516) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 8043708256622689763380) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 124804636737558) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389500989) (lf 8191345242015231868948) (lf 8389500989) (lf 8389500989))) (node (node (lf 4228079631) (lf 117660227125306) (lf 4228079631) (lf 4228079631)) (node (lf 55531042086981) (lf 1035951066443415606) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 990895278759051324) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457327) (lf 720660608143589402) (lf 3457327) (lf 3457327))) (node (node (lf 12416524453) (lf 94561624244268) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 9371981929517390020684) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 5534689832924518449166) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 7010591500505180471332) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 8117396146029278461990) (lf 1335429)) (node (lf 26941055082509) (lf 1008900880973873196) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 1008919574282502222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501005) (lf 6789095451536813932558) (lf 8389501005) (lf 8389501005))) (node (node (lf 774698310208405636) (lf 16912523388) (lf 8560172059089269456956) (lf 774698310208405636)) (node (lf 101716973740197) (lf 1144026463994478638) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022405085738827788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 5903651739295679725588) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 9371954894725486215220) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338127) (lf 1022420480244023328) (lf 6510338127) (lf 6510338127)) (node (lf 9408965512754617893054) (lf 8191075027137100775446) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3422904355) (lf 119860592590926) (lf 3422904355) (lf 3422904355)) (node (lf 127007486173379) (lf 7896134307331279798330) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307766132933) (lf 124807857963078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 8560136011600552755226) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3473785) (lf 7231952435987167510576) (lf 1155205)) (node (lf 8707709976289488486564) (lf 8265069181109560524844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 1035947767908483156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449927727) (lf 8117288046444081840142) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 1135006071070359604) (lf 7969885257028256448574) (lf 2214731789)) (node (lf 34638441930791) (lf 1008926169741606958) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159866687640) (lf 1022413881966198798) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523800679) (lf 7010510426915794632724) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 12080037940) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 1008918473160097846) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862871) (lf 1022421580158320678) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 7010591492808599076886) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 123159664394326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 8412697184591615311930) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 6936615359831718608908) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359055) (lf 8191147090228696973344) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1253511) (lf 3506559) (lf 999895880608383024) (lf 1253511)) (node (lf 1369121227842846736) (lf 9298167914032467279916) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51133264076821) (lf 8412724221582542372950) (lf 51133264076821) (lf 51133264076821)) (node (lf 15973810352) (lf 7969822180245194080270) (lf 15973810352) (lf 15973810352))) (node (node (lf 3422724115) (lf 123151745449989) (lf 990900775847329862) (lf 3422724115)) (node (lf 11511308765289616048152) (lf 1144013269854765108) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245001371) (lf 124804502519828) (lf 122610245001371) (lf 122610245001371)) (node (lf 113643491687329514818043960) (lf 7231979442191768993812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214813711) (lf 688182) (lf 2214813711) (lf 2214813711)) (node (lf 104466222547104) (lf 981902372551442486) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510338129) (lf 1022424879901212728) (lf 6510338129) (lf 6510338129)) (node (lf 3244321) (lf 7969885235038023893014) (lf 3244321) (lf 3244321))) (node (node (lf 3825541159) (lf 139653010145376) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 963882476215369804) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 7231952416195958210572) (lf 15638241481) (lf 15638241481)) (node (lf 3408215) (lf 8117540257918819696672) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1812045835) (lf 13825515598) (lf 972878680488017976) (lf 1812045835)) (node (lf 12550840499) (lf 8053506094) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215052822) (lf 1135026961187274842) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007251) (lf 8191237152325639897102) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 1135033558861054054) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 9371873829932193398836) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977997) (lf 999881587292880918) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664527069) (lf 6789095455934860443670) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6375530511) (lf 126456320278586) (lf 6375530511) (lf 6375530511)) (node (lf 125907840344261) (lf 125352379449398) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095064) (lf 1022424880303865918) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309875) (lf 8191093043734633545754) (lf 3309875) (lf 3309875))) (node (node (lf 15637881001) (lf 1008900880973807660) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 1035941170838667342) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 7010429358823966933006) (lf 1941731) (lf 1941731)) (node (lf 3514795) (lf 7231970443788607258660) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 7969840207837843128358) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 7896044227642150830124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 9298194954321929224270) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072813) (lf 693632413309550606) (lf 2072813) (lf 2072813))) (node (node (lf 1171471) (lf 17046741118) (lf 972880879511273532) (lf 1171471)) (node (lf 101716973625493) (lf 113257751363630) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 1022418279878557708) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 8191048004439824875540) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 12482723886) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 918836583665713206) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 1022438072430329888) (lf 6376087639) (lf 6376087639)) (node (lf 8389599329) (lf 8191093041535610290198) (lf 8389599329) (lf 8389599329))) (node (node (lf 11476983971) (lf 13825409102) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 927843785873408058) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 124809065988176) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309885) (lf 8191210137324945391642) (lf 3309885) (lf 3309885)))) (node (node (node (lf 122887) (lf 3375485) (lf 8117414165925346115632) (lf 122887)) (node (lf 8707709976289488437388) (lf 1008900880974118956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 1035951066443415636) (lf 5704933395) (lf 5704933395)) (node (lf 1958119) (lf 6789149494732342476814) (lf 1958119) (lf 1958119))) (node (node (lf 5436088337) (lf 138546787041287) (lf 999903577189777470) (lf 5436088337)) (node (lf 34638307680279) (lf 1144034160575987758) (lf 34638307680279) (lf 34638307680279)) (node (lf 52233044189211) (lf 124804099866638) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798647) (lf 7010555462912068419604) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 12080283700) (lf 14564139161) (lf 14564139161)) (node (lf 12819341497) (lf 113255335444534) (lf 12819341497) (lf 12819341497)) (node (lf 140202699612367) (lf 1022438072832983078) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326221) (lf 7010609507207108591638) (lf 3326221) (lf 3326221))) (node (node (lf 8412526040113757855876) (lf 138552827412566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 1008908579166224442) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 5682272791614206427148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490127) (lf 846764696245076000) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253509) (lf 11543830572) (lf 7231970454783723536440) (lf 1253509)) (node (lf 11879686289) (lf 1144008871808794668) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 9371954913417183887446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 7969840194643703595022) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 8926462036) (lf 999917870841004112) (lf 10134659219)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1022401787874983958) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 8191210134026410508308) (lf 1007675) (lf 1007675))) (node (node (lf 4228128791) (lf 15301640246) (lf 4228128791) (lf 4228128791)) (node (lf 13356277955) (lf 1135024762163740726) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 1022438074040942648) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227941) (lf 8191327228716233981974) (lf 3227941) (lf 3227941))) (node (node (lf 3825606697) (lf 139653278580836) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1135019264605585484) (lf 14698504387) (lf 14698504387)) (node (lf 1007725) (lf 8117423153333391573004) (lf 1007725) (lf 1007725)) (node (lf 3539287) (lf 6936723459416915230756) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13624254603) (lf 14362402902) (lf 8191345261806441168952) (lf 13624254603)) (node (lf 12550824083) (lf 927843783054671918) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 9298194964217533874272) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 990869989521752078) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 98967589650476) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 1026919677798547508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160135155916) (lf 1022407285701640218) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548161054703804) (lf 693636811356061718) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613844508694) (lf 113263388508236) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1026932878448541828) (lf 1144040757645852726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709823844512) (lf 1130522266477199422) (lf 123709823844512) (lf 123709823844512)) (node (lf 3359031) (lf 8117360110635189665818) (lf 3359031) (lf 3359031))) (node (node (lf 3959808043) (lf 810742494550982700) (lf 3959808043) (lf 3959808043)) (node (lf 990904631520952460) (lf 8043744299713359953998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958115) (lf 5682272792713718054926) (lf 1958115) (lf 1958115)) (node (lf 3457381) (lf 7231979450987862016036) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 8117450188125295378468) (lf 155655)) (node (lf 12550758539) (lf 8043591158634331406380) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 9371909873022863589454) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 7010438366023221690382) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 15301927012) (lf 7969849227131725791292) (lf 13624369291)) (node (lf 33538930286613) (lf 1026922976333217838) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1135033558257041510) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 5682272796012252938260) (lf 1859763) (lf 1859763))) (node (node (lf 5838921751) (lf 11543412780) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 8265123228703135580212) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 124804905173018) (lf 53332690034775) (lf 53332690034775)) (node (lf 69826975227999) (lf 6789122477532624715798) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6509830169) (lf 125358016593996) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 918836584202731578) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 124807723745348) (lf 1859779) (lf 1859779)) (node (lf 3178809) (lf 7969822186842263846938) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3506547) (lf 8117423167627042734118) (lf 1597587)) (node (lf 103915728511141) (lf 9371783753541599313964) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770998050958) (lf 1008923970718318676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15906676909) (lf 6493974567954688507918) (lf 15906676909) (lf 15906676909))) (node (node (lf 113259362508934) (lf 94566926450732) (lf 8560262131081817030716) (lf 113259362508934)) (node (lf 9002857885867424759972) (lf 8053751854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 1022435872064864268) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 8191075026037589147668) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972959257) (lf 14630469678) (lf 5972959257) (lf 5972959257)) (node (lf 4228341815) (lf 1026922976333217846) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 1022421580024102948) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 747680006884605974) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 15033172052) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 8043744288718243676218) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 1022439175700070488) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 8191345245313766752282) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3506557) (lf 882802289357127728) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 9298122878036193493036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1144040757645852756) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 7305703364793423233038) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 1026932871938015239) (lf 8117459212916736180292) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 1144040757645852718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825607806998102042) (lf 1022405086275698708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139654554501334) (lf 7969822183543728963604) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 120409073868939) (lf 126455917625396) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819243169) (lf 113257751363638) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621446862) (lf 1022438073504071728) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162391) (lf 855766397941694486) (lf 3162391) (lf 3162391))) (node (node (lf 1035920284480454790) (lf 14630715482) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 1144016568390189114) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 5903651734897633214476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 7969849211738563002400) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646737) (lf 12080701492) (lf 855785089639366712) (lf 1646737)) (node (lf 1466419) (lf 98964099989550) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1144031961552978006) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 855761999895183374) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 123154228772960) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 8265060178308352278580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 855766399216762902) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 972858889278717972) (lf 2072701) (lf 2072701))) (node (node (lf 1812127759) (lf 112162668904506) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 119854821228598) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 124807186874428) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 6936696432321592819738) (lf 3457325) (lf 3457325))) (node (node (lf 12416524455) (lf 17046683768) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 999876089399083020) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 7010555471708161441828) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 7010591501604692099110) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 927836086473244716) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784527) (lf 9298140911126400680014) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 8117243010447808053262) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797105876965343236) (lf 983047) (lf 7969876248729490063420) (lf 9887797105876965343236)) (node (lf 93091568025198314593337364) (lf 112155823800366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 1022398488668962828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 6936651393026784149524) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 125355869110316) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107373) (lf 8412724202890844700724) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1022407286104293408) (lf 53332690001999) (lf 53332690001999)) (node (lf 1148555360443678910) (lf 720658409120333846) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123156108083344) (lf 139651667968076) (lf 123156108083344) (lf 123156108083344)) (node (lf 127007486189767) (lf 918836586618650682) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 990899678416175172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326265) (lf 846761397710192666) (lf 3326265) (lf 3326265)))) (node (node (node (lf 172037) (lf 3408249) (lf 8191345251910836518950) (lf 172037)) (node (lf 130304007577741) (lf 9371864818334892130348) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 1135024762163740756) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7231844330904412749838) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 9060679726) (lf 8117450202418946539582) (lf 2214731791)) (node (lf 9002857885867424645268) (lf 117655797940270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 1022399588314824718) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147495) (lf 8117306064141126238228) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 983086) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 1144016568389681206) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195727) (lf 1022413883576811558) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227913) (lf 7231916392896497319958) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 16912449620) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 9298122885732774887482) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 1044957166320771166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440973) (lf 6789149504627947126816) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335889) (lf 3408255) (lf 891809488611885104) (lf 335889)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 981902374564741206) (lf 48933972369429) (lf 48933972369429)) (node (lf 130857723297968) (lf 6936804512115580141582) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1204243) (lf 1135020364721520718) (lf 8191327254005001420868) (lf 1204243)) (node (lf 11511025036863824265240) (lf 98961684086836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439131) (lf 1022420479438716948) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121032761) (lf 7969840197942238478356) (lf 8121032761) (lf 8121032761))) (node (node (lf 119859250946186) (lf 12482723894) (lf 119859250946186) (lf 119859250946186)) (node (lf 12416589985) (lf 125351037141046) (lf 12416589985) (lf 12416589985)) (node (lf 6510338141) (lf 855785090914435128) (lf 6510338141) (lf 6510338141)) (node (lf 3490079) (lf 8560145016600784257046) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8486430127586663841868) (lf 13893214411) (lf 13893214411)) (node (lf 15638257893) (lf 7231862344203410636812) (lf 15638257893) (lf 15638257893)) (node (lf 3473749) (lf 972865486348484640) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7379454317793767374980) (lf 12483354682) (lf 8560145035292481929272) (lf 7379454317793767374980)) (node (lf 3691405347) (lf 119852807667758) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151174) (lf 1035947769116541018) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 8560145012202737745934) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 1135032459349426276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 8265069185507607035956) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767885) (lf 972859989528608790) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389369917) (lf 5903651740395191353366) (lf 8389369917) (lf 8389369917))) (node (node (lf 6375563279) (lf 119859250413626) (lf 6375563279) (lf 6375563279)) (node (lf 97926090784102505085681668) (lf 1135030259721961526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 1022438074309378108) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522863) (lf 7969714100451206758426) (lf 3522863) (lf 3522863))) (node (node (lf 15637749925) (lf 927836086473179180) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 963883575726997582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 614443) (lf 5682263785514463297550) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 7969822192339821985828) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 8560118003799113007142) (lf 1138823)) (node (lf 33538393350157) (lf 94566053494828) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 9371954909019137376334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389500973) (lf 6936669404126758780942) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 16912449543) (lf 7969885255928744820796) (lf 918813498284261508)) (node (lf 103915996995749) (lf 113255335444526) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 1022407284762116108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 6936669407425293664276) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 139649520484396) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021037) (lf 1135006070466347060) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523620447) (lf 1022424878290599968) (lf 8523620447) (lf 8523620447)) (node (lf 8523849849) (lf 6789140491931134230550) (lf 8523849849) (lf 8523849849))) (node (node (lf 11208532131) (lf 123159127523406) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 8043708259921224646714) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 1022435875957178438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473723) (lf 855768596964950042) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 3539321) (lf 8117396151526836600880) (lf 1220741)) (node (lf 8707655931444491223180) (lf 927836089292013612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1135026961187029076) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 8191075022739054264334) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 8926462006) (lf 8191246185913173721150) (lf 3288473613)) (node (lf 34638441930775) (lf 1035947767908483118) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311374549144) (lf 846754801915494414) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800663) (lf 8117315071340380995604) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 102266661453876) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 112158239719478) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862863) (lf 1022424878693253158) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195149) (lf 828744800177422358) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 981886981401952314) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 7010402336126691033100) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408207) (lf 6936804522011184791584) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384583) (lf 3539327) (lf 8191327243009885143088) (lf 1384583)) (node (lf 1369121227708629008) (lf 9298194935630231552044) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 48933972254741) (lf 8486511197877514797142) (lf 48933972254741) (lf 48933972254741)) (node (lf 15839592624) (lf 8117396132835138928654) (lf 15839592624) (lf 15839592624))) (node (node (lf 1812127763) (lf 123154228576340) (lf 8191345269503022563398) (lf 1812127763)) (node (lf 12416622761) (lf 7600896326860307644468) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 1022435872601735188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1024123) (lf 855765298430066708) (lf 1024123) (lf 1024123))) (node (node (lf 4228128795) (lf 14362001462) (lf 4228128795) (lf 4228128795)) (node (lf 104465954111648) (lf 1008923970718318646) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338081) (lf 124806918438968) (lf 6510338081) (lf 6510338081)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 7046766631) (lf 126459138850916) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 981896874993287244) (lf 13893198019) (lf 13893198019)) (node (lf 15638241449) (lf 8191183108030599725068) (lf 15638241449) (lf 15638241449)) (node (lf 3424599) (lf 8191327234213792120864) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597722763) (lf 13825531982) (lf 999900278654894136) (lf 9597722763)) (node (lf 12148170915) (lf 138546787041326) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 1144034160576233562) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 7969885230639977381902) (lf 2007219) (lf 2007219))) (node (node (lf 10182981044251920580612) (lf 138547391594616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 963869282075836468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 1022439171270885398) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 6936669408524805292054) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6375858199) (lf 12483231802) (lf 6375858199) (lf 6375858199)) (node (lf 918844288368394372) (lf 1144039658134208566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 124807321092158) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375413) (lf 6789149501329412243482) (lf 3375413) (lf 3375413))) (node (node (lf 1400875) (lf 94566053429292) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 113257751412814) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 7969660050658608447502) (lf 2056429) (lf 2056429)) (node (lf 3375461) (lf 7969840206738331500580) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 8117414160427787976742) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 8043618180232095678508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 9371981930616901648462) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941709) (lf 7969687072256372719630) (lf 1941709) (lf 1941709))) (node (node (lf 3154255887) (lf 17046683655) (lf 990895278289190972) (lf 3154255887)) (node (lf 134702591025317) (lf 1135020364117164078) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 1022420478901846028) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 6051252713483388846100) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 13690830894) (lf 2214797333) (lf 2214797333)) (node (lf 139100905971885) (lf 927843783054671926) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 1044959918857977888) (lf 69825364451407) (lf 69825364451407)) (node (lf 211114689232992) (lf 6494001593950499291158) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 12013854883) (lf 138552290541646) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 9298086856935755857978) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229092) (lf 124809334456400) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 972862187813601306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3391869) (lf 8191201142220318539824) (lf 188423)) (node (lf 34637904994343) (lf 94566053740588) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 123153356161108) (lf 6107619411) (lf 6107619411)) (node (lf 2089199) (lf 7010510423617259749390) (lf 2089199) (lf 2089199))) (node (node (lf 5436219409) (lf 918836583665713157) (lf 8117540274411494113342) (lf 5436219409)) (node (lf 30239992635415) (lf 1026943867054456878) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 972855591482097678) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986667575) (lf 8117360107336654782484) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (node (lf 12819341489) (lf 963883575726948406) (lf 12819341489) (lf 12819341489)) (node (lf 140202699579599) (lf 1044959919260631078) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178773) (lf 7305757412386998288406) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 9298167921729048674362) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 5903633720499123699724) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178833) (lf 7969840204539308245024) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384581) (lf 1089582) (lf 7969840217733447778360) (lf 1384581)) (node (lf 1450157) (lf 9372080991117006307372) (lf 1450157) (lf 1450157)) (node (lf 102762974708232082422267924) (lf 1035945570093285462) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 8117414147233648443406) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 138547391594580) (lf 999920069864292432) (lf 10403094675)) (node (lf 33539064422427) (lf 837768494790950964) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956382669815962) (lf 1022405086409916438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072827) (lf 8560145015501272629268) (lf 2072827) (lf 2072827))) (node (node (lf 6375612439) (lf 15435874358) (lf 6375612439) (lf 6375612439)) (node (lf 13624713411) (lf 1144031961552699446) (lf 13624713411) (lf 13624713411)) (node (lf 6510321745) (lf 1044959920468590648) (lf 6510321745) (lf 6510321745)) (node (lf 3260709) (lf 8191345243114743496726) (lf 3260709) (lf 3260709))) (node (node (lf 7046832169) (lf 15436021862) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 8265105227498765598796) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 8191210129628363997196) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 7010510435711887654948) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10403045515) (lf 14630821978) (lf 8560289150480558047288) (lf 10403045515)) (node (lf 837768498751226002) (lf 102260219002926) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 9371981940512506298464) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 999877188910710798) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 11543167020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 98964100251700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295962) (lf 1022418280818081818) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054572732) (lf 7969687076654419230742) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960982613844508686) (lf 13690896460) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1026932878649892996) (lf 138546787582006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 990896378270679102) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 8191147086930162090010) (lf 3408183) (lf 3408183))) (node (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 8265105228598277226574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056431) (lf 5903633721598635327502) (lf 2056431) (lf 2056431)) (node (lf 3506533) (lf 8117423166527531106340) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155659) (lf 3506535) (lf 8191345250811324891172) (lf 155659)) (node (lf 837764100167843978) (lf 8264952087519248678956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232238784583) (lf 8265123242996786741326) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 7231799294908138962958) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 15436144742) (lf 8117423179721670639676) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 102262634922030) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1144040757646000230) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 117659287601196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570810925) (lf 8412697181293080428596) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034767) (lf 1130522264061280282) (lf 53332690034767) (lf 53332690034767)) (node (lf 115457101795695841518534718) (lf 6936696430122569564182) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1297089471455625232) (lf 126457528238156) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 7896125300132025040954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 1022435875822960708) (lf 1859747) (lf 1859747)) (node (lf 3211577) (lf 8117396139432208695322) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597603) (lf 3539315) (lf 8191210143922015158310) (lf 1597603)) (node (lf 97318390243469) (lf 8265060173910305767468) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998018190) (lf 1026938369496236116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484301) (lf 6789122473134578204686) (lf 16980484301) (lf 16980484301))) (node (node (lf 113259295359110) (lf 1135001673023848492) (lf 8191345264005464424508) (lf 113259295359110)) (node (lf 9002857885867424759956) (lf 138546787287086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584074776) (lf 1022438071088152588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 138554908639412) (lf 6493992585651732906004) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5973155865) (lf 15033172014) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 1035930175722176566) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 1022424878559035428) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 8117315072439892623382) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 15301640276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 8265105217603160948794) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 999917872787210328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 6789140497428692369440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3539325) (lf 7969876242132420296752) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 8265123224305089069100) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 138546787582036) (lf 14698569923) (lf 14698569923)) (node (lf 16040927409) (lf 792711605111881742) (lf 16040927409) (lf 16040927409))) (node (node (lf 11879456909) (lf 112159112495180) (lf 972885277557784644) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 138546787581998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350227) (lf 1022407285298987028) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147497) (lf 8117396136133673811988) (lf 8121147497) (lf 8121147497))) (node (node (lf 102264984453258) (lf 12080578612) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685090993) (lf 1135020364117164086) (lf 12685090993) (lf 12685090993)) (node (lf 1144036915530088654) (lf 999895880944042032) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3408159) (lf 7969849206241004863510) (lf 3408159) (lf 3408159))) (node (node (lf 1035920284480454790) (lf 138553095848026) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 9372080998813587701818) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 8191048000041778364428) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 8117423164328507850784) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384601) (lf 1089590) (lf 7969849224932702535736) (lf 1384601)) (node (lf 3691421747) (lf 113254932594734) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 9372081014206750490710) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7969849201842958352398) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1135030260326170720) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 927840484922605620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398294605) (lf 1022424877619511318) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389566557) (lf 999880487445594132) (lf 8389566557) (lf 8389566557))) (node (node (lf 4228079639) (lf 113262180548666) (lf 4228079639) (lf 4228079639)) (node (lf 55531042021443) (lf 1135026961187029046) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510288929) (lf 972880880249536572) (lf 6510288929) (lf 6510288929)) (node (lf 3408175) (lf 7010483408616565243930) (lf 3408175) (lf 3408175))) (node (node (lf 15637749927) (lf 139654889193596) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 9298167931624653324364) (lf 51132727140365) (lf 51132727140365)) (node (lf 909355) (lf 8191327223218675843084) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 8191147092427720228900) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 7231952430489609371686) (lf 1138821)) (node (lf 33538124898317) (lf 963864884029079596) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232104501263) (lf 9371927887421373104206) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 8191029986742780477454) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 1106040) (lf 8117450201319434911804) (lf 112711552835723)) (node (lf 93091568025196665124454420) (lf 112158239719470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 1022399588180606988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 7010438369321756573716) (lf 8121131109) (lf 8121131109))) (node (node (lf 117657945956486) (lf 126455380754476) (lf 117657945956486) (lf 117657945956486)) (node (lf 16980091067) (lf 8486511179185817124916) (lf 16980091067) (lf 16980091067)) (node (lf 6510338135) (lf 1022408385615937568) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443547838) (lf 7969714098252183502870) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2617548835) (lf 13825114190) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 9298077849736501100602) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 1022439174357893188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 7969840201240773361690) (lf 3359035) (lf 3359035)))) (node (node (node (lf 303109) (lf 3424633) (lf 6936804530807277813808) (lf 303109)) (node (lf 103915460010125) (lf 927836086876094508) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1144031961552699476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 720654011073822734) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 138547391594542) (lf 8191237178713918963774) (lf 3288473615)) (node (lf 34638441930803) (lf 1135024762163740718) (lf 34638441930803) (lf 34638441930803)) (node (lf 123159866687688) (lf 1022401787338113038) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121147479) (lf 6789149498030877360148) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 16912449582) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 112155823800374) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862875) (lf 1022418281623388198) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260681) (lf 8191147084731138834454) (lf 3260681) (lf 3260681))) (node (node (lf 99517413531813) (lf 17046683732) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 9371909862027747311674) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777095) (lf 5534662810227242549260) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 7010510433512864399392) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 8191246178216592326704) (lf 79791760605869320014184452)) (node (lf 11215841098488869093392) (lf 8412724198492798189612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 9298140915524447191126) (lf 46734814781461) (lf 46734814781461)) (node (lf 130857723297968) (lf 7010591488410552565774) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1543675923) (lf 1135020364117164039) (lf 8191345268403510935620) (lf 1543675923)) (node (lf 94300641405253634983526424) (lf 981883680853508148) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 121510733373595) (lf 1022421578950361108) (lf 121510733373595) (lf 121510733373595)) (node (lf 8120901689) (lf 8117414150532183326740) (lf 8120901689) (lf 8120901689))) (node (node (lf 981886983751221386) (lf 13690830902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104466222612656) (lf 8053751862) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690018385) (lf 1022421581366280248) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522847) (lf 8117450180428713984022) (lf 3522847) (lf 3522847))) (node (node (lf 2751782949) (lf 15033368672) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 927853681478058060) (lf 13758980291) (lf 13758980291)) (node (lf 15638257865) (lf 8191147079233580695564) (lf 15638257865) (lf 15638257865)) (node (lf 3490133) (lf 990879885126402080) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 13691297868) (lf 7969876246530466807864) (lf 1138699)) (node (lf 3691405331) (lf 123151745204270) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 9298194960918998990938) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 7969876223440722624526) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 126452763656294) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 927840487338524724) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057749) (lf 1022435872735952918) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 6125012669280108625942) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375858203) (lf 123157785346106) (lf 6375858203) (lf 6375858203)) (node (lf 112713432342723) (lf 1144037459110920246) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025179297) (lf 1022439173821022268) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 8117288053041151606810) (lf 3211569) (lf 3211569))) (node (node (lf 12416589993) (lf 963864884029014060) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 981897974504915022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 5903624714399380570126) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 8117396144929766834212) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 7010609516003201613862) (lf 1204359)) (node (lf 33538124849165) (lf 1135001672419295276) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439695047) (lf 9298185947122674466894) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315497005) (lf 7010456380421731205134) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 16912539772) (lf 8117459208518689669180) (lf 918828891447050372)) (node (lf 103916265447589) (lf 981897974504865838) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1022408384273760268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 693635711844433940) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 12080021550) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 1144013269855305780) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 124805307826208) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523849825) (lf 6936714444521079078934) (lf 8523849825) (lf 8523849825))) (node (node (lf 11476967587) (lf 125358150811726) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 8265069188806141919290) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 1022438074980466758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506491) (lf 7969849208440028119066) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1351813) (lf 3187075) (lf 8191183127821809025072) (lf 1351813)) (node (lf 8707709976289488486540) (lf 9298086849239174463532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1144034160575987796) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 6936714440123032567822) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 138546787041285) (lf 972881979022901310) (lf 5435957261)) (node (lf 31339772698647) (lf 119854821228590) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866572952) (lf 1022420479036063758) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523800631) (lf 6789194534027151147028) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 112162266251316) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 1135019264605519926) (lf 17114325179) (lf 17114325179)) (node (lf 122610245099727) (lf 124805710479398) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244301) (lf 8117396137233185439766) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 126458199326806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 8190993956846249820172) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440975) (lf 7010591498306157215776) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646727) (lf 3342721) (lf 8191345257408394657840) (lf 1646727)) (node (lf 11879686313) (lf 9371981911925203976236) (lf 11879686313) (lf 11879686313)) (node (lf 51132995510293) (lf 1008923972329013334) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 8191183109130111352846) (lf 958563) (lf 958563))) (node (node (lf 3422740499) (lf 123151745449991) (lf 8560280150977884684358) (lf 3422740499)) (node (lf 12416622745) (lf 7896044232040197341236) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1022438071625023508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040507) (lf 7969849205141493235732) (lf 1040507) (lf 1040507))) (node (node (lf 6375612443) (lf 14630469686) (lf 6375612443) (lf 6375612443)) (node (lf 103366442483872) (lf 1026938369496236086) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555800657) (lf 972878681226281016) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326241) (lf 999881586957221910) (lf 3326241) (lf 3326241))) (node (node (lf 3288670245) (lf 15301804132) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 1008918473160163404) (lf 14698537163) (lf 14698537163)) (node (lf 1049465172316979368) (lf 8191201122429109239820) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473751) (lf 8191345248612301635616) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10403029131) (lf 1089620) (lf 8117540271112959230008) (lf 10403029131)) (node (lf 12148170899) (lf 139646432886830) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 9372081016405773746266) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 8117459183229922230286) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 139646433427463) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029082) (lf 981883680853753908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 1130525562327777302) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104664395965) (lf 7010456384819777716246) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6375858191) (lf 138550948364346) (lf 6375858191) (lf 6375858191)) (node (lf 8412634141899923931268) (lf 126451891093558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095008) (lf 972881979761164350) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424565) (lf 8191102050933888303130) (lf 3424565) (lf 3424565))) (node (node (lf 3154485291) (lf 1135001672419229740) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 1135020364117213262) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 8117234003248553295886) (lf 1941707) (lf 1941707)) (node (lf 3391845) (lf 8117414159328276348964) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 8191201136722760400934) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 8264979109117012951084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131406606491791) (lf 1135020364117508174) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941677) (lf 8117261024846317568014) (lf 1941677) (lf 1941677))) (node (node (lf 5301985295) (lf 17046757502) (lf 999902477678149692) (lf 5301985295)) (node (lf 134702591025301) (lf 1144027563506122798) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 1022424876948422668) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 6789122476433113088020) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 13825065006) (lf 3825410069) (lf 3825410069)) (node (lf 1135011022429913260) (lf 963872580610506806) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087631) (lf 1022408385884373028) (lf 6376087631) (lf 6376087631)) (node (lf 3162371) (lf 6789149499130388987926) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 139651802185806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 9371873833230728282170) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8707908163813707907236) (lf 124809468690512) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3547567) (lf 999883785980477466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3416479) (lf 8117423173124600873008) (lf 319495)) (node (lf 26941189316623) (lf 8265105209906579554348) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 1135030259721961556) (lf 6107586579) (lf 6107586579)) (node (lf 1958095) (lf 7969741115451901263886) (lf 1958095) (lf 1958095))) (node (node (lf 9731956877) (lf 918836583665713159) (lf 8191327250706466537534) (lf 9731956877)) (node (lf 34638307581975) (lf 1135030259721961518) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 1022438071222370318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783975) (lf 6936804515414115024916) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107127819) (lf 119858847760436) (lf 6107127819) (lf 6107127819)) (node (lf 12819341473) (lf 981897974504865846) (lf 12819341473) (lf 12819341473)) (node (lf 1008928926708973774) (lf 1022418282294476848) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195157) (lf 7969840199041750106134) (lf 3195157) (lf 3195157))) (node (node (lf 56628540203047) (lf 123159932829786) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 9371954898024021098554) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 6124994649384040972300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211601) (lf 8117414157129253093408) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646725) (lf 1105966) (lf 8117414170323392626744) (lf 1646725)) (node (lf 11879686289) (lf 837768490630152238) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 9298194958719975735382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 8191201123528620867598) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 139646903238740) (lf 8191345279398627213400) (lf 12013707411)) (node (lf 34638576115755) (lf 9297996781644673400884) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 1022408384944848918) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 8117450179329202356244) (lf 2089211) (lf 2089211))) (node (node (lf 4228128783) (lf 983094) (lf 4228128783) (lf 4228128783)) (node (lf 14161584323) (lf 1008926169741606966) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 1022421581634715708) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 8560289131788860375062) (lf 3162407) (lf 3162407))) (node (node (lf 7046897705) (lf 138553901154406) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 963882478497087564) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 7969876222341210996748) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 7231871364596804927524) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11476787339) (lf 14630838362) (lf 7231979464182001549372) (lf 11476787339)) (node (lf 1482805) (lf 963872580610506798) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 1144037459111116896) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 8191327224318187470862) (lf 2056419) (lf 2056419))) (node (node (lf 98966046916740) (lf 102266124582956) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548349) (lf 1135006070466052148) (lf 1548349) (lf 1548349)) (node (lf 138553297944780) (lf 1022420479841370138) (lf 138553297944780) (lf 138553297944780)) (node (lf 1139548160517701820) (lf 8117261029244364079126) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613844475918) (lf 117661435084876) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1630279) (lf 139646433427510) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1130525565012131902) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 6936804518712649908250) (lf 3424567) (lf 3424567))) (node (node (lf 12550774955) (lf 7600869300864496861228) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472097464460) (lf 8486466157483194499150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958091) (lf 6493929531958414721038) (lf 1958091) (lf 1958091)) (node (lf 3359079) (lf 8191210142822503530532) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p32199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97411d5215849a19527eecfdd047e38e2909c25d03fe08d27f4c63b0c953f6e7f48f17056e3f6a3b2c81b0ec9484601980390805483e1e390f2884f18fc21350ff83f643fa906c24d0489482e31f8650a41318ec3265207887a146425f47b990361ee28a1c455228511e623c8688a40b1b6c0fd832305c11fee14587fb10361de2901c21b24031fe44188762a2f7180432851278ed61e5280ad1270cd5092631986bb037e45ec124500f8c7a1c327ecc03700723f6480a858b201d47fe31d85baa3fb206c3fd51fb8c5e16a2396c8290e5a013a8f0c43123c2013a8fcc7f9106221023a2c8370e8947de0fd916ea3eb20143f5481f907e207c3355143a3ea03d43ef873f90721cfa39ac73522860952512c303143d282e5058303144947d61d584a88ea71d4c0c34c3f89ca13ac2748bd697cf47d45f384e7187d47d627084e317b51dfe418877ea3e71a74410c831104219aa8f8c6b30c5e124c248850306fe1c1c8c085a8a3df20143ca51ed8d7211b48b985a8a3d720e439a51e98272032403651e7a3be19423c7c4eb02821e3a8f2c3470ca1478e880877c8e5f013c39787e0a3c31cb441487c08eb720a43ad414d8dc21b8c0a5c14d003a052a8efc26304c201b28eec1f9060a0b928edc2e50e9213128e6c1d7034d1f5637084d909ae17fc8e647b784f609e48c2474b8db209ac0a0910b097e1d263cc879f0fdd104e3a584130ac615a4239817f0faa20c43a4474b8f6e1ee4418881b0faa1d2c239856702fd476636f86bf0c821c328e0c6bd238146be8d7870ca3af20c43ea47bb8fe61eea8eac79f0f31474e3c08805903620128b5c6db064e45aa8e8c6db04d60c9417051cfa23e20ea8e6c67b0e25472e21e85050979472636d81410a1613028dec6e32379471e8bf86088f67212c3d951758afe45d28e2c0c30145470e301868309b5470608282c6a37f0e142d451bd85ea19d437d51bb8c361bea8dcc3bd00d946de04f81bf049543b6371880f05f643b413c827b2315446637186fd0dfe19d488c50eb8e5e013a407c6e30c0e080c10290ea8f6b203c41f87b48f171fc43c551b5887a11ba8d9c5b50bad46c630e864a892b1b8c31e8494a35f19f417a4813902617ba8d6c63d0e1546ae30f83d7232946a627a86fd0ce613528c3c6e30d0e09e413d918709b9469e37184d70d0e0bf241ec69715f91c86390883ca327464c3ea47e590961f928d2c637225d468e3718205028a0bea8d0c06500d206328cfc61b233b18fc325519b8c7a1c428ccc0e3022112ce24d846e895f12bc03484b2a32f0c3c27e4495866e1c42247c4950cf6123a8cac63f0c11464e418884e87b30f641ea80288b5b15fc2d651918b06190c1ca86c30b81463e360870a901b079c0f0859c838b160c2c381c48e4f1c9c40685ee8fdb17bc41d884b10191c8e39187eca31b20fc3f3518b87ba461a8c4c0850286461e1ed8028a30b0f4c1e78028a23b44743f35183804a05228c0c803109d45fe2c2858700511ebe40d87aea21b13e4886517d8c5600228b0c43909ce12f2424c5810c4a00223b6d16110911c96392876ca2f716ac8bcc769100720c4401517783f6091287ad0f50bdd45d61c285aca2e7201440d87d6a2b71c1c8ad8244a2e313048b7c5ef0fd6206c409516d84ba08ca8b5c26b05c145a60fd826b05d1459e0978108a2cb10dc23651638fca4586425883aa2bf1b5c383915b04911dae40d876aa2bb1b5c0fd832b04961c1c8adc76b10362142085c0a7014a0074030810a8387011c0e140f98066037c07c515985a2013c3c4872f90321cba156c03703c206540db42a3854619d41565157808e078c0e14093806608ac04951558882135a06fc0e101be1a228a9c27305e9454633e86870919453e2c185b70c1145360ca81b4a2970a9c15186a503da175a20bc41706c20e5a873d0e722920e6c1ad83f8a2930ed41fc50e7882e439a004c6e303fe1822000c009000211541b6514781ba03e28a2c3d10c11450e41c876ea28301241dc806ca27f160c36f86bf0d1144f689d80950c5608ca89dc0330125198e33386630cc217bc2d5880f107e20023acc8390eb144e60f09138a0730d0c1a68349207144e60238195038d44de02381e303911e9e41b87a68f230ba40c08791107e1d1a3c7c6d50cb2130417187e50cb61c9c41d86f08cb31b543c787970e4e1c8c41d87ed097e130432c85dd0de144d6194809f02f944ce0ff823904660bec03b80c7012944c636e86210d421bea897c6d70d6e0ccc383512da2561bc441d87270f1e207417085eb0cd544ae2ec85df225319ac1709127904220c43c9512581b603fa883c6e10a5a441a891c7b10bde1c8c40a5121886e126c23650f988821b8487c84dd07b60e6288fc84b0f1d4476390884ca1d343a426e511b8dc607fc18682f8a1fb15f434e861121f944662fc82f4a22f09cc155459b8b02166a88ac1a12227093410d51118dc20f4426d510f8dc243e2886c6270dfd442e0a082e8a2131b842208537220f0f5c26a51058dc2110429b83d709b9440e4269101907e1e4287fc26905c143f60d28590a1f705040fd84bf0cd20ba287cc3d70882137287bc5ef109a43d641f880ea1e71b6421c84e9097943c636c814105c943be4258848a1db136c34382faa1d7136c874c447089200a2873c361073d43960fd81f913e9) (ReplayFast.packedGroup 6 0x443c1c584ab2426123a94bc49d08d94a5631086a10df14a4e85990f8a52344f4211528f8c460dcc2cd528d8dae0cb413487072517207c426528985fe1bc2943c723102d4a161b59220a50701f4050528181c649fe0968108a4fb110426e527b8ff21fa2859c3c7087a2004403918d0f761f64262841502ca11d27a9cf5302e242ca93cc43d093a43cc93bc46d24eb475c3f45273865a1e6491f527180fa029a937c0df01f949b6398877104a549ae2e291ed8c1e47b2934c6cf0d9641f2870d0e120f1488627392211015499e0d882a4a4cb21348c6880aa2c7458c3785263820e1d1439452618c4e1be292fc07d0145206e2fb86f889c7138c1e2881aa4bb163492dc45924b31f3c3fe52578c4e13dc37c5255861e44c2929c3d709ea1352928c7b90fd5493e322918ea1c31b34870524d8c4e1bfa925c43d09d649261e284bca48f13cc26a52458c8a14d4385523783d206ea919c43904b70f1c25e425784b6095c036522188b2485e3e587e8a427038c08442558e621dc412a5207891e12342228108a3f7170c2c651f18a56110426a51ed86d616328eec60d0de1476e064818ca39b126423951cb83f60ba28dfc6450e1545a606180a4879707dc409409d879602748b451af86b60e6a8d4d0f5100145a6006872890170f1440544138a26104a8b0c6d723e1457e36d91daa2b71b5c8ad51338dc644ca3c8c6db0f2143ee19490faa25b1b54896515d83f248da89ec043246544ae2bf91ec8e970c943a540f9826203e2885c63722bd43a637090e8a1ff00cc89e45db8bb644aa124c57f049143e635c91bea1cf1b848d448578dbe46ba425c63722b920fe02490e69073012487c48378db6442a418c6d7244120be36d90fe905315fc8fd48278c3e485a412c61f2425208e36b9206903b1b6c8ee481b8db2472a40cc02f2399042e022810a90230c8c8b4480b8db24582000c3ab00010b9636d82e48b1b15f42c640f3805a03ca2d4c57f0b5106a601781a8834f00bc0d3436d80620db2045c02b01150236015808c820f00f408340f7805a03da0e0c03f038103d601680f4870f01041c345ab8afe16aa3e4c83f0f911fde41f87f68fff212c40847f390961ffa3e8c84b0fa11dee425877a8f4b20643d2475d90321d7239cc8190e711f0e40c880a8f5320643e147a390321ea23cfc8290f451e0e3cf87828e9f1e7c3a747d98fe61f623e7c7f30f9d1ec63f987b08e9b1fcc3a648139036204a3fcc831105d1dde41887768f9720c43e547c590621fe23cec79d0f891fc63ce885684e31fc4138479b8fe21e6a3b8c7f10ee11e8641c87a0801b20dc006475f906e1d7a335c8270cd5205e412866a902b208c3354811903a19aa2f7c8170bdd1dce40a85ee8e6720442f742718ee609c2027c733009d1cc6398804e8e571cac02747298e52013a921c36b0c1e1a6c1f78089047206842c847998f321e7c920c8550e0d48fe290832d02820b8c33486d705ca17b433085e70e0e48f642687e7907e1f9c26242e18db60b82174c6db05d10b8e36d82e285cf1b6c17346f18daa1bc2383c6d70e0d130636c84c0898b1b6426244bd8db212f225fc6d9097d130e36c84c28b1f15f42c745918afa164290dc5852435459e0229166a01f1b7c80751c5808647128ffc58323fd48ee30e920aa4231874908519b8dbe466a8ddc6dd237546b636f91aca31f1b7c8c7523983c2070a049c0c7012520362c0880ca33301148cc510d8dba44328aac6e122a9454e3719152882f012420b514d83c245328a3c035228d071e02381c68397011c0e5439b80920e6a1cfc049073d0e660248398872f01241cb439d80920e72387c6df0e1d1c3636f870c8e231b7c388470b8dbe1c2a389c6df0e25072602381c8836b00dc0da44d98dc2136226bc6e109ad0bf637182fc89bb1b8426e44d58dc2135226dc6e109b51bf636e86fc812f00cc04b4095806602520cfc587033d0d8e2c2836281ff00d407f40fb806a03ea053c043014d17062c185c0a24b00d4892410d808a0432088c0450221043e022810e814b010c05240a180860282051c04301450266019809881fb00d407e4109808a0422080c035020116762c0859c8b4316042d045bf8b0616fa2dec5830b7916ee2c185ba8b73160c2dc41b3806e06ca0ddc037037506de01b81b6837300dc0dc437780720dda1bac03906e90dee01c837a86f300e41bc437d80720df217ac6e305e90bde37182f685f31b8c17c42fb8dc60bea2cfc5810b3d168e2c085a28dff1b7437f46fb8dba1bea37cc6dd0df148a636a9228803300dc00c51c38dc2470a0e2c047038948de18292368f6b1ed42f7523782821964878471f866e052a006c71f0019456605e9158a46b449c1255233814201fc0408608a46314bc0a5522f8d1203b4915522d8c0a081410186890887110c22280289f7b48b47dd85631f7948b62b48567213548ae302922aa28704840189142a457180c043917ea4531b6436d8bb6a44f14a42938c02a44b18440d2821aa447012424752218c661acc38350e3878610ac2085007a1c6401c2c590ce958718dc3178ac2a4370edc1dd8362a177486c4c54f698c7e0f34212401980aa00640db4f0b9cd642ec20490b49c5b38b478581651ed1487e7b78f1102ca38ca90ec015002e052290dc9ad09ce271a90cc57f0c661aec0df85aaa42f)) (q (ReplayFast.packedGroup 6 0x485690a87790d46245c13486db0d4224a449086f5221a24741b5860f125a4fd42be93d50de613d449284390ffe1fd4a00858ca42b1bd46d6c61b0dfd1bd63bc86a1125215f449686a3122e248433993d505fe1bdc37a93f506360c3c9f888f9123618440fc81a51b5a1fd43b0858f0436170c2e2824d241224aa6d6c6db27aa447c3ff82e7087210dc09e8925124614ac26b4779925a4f54930891d0c361be437d892109be13d417f8925087236b42e1831926b60c3c9f8891711f2246ca0081f927da24a42cd83650ef2185c3b29215043550062e185c51fd224aa9f6c1a1034a16744944dada4c2247430d86f909ea24941e2892108721b6437d84df125a4fd49ea93ed125236b428184bd0fd24ffc495857f27e220829ffc5cd1fd136b64969261123a186c49086f909be1bec27a892527da24a41e284390db24fd49ea93ff097a1c8c18c830f122e246c13488170afe36b42e6892aa7ff148449893fb0a36248a9fec4ad0af14fb61e2843927aa183c1b5858d0fea1ff43f287cf097a1164281849d12464fb49fdc63d231d4fe60d2881523fa163a9fac6ad27ea24aa9fbc6cb08b11de63bc87cd05161b4422c53f58d5e1aac49189310a664aca9f9c81310294fc618c830f122e09a448d53ef8a6a4aca9f6c52112614fae8fe87eaa7d3099c48c53e78a5e1c2a9f2c1ed03754f8e1de837ca7bb099c3ff53d5a7aa4f729f0c3190df94f7e1de8376a7ab4f7c497862127a94f7e34b8920a7bb24a434d8920a7ab4f549a18916a7b70e1489553d983f20b829ebc62726854f5634f8920a7a707e447c53d186ca10029e7c67d05494f36295848ca79309cc9e453cb87a20fe29e4d117054a04cc07d53c78fee20b2999c6e326654f1690c81bf10121e0c16353c381be4eda9e0c0e701ca1a229dfc075017e02829dec01f0807030405043fb8be217fc1fe43f7880617dc1fd43f387ee0fcc30453bb84f2080c17d53b981e60b343c58742a76f04c407d53b58bf2181c1ff4001800202329d9c3bf0bae3d542d153a1877a4e827aac6190bad1dc6020803d1ea90946398877104a14ec61dc839ca75f17c42ff83fea75b201440a53ab81d21a220ccc199036d165e2cb81b6a75303cc003808aa74f037407d53a580ee02529d1c08302914e862c98378a73f01d405f80a2a73b07a40db539b83d606d28dcc03923714e662cc837ca72f10f421b8c3488db1abc24f850508d903d622980f4986f10f421b8c3696032c0458b869f18912c06348869316014e562218490a72719f43438490a72307ec12351af876a46ba9c7c18f034d4e3611381b4a71700e401983fca71304d408044b1827212c4032818ca5174dec133857d25154e1e187935b03fe19d417d5385818a02629c1c12b021d4e0606080a4a6ff01dc0a4537d817e02629bdc33526f318dc383537782ca38aa9bac6a3062609cc37d85f905f51ece21b826726151eae3d987aaa63f1a5c98f5373886e4c729b8c2f705f219f4300870ca6df183c99b536d8e721d029b5c3c507dd4da6075844b004205229b3c09f1cc948b691682f4a6cb038c086536384ce0b0a9b0c10505854d7e30082fca6bb07ec878535b8c524d6618d86faa2b718dc8ad5357827a07d417d53558c861b0c1ca85b8a6a7069434e858ea6a3099c410534fa20220da330c6610e0d4d36181882ea6970c3496253498d461bea9a3c5c30b1d4b5e19b830f25aa4b5c37d53458d5a20829a1c6a306321bea9a0c32903f620da99fc5df0de14cf60a082e6a67706941455339887212fa99bc36b0b214cd60d882aaa66709cc9169152a6630f1c31c8414a65f06fc8e0532d8f0619aa995c09f0786092c2f7c7250bdd499e3529266a65348b417d52d38e1e1c4433e92d2a64f1b0c34452b78c864ada992c5e909794c3634c861526194c8e03a8028a64318d4897531f8c261bc298ec105263712742375319893a116298bc61322c54c560829313870a11d2988c6bb261f06fc90c91d3a3a60b02986c3070de14c2e2bf86bb10414c2613982f6879718e41e55307840a0be2982c5c30b754c0e12692fca60304147a352ff83f20c148e852fd813e18e412352fb82a205547a352f98222466407282f6a5ef09ac8e052f580d6019c25b52f3813e18e487152f1a53e11ba977c1050d7a12ce21b84b2a5db1d2426051b5820a46d2975c607046d4ba608286bd236910461e3809f0c721042973c26b05c54b9632c82e2a5c704bc08752e1818a0ff296fc43d03f61d2a96ec1e503914b6e031806703194b662e1859ca5af17c42fc8856a5ab19b433a870d25a7180417a52d1837e405a8e3c14502860bc48e352cf84e60a9a966cf5b02b239fa965c12b02114a5e21b9296a59306c431285a2a58f10dc22c52c583fe0bd2961c2730d114b0603f80a6a57f07fc95a52bd80f244ea95dc1ab0465491e1e89246a57313cc2bb52b7872a108295ac30b22a54ace35f86410e154ac634f8820a327464c23752afa3fa1632956c37f08d94aae1b5860f25531a6c21b84590f9a1f1c8fe87d10b1a11b42e192a586fe16e22dfc5b90b7e17c4406c80d25494a9e0cc81b2a54b070c0ca859ca5470d6c1cb52a18d2a18343f5872323fa21142c786f103420bfc151529f8fb2205a94ec68f087a1274942526189f249823ddc7bb08294a6e00e80a6a533079c0e1510f80d2) (ReplayFast.packedGroup 6 0x126ca749419031a04aca708f5aa9d3539427789bb020a2582259c4df29ca13bc3f089c709da262c1e8818329ce12c425994e8a9d7030492f54e989de26ec24d8961020a4e0c7a3832f125d12cea7389bb0a1e0c8419b896112ee24bc35e81050db612cc3e987db22021d3c408817f027a027c26c853b13395396a7289aca9cf110429c84d4a9cb1c6c4d554e38e9a214aa70d1490a89537e09880fb274e038426d541780420094223814709b5452630e863f282e0fe41ad914907364ffca184f53813e0cd47334e7581060e140518f531ce9537606294db80ee44ea3f0c7e109c213944d654d98c3a07c48dc83f8a9af023ca6ac201010d534e38a89cea9a326942788982a99f18ac89d83f6a99b18ec2dc512b870a171489547e193a213a44d244a7a1d61f8425353ab8c321672075c0eb275552b61ac94aca9970edc03654c980e61c4aa63c28705a5531600e80a0a9871d0c3c582d2a98315c409c84b684770efca604231846217e411d54c18272523aa5fc5990bad1e963d284a4a97b04ec16c54bb877a0de2a5cc3b9073552de0d98625036d52d609d83bf096952ce0628094a963031489d54af86b60ed41ba4713816e0f94046453d8d8214f438954ad87460e1aa55c1d305a152a61f1836c817f01d405f8094a94f036c08654a583da4502a51c1f306ad52863228710a93f01dc87f548381ba520aa4ec00f002a01b206fc0df01f50a4e14e82930d1110be1d18407085d4ea68f593a8a937018403284b6a933207c40085aca92f07cc2eb549586b646bc1cb86430b75524e03c807b0c1150a6240936483c30784a14425f8c3e097a9b2c12f26c9524605f913aa91f00cc062806c8e271914389524f8a7a493a1afc35f06f5523630c919ca17742eca46948f09e22602a47c9a3291b13a4275897ca917034414380f2a91315b40c65487825e120408647318e621e2c166548581c6459aa41c13501f5520620d925ea8ff1a8c35081b6a6b318a43389358a8fb08cc11c80c7012951e63fb88009a4301f48bf4ccb8c0a51e2663ccc71a42352c1448ccaa8f702b465d5479847251b411b5477850a047c07943b1876236441d48da0a8eb0a249c7547380ea0282a38c037006608e2368d0eb0da21e24169546f80e6022aa36c5810b0e4e72a35c135096d51a605e80af1975333609480db01f52b3615b8acc998f51a46668283198d51a614282871a45332669882851991519e018802f1a4d0ec61d883ad1b09519605980bb19454ea639f93a8a8c7261c2e28984a8c300b40188cd085370a6ca215449876e5122a2fc8130f2a0b9a66cc45519b1517666784551ae5516e098810081ff037407f5459815643aa8a3d14700a650f2a21c5810b0e510aa2bc9cd0b8a272a3bad11f0ee933f66aa8d5307ca326a67dc01d0129330e67e8cfb050e330aa25c0b904a90106020803d19d135764d485c5134d30a62c08583185217146134d599aba1b2c3668d589abb35743678da8a88b0efc2eb45658aca346ca228d188acb512c2b2855f1b45512e6ce855b1b352196432944aa8ab17b426154538b02161c0f681b6a4bb183c1b5925ca89b513468a54519a2a115468c544f8a0a10f425f425f84be1942a26c5691b09512e68b85631a3151262c1858508fa0e6a128c23f04a121962b385691b35217e430886500d9217642e885f00d9511e12c81f30c9951162ab8d16a87b00d4a1e4d119a2224eaa21c1eb036d34466888d0d050e3312a20cd991b4a11a467a543f83c6071aa1ec0dd00ee45faa1dc6710df150e63f791d505c546ce1dc91b28e5f1cbc25247a38f461f82312c6250b3550de1dc85d6a86b04bc2429433876e12d28d9c1e7236550c61ad83788f4b1e943f0542f87ae1092a16c38f00d950ae0f281c6a85306540d95427818e44ea236c43d08d9509613c820305e9508e2e092990b7150863158238a83f0514983541d826a451aa0dc0c707f9506630e80c507fd505e30e8423277e0ffaa0ac0c12505504e1e884f309b1461e3439186a823181c101820521d1503e21e84c4925724ac24a940e925724aca07c931281e249c37a9411125d503612e8652a68f194c0d09346a6af4d5c409492b9256248c36094078c7a501a9a4c61b262f0c4c9a45293a49613ac98b492ba81a1bd449794132526503429a891f0c6224ac9fac33723b14a4e9fa833725261aa480753f5a81a1bd4a09892ea5274a4ca0a8925281a1bd449785030c7a14d419b891f23b224644958105070a10f423a87d3231a492c8d8891ca527170ca0a8925281a1bd4497892d0e2a4fd44988337252647644955415a81a1bd4497852f282724c4a08c715125919568ef86538caa17c432950f98afe43e2a06c927281a24c4a07c7191259503649392d7125e1c6c496540b82560432a04c687098e134440782fca52715fc2818535123e0e149495407866e1c32a02c6c10e1d500e1ca935527da125c2e0916703ce008c0e15401825a043a8c3c4dd07ba461a9f8c1ab27914fb61ca86c309191d4e3968752a7d30d942c653d5862e0a929e3c52b22a948561eb8420a2674f1c2c747798a56491a127c0b5049e022c8f5876e8deb1bd46d6921512361de4350892912421bd4886891d06d6183c49693f50afa1a8c48b867527aa1bcc27a89250db210e489985910fea4fa43ff513390ba06840d2913311f1))) (q (q (ReplayFast.packedGroup 6 0x4dae273936aa63310dc98c55898d225622ac8c01d01f553e6a7c90b2ab1f1e4c261958d8bd22082ac5c6b910414c160de9304ab1315fc3569540ab0f190435f85baab0b127422d558383ea204aac0d12725f9555636d87e90fde20848ea85eb05d154061dd8374a167139caaa5077870a42cc87c4ec3aa023b0c83b557f806e00cc118557d8282271aa7fc4390282139c1e294ff21e155ee2979412aaf300840128146a6371abc98d5577879a0ffaabac0eb029d4cd63529334aae7199c4095571836a0aa28a2c61d22894d463589350aadf52bc2cf556d85460a9c0f486a503693d867d98f6102d23c0aab5d2fd2aba46343b355698c2e204aab3cf0f02e638c2ab2ce291e0e05cc7e05501a0ee114c22b906ea9c35404a708f42aa0305740ac8e5e9f7354047dc4ec39d8611447624fb99f723c140b98e26aa03540479c81611c01558e7b18fb902d23c12752ce871d4a05cc6f7556182664e9aaafc1ff04e60c4417d555d8872147c1e384c4aab705846ff5559a822461c17d43f58cf613721f8c3f107ea1822aabc57f0d7606fc3d1555588720f14261547da8fa01dc11c55538ffe1fd2aa8c0c70131553e2f88fbf8bfe0fe21aec35d06f53d0672e8fbf02b23d028c1c02123055536a499426aa9716742d083b506b6188c1ba52918c0218143039290aa9301941cc5547810a01dc1ff5077a0ee3b1c22a9070aa8b10e426151a7a34e181c26c45b383c216cc2ce5543a2a2459c24b551584f2545417e45ad8c620e1485985acaa831b6421c881eaa7f50448c382fca7ff1af42bf838527fe205c15f87d908e954f640285acaa77187431f83cd1ed21084a4892c907f94dd6351935b26ea54549cd553980ee025a9cdc2732a72037488b939b054d54e613993c9036a019c0f580fb054d54de12e95358c3e1942a99c1fb04d606fc16082452a631dac3c053cf8cda4f3a95dc1fd257554be93880a700fe0bea094d401021e04a4153552d84d6050421e901525cd54ae0d09526aa530f4430e91c6aa4f183434a858ea3171a1c13b918b09b9549622383db09a9548e1e8917caa4318fc29684248bdf0f1c2f792fcaa3f187ca8ec1ff0465546ea8a93baaa33186c807866d0df5517e36d945ea3a706fc8e995178b8a4862a71c3b9072d508631b8529013e538c383477988821de29cec62b28424e7411b5515803e008c0a455138cda1c32873c6ff0bee439aa4cc3012931544631481ff23794f66134830127b1543e34e87950f2647f43bb858f0d9a0a2aa4cc26903f20b843ca87930eca1ddc34e81a5244a0a2c12682c9069d4cae31c932aa7ff15fca4c53298dc64ca2916c6e32459471e37191c6a2c315fc8b0436d87560db2859c51f216549e63579278a63b1af498e50fb8db643ea9e2c62327fd303e34b8c0ea76707cc9d953738d764f12942c6bd26e549ce2909272a44310e491052698d364a12870d26921c154161359504aa071904a81548b823e522aa4ac3b52929505e1ed9416a8eb073ca3a54478c3e511aa86c3bf1ea94ae629692b8a5e7144c979510f8a5a443aa85c3bb0969153e0f6854e8b2f07b42cb54d787a6535aa53c129294d54260f994bca71f073c9c74ccb8be6332a87cc63121f1541e30c93fea71b07a49c652538a5a494a990c529264120a6359882890231b6c408491b9256246aa48c075292150c609893a6a5930ed4a1852a38d4a4b2291cc3b5254506560ca9238a29b00dc8a6550583f20c9c17055038d7e508aa80c15902ba395aa7fc7970e46130a208c51f082153f62e9928ea9f752bc2dc4857866e215aa7cc74905cd53de88e8706a9eb20142d554bf877e12da3d2c1e903651e8e40f877d0581155e2ab87a48a9f0ef4a5f438788ca153c1c387a309490e1e2328407070d53ce2fb8424a7330ef49cc40f581a2048407a54f1818e536aa77c0c3250553b609c818ca9cb17c43008232a9c3058470154cf8fc226fc4d184ef138d506678381531c054ee604280830c114b1e31f83cd0c3a1822961d0e923c7050c01443ed8c260f1427583eca29309ac16391e305c11e961d4845107c60db63d2836c9ea71b048074e758dc64b0a724c61d1ed237d6061913c981f13c4963454587860fb20bec17d180a147c628417d8a4a146c607417982f205f44d244b1a99e0fe20bec179139e05e46fa89d109621f844df817d13661274a6884df2832063409585451c92394e38a89d29c9326cc8d689270a7625644ca80a5020a027c7054545a8320634095861d13661b8433d867909b613548a489950a8a18f438486bf0c12273441f8e749beb05e44e884df09621f844df94e729a6274a259c30512dd12c63f089bf13a20f44a68417d8272063426f89d1283253420bcc7e109be539427784ed138e262c1e88179027253820bcc55929ca13bc25887e1138e137c276898b096605e44f383d10a2a110426a8537133a136ca0c818d026e044c09e94df030653b44979271066a3d4c6fa8e5302fa0cfc1a280cf0e9e396c7248855050a076c99093b8a9c7538c0be54ed87a2110426a853729d353a44ce4179a9ca13bc25887e1138e137c276898b07a2110426a8537133a136c09e84b302f2279aa70d419031905e628a818329c2214c3a6817929d3027c49754e18a2a4c844b044b1a9ca13bc25989e70a2a1f844e384ed13160f4426f84b11376) (ReplayFast.packedGroup 6 0x18ecb04866aa7e72c0c576843727e52ff660884af12de0c9c13586ab0c76160c15786db0dba0f4427b9257228a36b433981f505fe13548b585030f264754b3d88552c8a2ff2608cc1112de1aac34894fa8cd71b6c2be87ff0cd61fd48ea91ed27b2289a9f9c6db14c6281c5868ae503f618442be83c327e5304622086c312de0c9c31d8583055e186c9a186dd17162a64b4090bd2c165a3c126825d04c237d40dd969115da304451982cb293206941a38feaad230c9cb48832726422144426876b22024f644f9809f27215a465318b0d15ca027c1b58e60ad1f18ec32856818c76160c36e83d109ee451426d8dad01060c6c10396798046051ab16c32704d61474b3c54fbacee26fa992c527250942f630d86a129f52e2e220853705734fb488242afa17a0abc5c582b8a6370f1cb164b8ba17a0c941574b23908220ec41087e526490ae61948a6e855f42f43488bbd16461ac45df82b9176210e431e919b2d023d4c28182bb055e2e9c98d849d0fa61f448c6882b10161b4c5c593ff8b8646c215cc6d52bfa0ae45d34bb9a782044215cc43716461ac4348919b23b2140c29d8bb9172e18c41c293ff263a0ae4a9ed53d0fad2efe5df8bbcad13110426e968922a942f685e896f2d1a2564afe919b2d0f140cb43568b8d625a2ab46ce5313a15a2e0df92190d9a0b0299fd1010e424cfc17051ef902247bc90c568987a21402b43c4af0db659b44d956858f262042af5c6192bd535361a38d4cacf71a44b3d568383f65902995c1bf265542f64e8871513a63d4c25790bd13652efe38a8bbead0347645dc95890fa610e47a9919b174e140c98e50bd893a42f2a2ad45505d159fe2e1919eacfb1b6c0fc9569878655a2b3dc437093a35dc4105679887218d4383884d231a57b4b0182ff09be1bfa935c69124d54fb6361839527da521424b56778a4259ca8bcd179049559d60f381c8ace70c9413586db0872050498b84c52ce317b42f49015106d59be9ee883aa51313a48c6872121e656e42ee813d25124dc2b36c26b093a10dc3588691064a4c746bb929ea62f0c9413581412aa90866106821910250c4e18991530bf24c5ab35c25d247559a635183192375599e098818caccb140ca9d5201a4024892b31c07729650a3e134828eacc309341648354acbf0c64898565d8c7e572496483f88eeb09a40fc81a505ce1dd4147565b8fea447cb2cc32d27b1595e4268706a7734ee40a356558a4249949bd55cf8c1e0f142be86d70d2218dc0fd95cf0e4e1b2c3fa91ecaca718a437f56518c225932b27c8210fd212f290bc45b242e12f299bc60f266e47b40d085c329ca1932b26c26906024f640d2950ea7ef0dac9fb91ecac97447c3fa564984d24d12ac6c1410db64d04aaa87932b1a1312b23c24d0ca1591631a8706ac870c0489456418c720f0c39351299aee44a2b1fd5ad0fd558f60a084e921e21e5c8ea8723108e58e2ad6c3c72b5958ee12e8352ac731bc42ee9544a17b13f4a6790bcac6f180411b459b8c32166ab1ac61f046958ce1b88362ac63187c11b562f8b8a4d4aa73c3d129cd359e3488437093a1abc6b38820ac5b0e1493c562b828219649ae5629a23e4cf2b13c0c1014558961e587eaa6bb0ca49ae431d8d4618a418e86faa8e3181c1ed83dd28e200a2b11c5ff2c29588629c93faac3f1b04344561d93060dac4e5561b8c361be2b0cc26b250a10dcaf687d2ac2f44042f590f4ac2b110429c84dca9a353444e85613a9ce17fc8c75611806e00d41555583872a1b0c3219422a9f718eca7d52438f5e47f42be860f2b06490ab07c519253953ee2e694fb0b3558362938c4aac174f8c32556098b86192ab03c4392c0b15f480a524d89ee4932b01c51d246557b636d91012bd95726ae49576953318dc54c511da23a096a60acc150a5214846034c1598d6147c60a4a998c6a2a62b00cb051626147457655ff878e0f2aac9c57f078e564a724ce49247557f636085390e1d57ee29d91beabf3140c95955f796224d445b655f5893a28faaf9c321201d57c636985c323fd463e29c918eabdf0bb430455ed8bd6207aaf5c5cd0c9d57a624e9084abcf027c2928e7eaaef1874abb5301893a4c02af2ce691e9205647e355e3879a0ff2af0c14121654b660d086a125b155d69dc9574857b0af441053d181124f429eec6b127b9575e27095d6abbf19042dc55dd87760df2891d1230a89573e1e284e7087215f4307836b2b9e1ccaaedc039006e168aaecc0c12279575e2839232a4d310e49345585886e5612aeac4372635574e30e84f32ba30f441ff55cf8f961162ae6c4f11319572e2bf8631078e204a9a2c57f2689445688a859cab93524421155c7a926025aae2c0630bad570ea57859aab83180c344512d84d61a5c896518b84ea462aadfc6970daa10dcac545eb8bd6199c170512d886e44b2adec141139156ee28b920e8f431e843df55b989d24ce2aa2c4e92a8956de27489c8ab6b19cc26d55b386d615129b0c2670d7a4d82a2ed45d1af156c698589e0ab5f059474055ad8c72204a3adc75b0e6e51ba896c6bd225956ae24e90bcab53011c02485c0ab4f13a4ad155a580d6071aad1c51f246556863528e74ab3f188c2cd559d8d4a4ca2acdc1412ab9562e2bf958aa4b349642c855998c221632acbc4590f9e205aacac57f0c62204aac9c6310e4d)) (q (ReplayFast.packedGroup 6 0x58744c186370afa183c67689cd0c7635ac4d98d7d26420f0c42883cb2486242a7fdd11f105d16ce2d986f89afb27345c589949aef1c0419c82ae9ad7127429392a899db545ca3c926a997b1a449fb4c798d62127428d91b498d309ccace4c5984d61b640a093172b1e5152629c7d3103e32f40858cec87eb14ec1eb83f52bf5312e0728110960b187c3264a5194a20b8255fc30525fe29468e786f0948f18ecaf54a33a62e566a4f9c51b2ce50b0698282c091d309ac09e9199102233b480a43138eee0a2a157c2af12b10af63489584855f0abc18992d713a20c4c15e8495055d0af615782bd06264b5c47494cf0a060c341858f5314a22c12474c503055e0af418683130a7214ec4748a330ed224ac4858995139a07dc1978639236d23a68ec8312857b0abc15e8313269619f480742bd855e0c4c96b869123b24b4c9b892d50a0604f44f994cf057a2afc6348c7b0db210e499c857f0fd223a4afb42bd855e0c4c96b89f3299e13f49b8813d25a6140c34882bd1ea6314c52395b90e4621145824b0f8afe18cc8b742bd855e0c4c9b892d313e64b548a98d7d25f2314c36a92d7299e13f409e8503284a47640e586b10d22312cadc8d6b0fd20cbc15e49f3855e0c4c9b892d72bfa2c3c18989f32bfa3fea582c90b261a25024f9c2af06264b549b892d71aee0abc18992d526e2454c2fc81f5284a4e6c139961125a614ec2658c59283e47644408029160a42f44f94a51908228ce8eb8a27a50a26ca4f9c6d513e6289c5288a33065e184c63c50bd8daa18544c1892b132a2734855c32f18f315fc9954b0586e24f2a523c6d5160a31e45234ffb895e0abc495890b13662504183832f2bd1312e2578c4b156535f630286e30d8203ac9d14b0f961e2afa6bbcabf11d30abc139961106264b5c4748b0f0d824cca587c2af06264b5c1978b0e857b35f47a482bd204935ae1578313092a140c7a992d70d222afc5598aab25121f4c9424c4b98960cbcad54b0d8c0217e491d826104c6192ca1b929086270c4c4e945e984e60aac06e93c886270abcb46830f284a1ac434883132a22446489881b90c3646f40fa860112560cc42f4960b1282242cb0e89cb034a3fea2f4c63706620c3c8dd867505ee04f426f84f7137e10e458685e9109a1c1c281851d2a762652586c63706621b5c3338267161a1c1c281953b2c012c365038b0d0c22214442695ad231a2bb4b3284be8bd3463421c84c30bd25502189c2af06265a3263cc307261a35acb37436f86de0fe262cc27b02860bda62ac71513a1304609b818c961f12bc8cc930118b12a662e6863b0c32508c54c91fe960700e401984008b7b18642e685bc95330654ab74a4f88824c9a2d9c67309a90abe4ac8a4f055e2b942d9861b268625bc3588a9922620bfc58182cb161d2c0e13586b11626298c7a9832321792a664b7826b0d622a641578ae50b661b6c3488c1116063d4c62989cd1396242c2bf85c50c224fe2581ca4f13a52a664ac82af12de293c2d9861b26861ac454c82cb160644c417f8b0f924e09ac191882f18f21e4a581c96f0d620abc5278b0313a63d4c19290aa9607495c4e9866d201d2a6636d8b1323363d4c28184af2cda2c0a527c95915321aac1578ae50b66186c9a1896f0d2209ac1938a4f22620bfc6bb826b0db62c3c5828a070afe10e480a9504949f25bc1938a990d560abc57285b3149e09ac30d9343161e2c1458695891002545c5314a9992b21aac1578ae50b66186c9a1896f04d60c9c54c8c55215644c417f8d77217b12bc36d86911606281c21b849d03f244a2855c96f055e2b942d9861b2686293c2578b03161e2c34a4c849d0b8a4f8c8604c55953212bc4b7832704d61aac2d982af0db60f4427b92571b5a19cc17f84db09aa04f428182e30f264754b3d885518aa18bc3834a9992de0c9c13586ab055e2b942d98a9922620bfc6088d77859631e43c993d9105e27ca63cc77f058227340df89269823186c9a1894095330abc4b786ab064e2b942d98a4f15312b9630d9343063609741a9834f026e0b6455ec1eb29ca511a527c2cb04d62b9463c8a4f157a4f645eec1bf0f261dfc1604ae5859609acb288a5123a627ca54cc2af12de1aac54c85b30c364d0c5878b0d15ca171493587f50fe648645314a9988820c9c13583d109ee36b488484db09aa0bfc09e850305c6475454c92408b6747642d989d28cd7097499b45b392b20abc2d9866b252a4f1427d466b982216cc157896f064e09ac31d861b26861b6c3358c53055e186ca9b864b0b862f72629c439086e312a5eec96f064e314c165826b0d562f744df4c53895e15f46bb849d18a52f7636d86912a82208441687930da64f64afa466b895e1aac5818b0514c659ec28c8637109e1c1a2d9cc110c76160c157861b26861b7433583d70c1207d49f98bdd0d42173485e935b0b6616f6ae185bc97bb12bc4b7832704d61aac157861b0db61a44b0594fb0f2a1e4c8fe967b17ba314c1b591ed0d9642aaa7dc3d712de0c9c13582af22d60ba417f813d237619ccb4384dca93312bc5818ae5161a12741b590aaa7e713dc91d95772a6e2ff613192bc8cd73044157861b268625bc5fe95072d1e2a6412e832704d61aac34893f30cd610dc5ee8c53147e183cb26466b895e09ac36d86910cd6314c55e8a4f093a07ecb21466b84d6) (q (ReplayFast.packedGroup 6 0x28bc4828635051a0bfc19386b104d654142f5879523aa59f442a8bd910521de46134afb86321c6414682ff064e1ac413586db0c362bec57c8a3b059654142f58793187220849a28d4d148e30ea57dc2ff04d60c9c35895ed109a0c6414684f5252a1be4339925315f64c845174d4d867a3532517c28d05fe09ac5178bf10bd6541257dc26b0db6280457d96052a0935f640a86cb255d305e366907095330e5424b45eb834a1844a87428d851a1c6415742e38c7e46c2146c28d05c60bfc3488715064e1ac413586db0bd6271c48984392a0a1e4c41093450afa277ca8389d88bd70bfc12e861f138e482c21c899d2bda18d428e96568bcf18d428e8706851b0c6434882ff064e1ac430d828d24164674126834b0b861bd431b81fb22d61e543c991d523fa1dac40287f910aa4e4490c87070136140c7b48579093217ac369950705962512146c61b06320c6c171869105fe0c9c358826b0db6179c54c95050f261e5c3bb877f0ff21c8c60b82cb051a0a2c16181a1034a040c6a486a124c2168c2ce94af0b8617343698499089a123c9a28503130e202c4e14d49932e58b44e04c17927258b449f45e78c361a4419386b104d61b6c2f384372bda213454c95050f2620842f087070a32148c4c94a99921258b448145e7936258b44c842e38e2a179c171481b89ae1364339881a8bcf0b6c27a831b05fe186c37c866d0bce14ac9e391f10bfe0f740a380230022005c0719395095612b48f345eb8d221ac436982cb126e47b44a145e789ea186c37c867324a61a4419386b104d61b6c54c92e72a0a45ac2f5813d0bce135c2818707109e208421b89069533475442a8a992642264254cc79323ae4c92414c6350a461c1a171ca990d620bfc34882e3182e0c5c41483270e020b6c6a483d70a5a18fca9084210ca60ee419c8d7d0312062c0508021293a17441cd4d7da60a0d5254cc6b105fe1a441718c17062e20a41938347069609841318d4907ae14b431f92b92a4215e421094ef014250cc1db84dd0042007c09a86730d0e19ec1cd8a992ae1305e171869105fe0c9c358826b182e35f430f920b1a9257b421b89ba9afb0b6c18f4d49909a1f4c35892270e0e18d49928c02982f0b6c12e831e90530c9c13591012bda541421b8a4485c7305c6be8c17105214ac34882ff064e1ac413582e3129226741658529264241ac427884d06921dfc8808fc90586054497348298d220bfc193826b062e35241a5882905c718fc1714d49982e35246bec52b064e35ac8b4899d144e24ba6b5c3d7220a53bca904d49982e1de4295832704d60d5416492f8982f1c0416d833890532674489950522064c82171c7790a5610141eb910524162e2c3298421027a18642e1837f05c61e548fe880510522fa48f68c1699e718dc9444c558e2a27346798d6b239e09746be834d12921ac434882cb04d61b5c4dd8913086e315418087931a9220826b5ccf3064e46dc4e6932b04c2098c6b58189068a4a2a6b5c2611ad64c9c16c4d6b8e0235aa995ccf3139a473e9958189239e4d8e16c933383e6194a8e7c701239d4cae1a9870106714c9e29593fca553018c03082d899e727349548cf2a61f562cb424cf38e020ce413586d71afa4e0c6794d7d9afa26ea982c653296a15e2679c9bb0a4e59b42b78cf2a603194ca5a857a99e71b5c3588691086e4c9429381050fa633cc40f52a9a36e273498092a8845308841148608a6030c9c380833904c2098c980818925154c0613182610e020ce41938d6b05ae4a2a954c9cd064e1c048e782d705aa1c0495452f98d621a444c5892f0ca615e42e18499261e1b4c4ef88330c7657ac8fe91ed13b14aa619c835303164a2e2958893112e24bc036910f014a289c4ce52898c6a2a728e7c339069d46f68ab8356a36f1c544e351b58afe4eb490c4d7d864e09ac38086b1020a4c946b587db059235f28b7c805243142f625591dea02b173c361863b071e16e26bbc2c906ad35ae19c8350990715f41b5959698ab0c9c9ec8948982f320c5c58c1698a7027c4954a27813e14a473549cd855e25624e5c09f2661260e16593629283588c8c748e98cf61c2a157c2af130635dc4744927879a5972474c8e90d620abc1908691124e273435086210df2137c4a049278d221ac4474896f137e272c49386db04d6581c9a049cd91d20abc34883210d62533c4a0c96f137e10e462c48e9939a23a492a89cd11d218841579015268644c417f833b2c4212bc35882af06421a444b78927128226cc36d826b105e0b2c21b849d0f26355c41048e9855e23a419b901491d3315431e918f095e1ac434889d112de249c4d986d504d610dc24e810511d20fd44ca809f0a4a314c51349cd939a186c6b550159306274a729c1fb14a127364c182af1aee27326bec783058527366b589830d620abc190869112de274c4e586db04d615f4493934312820b2c8e989cd0c824acc8c785031366289c21b929e9ad7260c1578d6b1aef0cdc4e94d6b98aa18f48c784af0d621a444e8896f124e272c4d986d504d615f421b849d020a205c47487d907ea4a14292899498ab260c7298c809307315430d8c551aee0c3c8988c5513061ac434893430dae26fc49389cb128210e4290928a9307315430d8982949f160c527498398aa35dc18791bb1b5a44c433684df09ee1b5c35889271396) (ReplayFast.packedGroup 6 0x443427c929505fe1bd4882879310424d142be944713a948160fd93d294674c3c519871b139a481413e89c8a61f4c3c519c27d13ce28cc13e943709ee2722a1bc627101a4a5437f831b239f09f48e74a3384fa279c40686b108720b2c348827d04d60c94b398a3313e63164281899f137a137c1e692b7252a24c44f091d313b54ebe1ff83f7275e0f3ca5d91b0a4f749ec369480d901a1c6c4e693e9286d20364068949101a5154a1b893f24ca49349ca82ff0a0651e69e4893ca86f2034a1b53f9a7f20abaa2ac80d286e10e434886b1122e511eafc9672a86f09f44a5539587a2189c27b85b2922f1a44358826b0db6251448b857f037e46d419193058d9a1e8a406d437272a4c14157871b0d221ac413586db27ae271c31e861d231e26ec21b92b90fa6207c2be857f13b2277c35285cd101950de98282af0d221ac4a09c43927f3138462c5395a60a0abc38d827d27ae279a982d30527d24e529fbc76704954fa698793e90a5e491c33d91aca7d3439c34886b104d61b6c4d884370c7a46c4a9b89250b8624248da8305138657e49e45395a60a09f498789c9240b13cc3bc83d104fa0b6c4de861d020a0c941ff833912624e54281852d2792267c9cf86ed24094e56279877928264e548cc8f48a61f1a44358843909d23162982c691260a4fa49f990e704d61b6c4dd89c7086e55ec297813d2566277c987892ea7e71a4435893f30d221ac49278a3313394fce4f989baa7d34c1413e89e6a7c3187432594d90ca14f2e0fd958122094f2619286910d625862996d32d05852afe30a8abea75b24dc273893ea74714bc923539b860229729cad2470892504c26f861d2a8e051a9b8c1952a954cae31e9536a64f26d49138906901b1afc320880d0b754c760f48356a60b1a8c93052ad8d7e4accaef850325594be62c1863b0c9e524c12e9426a573143c98e52af8d464f82174c32505d14a2e135832502a20ba2944c6212bb5499627b94e6a44f097418b81b115f115161b58544a40b027c73451e78b9a167a8e7c9db122a45e61928312a2470f0c8914545885615128b5c1f929f144760df91792a2d1ed61e187b498b30c9462c510584d64812873c53327f53efe0fd82e0946710e45194a998d862a621bbc35b06ed353624f8c2c9a9318fc2114c558c6a55a2619d355189d2fce32783f90b864fa25ecc0ad030d2c1e2be860f14712bae31d953695cf277c489825d148d2b8e12e8a618c3e482a51dc3d70a5a137251cc6db0c6e07ec40943138d1e09ac16581a527b20c041898792940b18741df83bb1f7e46c240ad2650e0d19ae2f3851d223913062bc83572416194c2fb84c08bd74c141ab45bd8c7616f2260d2b703e6543216ec5ff2a6d09f616e871504fa271c35884c1135909f616e87150e3209f416d84b918aa26b2260c6912ced10d6298857285bb09f451d87190bd609f4886843522620c9c35886db1b5a137c27a866b102a268c4d3897d120a15f430783c504ba16744c786350bce1474428884d1026463416e84c0902b0c0449d466b84fa36b427a84df23761a2c30d910d22621ac413586db15ce205451c857d0cd610e4b1693dd0fea1f1c65e8901140a25ea335c57d1b5a13d48dd868b0c36443489886db121219ac4c0825d0fea183c2ce89252d06264a51cc61b121a3524502c25d0b3920566d684df23761a2c88691310db6250c2be8a050872205440b91fd0f9e32f449b4a058afa36b427a91bb0d16443436d8a0515c628e412e860f0fea1674530968315d52b9e13e8dad09ea443421a9131060224dc4a1893f2b9e1bd221ac27d086a28ee35191ba886b1c6421a85eb855e269221ac5eb086a09f4193826b14760b2c3498ae7160e4b9c0a089a2960f1e4c3bb828b0342241457dc25d15f35394a9b4ae7947609f488685eb064e2b9c41786f495cf1a4c21a879523fa1ac413e91310c3659dc335c9c1130219ac4844a3b927609f488685eb086a44c4358826b0db61a4451d8ae722d607ec48b4ae78f2a1e4c8fe8821087228e251dc57d128528e68988a0515c62c1c314866a8bd709f4898871904d654145739505086a09f4898826b221a28e42f589a704d60c9ca8285eb03f22614a7f89c0947324eca8287930f961e548fe8943127e24dc21c84e7197910d613e87190e020b6c8dd86a3086a28e41578a3b15cb0ce45724a3984fa176a21ad50504fa44c438c826b086a17ac2ed8a38886b1c642ed82af086a36b2573ca390bd60abc57c4a39855e30e2517c4f521cd176e27a8dac851b1c544d6427d8e2a0a3413e89ac8b3b186c905427d851a0c6413e8693127510d627a8af884fb0a3438c831b145e269414689050d620a342ed8a390596186c21a83190dba0bfc193870104d60b6ca82879323aa1ddc3bf87f910aa0a2c16181a10206268c2f38ae70b021a842ce85a324c2170c2e685d3295e1b4c1ba8499004a009c13e86890d8a123c28185310e0e18bc5f94ae784d60bfca8285eb051a269a51cc3191275176e18c828d05fe0c9c358826b0db6186c2ed920b12760b2c6a688210f26541448245db85fe09ac19386b12bda213418c828d15ce176c2f3898e8bb70b2c35882ff04d60c9c2ed828d0db628e4a82964d0f2630c441093451a9a291c6194ae795ce179c57b4a2f86362bec21a86650e320a344d28319051a13d492992951276))))) (q (q (q (ReplayFast.packedGroup 6 0x27c0a0826b03f61e42538d3c90e2a29c25d9d27f288d2e661e884dc96c3190ca014b5785e2471ca3e81ab23112d0e3248608964b1fac3dc9330950b43b42b6955894e32ecc9e4871b139a2a1436a86a50d1619b432091d9256649149f38321066e140c2998a71164a06c40fd8b4316c22d5c31c83c7241e10e4b1e81410d5e1facaaa86eb2ae52c9638d89cd248a4fcc5cc8b25241e49d49fc5455a96608da5d9c6a513b52ea638d89cc96e352ec3294a85950a4f243528ac18e2a276a542cac127921a943368a85139a491431e870d0e164f9c19b85030a662dc40d893f9176625cc3eb87b91751511e66682a2a86f0c2c17b4ba997522e641c289caa7e72ecc98dc63d27cd2b0635293f3158219b43528a70a5ab0cdc18592d496e32dc45b08b4326362d5a9fcc1b1250a2ea29f9c71527914fae2799110950b1c6c9e44a7194e206c4807833715094fa6a9485008bd75484a7784c10bd5208e28c94f710454f2635186a513b14f1698b84c4a6df08341f7535390164fac47c53438c8a1082996c421264f0edc1cd530f87ae14ec26a530584ba58c296cc531294d4ab604f8e0ea543170c18952798716109a932c1e30336070a593c42507aa52e2565c715165a1b7c31e87f9163a14d48df8679159618643288b2716360f1493c837f04c644f42134b278a6a46fc33c863d0dbe3922565cb25253a392458d47f9886e13a438a8b2d093a1a34357920f078e1fac3f4927923fa1f2c8eb87f9070a0af459380ef255a170c2e686d3164a0b24a9392a1050e2b2a8f6c7b90829473e11594f0a35305a479b517984f60bf28b7c1051e6545168d49218812f025ca9c820505f5138e36c84e3087a4a1a1c3c3a5070d44a621e851704b54456a78865297e70ffca788bf297bb186452385cd22292b9630e8650957b0f14409425984b22af2527c6112c5d28ce36c959293ab080ca8a49298dc24512414c6b5105124763708a4e922f1604ad048f98d364dba410c61d2bc51fee34d91ec862718449a942af8c224d4c0d287fa83632b940d882af0e36273429792b30d221ac413586db23360c8418984f1123a24a421b912d06060c1448b9227121e208447c492995ca06c448e8589055e0c4c278871b139a14bc8cd832122de4acc34889b712462f7455f8303264e24f248ec2af062613c457281b10e362734297919b064245bc95986910d6209ac36d891d086e20344ea8929104315fc8948820923b26dc4918ced13690c4e57281b1055e1c6c4e6852f23360c848b792b306261a44358826b0db625fc4c3891d086e28ca8b7cae5055e35f638d90e71399355e4de91cf13b52b96157827d06265734348898d0c262b944ed92650de220ec88f910512612b96157827d0626263430995cd0d2209ac36d857d064a2afc48a861f04ba482c4cf893103f62944b2082ff0fea4cda157c31303622b9431e918f1aae262c4dd892f1afa140c297853b250a0abc4ce87d70f724bca6becd5703622b94497863d231e26ec21b83250d221ac413586db256635f489489de9aaf355c898831b05fe186c9a18ae5036218f48c78d67055e128434886b104d64c3c165828b0f2645bc0fc91d09aaf06c45728d670c7a463c257861b26860abc25083130d6209ac96c9305261e0b2c8bc83251aad45e68bc89b4a61f51e4287893ca60b186c9a186db05fe0c046d68943126e24f426f91cea5b32b940d8863d231e359c15783130d6209ac36d92d905fe0c6c8b7d16f120d4b6631e918f1b5a137ca9b890d1202241c8e7c43710191516307854495cb09f498289e705b62b9430d9343055e1284348827d0d6209ac4a582cb122a07e418091cf23a21e4c145c7770ff20a2c96c86d2a60b09f44f381b109ea4abc6d6831b036213d494a827d239e252a8b7c50f27912f763588bdca2531b348da4bdda20a2f743ca86cd22dd35f695989df137615fc4104bdd84d62f748824d678a5e13d46b386f90b6619b42ff93e69acf14bc2f885f727ce19ec26a41b19ace1c6c4e68d7d0d220c4c37290bb2252439c358826b0db626044d88325157e10dc8968909101a0bfc1818afb138206c449f526586060c144a592271229359e8948d7d0626271c30d9265086e26c48738f5309f60c84b0d86a31ace24fa932c6db04d61ac41898d7d2252271c93282ff0c361a449a1893f05960c94af68d670efa13ec16190e7020a26c2932c61b130244c437f89c109be13ec40690e7086e26c2894c4390d221ac48948d7d06261a44358967313e6140c9fd897e9afb09f44e486910d6210e46be912989ce31626bec31304fa2632573d13113b528ce2bf81bf260a46d2492c7250fb5208613586db086e0414996480d8d2215f4641836b0c1e35f2189ca3306261c6c9f489cc8bb310e42748b230de217642ee88210fd243ca189ca33101a0b2c34886b104d61b6c987863d06260c944e3918f137610dc08282c30efa440440f93d90afa15fc57389d8862728cc31e930f101a0c944929265272a495c92685030d420bfc18d93c9136a0c4c483492584d654dc484831327b227043ca8793100a1dfc9e289c32d1624926b3d2950dfe270418d83131211355e21b830103f21a4436d93d922521e4c4108d670676355a9e9c61d0c7a44349308651067a544a9a2d10122094c3e35884390d224fe436d86b1087228cc348826b27e6) (ReplayFast.packedGroup 6 0x19cc33693cca2e31a8c497514b87ae548288ac0d904fa0b943518960960f0f0c5834b71a9e22dc281dc5311339407631d92a4984f1a8c4d64ba38d460b944d64b4d849a2b92172c71501b1081638c80d9984e081438b80d885bb0ca417242a18a3e4bc2102c20501b303644f2429dacd62d32102c20505ba0a744e7867305422d345d18503248e14846054ba3953618dc8978b44969b187435286710cde18fc963923b04c64a44964954d10410a86150863510622a96294870690631adc4af42a1984e2a94418944705412a96190861d09e619cc9f583d107fe0fe43528aa5222a55e4a5d4aa58c3a13cc9f5954707a20ffc95a94270c022b92418cab706622d92150c3210c6a29c4613860d0daa15f43458675078e1474150883106562a944fa830525e120c65d18a21150e580c0fb963e85434ad4a1b81f5027a45c214ec2dd040a273c30e8a71184e183434586750ce619b412e83172a6e3154329820b2cd62be4abf86010bfe18ec0c581890fea0a7415081af046e153c8a591410fca0d3c04784b1077e0c8426f84f30ada12345a68a9b1832302c2908830969b20a46159603189928a681d8e5d047e4072409c3c50c6a580c92187ea85bb273c4d5820514e2309c306868b10261f343eb87eb10862d3451482dd12221a8c33a825d15f60a74150834f064254dc329862d0c76452c1df8bcf0a061c1c879c6b313b942f60a593a503fe08da16ec6731222187c12e8c5505ba062c62b93a5046e1804a9b4c5789ba15b426d4c558ce619c4337866d04ba0d5c1498af8969b0bfc5a686f09453309c538860d0d1628a452486f0945308246138a491452266c990895e945331542818a290a6214b462686b526f62ada62ac63f0ce63154a1783d70bd6137262ac6a3179e12644e28a710d1610e422c836b13112f3e27f8572902708144094a3d94e60c9c54348138f5e47f45388c270c1a1b542be8a3d13120dac47c8c5718aa2f3c4cd91fd14e21fec2e1919d0ca617dc12688130c6e24b2409c76b14e2309c30686d50afa19b440983c5125a18fc19a8247048a026c0de9521084a47fc281883118d9315e3458a7123fa2fd44884c558f5e0f0c9b78c5497eb187c12e8317266d2f3e2f6936e947b2924613420590a2213410289ce946b07dc87a4a298a060bfc61386750cde10e4b01880b2b7228a45e7813d060a14c45c68bdf05f61ad459a85f9020a482c23a826306fe4a42493c653095a42f2102c72123fa29c4613860d0daa1a943458673040a1bc426f8a35149218749d78927011228f427489c50ef24faca6d806500c2062c25a857a947b18743b291fd0afa28f45fa8aa5079607dc1e0821d07f209341b291fb0ca529265a689aa946b29c4613860d0d16082e18b8c3c840b081417f91fd14e2309c306868b187a26ac488876b0f5e47f45388c270c1a1b542be830512ea2624495836b11f2257c31b81f7042e08441988c5521ea091c9b5899b0782026ca9089c4840b26ac17f918d0ed647f45388c270c1a1a2c61e820b1222093430e8a71184e183436a857d0d4a19c4337866d060a25d448d863703ee257c87a8331078209140de81bf13ba18ec2e0860925920814a1383fc841718348fe82ff187a187436a857d24162b9432985ff0b86549c2c6836507f213cc51a83050416246c4e295ad133528d651a8a490a3a483a61ec25d268e2be25a7c1ff169d304e22a8ec881b351e44e789ab12be19b48d6850301b218f48c7949914e215f434590771371036606c89c4969f187caaf831128f903663368a710afa309c36a860d28f2539406c8b4f01b2309c538866d280e46b428183c721e61fac31e860d0daa15f46098a87079654dc5104c138daa24b45ddc1fb2b592d3e1e38c3d280e2e8c55281fb2c7e472206ccc2728f22d3c06c94e5249e2fd46098a9b0872142c0fd874b168903665a780d9249e2e6a5a7c66d1776539c5a74bbba8f2315c61394e50d1619b48078321265652ca5a7cb4f28f2315c538866d29b203645dd8b9b1756126cb35926917195366a038a20969f51e462b8c2729ca19b4615843d29b2050425f87ef23aa2d3c55254e7abe651e462b8c2729ca4574a4c54e589ca13a461e54d9a80e2e8a62bc50b0a36315aa4cc0d912e951e6336924513364cac3458a71184e19b48d68503201e0c84873860d0afa51e4a4c94b3280e0f1c36a8ba31442483cb128a86a967457451e8a4313e62852a4cc66d0c7a4f9c4e254798cda18f49f389c5184e511e27489aaa5e3483c27491628f7b04145394383aaaa131209fc36b0c1e13b497840d98cda501a006c09f020a1af428d84390db215f493492e90fae1f4c3ed87b9231a207c3a784112662557406c826d02fe02ec1d18383027e00343de843293e71af44f95403884637d491d53f9a9de194a9f9d28300c64f262eb86528cc359aca9d42e18dae18d41e188130f2a214433082e0a5e310ac891524baa7a11d28fbc49b18c541de21b849b1861310e1e3863923ed30e6b1f95a698631b6c13581050d7a4bc2613c6a313c51e46082879097e31ae483b4b4f90222d3a5d0c51b24952d362788988954713c43fd91f90de117ae2f5818b250529c635289d714e21a949e48aa30e2a310a551ca710d4a2d3455193c90cda1c6c61c900f0c7a46b4873853506420cdc9f38503184e2fc45d08c31020a)) (q (ReplayFast.packedGroup 6 0x1bc4421884123fa1f2c36687f91ba506ae10586a50cda170c1bd82b909e229c41b5863b0b724b2406c86710cde06ac14c82ed0c12133c60b41ab8416050c00486a50cda170c8ff914d06f60ae42788a7106d618ec2dc92c90cea19bc0d5914f24ca19320d5c14307ae134c267900717663d3c0b9952f1ce10026336863b2b5219c430f8009062206aca3844a396ae4afa230c097135d117e338866f2b8d10eea0d843a8417170c923820a887719c4337860907fa524c111913a841710ec1bd8a7101b217142e180970d1631c462284e90416117cad18c1c88bf170c171420b8c1a1b542be87eb23fa0b8c1058c1d14ae57fc562443b81b229c404b85c513c219b42e1843b29991136357929688771a9496483d10b8619bc30e92f907f9102e1bd809701b22ea438d8c4087df127caf3437d893a1abc955437b812e1a8c4f3429f89be126414f80970d46279c538860f0d160dea14fc0970d46279c53880d90b8a137c1e1836b0c1e025c1be87ad07de22f43e691fd11f2085c14f437d85fe29c42e1836b012e1a2c3e287cb11f2118460781a101de0a8c09d889b113e26f42558654852729c406c85c50b86137c307868b05260dee37888410f9622f2149c4df078629c41b5860f07be025c14983ef0f5a1f2c60785eb218e377c05f8e6f081a433429589bc852729c41b580970d4a19b44f0829f0c7647fc10482170b7245349649002841f036436a84df078629c41b5860f012e15f434587fb05262a8c3fa87fd0fe61ec41f795b3080e102c39385a9041e0a7e4f08aeb1229034e3458a7101b2034c149c65f0d924972069ca7106d61a941ef86730c1e1fec3fe87b12b660dec9f18d8d07860fbc05b91fd10661f3c3fa840501b215f413f868b0ce219bc336829f24ba117c25186cf20e20a64149908f200a085c3ff80d301e61d0439c875d0322022c40c806f00e241248e28e70853f152406c86a504fe1a2c21b843b053e118436990cb023e03cc39e873f0e8a1d440c38fcb0ade433c20390c5286a46cc7a7902b056e041a14fc0d90d9e1134838829f1dbd0dee20290d125920dec1be90d70042019420480a31d0522f62788a710d161b5406c836b012e1a9433685c30b8a1b1c36584590cd2226c44f89e11aae194c31d852b04c2098c2dc88cb28591fe6538836b012e036434587fb11f232f42e186c70d9a1b2c33488bd20de0a643fc908c917b025c06c86a51136227c4938d568ff3085c5fa89148bd7025c352867325920d741bd837d243619b48fd94cd18c10ae61b4800d8cda190415c80d9119e27dc4e6800d27ce2e240d88b30801b036446789f7139a17ac15c8a710d1619b495991d9248a140c2998321146e2e1c45f8b83117a12743fc800d14f128de06c8a178362253a4fbc8cf0c820ae406c868b0cda2e145eb93e7256647645ea85030a660c845e98a8d165e2346357843d04d65632467c5eb0e3603622f5c0d90d462f6c15c8b8f03622cda1b4c09713190ae604b93f51319025e06c8715012e14a4351899d119e03645d180970a2a27342f585030d4a19cc1eb8a3b0572443c1b448cf919e025c06c85270d462eb413e8b5a919f233c06c8ba3012e14544e685eb0ce60c2c13648cf812e14a4466c6a3133906ae0d58b4e85cb0b944b948cb895a06242bc45eb812e148406c86a3236d0da66b593f32a410d9e31f84208437087c05a821a85cb09f45bc426f89422732102c09f1ce5025e17286a3222a25dc17280d9040a2e8c4e686ab14e21a8c339809706160a74136826f26f6214442791fd100a475c1b3809d24d61fec5b38c6f0b864c946194367853a101406c8a710d4619cc5f99517264a2fa49528be10a624fb2137ca91013a2ae2136ca3b0a5a0f5c2f59520813b202c93487eb0d9647f43fd409785ca03645d186ab0dae29c42be86a30d1619b4679809d10a247f404b860f24d61fec5fa85c3125e26743dc83c3013e0f2c20a901d14a90276897937b14e9025e35182e519e603641028ba3139a1aac36b8a710afa1a2c8fe876b100a025c5f988cf11a2232c4668bd1153a0ccc8979517109e213460d91d70c76491c9928ae5148a54dc2e185cf049a303451b959923be550430881f706d20d9c089826d04de163c87a915b048e073c04e40978d460b9418580d90d56025c95f955f18aa0c8409e8183284224ba04bc6a305ca33cc18580d9040a2e8c4e686d714e215f433a809713ee2a4453a8611225e213c42691d7231a4c94557877915720f1c9ab955c812f20143dc86a305ca33cc06c86d714e215f43368335013e025c20a837f142e28ae30883ca942f1aac50b8a2b2a2e295431d85c115ca06f4126910a812f0364355937b10a61d3442791d7013e0cd43b591fd05ca08145d189cd0d4617b42ee83c1078e4bf404b8a17149628ac9929290812f19d4185952f05ca03641028ba3139a1a8c8b08b3717ca4c945f080970a5636dc10a8e5ea2c3093433a830b2a5e0b9406c8205174627343808a710d461a2c339866d0c3a2b9432986010c76170c17d95990b1e04f41b2821103020fe472f810309e6151c2b5916118dd4a9606c8a710d460c2c14e93bb15222f84ac192a497e71a8c59b829d168d29163398a710d461a2c338861d09e61de41e893eb2a462fcc3088a44a54b545c5f452918ef22912923c63b2361490e3bc896aa3f7) (ReplayFast.packedGroup 6 0x25da0cdcbb703622d9a006c0090c7a19c433684610b8200340cd8928894700240068be288bf501c5ca413f8afa04fa136c3690012036435184a304da4b5421d426d8946117c1b4800901b229c42be866d0c1a1c6c4e692d5248a133c0d881fb167a09b498d8b52899f49145c9863d26362e9413681f72a6e286a251c369001203646be800908be0da406c8a710d4619b4927863d21ce463c4e69407094606c445d88b716ce06145a344a3a4522e745db95d7078e1fac1c795371445117e1b4800901b219b422f8d7d22e1117e53581b1280e29fa21dcb5b03622eb21bdc6db06f510b631e91b086d30364613871b06d226921e9c141267a19a425f437d887a05042624369812e002406c868b0cda4914807931b21ce46b4190850306d22e4454a8bef17da234459d4369801219b498d89a3078e002433691ad0a06439c5388c270c1a1b5404b80d90afa1a2c1be836912d1083e10784c486fb29f45508a6902821abc21e93c486f7147c1b4c141078e2eec3ca87eb05e30bc49a041858a26061214fc57d0c1e1ed48714185865205041e382b9030a1e543f5829e85e319a42624185830a027c31c83c7065207ec36d876b0f720e3c97e824b08220744216944a857305041e391350e8e4634880829f898a19a48e5429d85e2504214cc4a32abd083e3f7874f0301025e96a8009812e00244d740d3862e3152004c0d905320dec27880090e36273410780d3012e267c34580d914e20a641bd84f10012083c38d89cd012e19cc88389c90872027492e8503093215ca14cc29d05fe083c352867506d2187414c93af053e0ae4a78942700f20bea15cc61d15ca194c30085ff0c760bec1fc94db077a571214fc25d15f254dc04780910ca617fc31d854f09610a7604b898d041e0dec04b86a5053a18749d7939f06fa0a6415c95b707a6427472e909708120a7a15cc20f01b20dec38d89cd14e2183400480970d1619cc1e884d50ef20a4c28183650b1a1fd43e88963250a26f214cc0d906f61c6c4e6829d041e025c53886a50ce60ae4a0b8293053252eca06437d81b20dec38d89cd053a083c04b8a710d4a19cc18b830b05320ae6adb845e853318749d7941727d62dc4149426d8daa30e2107c0970876263434580d914e20dac26f80090ff61ff43e7931906f6183455182ff0fea083c38d89cd012e15f43398299099e09b44618baf04ba315457d818b031215c40d791fb2282194a136c2ff12620df4136899e853318345518979060a2452107c43b09be0dec04b8675099e0c2c8d1820f15260ae430f825d03fe515462a420f8d160364538836b09be00243fd87fd0f9e4c643fa837b0c1a0c2c38d89cd099e1b5404b857d0cea19cc136820f0a56132c6028ab105f607d4b20420f8cea0c2c06c837b0e36273433984cf04da54bc3458a7106d6137c00487fb0ffa1f3c98c8097133e26f421d80d906f61c6c4e684cf05320024538836b041e314c73944cf88761a8c27f42b9812e2ce41978a710c1a002404b80d90d160ae45168beb03ee18cca8b81bf100220243fb87210e4a549c3788211048910ee06c837b0e362734279829d09be10ec3458a71012e117c14f860d0cda133c55d830b0c72027c5b4951b065e11846389517223a20040fb87f7187a2932267c68b01b2025c1bd8a710c1a1c6c4e684f3053a137c22f843b0daa00242be866d0542568c1e382ff0fd6546c8fe8805187a118426783cb1261133e4fc8a192432295a230c63b2845117e306857d12f21b544e4899f1262310cad1443b812e0dfc4e4899f1262102e04f95a30a3e2c921e9c6a52592187433a830b2a36102c22f8ae50876181c1e992b505f605241a080dd2ad9117e300863b07f60bec8c1954929b5102ea9b825d2abe18ec329918307db0ee41cc438f8afa28aa1c6c3d10c3a54dc3288bfd07f90df636d968285331a9496495dd23f50a4e30e820b87a213cc1fc41ab8446509a0c8c43924b90026105837b0b86025c06c8a710d4a1a8c13f868b0cda00240d5863b23fe56a42dc82b906fe4b240c8871b0d8e1b343658c4105260b5ca9b914d053230bc256906f0b163fb214cc4b9186e146c93b8ba08527237c1498bf9071a1952149c4b9080a19541db838f0a8e2f3a0c8c36b087213ac30686d50b921b1c365880d08b21f343e387cb23fa1ebc3f2884111f20fb49b590b30de2064405b82170eb6069a0d5c60d0b8a2fac62284e708720dac36584590f9a1f2c8fe87af108223e45fa81ab26d5002653880d90b8a025c00489e083571bc410b8a568013025c2058461139218ec00481ab04160ae431d85c30ce60a6414984d505db17dc325429985320a7e04b899e8533170c14c83d727f2548214cc0090c7619cc0d584dd0bee58220d5c37b04160ae42788a710cda025c06c85030a560df45d781b116b900261bd820b057213c431d809701b229c4339866d001228ec36386cb03560a6426d84dd0526140c9558c048533557c352866d0b8616e4964820b0cea17dc303845f05320bea0d5c6730cea14ac26e860706160bea004c20b05721a94336863b0b8616e4964867502860024a9c81ab0bee17e414c82f50ce60dec2788a7106d6025c06c86cd04da0a7c149899e853f47c4838834306824c02149c0d90d960dec14f829285330dec10582b909e229c41b5860d0daa036434582ff0532))) (q (q (ReplayFast.packedGroup 6 0x71c342858716fe17145c8825d04c228640da8307054a2b4a5d2cd4f0d9a2e925d9c6030be6506c1fe949d01252ebe66e816519612ea601a85870b0a01f406e80289747050428584e525c92cbe1358aa183f22942505ca0b178e4e6c58c4a8b9262160c2c381cb038e2a2c5978ba315420d5c342860505f634c469681c71a5e17cc5d9823717522eba5d9d4dd122a085464b4aa18b02161c185830d03722a8468f4ba3837e160c4f04b2f8b062cbc0df89e0965f160c2c381cb038e34bc5d989e495172cbc2c1858703962a2c5d14bb38d9a1b3c69e8b711a712ebe342860505f6071c338894b259e227ca1e4ba984fe451c6644ba59a9e36043678b69077e35e25c8cd4b1ae21b3c5b483bf1ad12cbe2c18ba5172206c45974ba58b06161c0e582db17470ce46994a8b92e606fc54549f994ae28640df89f897431aec31983232a652e466438b7f037e2b220e3c1c71549169e6c98da10b4e34da5c7c3ad0766361a5c4c5830b0e50aa5c3c9af13ce13bc4e94b5188d2129a59bcc9f194a11546464b31a8a23312551c69b15452cbe62281bf16a1071e2c1858103e6175c0348b3705b259a41df83b907422cbc2c381c70bf6181434285f32a6e19442e4834d0682219417a8b31170b24545c289789663519c6898d691aca348c6988d63024a02ec01f81cf009e47843ce8409086632dca488b30970b0c144f34b838626592c9ec4aa19542252a5b8c3bf16d307c43634b578b02161c54e4b4f9a5232541f28d26969b327c1f38d84966f17ec2f991e494172cdc5054b398c0a17cc8b64b37860e0c145704b2f8b02160c0f98b2e966332746b083e51ac92cbe1de85d6954718345514b2599b632bc0ac8cf8961b0efc3634b0380ca018c3634af98b06161ca1f4acb83ce071a562cd251a9e0a1c6674abb8bf617cc3284ab18b061614242839a954b17ec2f9864a89c71ae42714aa1922a06944ed41c583ce07121f6c5830b0a0fb2112c5810b0e089454ec1e903692a4eac587929523076c8ac4a8d81c6348253ec285050e3fda538ca71139d29e653c85690ace436253ccfd30ac63f3a538c9cd188129a64e689ce94ab1acc3354a4d8a124ce2525c5f129e523564e688d4948b4e2c27f4a37a1ba3a0420490d488530f5c2144a358c821afcad442ed8c7e0bb2516c3b7084128ae30a8a34944700dca5241e583ca070a50ec30f145d286e33e954293ef45fc37080090d12111c9f88028924f0cb49bd91032395237e19a942091a3025404c861f2925233e02494ca919b181c2fc8b0291970ccc19a8a729187142c28a8c74917f09cca1b48bd865a0b822a2c4ed0a8922ee8e0953104951e461358790916f423c76784552141215e1e68422848b18cc1224819863644323fcc105013e380a3fbc5330e1d1f9619292f68f9b0f1c894925108291f2e95483548f8f028494193068f6b054c73544298c8a10a23d8c717139d1ebe134869914a11eb6082914888bf1ae422f47998dc2570426e475b8d661c1a3a7c67b09a21c2a3a3c43925611ce60fd92fd224e43c216ec1fb05b91b1e2c185810bad1a9642191fd06251a8e27586f08bd71ad4293870686c317042dd836129c509161919105037e449c12245c983da06d22dfc27904060bf22dcd493012516a633a91ba899f3a340ac8df0894739340ac8f3088bf18c48ba438d8c7a215a1b4c3112abe09cc99a956124cd0a6603b8028812f0c4404b426d8636594a0cdc6690cbe0cac3cc91ca81b30cb455240d384de31fc24d8c64812f00241399611053100362e685bf26e216ea004c0090cda025c538800d04da03641b480d3139a141494e84e1071a12e421b84630d4a1a8c338866f0c7a46b429f819b16562cdc0a0923b258e12fc9328b0d0fd217048eb837f08d9066e04b80d906d20e34267400d86d2036400486a30cda0e3400694070335003633680092bf60e3400688cc871b0da41c680d8801b03641b4800d071b1c6c1c6429f9d9a115c846400d853e0da406c800d071b034c4e6400d801219b4a0380d922e218e433686a300120da41368463235a10142a4853f14e2127421b8503057a403c19086af17822cac04f81052572104c3eb837f0f724bcc006429f880a03641b4826d093a10dc231800914e21a8c338866d0db606c406989cd0a1a0af48d6863d0a7e45c45bc809f0c7207ec14f8b37001a24a491c838c857b18c489540d3801219b4922836901b216a436a85b903620af4069931b08bd034e04b80090cda09b41b4852501b20414aea87db0e9e1f5c402876b036229c42be863d2636403c5408321013e18e4a8b817f0306034c50e81f72ad24bf45a684a2857b16a41b484e901b216e4538860d04da1a2c082851b18f202743eb87d30fb61f448fe918d0f921c843c1882b2b760af437880ef05fe172416486cd2a560a8a2e4c66d0012403c190863d248a036413686af06d21274538868b058a1b4c0de85c30b8a46c42dd8bcc8b7300243369407001219b498d8957001219b406c85a9235a140c538826d06d20274565836909d2002433691ad0a06403c190863d14e21834922857d22ba28dc572825d141a0dec4f545a9801219b4922836904da10dc06c849d14e215f4351809722e216a45a38b2b0a4a18e40fd832922562de432093e716ce05041bd956b0c16591a2d4c09706d20364267c6a30362) (ReplayFast.packedGroup 6 0x45fa0c7cc3f17cd04b62c0858328c50476ac8913a800b273c08e800319a20014a26411d809a17cc3388d8b0df21f82066c0db290d01360268d8b09fa17cc33886fb26b20c640664107818a44ec00e93b6809b0134a6740ef8be650ea066c9090b0227042c3893f03720694693404d8be6137ca1d400b8c061a0c6c7800b1b1613540268d03097615344df40b39b1e05b465c404d8c061a0c00584d5000633440268c9f243a50f2026c00319a202b404486030be6002c2008cb91b16363c2fd8d85084a2d342a5840d1791002e6c7800319a2002c02694830165013634286710cf21a0c3cc800b1b1e000c668804d0aaa3452059c5511b0d02b60218ba88017002c6c7800319a219e43418ccd19ce12440ea89b28017000c66886790d061a1433894830f32002c68a804da8b613f49eb84fa8017000c66894831a0605442e34007826200d402280db245603040c640058c0617cc9db84fd09f600749ac83fd25c244ea001c003009a354c07781db03b235045d28d26800736140268d53023e000c67380cf000e327c00580f30e8200143ae80ac801701346a985810b0e09fc14382851a4e358411781b8800f000c67380cf007a36140268d53023e03bc01685810b0e02dc00280f304fe0a1c6938ba528a606e46a083b104120952002c0cf007a36140268d53023e00b42c185850e7a1d043a290eb07420ec41d18d830736118c08382b7038a34d2001cd85009a354c08f80ef005a1a142c18671008a02cc08e87890e8204b40028cb900761cac3ac80071a4e0aa4143948b01e6340c066800b034e06a40458c9f042635044a28003059e2e445c7408b8b0e16140198298800f3614096802d016601346a9811f000a32e401d872b23d604743a0804501de17ec2c085f30b0e161401b8ba5031e09fc07980cd000e03440148d0300ee327c04582090b92193a0c7c04d01de2e946a0803b1aa6047c01685810b0e0ab40dc8d3504120942002cd85025a04743a080b3008a01346a9811f005a16042c3818f1a8200146938037151a340c06880f304fe0a1415694530372358469a8d91041208bc0e08c9f23d6024a002c11d0e82063c6a08d85025a02cc022804d1aa6047c0168287291603cc681800500162a3439580330eb2327c10981a6831f01346a980ef174a349ca4594ef1a0504b605480b1016e32e4a398c9e823b36143ae811d015b02f40568d4115f234d208ec02d1b0a02cc0268d53023e43ac01f8d35009a354c2c0811d055a349c1438862823b03bc34285830ce244e415440b387420ebc1d18bb71b0d024e03980b50115013655d80b3009a32e40af818e809b01343ac8b891a6a02b439f804304a6349c1a68d15023a04b4019807522fe03340498d61051203ca096cb891a6a01343ac80ad04a6349c64f812d068e3582129c04303de01348f585810b0e00dca2181b5271a09fc1048c9f275251bc08a8d03151a339a096c21728e902b66c285810b0e02f405880b71a8232e464f8093271a2cb46b08d27041251d2026cb89005a34d401f80ad19ce0454026812d0e56361405e80bb01663502096c3a10b02160c16840ad815a35cc09683411a8104b60568d73025a02e4166412d9a6a0744096876f04a50b361a18d14825b04b469a803f005a16042c182cd1a82074411f8cb90212007405080650152030468a811d0e560b46a4b83b0859b02b40c7c3411ae502b619080ad031e0cd40e3418f8cf217ec38640ad9a6a1dbc0568d4103a2361405e8252815b1d441a68d15023a361405d80ac809b01340e8818f1a81075623185830b0a119c2358d87264e360a0e0c03f03aa1caa0c7c751015a02ce1a68d14815b060ca2681868007334457c8d350d0a160c33882c900062e940df8d2705520a1c4a24003815a1ca45458b73000634540648131074d000e056872916e62a2c16681d3007e16042c382d10f0a1e243af81c10006063c8758d2701664e3464f4b738246046468a8ce701b64eda394c0ad056e171e6668ce6874f361416486850b02161c338872904fe2dd405b80b1193e32e49c6809305490b362c0858315160e9c67382b7059a36445b985c716ed0b361d08b68815b0b245d282cd056e339c05683a787420e9c5b48d90815b0b245d28baf1a2a02b46688d27050e047ca3081d3007e43ac3c48a8b05a502b605680b31972327c5ddc075015202825c7c5c51b210e9e1d08b8f074e2ede5588d82975f0b245d282cd05660d146b94ba58d0a19c411282a728d90b36668811f03a6349c0c7828703821d7c3c282cc8e53074ca368d27031e07043af87850e5234545d28baf19a2047c1664bafa8da349c3948d15174a074c0c781c10ebe1e148928ce702322a2c16747299b0a02ec0918d27031e519c0e9803f03821d7c3c2872907622e441684ba584fe51b4693828306963582545ca8b17232da41df86cf1b0d2dd66c281d3007e0b3c3c287890ebe0704001818f21d6349c1d883a3006e07a48a08d82965b01d4a134a8b8d9a3642049c075012529de10b938e943317ec2f98af9038a19323b1cbaf02a2054c65641c792621d8c19781c68ec72aec5c8876315a60c2c59681c7065229da3b1ca771576097450c81f717220bfc126858316f616045ba92250ec61f145278b7e838f2aec54581c717220cf45d28b7e972319c42f986fb1702160c5bd858116ea)) (q (ReplayFast.packedGroup 6 0x82c22d83b10322123424892c9224a424c77186c90502203222dc96912e225942e28973256646744bc89670a3a0272105c0b10de625d44b486a112e21a2c24c820b032217147f48972841725d44b784af27f61c644bc40b192ea25a435089710d16170c1d893fb12f2082c24c80b10323137c0c8420b8b860ec4339866d041612321d8c4df12ea25a435089710d1619b44b58437093a49744b284f912de094e38c91ad12f1082e2e186f709be1a844b8857d12ea002449a89690d160dfc105896b086e1274357925d12ca13e427b896f095e25b423686d90a0a1f4c85187c9103e0a0422d420b92d24fec4bc85c312ea02c435089710afa25d400489350d1613d427c896d12ca1b6421c87fb0fea4f744a6419189ea13e44b6819112c902c638c896e815f14045cc84fc815717cc33886f902f102a66a280af197d012e055804b0152094c05883b10a82000c1b286830c0a1a142f98007017e03b460883430692082c2e3c2f5029502c6054800306ca180c34185f307f24e1405f93a526b2136c85d8d9d016232fa1d8c0ab009602a4301868307624e149d293590a02315c27f43b184a602ac02586790bf61a142c085870ce20ec49c682a90b8e13e42b8856d0e16071c1a58cc70e760d14394473b95fa1c5457f47298cf217ec38581c700060d94a2e870319b236922e3c0ab015206342d3c5fb0be601a42abc08b0c950ec602580a928e60ec2129c0ab009602a4342867104a6155c00e913b28b64f5402580ab04a6155c054801d012a17ec2c08587271a2b922abc1310d0a16042c38671000e03f41d8938d06960a92129c0ab0096094c0038541869a0ec6a348cb30162350a129c29b0156012c0548605003a0d241a690fe8157012c16880aa815b11444d640ab9a2e02c45dd8cb0800f00cc2c38585000d012e05680ab009602d405b82d11a2e33ac6a18af91a6e0d346aa82b71aaa366c2f986710696094c37d81c70d9e1ec45be40ad815a0edc02580b7016a350c1b6c5fb0be6155a056c04b016e0b4468b80b51a860d345b8804b016a02dc6a18af90b4e012c05b80b51a862be469b8ceb0b06355415b895c8157012c05580b5016e0b4433c85fb1a2e350c2b78d9f0e16071c38183451ae902ae33c85fb0d0617cc0558493092214c41f6864a815702b402580ab016e0b4400183650bf6180c2f983fd1a2e33ac6c98cbb1b3611a41d8856d1b3e10841b643b19b36000c6ce83eb08a22f4a1b6c0a902d2497c68240ad809602ac05b80030b061614a5c839f19d632ec6cd8da10836367c23381691a0a02b466984550761012e65180b11916323c0258ca106da17ec2f98ca3017a32642a083b70aaf2da4325454180060d946548c8f0cf21a0c2c18585194a124423394b9195605a464880ad166e0ec21b6c0a9194602c46459481192202a40b28c8b08360292025cc8f00960db42a0817319151506168941519250db60b48c90809715040018359191e0b44649804b06ca32a465180bd19322be464b85c70aae15242b6856f194e2cdc65283e308d20db22e3cc8d191e000c1b286850ce204dc09c8ba519362cdc64a82a9050e2b322abc2d1192602a40c64541991e0b44649855708d611a46548ca50ade150464580b11945150623182d1192602a43018683015a328c2e380bd09b6326412985408aaf000c1ac8c8f06ca180c2f983fd194602c464580ad1922155c0b48ca88aaf02f464c8af9192e0b446498c8f009602a400185c7194e155c1f18ca50ade0d3464d855d056e2cca2e3c13129110b46a328bbb05a1152e39d879d086512ee0f991b8885f26844d48385131d0ec66148c2a834f01140d343a7824a045c67742d1817651ea167c95504fa25aa166c9bb09d226c2156c12b03190a664cd87151339094e33c85fb068a1c32127c1d1042a08fc127400b911e09f44344003800617ec2f9800b0c950756299818c83830c1437840db8c0a1a142f98671199608dc1a682a6819b2b54578830513fd02ce2fd85f306961942045c5fb0be62da43284005800a367c2048d9880eb510403a846508ce33a203acd9508d633ba026c04501c6022a005c5810b0a52ea002c40d081e364a001c1c1000a340c001948319a100160058cb903820014026856f02a63452026c0b300170704002807519ce002c6c7856f0099002e0058d8b0086000c6688ba91a0612ec2f9860307f21a0c26d80bf169a260203acd850086000c66881c10016362c0028549006a036c066917f1b1e01bc03a8c9f169a02dc046873b0f3a10bc6c183b7156101360268d148383002c0e0857b0009070600585f30c060fe46c5800319a219c4a6f86f92175002e0018cd1199a002c6818005038234542b68d8f02d2339a005c1c11a2a000ca188cd0800f010c9914005800633440e08d150262002c00281d50996340c0c680c50182001c65c816519cd0946062818c83ab000c66881c11a2a001430194de8383000c6688ccd038107164b98bab070a2e6a0e0cce7009b000c668815102b2340c0568cb8800b000c66885fb0be619c40028d87026a0134b0d86fb0c9619441df81f1176613ea002cd85000a063e2b189ce809b013430185f309fa362c1fc818e800b00142fd85f30c9619e42fd870d0be607046c386cf1aa60d0432841c1800633441df946a800b00140e381a98e3227344d241a781b6) (q (ReplayFast.packedGroup 6 0x42b202dc69709d2458caa2405988224944aae40398c7600de2e7864a801f003c43388770362222a007c86b11c6003a01ac6990606394a019c40f2099004e30383fc8023057c0b88f02801f016444d803305fe239c227830d00ba016c16c80130386217402f863d066e501c7a991d90cda19e400788c1002200dc01a84df0a0213f430e892910c607d42eb864d049a00e445788b90de623b447981bf1fb100e698688430eca4894441403790ba236c38d88dc806b017c02d84b500ba0b6442e803500721a7c76186f30daa185427786f110821c6c45a88e10f6623ba008c85d114e1c6c452400fa80e19f43368495066e2174008800f006e00e4297814905fa17e430385a3148a233442e90bb10de1f8443b444f8066217443e932b063d00ce0198037104e217402d80110026017425b88b1114a23d4183880d03860b6445a8267089e23ac0d281091fb5113e42e88f50daa22ac01a8037007218643d1859f11b623bc2e186bb037e46d480c844f1d6112de430805d00b621f416c8033006e209c01a803900be12dc87384b50fe6219c165905b1d7e231c82e47f390ba224c1838858896f2354464871b00b6017c25b805d05b2217401a86f311ba1fcc13782891d89232602e805b05b2217402f88d5096e232438d86f29193217401a803920b63afc82e871b08aa2372463c45510ed230646a88e4848b07ec12248a18d3a4cea43ec059113521ce0df845e90bb222c43b805911364b5c43581b110cd19be30d863d0c99100630d8650864f1844337405980b20c9a1bbc63f0a5a485202cc0591142216202cc85d00b207dc1bb86d7006600e4441886f10ee15f43088401104221f443995ad0fd6580c26f921080b321740fb863706ee1b5c02d8059006600dc01c805d00be185c44188772cd215f41b5885f21fa06943fa8dcd0e4e0f84800485d80b6016402e805f10b9228612e88a0864f0c9c44948a1863655fa412c009222d0c9e1938876901b1a3434c88b0864f0c9c43347a38c322322193c8c10e2a22ac19886970dca00e4406886b04d607ec3d18293118e13c4309832714a2228418188b0901b230438a88ab0dca00cc01b8039104a238c3d188b1114a0a4c46384f1261a210c40289a5101a23aa4d2c037007218642cf88c90b86486447748e780ba016c02c805f10bd238e01a803700120c2c88b48c9806e00e48f348c18e2a238c38a88c11192099c45848c98e2a230445884e908721c5434b88e7261a1adc45588a50662187c12e866b24162322473c0130d6e1b5c4208b232616147428c88c911c2560c47748c18d2e228430a88c104fa0c9c27488e29183239c18588c091cf002401a8037222e230638a88c09143002401a8033006e239c13e89a5222e209c45049a5862e0c2c45048e7806600dc4528317104d23161338784916713a434b861322c6202a406c36b1019228e1b584f11019218e01b80390c46168a193c327060a2cba406d30d23f243f2200c627006600e41e884f708011fce02d8035006e017c25b826f1d563fd41428fec8fc300dc01c888306d640140d288588f6300f493147a38f461c5438c88e68f47273c38b88f48f3318642d147858afa47ca3b8c43d253e4ba21e9d1c90bda0f4a3b7c16d02ca3c4a3b0ce3502d237f23afc56b0e151d667d382891f691d467b393771e111d2ea1c84be8e8b13843a5473d870a4592379c8b911660b2c47a46c98c2a2a82337c57d0e4e1d84912464f8d3649722e2c399092d16de1898301240110761b590fc86ef1a84944407f80fe187403f87710c320ddc7ab803f1e5216dc03f8619229a3c6c20e8dc307ca228c46282130b163cbc3248f5e8b6f187c03f441d80fe187c01d94911c1d0dde7a881c9876a0dda03fc03b1c1e01fc0618063007e3ca43b881c90b6e10722dac081014d10762da864e80ff00ec707803f1e521dc467b8cf500fe107489e407f8146008400f807f0102453cad28398805700ac01d94588a834e2400480de899329a44d2445b84fa25821d8c71712f1064611192bc816306444b780b112ee094e38d897484171aec8da4191832202c44bb41918cda06444bc924512ce002449a8969041613a4ad18723108a4c3499588fe84174c6c4b6419192ea02c438a8976816302c435089710afa25d4004893512d206444e6820b12f21b5c13688ff0c22094c31f863b12ce1bd44b981f70b8a293c3fa87f32c8228cc87c8965248625b2129c61b0ca21a844b880b104da23fc3088009126a069430d86ff05fe25a4338866f049a16e49d786f512ca07dc90188f8841725a44ba8191139a02c430d86ff0d4225c4338866f0cda46b498d863d0a0625b404e896515ca16e49d741918162186c37f82ff12ea002449a86a112e21a2c336871912f2403c31e833d04da253432688ff04ce0b2c2e182ae816325d433680b112de094c4b486a112e225d4058819112da13dc4b2836b0c1e132c264826f12de1bcc26f857d0ce219bc38c89792c2a0fd431e84af12ce582c304891b1b1218e421581f5224506464b4826f12de15f400489350d1619b436c84390e3225e4807894d0642246c13382cb0d624f748e987a3105625cc0de95f0816325d44b486a112e213d427c896d12ca02c4281809c816325a4350897109f225941b584f512da10e436c86f70de6137c4ba8009126a1a2c339866d0162) (ReplayFast.packedGroup 6 0x1a7c4a14c178afe1ae424d8437070a207c3e99164981f14644054c058206487c0a881591c3d2ff67c48e9b050e3dca5fac1671e252fce4b78141137d2f565e68bd518b6146c6354bf1828253e25f7c04703ce01b25f5c26704152fa688289f097cf1adc4aa4bd58a425832596cedb21123ffc5968bd497cb1484294899297c7146428e899097c315a42b390da8b1f1a6c2c74bd5851223ea5e9c90d0602250a109c1751de908461088e37042636ca5e8c3850f992f3628a850f0a1631420ebc1d704a9162e76e858b1da52f263ab8186978300840138206977705447c44bb99e0205647104bb79f923d2c0a88f9a97670c944b14baf89d224125d2c63f285d2e467f89059050e3b220dac27503692e2e3a387e895cf1e0c4644837837e18cc19781fb04d648d441b4a71814e029400f80630385217634b963885830cdc3fb41c9a5ae0b044a581c9111521660da82d526391dee18784fb1b590b06187913105810d7e76882871ff10b0616088a503920c3c8dd825d2a36165c32942c183924b5c4e482c125ae276a160c2c10c2206942be877b0db208140e492d7172210e442e8a7115ce09bc16586b110b21a3c3f485c32bae0d7c27d4ae7a5ae279242ed2d7164627940d2857d10ba1fd447c898c8ef74b5c4b1458986d6496c47c435f85c6267a160d2d7122908161878dac83930c3c6d692d7135e072496b830f15cd072627b84f5174a4b5c187898d0c1e0dac5d4866d0cea2794495826f03924e1c17d82f7122a18044b18321034a43f413382cb0d6233b43fa868f13c21dec16041c9861e2ea433a892b25ae19b427b898d06d6183c27a89d30b122e9413f84cb01fe0d7c0e48b8b133e54bc289820486bf279413789d30d3e26f4257850f086e1abc6d390a306be3ba25c5c92b25ae279427b898d17162784676896297530c3c8dd4ba5acd24b5c4a54b9989ea4aba5c8d2d7135d2e3e187924c97131c6c6324b7784d21e125bac5cd0b352dce0f781eb04612a8630d8aa096c30a9413a81c28bcb033ca3b45e18bca1784b274b4d92e20c144ec4b3786564de23adc75b0e321c5c5be850910a61c643ad87170d6e1c1c31b8ac68eb7186c3ad86f900121bfc38c879704da0c3c5974b2d9bba085c7ff475b8eb6205e38c89aa8eb7152425c84fd165a186c37d80090d162cdc40b84390a121c643ad4817965a1c6440b8b28966f2cb430d86fb0012142442987190b221e5c16d8b2f15d62772596c7190a922cb425c84fd0f2e0c6418d8b2f9222251c9ec8974965b152425c9196902f142438c84392692186c37d868b12be1d6e42986d70d6e1c1c2f08637102e099c53245918c5e1d6a1afc57d05120a04aa98590839307241af95dd09192c8e187910c95ff3da49df957695fb1b7431d861b0c111a3e34791330da52b3630c8650957b1b6455e402f8d3200ba558c5030aed0a3e293810523260a3a550c63d0c95117e36a8439250e483a198c33108bd167e30c8531233a482c2e9859f27fa243a546c52b0ae50a3e293912e805f00bc0168303051d069ea3a82890eba1d04079400f801e069a4fbc00f13ed233e00788ce9517003ca9f429d801e0a7232ac00f0ca92a160078a8494d3003c9f44a51801e31a2527c00f2ab12916007918a947b003c9614a33801e5022515c00f230d289e00793289437003c9164443801e110a4ffc00f238d2696007922e84af003c12b4929801e47a23dbc00f0f6d203e007880e921f003c8ef48f5801e43b21ecc00f07b123ce007918891df003c8c248ed801e43a2475c00f228100a6007802880db003c03648238c6e208a473c903121e22c4484445f837e117a108c215042236c2472ca3d06620cac59448e38d2a4772470c6df2c3d117e22f918110512376341867b0d0219cc5dc48db82820cb493986ed10452356a3f86fa8f230c943c8400d8c760032466c50f20ed176636a85d8898314c4260488bacbe222a3a3c6d90e8d2326197932e806b09a401a47cd8a2e1f323d7c3030f5d231e36a8a2a8e730ca439c48c18d0e286a15cc32905710a8634b82a090471ad441148b98d2e4bc245ad5b713cd21de31f88768d8f020c36344b78d0212da2dbc1f90b6d070630a81c086c317fc1b0419b8c6e066a06cc63501b122c63188bf0915f146c974477586021dd2079c11501e5034606894768fef1b043fb44298a7610a2455c009259d229e0048e74854b002415242ab80120aaa153c009054d1a9e00486a680ff00f403f45978012165a452c25d061a547a44dc6db2a5917be36c85ee91271a6c641488b86324dd2441c61d275d21f636c8b2290ef0f34ae4486f8d2e58f2435c6bb23a504a6004812890cf1b0c5b04863886e4ae2157c69d055d17a600485e890c30cd451347758d3a1dd242ec69327b921663499350907b003c1df81f123d103ce06780f2844f089ca78480d860e252a23ac43d08ea4cc43dc87d68fe7054c70647e182be05c4786400b801621b23d9c71911011e8e0af815b1c1d1b1e007820323c5107e171923b03e218fc1e684211c920ee43634419883e106430442a980120aa2240c48125c51bce2e892088127085404945a393c6262427589c488db0e14236459f801e06248ef45418d1a1a6441e44ef9db637cc0b98e8e896f04d42a0444f848208fc812405f8c5208c411b8197036d017685c8ddb07ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15847ea4d819c6a05c47894d7d8c3e4652651cca313c9358631f9402990326ac27089c488b7116c4f34bbf977e1c546b08c8088c31b0c2304d798c7635ca651cca3135d35d66ba871b0e32279a6bac9e30e2e27926b9cd632791328e4bc81b112c50fae00183eb07c6328a2abc5fb0be6155a6b8cf5d2b5e3e926b5c16b02e23bfa6b4cef31c2605647b14c3f9ad230fa0adcd6b02b605647344d6b9e92057c7064d699ad2056c0a88f989ad33bfc0aa8f489acb07740ed907c9ac70efc3294d6184fa2db26a1c61d1a8501260218049084d355e21c92169aab0fec3254c33865e30ca6a9c5f70bfe19426a7c62f0d6620526a5c2670bb1350e1fd8650906f027c41b4d41a2062cda451c9af122a252c4c688a313b534f600f967885c318d430b81f927b20b848ea865d24810e461c8802897470ca45d14bd782da38aa5dcc9cf139a2f5a4b7c99f1336259c13e89508ec31dbc3b08bb902ba25ba4dfd68909f92656071937e8a27144c4ca851f137d144e28585131325274e69e89d30a4226fa69ec50b0a2a272269cd4e12ac909d696e82748edf04f43b74cfb8db2572a64ac11f1929272e28f89ca8b5b1ae42d642b98a3e0ae257ec0c519f508e611c8c148c43160c57e43cf879e58ca25bc67b096d0a2e310828a90271b5c40948bb865e22ea2f7c6390bdd0f4e28583d29a6b3d247cc8169218534ce17583549a63244447f827d11f9305630185fb0849142660a8d31133e14244c94d318a0e14444e44d2f856a0acc7934be39a5e43746f483e5219d2f164728be3178a0c8c5bf4be391ca2b22005c00b113d05f60be8be31326148c4d84d2f9a5e37841f18de49a5f0f9c1f590c89a5b446c95e82fc852b0a8c14a82a684eb06540e5827505490bbe17783389a4f07a40dd4d259d9e3b1c1418eac837706d40dd4d23a2364af417c4cf79a4633dc0ab815d1dfd348e7b78f1102d23f5a690cdc51b7a05a46e54d1f83d652f267dccfb276d037606e937e999f333c8694cf58d9a251a1ead1bf0cf2191436f83d519d633d2654c70f0e2219f49af4c1b98360f1c6374c9d99523274aad8f2e999f103c73d4cbb99763d82592cb25199d345613c80288f030cbc3c04d059682027c5374ceda94e081a166c2cd1341176634b85d8964b33b475b82831d4d1d8e3b18b24994318ac11b4c05980a34140a98ca09a0b386c0a88e089a07340c77d8e1b02e23e52681cd051a063822682c16b02ca3d12662ce2d198a054c0a88e0699cf08acaa84c059e1a38bc0b28f6a8fe7339c60287f3243d340e0b38e6499ef3e940a88f5c99eb44f405085f700424cb2679cf1102e238ca677d5252305004e2fc8012806700cc72343f98be6180c1fc41b5854e06d41514c6998d2216a676cccf05120a147f04ce98c8a28b41cd406b80d633a2675c06500c212d2674c0670969339e6028efe997732ec0ae81511ef9336e4f189750606251a61fcf111f8e059c7b74239a89230fa116c5f30c0a08e2111c223045a1822258c4b1012933662fb92ea99a717c4b1b439d876e0e72668c1f928bd333e7f1902f050e3ae2661cf3120b20afc805458d8d3a16347fd87f4958b330c0aa8ac48eb31d6474e8e9f05063a82664c15b02b239921cdc39b26850f5621383b707a9322e64590651e8a0adc8104c8b99163cd41598f2499170ad415f90108ea30ad415f9012840f322c3a8414f840e008c0a74cc59c32056477c496f82c237ea3f0ce090fc23d121eac645084a109c1ea839a8ea31d444b78e1102e23bb265dcef102ae3cba65cc15102b605747cd4cb79e72055c7794cb399663c541448f308eb31d6414282871f5132ce14282871e2d32c6727815b1c0132b621e8c5897c315545f04ca5995a32921d9c1df076532be77e815b1f2d32b6656815302a237aa656ce8702ca37ba645c96f1916057c0ad8dfa83df07a40f782a2995738bc3f08fc2993b05640ae8e4a8da31b4464e8dea9953389478181731f65004600881591e55226e35e889a8e630adc3984ca59bda3a4c0ac8e84876b01241da806c9943056477d4c9f82c2056474846d182b2057c74743b387661b4264ec15b1be5326e28d89ee993317cc30183fc992f0a141448fea8913122446e4c9583b2531a648c437051f1ad41474c8f84d20c042db9661055d32367148f6502ca3c1a645cef71ece056470b496f92de05ac0aa81671bf925be3a8815302a238123b7c7610ede05440ab8e0e8ec325bc3b7876092df384477681731ee116a60d8898e852b0a542d4425384e6094cb34897684a709cc12989790e2a25d2129c2731916094c4b74c8b84e619f4645924512cd322e48d827504e619f464591ac8f0306fc29283850f01322e4a685030a5e14cc4b6896b013e1af4082847506fe0e14a818972990704147914c7f8c624f6a63ac71b13c931ae6358c7186520c9448c4c6b84e62534197891a98d321b4182889698cb10f493b912898c314d4a504c55861e4462629c6bd087a13ac62c48ef91de45f2628c43d0a3612fa622c335065a246a3c0c09f0c72470445d87810bda47b2621c197036531061ac94a8987f180c2fd8422987b4f04a05476f82a61dba48fc9391332247c4a8869f17d5239e47389069873008c00e8206986f0694b2d88f898673ff483482871db130ae27a9294903713d440d4c29886e1af498a4c278d36) (ReplayFast.packedGroup 6 0x194266fc6050d0a2aec112822b068e0aa466f4753844a1a141a382a919c5013e0018031009e1e7421987531a2d1b2618286c89927324c0014cf9800616044a1893b06d624da671c6050d0a337e18f833d05f933560e981d11a7d2cc634282a9166234422adcdab0ab636a2649c45108ae3352395c00300621cac3a991eb1a2e33e4a648c9299bb344c67f815119c5073e68681cf1a1d0e9e1d38cdc9983000c1d483ab1b352cc60018365166108e605f8238800b00142948cc099bb346408d8cdc807f00fc01e8cde9a5334dc0e78d289c4b515c4e74e19802e386270dc0c70322234212ac11b04a9386602980fa9a9318f468144198c7a18745a192c108312e066a98d48968718fc6fa86509673191c5a14acd8c7a2b32582d3a10ca5212613186010bf2374c32547cb97021c5c38c8b7c8b6b17ec59c825d28a62c1204cd385013255443e5423199a608c466c8849036d106630484190b6938265c582fa9ad335a47048e2702ca3c12704c15302a23802269c08509a60522703c6cd1f2537e66f986cf20c537ce36686cb20b9128e2518fb49be354dc329863b292d3796ada86f89a873bd40ac8e149a5f1b2c367906c9a07194c7aa8650999f396479d81651f15063e367818e9987526ca764c9794ba158c681482190420f348d78d608a8718f431f854298fb233c2484c7b98f61c5463e405fa262017a647c61b1b5a1bec2b88482959f1ac45674c6783fe4af25bdcb7b19863cec15b9016973f18dc123423595ca18ec5c5823497032e045bf871b16dd2e2e2fc917a971318fc52586508a9f3aec81882871fc908d6329861f1a86153c11a4b7b99860ad41598f208ea31d446978f36944f12442418687144d2c2635590f2857f3a2c75782bf1d812b3e3568b7a954f153c00948d7824e047c76648d3891e1244361839887231b8caf7404980920e4421344838cda19cc2484469939e273446988d708d111e62418478940328046674a89959e2c22500c407081a39da4fecde5173d27ee4fe8a01141206c44fd4a75881a101c7224283992e3aa41418ec0836707b40d9472f954e29d40d88a8888d30ebc39743f3a14611a47a14191818e06441f94b19826249ba57bc1a50c22087a549c69f086e2a4a39ec6b90e792b660328094959f2bdc56c81b1159d2bbe38d8aee962f2e2c9194b15991e2e0a43ec43d0a0a21f211bc2371712319a235c46b0e2e1c6458a446b96321c6c58b446588ca11ac79f4def8afe18cc55e43cb8d7a231212dc1f7078e1b6412d865f0cca43dc2f3425b878e1b6412d866b0fd619741e546638c2a0f2a1ffc61d07fd082e0fb86630415323e1908c8e985b1ad428c88148877318c21d8c2c9bdb1c546054de598422fe40d88b489bc71c546004d89849a2c12379c06d121e1bca233d099212a119c79e4c65887a1abc28b838504b631943f588050d9643e20cbc63f26b64d6418d8d4d15f6065c6c44de18d961b348334ddfa30243e26dec0af09ad35e631d86c49a8335e4328435f86563504417424386be4182101c20304f2067a120c24104864022516c63f0092367c51686549b3f17dc2ff864a85db0bb46a44d9384ba12ca5dbcf6502d23c1a413c827176d165e6cc8f6702ea3bb2127ce2902da3d920f2c1e5237901c6038824e832f065c2cb4d4d84ba2c1264cc00306ca3262519ca3309b512866a684a123ed35366a68c46829f1a145ab82aa8107020c0a74d6b9ad639a47a481651f3135ae6b58e1f02ce3832657ccaf1eda3f140b38f0e94bb36f452e8f4702ca399a52ec16702d6382a52dca5d14b51cd639a8db302ce383a5f0d0531f3e427c6f28ee71b2641d252ecbe11b3d296e5f08fd50aa63f3252cca5914ba1c6c52d4a598e321c5c52c4ddb816a076c0494dd38baa174c0364dcba0a2426c6f18f9d1dca364c8394dc5832e2a726cacd951c4d33ce6798fc519e63db40b58e309b6f36dc7d14dbd9c3a3e5c0b88efc8e6b05ac6d94093842a1cd40494db7a0aa379c77490a320f2364e068936d0125209e6c988269b6739ac7cd81651e9534d67d28f5d02ce34d26d8d0bf1eb6059c7d14da7a10e08546ed4da5a07a397c11f901e8f6b36940aa87b49b4b3e6c0af8e209b27364c65c8f0102c63bda6cfc5630aa23f426ccc16902de3c226cacf6302d63eda6c9c15502a23d2a6c8c15302a2380a657d2fb195d33ce6798f9702a6399a679c15502be38725dec63f04c64a0ca174b11993e37e2529c1ff260929167358f4b02b23f22512c63b0a9e194a45bca45054d0a7e14f88b692170ce4b1d415b82b633ccaf244b393a212cc4854a07940e294c1838a24940f2c4456d8305140d294e529830117790a7e14f845108a63b2a24dc49b1371127e24f89aa845308a46934bf58942127e24f89a096e7228c4f3482797ea3dc211bc7170e32318a0fec25d0c3e209c11b8b7303fa06da6c7c97712920c04489433386660cb44a64d8d98e2246c19a8d8c97cf1ad45f34d8d865e258a406c9e7101a24526c3d05d20360adc79f43b3824e0eca6c1c1bd0fc930be18283071269116e4bb845b13c52dde2be86db04d2554c87e4a798db62dda069c0d3185e127c24d8c488aab360c53c454d8a9a361c2a885551fa5362e0fe80289b0715742b085591f9915362a68d829b131b848d54d87a1be159c7eb4d85878e48f42f34d838ab2)) (q (ReplayFast.packedGroup 6 0x14844c043e587ca271212dc635066a096a23ad2a10ca511a630a86131201117e4e289b912ea24b40a08822886724441838946886330bc47f830311f510ae3b685ea87d7000418588bf114e09cc9dd86c505f6541c1f543f99a5e378486043ed9be637e485243eb80d22e2c1a082a485cb0b9464443e58a3226e21d9c10523323c4a1d5cbc318c62df496f8ac6874f099cad8436d92ae14644aa436596223a92174c2d1137a146c4e442d18a42149c4d8429b85360b3eab3816102ba382a14dd2cd1fa90a2e8b48c0484732edc0ab815d1de9053e413814f0b2e32e477b422f8a5615e2116cb4715e20b2c60f422b8a523002112c1630b2d0886110822502de058c0bb8e10844b08843da8f7102d638d2110c221044a2f5c7b3422582ae058470b42218f6a3f220ebc5290a4e26420e7cbb312f1013e1d4804e838f04f439a41a39466469a0c3c69d16ed034e2a480d28253312c094414f82ae3662096c26b05d1049628792ee820f1aac56740ef861a294a06dc2211b89031e05e926c816f1af43b840b384e627da055c693051502a627388128127178c2f0408b8d2e117a034c8590371013628b847480971ae4925403b8d6a236a018c325113500460c18010801f13a442e40058a4a30a2001c69b0b1100060028003000202ac0264003954a00040348002800f02d40494003800e00146d1804d000600c401d8dab001e516c666827f009633c401e83b31ab60d3455d400f800a368c0018cd708aa003c6d5403b800a00040268b030076599c66b403b800a00ec6538003011600146d1800308aa25f2000c0070001013e1f280b70a961c4a003c00500060d941fc40018bf617cc003800501de0014000804d0cf217ec301804f2176470c9f394df2cc6071c64983eb0e2a2f6a000c0011549022e1f28d9c80030014001836501160fe42a4804d000a000c6d183ab0076329c6ce83e5016e10cc3e087bf0f3e47ac000871319ae01cca188d088077000c0028da3009a18143428afd2cc6335c8e18d0908aa00ec17f82fb134605044b4403b800a02fc65f803b1b46013457e8cd70242000c9c28209075600c46b68ce7045e351405481d71a550136002800306ca0fe40264069a5ea2c32026c06901b601342c085831c4a02cc27680c71355013606d804d00d24bd45868d1d1b42000c1f1855f1771036e002804d00060d9406d83f900d2160c2c0800525ea2c346d58e251b3a000c083812d06d610ac1f289970472329a083c0030b0203b64c4836b13ad036e02689ab00d2001497a8b0d1b56031e2c085831ab902ce0968988809b001403485830b0201342b28e24809b013400280691a3a156c264404d800a000c1b283f9000a01a42b2804d01665342026c069000a15945dc8cc10b0616042c28d1b1b4636741688125009a52e41dc91b308c62da4a4b8d3b19aa11a2026c005000601a44e789cd1a36368c0928d9707ca329c33c8683018e309425284930fba01343d38d09295a054c202939f197d031e03489cf139a001468d8da3024a365c168858318760e14218879d179102ce00280ee80d32a94034808b8bf617cc5b8865080eb0f8c2194069800a15ea027ca4913c50106447871b1101001600280570aad00fe38d8946801f1b2c4d54005954a2aec0028b6923422aec5b8800510ca1322002c0050be617ec003cabb16e2192a002c5f30ce2001400380b30df5001e0028007157617cc33886fb06320404034836c800f001427a84f9000e17cc33886fb061e052a003c5f30ce21bec55d822506320d1c19e8cf9158a2cc2002c007199a0012003c00f000a50c4007856d01661a0c33c84910bf61c2c0e386050d0a160c2c282fb01162aec5ab8345069a0a940038cdb059e3564a5c8074800f17ec33c870b000e071a002c0050bf6003c33c856d0e16071c05980db1576053c5ab8345069a1ca4663873a800b0014341800f025619e42b6808b2962524400e8c15021a12341f68aa4800f35bc3818d5e800b001c00786050d0a0014b3184f30b8e0d1455d4005801e15b4002808b020d001e059800e800b1a0c33c84910bf61c2c0e386850b0616140768007182a0e7c03a80051bc6300a007c03f018e003c666857919322aec27f852b00822d5c0a78cf92802331a020c68519965004153403f818e32642bc85a7074e012c063800f1982152400183650b02161c0c38abb00822be401f8aa501161724027872b19fa07645a7408b8bf654da020c6050d0a0bec66e8abb0bf617cc14d822d0c9619e42fd83410e1a071c025854900060d942c0808b07722864020804f1a621cac5a781a31699061e34280c70af2326433c86830cfe19c44d28abb09fe14b48b440c78456003c2fd86850b0217cc2c38abb271a031c152864b011601a408040c784562aec06381330bf654dc08e404f809e073c0c387550f5210cc694422b801e08ac2c0858715764e34a788685055616d2115c00f0c0a1a1417d85fb0d0a16042f9858715764e3415587530c96022c034822a8ea71a141558cc7126a24ec49981b1128d08ae0f882d8801f15e41158c99001e169e26584fe801f08ac2d38abb193215e4007855700ca01a427f80fb0a5a00740518762801f180c302800f010e030c96c80a48b4f32642bc84ff09962aec2fd95370ea508ae66f8abb0456031c2d3811c99bf17ec2f98cdf239e) (ReplayFast.packedGroup 6 0x7f64b4895304fa26aa055cc0f093a02ac3f440938872024c40a41e5800a13d438581fd12da07944d1431d8362255a0fec70b000a13e437a800503fa1c2c87384df0e261ca4af087ef23aa59a418e4729934259a421e893b12a626ac34986b118b11c4e4b4896b0a3625344ba880b24ea4a1237ac96512fa285c4c4431d863a06c4499826926821bd218ec14112be204437a41fd800a13d4385831d12da272438984f509f259a40fe893f138a242418086ab06be1bd218ec0050e1613e426f81fd2cd20c740a087290a420cb4395843926721fbc8ea923f165e0bfc3558691226255545e98269013a24da395c521028225f449d8905078a4bb4b2c4729931a26bc4a5891504d20c048b5431d92f225944b489750d56595437a41fd863a186c9ad825d06361a841ab8afb03fa096446a801f15b237c2385c00509f213d426f831503921c4c3858981134624244e286ab269224fc92a89c1083a1fd4877937b0de91c4e28185788e170c543858713120226243559349126e148492a89850c221bd49bd825b10a225ec8fe92a1233d1c4e290831510161fac39191fd10a64d2492a86f526f61aac4a3870d922210744eb470b92fa24141e285210c2e26ac35586d724aa269c2be86f50c6e1b2e9bd81f721ed0abe2e182ae8d3b15fc3198772862b0c54a8d862903fe4e1ca3e88d500c607a485e468992be25d4496832313c6257c4ba912d135516a64a885a912cd1a16490891b03622462233c9b912aa26840d8896a88cb2d1460c81bf15350fce233846507e51a0e954864a8cff55e42af403583ae239401a422b8a4e08aa33cc29b0d9e3ee2338c341068e0bd2325cd3306ad19062bf81fb228900060008b388c630004410441980021062304c0012bb10e46000839088f3000423c460580022c62111c0010445180e0008d7c8453000411445fb80024ee22f4c00111dd16e60008c3c87e300041f845978002238225bc001096d152e00088d088bf00042dc444b800255d2219c0011be910be0009522885b0004963440b8002229a1c0c001292503ae00080ea81bf000406f425580024f02117c0012785083e000913c81f3000407c419180021822013c0010d11001611784f3004e271c4d18191000a25b40f2c95703622712002c5790a6626c429a8993066e47644ab89c3125600148b98872832313cc05dc9c900b31c544e2402780b2009c4d684df0af214d4299899d1376568c3f491d713c631e44b0402780b215e429985350a0608bc27984df01760e0434b8191241e1fac3b583810d2e079431c840b013e0dfc10786bf0c824764a8185c10642009c011819d037a112c1258255227d083e107854b12d606c44aa4381934226ac4b4843d0d5e1a3462c895284ab07ec058420f870a25cc4f9895c83cb246c49189f3123106464b3899113e6254205dc0010af214cc29a85030dbe1b6427984df066e476449580bb087218f4216932b15ca170c4738e1b0c2a07dc2cb891f241e22e43f5830719f6251205dc98f135218c44c789a1085e027c3e6405983ca01644bb857913ce278c35584df0a0624bc59b884d231a440487d405983ca08bc2198579087213cc26f850300b21c544ba88e5125a07ec05d853113360f1c907866b10de1fac32e86eb147102ee472845e80b3140c21c869709e6137c44c889d12f20644298899f029656f41e3920f0fd61c8c3b587b9108a070448a953704ba24c4316863b046a07ec15c89cb013e0ca4ab5805913c24e7c05d8381041e092c70e81d104a906464bc89e509e626f424e81410296341c0c841e58dc608bc2bc81e513ce278c355892b135a10e44f384f309be0cd40c8866b2075178648a930d129516262f0896283cb08bc21985790dc613cc26f892b032214c42f995a70816027c3f5872306fe201442981e488c34c3448841e5925615e428181e50b064dea0f2cd8d0af214c449584390d2e1b644f2896303ca178c4a595370596099c31d955713c107964b1892b04e60c2ca97951b03ca11842c489e08323000430e85470bd20f34963863f24763584a8381912592004a2f9c99b0e2a267a2f1c9150c2a178a2f4c0010c3a151c410863f032248ea2f1c99f101a0a822f0c9bd1296203435e8d4a886710cc4d7410b99e6042c65745c7813e07ec3c845bd800a45cc87c45b594f62a6c53381b11529165e18592b5117e2a9c2f44589837e48643658e3e8b0f1a3434b8c48806b2f9c36b898912ea26e44cd892d0c260f0c41481fb006a027c428894710962c1caca8009037a275c2de89dc8b0b253c13e89888b071aac4184423800218fc2fc8607084516062fc86010c9515969f186528abf008401383db11d9108e5a184228ab754dc12e8a251149155e18588aa8a9726e45e889dc845f08bc2bc852f09fd012e334804a87570eac63944c782be3cca252ce4f1c7a0adc70243eba1f22ad2117c4ff045e13fc1f5857888671c544d543eb894a137c26584c70a5a0fac4dd899d0c6a26b421b89e3093a0a3c4b043eb8e2a2f9c4c489ab13361a5c1f5897501b22134390931f03820bfc485891087d7257c4dc9321109e21348eb8721000a4c7c4ee863b2a6e0fac219451792a6263c49d890526421db498644a5937a15e44c684df0a0614b44f289af1946267c4b18437250a1f5c3e991fd100a1f2465e89db2a0e2784439892a8927))) (q (q (ReplayFast.packedGroup 6 0x1ffc3f487f524921fecb3f817c84fb2e6444540ab893a10dc0e4828f08f5024e049800d052e328c23380b112ea25344b4926112ca02ac4b8960f12da07f627a961a815702c4930896512ea44c4b2f929505fe24d427a8267059602ac4b64093801a0a5c16d8ca308ce07f4b34827d12be23944a3826b0d3e0ccc4eb86a1252a498426f84f50b0a27141f28092866710dc36d82db001a2314282884f1a6220a412e859d12dd09f600682db2cd2119c65181fd086e1b6c14b827d093a24cc134833312b61414698831b04da443426f88930b090cce00682db2cd2328c13e893304d207f434882970d424a5493084df09ea16144ab836d0666024a282c2690db60b6c3c2879306664f62171c5a913350abe40493730e4a0594125420b837e082a006c2e32cd218f496b82af097e4764190847b03f6003435095370a0a13ec2e18aa08a0b275c4a38911165e0c045c18611034a1e542e18765222619ba006c2e3055e12fc8ec83210d7e59a430d863d26b646ec006833d0c9a170c27d894712222e0c4eb44fb89f6256c0d889a689f713840d88933170623f2270c93b17062412157c2e32cd2186c31e92d7016225d44a6893512e64d6c8dd826705961afc8ec88ff05fe003419e8971055e1932171d2d705c613246b393d321ce13844b6871312c9138696b863d05c61324873846727a6359c30d847b18e2138417f86ff0df619b48d6875f0ada0792270c1fb0852254c4ab94ff129d10a60fd86b9037e1eb2171c5490afe59a496b8429016225d44a6893512d2586c35682670d260b2c13784e112da13ecac48747105a1fa436995d70b860b8c4b344e1acd24b5c2148935129a099c4b489750c7a463c233886308f62b9c3ed44298afe59a431e92d70852257c4a389ab0d761a7c27089c5231e233423344e18d3e504a214c6db0a9215fcb3492d70d5a14144a989330d2209bc134842912ae1384283874712a21fa492784670282513a214c9530afe186c31e92d70dba463c23384370a1e207c3e991210e7a0dfc4a884290bb310cc90545058d5a59a431e92d704d606c449d8693059614144d1918f17ea119c082832505861df43c19101106a4f6436989050b863532282d669036224ec349857f25ae17644c7924f17ea119c21e85051861176641b847a8a0f141c27081b1126609a458b44bf93ba25740d889a888f71a14496444397861c645e342a1832a2d8214bcbe7137a1abc4f242018402362a148c4311b1d093e0b0824e844312ac256890e820f018c94140cb83ca00d425684ab121e354c32a856b020e13cc22084dd29060884325950903e60024185827300da1304412952f123a4e640659497254654e2110c3390cfe0d541a995012a120a5c1488009123a4eca083c1e5006a12b425586550b86243c2b586e509be13fc91d8ae50c76041c4e289ab087208845648b7f1842321c90c91f52b45088658488cb0cd617ca083c4ad0956243c91d822115ca18ec32a85c309321b543468715020e272437889af08720a8433e84870bc61d843b7864b097e0b2493d42a1895a12ac487923b04422b9431d82a105fe546c1ab950903e6525c139891700da29442f1844300ee032a150c4ad0956243c57285fd0c7618b491d85c30dca176413285e308f6032c048899f0542568c30a87eb13f253d452b447b921e01b46e981f30d4e192c013847b0ec1178e91d86e5277e54bc11a830b0bc51bc6083851f0dea2d245fc8c1d243210e44028beb10662bcc369830b1aed08860a5833906aa053c110929b24fd161eade89788a2f04bca1a84b506ce0efc6cf44718ad6079220fc63f084908e611c8f911e8605447e043fba9de0d5a01ac1e5006a11c41fd856b19d61b8c37284ff083e029424a817d09324b8c26f87610e2a520c2c388cb04ba29141a087530aae145a2c4c653296a0d5a1fdcceb0ad6125437192e30dca13fc20f817d014a1d84a41858704ba53c41fd813b0aae1b944d7858913910feea8584b507f60efc8d845878ca652d4325447183ca00d42b58ceb25c61b942384081814a0284010808119d111c627f814b0c3a053c3b08339277e029436f92b30c6100d60f2856b09e600d424a8711131a07942b58035092a1c444d781e50ad600d424a8711137a1c440f280350ad61254675849925c6137c23882ff149e4a0c5d289e50d0a258c4cf81050a4a4ab2238c4370c2612542c386f11082475c4f286af12c6041494284710a4a0dfc1bb899e8e231c540f284f3093226ac3888b35151e2f7c31b8c908e23079401a8ceb0ad6126438882ff149e4a0c5d287539336257c4dc863519211c4634b861309be1bc45f38499137220ec877884123ae149c21b846f26f61ef201ac4f303ca15ac26f867f006a15ac388806b19d64b8c3a98ca28e23328c17f8ceb0ad64b8c31e91ad25661c44995867d264e10c41bb80a50ec201a6a418d3d05560a9c034834115991d4e31e92b30e224c9c1bb80a51a720cf4344cd631a9100d638a80350d1226e201ac70106720bfc1a8813b296a28b401a46898dca1a22147c637051d089619981ce829f209c112814e8e770c145514735860e4a4a395c619291a482c2e9890e88ab42fc85784551db51ca6355955485c30c04170470b8d62260a02dc1410d2e09a418186f100b620ec2f696288deb147c54f4191810206422c2c58512c9) (ReplayFast.packedGroup 6 0x1874225800915e90d8631e8341067a0d1436f89cf06c21c7c127cf651efe385412786cf02b23e447c784811de90d86a7784331efe192470342f1828227b464d89ef13ea0f1c35e843d0d1a4f1214dc303060a27a210ec0830642142c272915d04ba071638d89108113020c19081c505e2022412e821d09ca142c8ae871b1429087638d8b6481130bc40e28083058e0d0419e8345049a0c8412e808921ce00d40c891690536140c212821d14da29ac53389eb028210f41e381f9060a457a10ec1fb043a284459f830525fa027c1b0421d83f6050410e8305141a0e74507421d83f61ce44378b3a81132d7c4e78a6f1426050434681fb060a185440e87390f2a47545a08765108e08740e0808909be13acabb8b3284ab09548b3442594e62d945ac8b45083707ec20bc141073b10f414542f185e207141638341067a0d141ce83b32c420a6a1fdc441068a10fc25594850cfe171214dd2b309ce45a45b58a6f139e2d545a08d050a4a395c367829a873b0bc41a0833d068a0e741d9c64507470fd41eb83fb08490e7617881c5010645a41ce83a32c420d141a0833d025219e412e8a15060a34e21cec2f1038a020c1a28321073a0e8eb108549095d0e762a684df04ba1c6c50a90e515a218543d742f184ba14ec8b485390a5e07140418341067a0d14126832105e229bc4e78a131682341431c830527220d867148e4d0ece1b3c8808e5b103a4b8c6c842f1838a14ec178871b16890bc60e282f10e3629ca178c33d0106071429d916904ba0d1429c824d064207ec04f92fd0ece44049a6871b142a2b44182881d0252364471442c58d9a394214dc405013e0e148b48e7f073a39e2040c08122950a2e97e83c70fce1d9a0e2c00d12c106760a0851f078e0bc2041c337010625320c8c5350aed020e1638341067a0cdc1a286df0642138431e825d04c609840e2897325661afc20d819d2b0e17042e685cf11d606441248417248a14ec00080db01060a2c14d82c518720442162cc050746273c56e85690eb10a6e66681351ad230141d1818f14422b741838d868517094c15241918d7e18f42e092b308361b94873924f2c42122c23e814b1ad20a2c0c78d870dda06420cec6bf0c7a4acc20d825d0dbe09340de91bd24ca067415082c506c2493cb10829b07461224058802685372a1c5108b9b05362b7404f830719690d8601192b30a061afc31e841b04ba1b7c08883610a7610b41d18a2117562b745da8b8d0d321cd21d1c6e507450d86372836107471c6c56d8a070596128a1b0ca8714422eac5cd8add03ee18e404f826711750b1635f863d2566106c12e824d21ce00d49f7852f0746052c6b487f30dda0b141658bab0536041467042c594be2b5c3fc8ad484931afc31e86df2b0e17041b085cf072e2f0400041c58afe09742708341067a0cdc1a2824d06420714124924f2c420b1438d829b950e28845cd829b17690b165418a1f172e2ec414dc1f70c2a17ba124c6bb12ea1c6c5418a1f058a2e9a0e2c33709c20a6c38485a5226e1aec92290e726360e8c1248a87175607145cd8bb5020a027c026424986820cf41248a7f14f62a0408288b118ca1b343768f308493093419081bf09261b3436782492432027c4038b93172a1f64457429ba7f613841638337068a139c257829b150e1c6c541429b8b4a44dc12e86e506820cf40df829b02520ecc38d8a0715b60b2c80543b3939e28845d58add0a1e0c1c80f429b837e0d041a28321092614143b086790536273c5d585670aa20eca282c24d0136092452d86cd139d139e01a857687471b7c299811101620952150c1e305410b160fb81bf0c6604141d187690efe200c16286cd0b551386006833712ed106e8b480c30142106c00f942289270d041a28fad092653bc78f81511ee9124e7d68e3b02b23c7a163c33710da0d0419e8345064221a451a8493058e22b40d888a8892723c40d888d8858f07ec13586bb037e18cc1d187690ece1dfc88082c72396011c021928b02ca388a21fc1e50ae9104636a866287a70c34a8e43a386a20d5c190920c8497011491141d1865e320a0c8c4fd0fe5060627283d2822f4b040c880a68173147c1e38639013e4d740fd832902821ce415c87950f2e457c05c876b0f721d3421f824b139610440c081d10746045c3d8445fa4c213e457286a11106553c329863b29760ef401085d700c644ea1f2c329066a25e21e5c96909c2269a147c61b0dba498488684f915ca1a8422f8882806f59a4006828f0796002c30d80368797261c4d489e112e625144ee95e108720cb40a0869304d21ca2147c28f001a25d44bc896912ca1ab41b6d65508f50a3eb34800d02820a3c4d7893b0a421acc1348333924e11ea147c57f097210e4147898d131224dc249862f0d661a44946428f88721b64af087e9015627944a58b012c9102ae19685211a9d00de0c581890c7600dc3794093801a0a5c049830f03922c8c92a86d704fa02ac4a989a1127625f44d3828f134610f428c88c50fd236b426f9248851f0c3c2ed40aba4aa2c8c0e4830f0156257c4aa894f12b6583c2ed89568157495461381c90dae2c8c0068297015626e44a3898913ae10dc133857d07961ffc3f487f5181e1c344e284f504d902ae92a8c2703921b5c591830f015624f44bf89b504ce176c2be800d052e26c427384390e8e)) (q (ReplayFast.packedGroup 6 0x1eda108c00b101d01c6005890e80db002c47a405f80160f6202bc00b11e5015600588ec8053002c0144053801601b2028cc67276901160928630808705c4780404182ba38aa00dc1f71bdd006604f832f0949005e31195d0802b1024827400b80160c84020889700a6014400b80150086011402a8057001a227c44786ab0032006c18c831b061e217c42d886d028e4f643b091d508f6140c023c85526f5006e00c8041112e092c00d8043008a015c898910d10f222141bc887106d633142ed921c8033010444b824b0016014c0288047002a006c021805500ae0cfc1a283432262443443c8e19110a0de404a887106d60a5402f885f0032216c5928211034a37347f980711fbd092e0208897001a227c4408719111d002e1258041112e0034005424b808601141258207243a010444b81c9040a223c27a87b28497010444b805300a2063462a80930ada15c412540418082227c38a888e80831b9400b801510d211ec2378321001e0cdc0a3804110da28d444381bf0c7a1b7c0288047008a439c572887b0a9610a40828c691b7e3c747778ddb066111be51a888710d211ec0df919b1ea621ec0208c610a5e21d42d6887e81d303a468a81468897280451b443b8a52147c63b4431aac632dc0ae8bba81871b0c321919126aa56a40f383bf086212b403684270842030c6a9443188622a6409794bf26a910c69aa94bf0d02190c0308421084e17dc10744099c961024829433184d62e841989310884b1734ac3442389ca21f220dc26f09350fee31b85ea87df1014053886087d74b2421143d5828210f4135832502461ba43a543cda29618fc2ec43b38ada11c21d5c16f02d23cea1d1ccab19921f821cec4ad095619521c0c0c12ccd0d867c08f3302ca393a12ac255090e4b8a198c5c31b110bc607192ca858f04ac666810904ee0a9a0d3c217034d0b0e5f289c90a3e267a14dc28529861792127c18d09e605240a580e9258909261d48c40844741e41428ee8843b062c0c4806c832313c498f41298fe60bac7a041258c3a0f3431f923b0702088ca13408992c2279c4dd899d0662277a040c56b0ec101a6002857a801f00340078321066e020c0448069010204943978ac6824b0934927812504d607ec9a087950ed64bf460f81b117ed04961358ab9181a07ec97e8767220255f48e54081801a0204034800f0112020c19b834508761af40829397024a137c09484c90942143c23783ab0fa606c4397918d220243ec61a41298a6a4fbc1ea81e4824b02041a28191068a1324257855481030204971916900d2003c0448083066e0d14126832102961d84281800d02490206006833700d20204281800f0112020c1268321024b278c0d88c3508761cbc20d8bf681030d1419b8069010210fc2644081a2d2152429f814b0ec24b8c52d4069801a020c044800f00d2020429c853b09920cdc1268321087604a460f8ac7188e027c31c8125124a4e42081c1050e1502060818080825306c44d64103a9de0fd48b44081867a46b433691bb2c424acc034800f010602241358341068a020410e8103095e19e2081cac7183e32143c08c6281030cf48d6866d23765884034800f25c646641fa89bb08f6278c4e883ef133901a619e83450a5e4acc21f810325c60974131808122d21d8469c931b0cfa14bc21f8d67066e01a414841038a5e4acc16383370d82493c1fd8940819b19141fa874f261d003e007833d066e0d1409480cd0492040cb0988dd25c6466426b852f1f7a1322081c083011204a406684df0206150455f4103866e092412784df0206020c044826b06421a64364933f0efa1c2c12e8910849f09744fd424984ba10c2066c00f0112020c1a0833d066e0d1419080cd256644dc1d991692c420922066c129001e02240418341067a0cdc1a283210a5e14e429d91690a06093412e824f027a132c06684a31e820a6c16589cf0ac215747dd429b85364f2c532871b14c50a6e5778aec819b1b941818305053603342e38a02849f1b946b4824f06060c14503871b1411093e1618105049e4f2c556871b15550b0ea0c8ef4849f2ba41658c00825318f41a2833d0682003c10e91690542022404183370642463c094824984d611ec0fd824925fe4414408876f0a5e097437281c50965092612687950f261dac3bf92fd1322232412e824913310876322853b0745003e041800f043a0c1412e8908843b003c0448083049a0c8410e924f049e1c6c16193cb21ce2aca161d0e7180d093e55b93cb18150876007808901060b1c19e8337068a0934190825d043a1e543c9876b100a1dfc8eb824f03f6091497e82c305e21c6c1b0803503210d8619b8bf306c10bc631e8c4d18da1af408287e525661afc9f781bd0a06273c2e0837f239a3ef2161cc0917f6360c124424f84d62adc4f88aa90d621c6c3468abf020a1f9455984df058606f40c886cd04920fac54b421da5fe2fa2091c6bd1959003e10e86e50112020c1638337068a0934190825d001e0c143768d9321ce00d40c8814104d60bc40fd91cb0f2a1e5c3b5872325fa3144518400f8c7a0874041814101120b1c1a0833d066e0d1436f870106424b9c3c9879723aa475c3918847001e0d84873803509ce0644281870922d21964275824f0e3a1fc43ab814b1eca3dfc70a812317b1093e127919909461b3c16588af12fe) (q (ReplayFast.packedGroup 6 0x26d47df92950b9a1e5427a89b71bde26c21c1c991070611ea170c32d05c10e0e202800d2cd226f44dc8297127a075c06c83eb06be09a4428890705fe249c8fe8aeb226205044db89a1136a26c4935924d12fd0dee19483c70a3e05041bd86650cae19743338382812f10bc04b4069a712516c034440183ee11ea02dc4e900b50df628d837c873b1a949864315887207e4134877505ce1e543cb91fd0e4643f422b84c284fb0f140fb8617161d06e60dc8b23061e4b5c898827d0a061984284427d839206e459184c9102e07240dc8b23099209f438c89c484fb072426487190b0659a44a3830f2262275c0e4847b26f610e40e486d7109e23144af41b988020c543bd827d040a0e741d9808503ca4e140c49255061e546c13e81b903924b5c8dd8c8f0ce619d423d8415066a0b0c59683452426382220ac61b0dba167431f919d10ce098421992790bad1006049877a873b4e24a2d81e4863b04144a6428da74e0a9a041c5352942020c90542818c3616748ce81f1252a10d4055944484470514237420b8992106c24f40cb8d36496422c40c38446428a045c09f0c66149c1c290f9082a170c2f693030ca5021618e80c3010a1b8c25684ab21ce01c4045899f0a62135c31f923b1aa654d421086a716e609cc23c408b81860c7487389e70daa0a344f28691095a12ac038808501161de457289c908f6122c316863b08720f1c2e189e10196276c2eb860d03da229448a820b12c5032e87389e10afe170c23d86d512c62fac90c894b1002489c4638914811712b4255848b051a0c7487380cb139210e406184ff131a0f0c4f395cd13ca1a4425684ab00e2021424c85c30802193c4ed8a470baa278410e857f0aee140c23f84771166355c045840b0502252a065c31d21ce263406189e7095a12ac0388085051a0e742958497290613042b385d5043a032c2bb45678b86279c4ed85d7292e2a8c0f68557114a2032260c441073a12b4255807121ce0c7406180850d8618ec52385d10816014c12f8b728803197c356864f06db278452389da863b0c7438a84ad095601c418e86ab051a1a44042849908020db41ce852b0882170c36982c9092e192ca6081e6892f11042958d5309b90db625684ab00e20c74355828d0186271c290836d13162b9423d848b0c764dec2e189df10a2201490c896088030c7435580c3105643bc20089c70a424dec23d4401905643bc41991fd095a12ac038831d0d56030c146839d0ef2170c4c587fb13b2135c523899d158611ec29483350e0d0c7606189e3051a12b4255831d0ef2271421c84e900e22b9491d847b0c76266c19a8a5513b90c764c4831d0186278c380828d095a12ac0388a4713ba11ec3599655138a122c6a985d523e20874065431d93120a3406189e30d2e12644eb836b063a27142909220863b12b425580710186278c146839d0b86257c55187fb05fe1fd4877932113361304a60910881870214102808524aa0c3c25684ab0ae201c430d848b29463502055c5310185021604284ad095602ac2e8848a815712b42558071010a18ec5728a4721ce0a34029825f0ca610042e180ab092e0c7422d4497931a1c544c5431d892e0c7438a8978892f1c5448a431d860a2a8c56040ab92ea275c4c489110e76278a042c4ad0956122c23d80ab095a12ac03890e7051a125c17f80850ace328a042c08501560c7414645678d5618dc290965524e64dec0588965109a48ec930918d12ce569c4bb431d863a25b224bc4ad095601c424b834f06a607cc10e4497a1ce0ce2042c0ab21ce021422d87151945079e6a984d4810b1104295839d095a12ac038859d2cd213d440d961b252a09b4a9284d50cda19d4a2293e50732181c04281e7092e067c0718028815712b4255807121ce27744ba89e50afe18bc3598567131202ac29585690b3a59a427a8a2f1036266c4a3929504da0bfc09e83c304d2275c488860f19a115a6055839d0b86439c4f286b30ace262425684ab00e20a344f1856907820f0c8f8899b0ae2130426b82ff1546275a2b4d0e713ca1acc2b3898913c6184c2b489748ad728e423d4569873a170c87389e50c5e1b6c4af864108f502ae87389e50d66159c4c48975051a02ac4e24567a1ce279425684ab00e20a343bc923b11ca27144cd84390cd6137c27489e304da117a146c28d21ce26ba146c9ab051a12b42558567120a4d6c18d825704da1a842b88df106ad159eb34847b188a26ac25684ab12761aac24c856712d22c8c92a895312fa269c16582670c2e0694435868f135201c430d85c32411159e35583eb0a52263c038859c81870e54061456185fa0bdc1a58b8a8abf2f8c5e543eb86020d7a074caff0cc2032c0c4854a802710b409283eb0025002e00580e8873b002c1ce421d80160872065c00b0195080600582008a97002c3954221801608822a0c00b0cfd00d600580348a7f002c2af4533801622da283c00b109114160058a2689cf002c6e941a38016068a270c00b0bd1135e005859e8977002c25d44a180161b1a24dc00b107902ce00580b28927002c54540978016025a14ec00b0539122e00586548913002c5424487801629a223ec00b27c111c60058a4e88df002c51e44098016523a11dc00b04750f660058a2a86f3002c8dc43318016286a18cc00b13fd095e0058256852b002c494424b8016) (ReplayFast.packedGroup 6 0x3241a58189008e00042b780870f8e0ecc62a942522ae0144178809912c2254c499830709e213a447e894f12ae095c02f862b07a20dba04cc3b302022dec4a9829f06f20e1a028cc5505ee0be4244827b00a24b2c0bf408780020ecc1a58dad088a00042b783b30312011c080854906960d341a284152106421c82c8ec9210a0ebc46b84530d9e12a43f187df0f161cfc64a80f51fe23e2c0ca82f116f652ac80b405fa58a446ca0f800a80030004023818906960d1412e80711b5a466c2b984ab09360eec1db8a05145a4e0c6cf8581013245a402f942505f20bd43d28cef044619d42d090bb02fa112c803855e80bf0a44112843480030624023810106960d341a2800100be021c8cd8225024203ec8868a2f006e2a22090c189008e04041a5834d068a0c740d640878312011c080834b069a021c2f885f50bee1864114408783d2087402f80c9068a021c3fb812125960074050927908f6328c1f7896e82430d143fb81e9043a017c0008571008e0624064848f09060ed41c594b722d234f409040878002021c8ce9380810f017c0438d3d27060d148cd812180be0d141128424810f011c043405f82420d141a580c90f8e509400081f104f6017c20f412184960cc41a2834b024215c400081f104f64b2c248942522ae4b4c0648189008e04041a68243283e13cc04a825d07560e1a121c24b07b20cc4000834b068a50948ab81210ae207c413d92cb0922525433a92d3008e062406484ff02fa567c121911b03fe4e7403b824e8487011c2b8834d000243844a3824b06620d141a5812103e209ec965849125a60324a12818902021e9414183ab048507c61a5834503e10f661ec83318cfa0cc21ecc345069603243e38427024250948ab92d3000215c40c4804702020d34246938306620fb41f9911b07b2348c0dc83aa87e70d141a6834b0ae20004a129157024212349c183ed066209ec33a80c90f8e109c9698189008e040417983f3037213fc0a480770756095c947939c87e70d141a6834b0ae20004a129157024212349c183fd07db0fb45bd83f316b10ff627980c9068a0d2ca0f8095143a15c4090848d284a1f1c21392d30312011c080825d07571e946c6880d03ae2cb2198c345069600040f8c58105e9048633986870cf60cc41d540018ae206241a580c9068a07c447580010d0e19ec903812107570bdc2669368824307c4000867306b20d1433d870f0192062447583790ae2011c080834b044a0c740904359869646ea000c1f1043a173c06481f1031223ac1bc8571008e04041a58345075600049c182f1240e454433682f7044a04848dd831c824304848444001875644dc06481f1031223ac1bc8571008e04041a5834d068a123c0008b7b07e62d745a58a6b066a0d6422a4001875615c406481f1031223ac24786c5008e0d2c1a2825d0c92191c000822505221b74517860902961092000c1f1043a174c12e80c903120de41a58345284a0a0c000824b943a06e2000c6e30c921a9c013800109fe092c1fe40018dc611c402b82f300011116023831c87570d148cd431d84ba0a42141d4dd1a4509de07d894684cb0bdc13d92ca835b089407d905919ea422a07dc2831721021e12e87a4808f06241a580c9069a0d140c182c7008e021c09e93a7054e22ac0f7867d04ee09940a5870f177a11ec14b8ca311be25ba043d669008e00240c4834b01920d3412e807104c203ec27394fd0a96141c9d58d9f0b364e148b48087035a01541dd8bce84cb1a1c33e8c7d1181094e00486e1045e14ca0bfd0bb1ad5011e1a6834b058e062423d817f0a0604f49d382a7115609941298c6b0296472c297852b23aa328c14b804682ff0d2c00483b30dfa0d1412688bf082a111420a847b0766140c0c18ca308b6160c9bd863707562144429809b27021dac3a68531272205fc18e8466888b0d2c1d986fd0ade0d341a28c6122d235ac667836114ba1bb436789e287570eac3768d6a882b11ec638832f12990eae1128cce870f2dec1f6895e86b31c0c090d08521063b24840907f024210541ac83868427084c7a18f9102ce4222109c3ab04263e2a07dc1b501f6008c54e847882130424087844501ca165a24fc0c1298a4eda24bc6770d02124223fd0250ea23d2415b906881fb030409888bf298a03f223cc277054911de2ca85c888e731ec4e7446f83d20a5222cc1e509910de60f8837884ab002412a44579db63a6c0b38e90886b422479d81731cb110ce3688ea2885f41ac0b98e4e874b0454016803d074a2d42212cdb302bf057c0b681691c09057e70b81731ded05566ca815502be384a20acc1320fd033629485251379012e3c081050a4a0e14025406d88e20ecc0364031884218f423384151a9a257c35e842f084a10cc35f91d90b9a0c844eb847b0afa238c0fd81050062137c8a489c5282e06f42e080cd29c510ce4af89dd08f610a66388428885f1a6434a8947244e275a212c95f1076447c882847a882b1054210c71b0991105631e8911139e257c0fc86bd082a143c19291d1020a1e4c8a491d7037a10844ee86bf0b8210941bf89d708e61564471442192be106e0df847a882b20ec88f92fe870725ac1c189bb0e2a26e2202c1fb08f50e0e1c1863f0c3659a44dc893d0e3209a44d9828f241646744bf824d04ba170c483920508f616dc18086170656))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc49d960f128503ce01f894b128e1c5401cc0391292035c92984f50ce6586a06bc03f129606a44a34039928e00fc4a581a9034e25240da89370c3624e401f894b09ea586c336868b0d4224ec4a1836b037a0f6c1ae8039278e14ac07f85291dc2433c2298085219900e61b5860f0afa00fc4a586ab12720f0c31a86d7127a148c21b849d057a251401c8397299a170c3fd87f50ffa43bc3e887270ffe1f3c41495d505be0aec06b819304e211743a180f2837b06d449b81a7129213d4b0d86a11286183c2be893b1b5a0bfc30d8939007e252c8f88de50b6624f42818437093a0af44a2863b0c420e440fa88bd126906d60d38949128e13dc1e886272c364e540da8de48377251c01f87191295069e01f894b02471c544a3403f801a25244a38421128e24cc01f893f0a5e125449a81b1127500fe01f893d0dbe069c49c81231266011449b800d1292251c3468c530e3624d426485350929011630e8044824724cc0d3893927de132435f803f127a0034a038949128e24d4272868d0245069e01f893d0a3618f449981bb128a1afc8ec9407064211ec0d389348377106c2d6403fa1ce1324006803f129106d60dd81b5129106ee26583d1001a252c38c84c904da0ffca78845e836b19cc38a894b274610820d6c7170991069e1bd860b03f6050421e96470515063e0c4818b0002139c329417f8b82538c2dd417b8f8a1ddc18986cd114105363f9855d18090296052863f041d04c68139041047e39aa090c26b03f618cc0df9219055e47ba08fc44706c5045630983c50f1d03ee37083cc80eb0ea403a40f7829a17ea059c3110165015e02b822281eb18f46a640c9971e06e205bc34f00020d42028c6d9016d00ae0f2857a800300ac000805112b2258404cc71b12bd014604c826104ba0324000834b069a0d1489881c90992516c38c88cb00a1026600084c901920d2c04c945b04ba44c491b83452a3200ac1a680f50e3203dc07d8ad281ef54640e740f581920d2c04c945b04ba44c41a2951904c20d345e28050813309740158001068a03d47a9809881eb0004015808681a3145428588c30e3631da067c3b1088503260158001069603241a683452cd2021c807867d2cce0a9a04cc94d00be00c44b040878f962db4a698b6e80bf25344b0830511f900ae015813100bd011e38b8c7480570d2c1a2802b284a455c015834b068a0d3402380870aae047c06882f9013203ec0f4825d254d02661a2834b01ea0d345bd80991e66403400080c9128e033ca7683f8819f251c067811506960d14a1282db00020d3424d906704de03dc3a087430eba1e6c0908209061104863d294dd1fd629dc6e84099850a251c36686cf01320adc7a3849b1e99034607a94250dc617e430081ff05e6499430487a501f60d840688946823f0d141a5802b01ea50941a68557010e011c17b82f52696537493287a516f603ec4a380d11ba23ccc7f581a7201903465bd86cd01320adc0688f4c81eb0bc413240519a4e06d413b402b810e0004064802b29da0d64004834b22620d341a2825d1a4e03ec4a383f92262170c4a384fb126900ae23d808700020d2c1a683450056416402891d9226e40340df825d1ea6403c9c1867d1e660a9c0828a0718ba1c6c62f4051810e0d341a2802b0696416423d8051226e40340df825d000225cc2398a59060a0b946424051810e0d341a2802b0696416400080f52706014479989cf020a2efc62d40f584c209741a5834d0d860a4400482a1054606d48ff859916e901469c1916f046d00ae23d808700020d2c1a68345049a00ac02880f504d63efc3ca876b0242047c0de819522ee03ec31b846b1625047e064811e824303248ec9137023f0ab45bd40f581ea476489b92d112e503d6064811f01f607a40ca80f4823f2b6c56f871715c103d65bd901702564e0c0df8053202a25ca015c47b010e011c000834b069a0d14015811f05420b1c15382a303de19f407a8f23037e25cc12e91ff0b9a06ea08fc28515b62b7c38d8adc8057000406482ad08f600ac0fd808700020d14126811f037a44dc8ec825d140e282c35b851522b5047e23d802b008e0a140438345023e0adc04c8946823f0a140688cf51e990346142849b1e8e1b3c4a3402b84d6021c023800106960d341a282a1058e0a8c07a8f2303a600ac7a6849b1e8e063c7a2402b850a047c0c186cd05a61e1c3c4873f01a2472c77b8797282a1d3470281211e8e04e42378251074200ac6e04121939e15440bd40f5850a047c06782b7013203d481481df05a61e1c39f947681eb126c811818f1915026636686cf2052126c811405186960d341a282c700a22dea023c0470256017e00091da808f0d341a2804700be021e197847a80bf078c000834b069a0d147608e8f0232065407d8ea903b2017c16987890f86021c76b84c90ac63b52043c29509360eec1d08edd0b16172a02fc6cd0d9e3b7424d8ed680a30d2c1a682a0808f0afc0238eb3056e3a3a023c2b505663a22000c345069a03241a58189008e00042b780870f8e0ecc62a942522ae0144178809900be03d44b08933060e097447e40f58ea211fa02fc47b068a0d34064834b0312011c000856f010e1f1c1d98c55284a455c02882f10132040402f832f094a027c3768949133a03ec29681e9044e06dc85d821d06e60fda02fc345069a) (ReplayFast.packedGroup 6 0x273c89886dd00260232049c0a9007203249eb894705fe0c6c0068975138a27940a0891112ea07e413489c513560b9c3cb87230126273c6408a4c812725d448889ab0c4e498427c86a113ae024c1e08314815300e406493d7128e189c926925709ee0f4417f831b0ce61a84888813d012702c448889d703f209a4173879523fa1d9487e93d115ed00e6054803912ea092c049852b037100e60548039097206e44ba4039807209b405480ad12ea03442659386807302a405689cf0dca24444c489ab12ea023430b84ed061e44c44eb836b01a214dc4dc820b086e032c0d29669007103464c489ab015225d4187913113ae0dac4e7800d13ca023428a830f08e244c41eb861b0c7e11ec18c960b066a42ba056c1b9176902a605680a91222271413684f5139e065c04640adacd200344f289ab1312251c0568c3713ad02b64a38301001a279405489c51312185c0fc86a1252a13d44e7832d0a2a59643ca91d50eca21542c88bdd13b902a605480ad131207e4b2f894704d244c417f8bf1135502b6054913106362442054c9ab015a00344c489d71222279418d862901522b8c4cd40ad935600344c489d713ca02b42be836b078a183c0fc84390db610740d281870fea4d4c3828726815b59a44a3408d933626ac0468975019249544c489d708f615143d592f2811b02b44cd800d13ca18d44d5888d111259a44a3826901a22624926925709ee0bfc18d86730d42444448889d7027a07e42be81a50c220b9c3ba8cd10f2a03c41e491fd0eca02342c790fd244a086c39b83ad03ba1cb2068c99b001a279431a86d713560344488831b2262275c202813e81a3266c00689e50a2259a41708946815b06e44cd800d138a26ac4f295d70e4623943ad40ab8a620e540559583084e4ef421f4081810200ac0568555099102b60408075171609cc17d802b269213240688a5a810301d41398b8b05f6194ca4182a7027652d404294be80eb02049a480ad016e0cdc03a813501b501d605680b7066e020413982a504c64d2403a82fb250601c406dc02b034d02b6040813306824e9c984408184e60a9c155867105ae01d628380da80bb0904720823d1c95007e02e822508f6017400f83430316000409b80750ca6354c4758367270225bc785817d26cd01d6000933280bb0d0c1a48001026e2e2c8a99362803f007c02e85351b19017609b818b003e017403a81d51b1901d60008b8b0692151c1c6841480bb007c2978d8c803f0ecc04081370ade0d0c0c5800100ba007c03a8653216e12ec05690a881030d246d640758ca6354c0f984bb11d602044c583e707c637649df8e61170253a202ec075003f00041d98343207e04dc0c583491716194c6a9818f03e612ec10e80810b9e007c6d3805d260a240200fc0011aa640fc9df801f1cd209d4227847a80eb0d241a183b3026e088c2b7818b000215243769039210a02f432981f3097623ac83f908108a209243d080748447420c37690b884130ebc253852523c105f620684071cc5057e0af817502ee05bc6fd41499c3e05cc77f40c7875e031a068c5a70996150c572401f818a12c4040801f270a06dc57d408f94fa3fbc144905e810f3af475a823f1bed01ee2b184c8808b089c0fa80c503fe1b8c06882f92abe0bec2388337068619d433e827b037218149658505008a025403d80872a3e07b427f90bb0c0605f487090a70412251a043c045044e07fc06882fb04f64b2c23881b905f20d0c19b93bb038613fc85d8087179e1322022c22703fe034417d867d04f64b2c282955f0dc619d434393bb03ea18ac04784e107a600a40a481b706e20f3c31285af008a4ec2068c1f5018a07fca4f80d1029307b432940d183ea03140ff949f0452598c31580b7066e0654a1885570292008c0a188d5036e03440c784c881a30bc42a4817909fa021e2a4808701a2088a0a4c1f5018a07fca4f822900ee598c05b8337044e052492681a709e615ca114c137068607ac95f82d8844f547c0fa865303da08ea111cf5d205a0adc83d421f80c608c2104ceeb050a41ea0fac1ff2c610536941927100ca0e6a08ecea5193e37ac0ae83648103553c23e4071826a01c404084c900024e9c666814c80e301c4b34938880e307d4131825d026a047403883bf077618746aa41f58a0202060008221294e07d4a41808083eb520c09a8071000209842bb822104c6233c1df82ed1b3e33b40078547096e136a0f8c28501ad07be02982d50aad07a62178f3283c70d0c8a941df92c226742de89de83b357344f341cf9b6a37040ac8dc8837b00d42bb41bb8e2a24420dac1252aed069e6ba84c883031b14205408d8436023410f40ff8e362712074c1f9060a142c0a0865903020b9c391865b108a070206bc93b007e252c079893f01d224e428e8439078e035c25e872310a6064c49a89470d56036206bc0d7032624d401f894b01e624fc07489390a3a0f1c36b84df09d24eb44a49295128e250c355847b166e2064428838f11f503a606b80ff0326069c49e80e9036a03cc49f8085006e07920dac0e901fe03cc27f40e981fe0ecc01f84f901d225220d3c0ff032624d44a380f3127e00fc4a585190e2a252427c89371276303c94e87ef1286475489882ff247d064e07981a70372252207fc63f01e624fc01f894b037613240d3894905020a3c94a8947127a)) (q (ReplayFast.packedGroup 6 0x415400f9381206e392c3678025813e266a00ac0032476003427982c315ca11ec27c863b0ca600cc81b808902f615c40de40038ca6009400185cf0ba208740f2808519d612d40978c9d24be32ea001c015000613fa00ac00d004a01946a9806f002a015426e94eb03ca0214675925e80df00140c3406582a6266a02ac00d0ca6110401986e100aa18640c781e519d60292019c01f296a079200ac033002901560068025014e03b40a984410cf61a1c33984f50dc22e2c3298549017e01542eb8065014603340379053009e373a02ac5c300ce07b406f963505522dcc38a89ad03be26ea012cd530ca62e241b3859d24160ee427f861900aa525c012853f107252e2012c0eb004a0014a5c40eba82a03aa02ac59d2416186435385f50ca6354c1b383b917124adc2e885b100aa087401181e5296a03aa076c0ed135503ae03e864b028d01563298d53256e0d9c1dc85d1043a079428b8cba8047008c00e8054814f354c32981070326029c1b3920b295e186407583b9292e175c81980670d9e067c82340eb8ca6354c1b383b9256e174410e81e51f62145c0ae8f2c80ab03ac02a40a7820e064c0cb94af001a194c6a98b8b02a641142068e43014e0ee4010807d29c60e64310927d09fd067e0429432832f00340a98197208a101c8214197801a054c0198653077a0dd401080a6806729d40194193820e00346a98653209652bc1de837506ce00840a980a70029054e4cf871500062672083cd53020e412c0a994af017e0d9c00a899a820f064c4dc800d1aa6194c0cb899b17120d9c31f859d256e0ee427f8d030882041c26e41978a5227920a9c00d13ca1b5c4c489ab1716354c3298d4720a6412c6e78565295e16642c983e907c20d9cb1a8fe70ca2266c48882170c5a083410c81530fd6278c40584f51389064e0068d530ca6064c8258565295e17341b3904f13ba0e144cd41938a4e2792065c1b1134500361d992b3001a18f49fd8ae509fe125401c849501960b8a0c3d3b10ca5032e24a84670a820e7c292904f070a032a0bfc1f30d1105ee2bc905527061b3c797895f020a26e20aac8110e92503a009c01313c5054e36a83c30fda064209fc30d027d053670783b31c1904fe21f813780020112049c09313cd04d6087811100ce009401181c302fd04ce28d86bd0daa0f543738132800b0214220852b026e001409a848f0a8210fc00086530772234ca0a8ba4826f14ac8aa844109ba17fc2fb808503ca01260008650800b0214295824b009245542498471067e0012024c049010a2a32024c1430a56092c1608085000a4edc09a800103160624247813f003e064c32983b917de288c02482eb282a363423d84ef0a9e07a41438fdc80930214160852b049600140c58189026a123c0008143276e04fc00f865314460ee422084910d521de4a5784832cc6060c0a2813d03ea02dca0a847b053a04dc024814d0f322dca0a6c8df053104fe2ab81ef06160e2425081e2826f14ac9c9848f0312062c2458bef1446067a09ac2f1290a10fa099c26b064a10f4b38837d087a4c5a098c52f0925017602e81308087071c21280431c4103c66ca81551f02054c72740e39962056426340db82d205b470640c99cae059479c40b19f0e46a483d40ada1be158c86e40a9815213f201bc00308f6004c04986ab2cd2035c0648037249a4e5492b82ff0a060d7c058403780060324b3480d708f6004c04986ab0e021b7401b961b1b5a06d405882ff05860d7a01bc0130126000c27c81a88007000c04985850126004c0dc820509ea06a2001c0a9006e02b427a82050162004c00480d701261aac6d682ff01a2024c01b80a9015a13d410280030c36140c40d85b307ba051c0eb80e3010a120a056c003002600dc00480d70d42024c3558701037202c406d8dad09be11ec1618b3707d6214442691fd231a02b458389a72466270206dc013012600dc0dc80b10006002406b86ab0e020bfc16180d186be11ea001c0a90c36004c01b800901ae19cc04986ab24a6482c0dc8001016211ec00182ff0dee2ac41af4003806e0024054863f2a6e186c8ce85c30d4219cc92981b9012602c4905847b06560f2c009800104c2152433686ab1b5a137c22c800309320214a228bd307060b4495540ad932e263c48188f903422bea01bc03724aa00dc0568c2b0151032e25f8972815b004c04981a9006e004c04986ab2262597c9ad929505fe035c2a486d7031e541c22c847b010a0e0c056826906be0cac28c882f13462a4c4e140ad8dae25a44b688ff12e609f460740378026024c35580371752032c9ad966901ae46ec17f847b015a25c44e080db132d02b631b86ab0c1e03444c9890312ce0f1405640d18c1e18dc36b83c301a2242447f80db8a3a0d7a068c57d03ee1ccc19387c5049a11d2065c1fd015102b60fc82690afa1b5c0bd8732806f59a40498013006e06a2054c0130352024a01bd35b0c361bec37c82ff061e000e27a861b01ae0f7c00189a7120a25a44d1919d006e170c58a400389ea137c2a480d707be02a44b888ff12da069421c80370006126422c40a9812613d430d85490026035c1ef86ab0152270401b847b08b20d7c0428519070502a6049860f06d646742e1847b06561632049c1c9001a328a046c15d1b7500e6927864507ae0fd42a0814d285d004e01c8093221a) (q (ReplayFast.packedGroup 6 0x18f487380f1129a119c4b286b1020a11ec02889670096149404f89730d7e04d49f3896d09d601340a6837f14e21702028c0f30992004423d8321129a02640d280830a6a4fbc5308039149625cc47f896d013615fc31981bf078a0142079c9750e360692078c4c90c3a093c00840e389e6187431f80e281db24245d781c481bf07644d740bf8872142c3a2403d83a600f2053cfab1e32056471c4099801e0042033c20b187d004604c919b07661fdc8ec8c6100ce0d54a008011040e03d40bf86528023403c0089231233502668078011233614bc1d980670c7a2b943fb8c6127024e0c0a5820b1ad5019e000806718c21fdc8ec863d23360ecc297900f0d5211ec89b850322d2093404c80a703f60ca405f80df013e4bf473487670dda4d1206fc32901be2ffc12f82450dda409206fc329026604146058c09037e09aa05fc24d12a20ca40fd809f25fa39a471587690ece1bb48eb91010e720b747df8b5316c605443349312814f25cc0538b1f16422c745948c6509d622c49ff8b1a814f0cbc0df8faf1c7a056404f826b1735026604c897303d2077402581c88133140c0fd83290132078c0be841703c9026604c819302ba20dc0eb40998652140c05f810504d606fc118818702820552033c03f201d01460fb88c727ed00fe19b80118cfa00442b0803e809318042fc8048807f02640088ca9076619f417e81ff0c0e318411481310d8219b445f8207199a0424a00848100ce0184078810b188634b4367847b007e03b4619895e802302640088c6103be1afc23d81b90346012c0d040118cfa0144008800106922e2c17a40118cfa09bc36091990132318411486bf00a24b7409e81df006a1254281852f02b61bb423d801111fa029c4a84011820a0cbc0e88f3b1e1238141a3823f002102fe0bc817b02e2012c0ea405188f6026433e826f0d8246646308229027a077c35f805111fa1254281852f23060e7c4a8809f014e05e40f781e511620e1416240a783ee18544ab843d078e13143f58cfb12b9014604c80b7061619f4630822903be04141978e051e66027c116919b0cfa0264630822903be04141978e05013e339435f85030a5e0ecc4ea8f4903961b9c0e881bf0562119460486cf00a1026619b919b0992077c35f8099014e14ec05f81a102a6068a05fc26501e6099c29d81df0d7e1b5438d86991336277406f89aa814f132405380ff038e029e04c8265099209b400984c904ca026413686d903be1afc36f81fd0152068c3498267017e029c0cf81b5034109b60ef867d04de1aa438d84e5128e099c34c842308c102662648099037109ae79184812802408c367900c83bf1b0433e826b03be09b451f826f866e4d2a12fcbff037e2cf202ac61f04be083c02a426d83be1afc360867d066e31849a58a31141e290c52089ef013e0cbc0df82291c7a4b74b3a8e4f0d9a39b2114d2c124e20bf20efc26b09921b040ef897f0cf64e8c19b86c10dbe18f424a8ae508320ecc000857b090208a40ad41df84d6132430b83370d7e1b0463084950a5e2554136815d03be064c0eb81f70db242aa136c47b0daa185c0fb89b721562642135c26b0d821c6c4dc426b8d8206aa132c337256a0c2c5c580f7069a02da12bc0270c4a4a9c2d0415388f6012e0df86330095048e091815284a314f49c04173a0f6429c7d28de91bb6415a074c4e501d101060b98040849f18f4007865082770efc09d8052816733343f9403784e6468c0594015806e00520d3c037034d076601b81d8849700dc4df4249806e35d2121c0371709017e01b805e819f00dc0674069806e01a2044c0370111090601b8290845b00dc116423d806e203211dc0371b7908de01b84b2846300dc60d4229806e0b32057c037015d089e01b8b86844700dc5e7421b806e121a10cc0371169085e01b94ce842300dcb44420d806e55f2105c0372175081601b889083fb00dc4a441ef806e2de20f4c0371655079601b8b6683c700dc5ad41df806e2aba0eec0371739075e01b8c0283ab00dc60f41c9806e2eb20e3c037138d071601b8912837300dc4b041ab806e26ea0d2c03712ed068e01b89de834300dc4ce419f806e262a0cbc0371129064e01b8c4e830f00dc637417d806e2d1a0bdc037190905e601b8b7c82e300dc563415d806e317a0abc037063d054e01b8b0a828f00dc280412f806e2762094c0370d4d0236690812902ae0232094cdc302a2371a090c2110b7e068c17e83db07ba00a613d8028819b075c066899e8237049c08d8e00823300dc4d6408f811e349203ccb8b00f206aa083c12902b503de185808081eb4e042bd40ed806e0ffc2d140eb806e05e2071c3d70a5a038a01ec03d02321cc200dc6170035038e26c84d5089203da023cf0b02fa399420790b0807357ec29d86bf007100c607180470e36152416d895f006209acb108ba31389038e023863d0e360b6c37282ff0dd60c1466d895f038a0c8c30f825d01ea4aec2e1812113ba038c35f9503138a57ec1bf918f133626e431c809f0d7a041420940e385b604cc1bd8467249e266a06fc50d182d02fe2bf84e2814f10f4357857f253e11b2051c0e31e0a389c0b88fb680df30045f68b9303622cf202ad19d164e109a001c3b3000500ce9be95350c7e4e7a00ac43b181a14846114003801a000c91d84f308f60b0c00a8085087e) (ReplayFast.packedGroup 6 0x33e042843e816f001402a40b180aa001402a9621034d02be00b923a815b184c351403f807e4c6a014c2790051029e7978f7d02ca392a030c10f02220184a6240a38a3a3612020c175008100de1888036813b0cd41fd409b802e194a045c3db023d022600b858880f7228c04940698a3a096a033c5e10125019605b800f06ad016e0a0805b060609a42ef85dd05ce1d24aa24019843226ba00bc0010112022c044800f01fe11ec0008017005606f424c80930c6e036200bc0890766000402a80f701ae003c07f847b04ba0984034802b00ce53bc03d94f102b60e8c6c694bd0866073c051828707ce029c0f087a5246e275400b914b00ca00644a740678dc604842a381b50902019a044c00f01fe069a03dd4290aed003e04e800f04420004015407584161fca007c00f067a000403a805480e3155c19c400f801e0cf41a08001013a01c4a7780d704ba11eca7880ad00561264110809b00aa02bc1d980b1020e01ec3d28d272a36005ca83852d01be022438a8a488163035c11e863701b21c541838910815f012c69c40ada83a00aa04ec00f034d01c600080710056026e11092e280e30004038808b810a00aa038c00f04ba11ec06b833d0682000414b80550dc601b4174808b047a18dc9bd88510ed6026c6b48285194a01c4015409b84ba098c23d8321049a026c05282470c3a18640fb8911121a2404482809d1211022e12e833d27761e9403680d7068200040458239277e45a41d9957700564e24105808e80f71d6425184cf050e32cc0ac8e3680973ee4142811c807309cc1524033824a00cc5c4402381d602b401c812b031a030403d80230096430c740816b1f4901ee01c812b23424b6c2048ccd015a00041a1807b015e13242a985511b9502be03d80390256063406080db090a092c8aa84270a2501ee01c834323424b6c0958409199a02b4075800117c201ec06d824b02e501ee03d8db6807300e4054824b01e100e60578343015a03ac0008039016203041c0818d29da132408980cf0aa23e840b48f58819f429c82b8f5d1dd6437c0ed86cf053502be05680eb004602bc26487d51ad634d428582510a1e26c2057c0ad004603ac0678d3522aa274a056c0eb067e02bc0c6812b015a034c05480f1825a0152069c0cf19520152067c0550992124c5e68d34815b03c419f80eb015902be078833f01d602bc056d405015902be030810f018203ac067867b015e00e2067c0cf061a0152056c24b22aa13244e980ac819f0304030833f0e1e03c407580cf021a039c057823b01a5033e19f870f01e203ac0678157092602a4069cbd5015a1322067c33f0e1e03c445f84c914ba109406780d28047092c054812d015e19cc340867b045e16e406d814707a2008c29f8001022a04cc06281310426325c11b4133982202da098c2011941045609686810cf619cc2dc8687000203049df861d182204541538cd30482084a096c471067e124a08ac681041d03861c09431276e00740708a3b2c4d042ea7781f482130304050801d259503fe7a9807900a903ce054854c81e3038c66140cf865a033a043ca29010e0a1472a9013047e40d2071c08501b7000409c8d63096903660d581b91922046204bc40b1af2025a068c18f01ed032e0f98235012204ec2bd4099862e187c07b80ef2abe0114328855b2cc60eccaa7408b991a36446a14079807e501a02fc65308ee194202ac00d08cd012e0258e1f02de39a2025c17702da3e6201ccd7101b60522006c00d0072097402f804b00aa035a025c47b009a0ca4025800d007209742318297012609a49a68793135e10dcadf8a7906d9017e025800d13ca1084049404b801a069c293804d0d6a017c06b804b05fe0342025c03904ba0034025405f807209740068055862e012e19c803b816e007c1a94039801a328c00681a7001a00e435a804d0db600ec0328635009607140cf81f90c2e0f0c02a88512ad256542be81a32a0e04ba02ac0d90099012e31a86db0e2a11a44888989060a07e40258843032226aa025c3c32ad256542be89dd2a0e275a01dc6db08f64814195863700761c54488899b060a18544148851109a1dac3dc88052c2e0f1c4e286e12ba60a4c03c83f10c76022c4ee403b88f60cac0d080130a4620a4427884d23ae4634880819d038e1b84ae98293023201e41f8849d0e7a18ec0d140398d6a013401c81c503f200ec0e385190c7e004c025824d08f60cac31b8b3710a2213c08c876b23ae30b45cf844d033e026c1bf8856809718fc3288ae50c1618640cf812f078a15f402587eb06f9012e1e2856a807700e423d804d0656149c1fd884f23ae04641bb837f089a004a01cc47b009a00e431b87150076271201cc71513561a5c31b804d0656038c524891108560702006c04d001a00c600981b903620462006c47b009a1b6c0fd80310992026431e8ae5001a14bc01c92b300aa012c01c82e28097012c25f4055929e25444ae86130a4a18e404f83c3070a1eec34e400d8992026431e8ae5009a0ca40068957129e146c309811506f6017c5308950801b18f436f8463009a003428185250a364acc4c98055138624241828428801b052c26480990c7a2b94026800d0282032c4e2400d83f604b43c887930efe1f9411f800d04163dea018c0310099020e0268051806211ea026c97501e613240d2871512f2)))) (q (q (ReplayFast.packedGroup 6 0xd4007802301c60004010803d008637fc7058343067e046c7008e0303b61b3c0038daf00660054006812d092a0b0a00ac54904fe0b4c3c687f10e3a1c04294822b000a005201ec023001e00f409680b6807b003c9c0800f0046038c0254021807a008445f8023002201040164021807a003c0008021001900f60078001067e01d4024800c8007003c0018001007a011419f8049a59603947044045807a000c0078075001900f60118011005a00f4020c04d00aa050400280bb038d00f6001800f000200865c58044800700840018040804301240168003006a010c9df80210046004401e800f0a923d2c82080d5016a007c83581db0d9e013c22b80e101fa01340a089c4809f03048a183a5215e42d41ad8b0501490126000800e8043370c0b38ddc800700b401a800f00460cfc0018f4302ca397c9df8dd700e600040c585490ca6427c0c780a50806013c30e802127be4242001c00f06860004011803d005a000c06480a703b61b3c093807f0a9222245c4899b0092383c7ab809f018d01260ed812702ca39f41d780bd094e04145484003801e0d0c00080230316062401693bf0006375481b80071aa607346b288eb06ce4e02001c00f0002008c01e80490d9e000c00986ed20ad012601681db000e4efc007803d1b861b3c0ed81270536127c6dc403d805a003c01180e30002415401e8db11eb60d0c19f816520f2428c73f93bf1bb6379a01ec00f007a0d0c011800f01c6333401e833f018601d406b403d8046003c071802d217e05ac0848e7e805b00f4011802d0022003c07180490586012e0578222809300b47cd8041804600446c6403d805a124c05b8022805b003c000802306860cfc016812d001a094c33d8d5318ad00b6016800f007a0cfc33e800d00920bea01ec02d0cfa003c19f8343054e33349e780010046062c0c480e31716194c17d8a23091e0152016c00f068600d40168009235a08bc038402d8046003c19f834300020624071800d02020cdc028802d1f463a647c28f8f050a08f42908122805b003c1a18001001a014419b80230312040419f80e30a9201047c68f911ef23dfc74a803d017a049c36781db005a23dc1044041801e0d0c000800d00a20cdc02080230312040419f80e3047a012c01e800280973a5c0f88f82807b4eec05e83af1716194c17d9299036609ec965939305a23a6c7808f771f122ff4016803c8083003c01180e30ae500d636f86e3001e008c026801f01c600d4020804b18e23402025c6e3009a1b840b781411af6354436789c48083008c00780350dc6013437086df1afe342c1968586806b1b8c02a800d0dbe007c071833f058e125a007c023087e003c3b08023010a4b8a007c00f019e008a007d3bf004601040068061029e023402584710472003c65d81f5042a0714076803519ed012e0a78023067615dc01a843101ae06e41658012808303dc02a40238096008c02080768097025c006804b00c6095203bc0f3099101d61a1833f058d018e36f86e30082018c685824917e5018e36f804113a5012e02080230152085c67b40418082012c26e844100a9012e01183d70bfe17dc370804b022e1d82025c04b01ce08ea025c211022101062498337034d00be01780411c0a0584784404382be010a01bc0d31489007606d801d0a0602fc00781f5277e012c0ff8065006e1d8417d827b24fd00de01b804b017e019495480db003a140c00781f5277e07fca4f928103d652f4167813f0aa21322025c0bf003a140c09b404585e245e4965401d81b601d404380ef003a036c00780bf03fe018c03a801d01b6003c05f80970096050c03b864b008a03140c4948909a6156c258407780f200dc03b404b80f2025c01b804b00ef007ca5e802a809702fca8d81c300ea03744ca80db001e11ec01b80d700ee01140258da480ef02fca8d803701b6003c0ff8097003a01d403b862b046606dc1d9808106e6553ca9b4081843a192a03bc0952cc61a0a03ac01d01b6003c05f8097006e07fc17d93bb005201d40778077011e02549548080811f1a1c33e8675017e00dc0ff86e30c5602441198199079e0dc412b8a230312036403283b3019501de05f806380c643fc0f6809a80eb00dc9df821f0141007606d8097003a4efc077401d817e01dc036801d001e01e4a6b80eb0102007c93f8761076601d2040c0bf03fe0bec03680370dc602041d98050810319f433a820b010203e4059408181ae02040ca808e81d73364a6a40db80f202fc04b803b802e00ea03bc07701dd026652389d6812f01e40d3408785d64efc085408181ae021c23d4037aabe036c0a180370cf607fc1889153001e01e41b4861f012e2294329808101321b0c0d791a10bad036e188955f01b622ac06e80ee81b707fc1889153068603da06cc8a500ca347c09f40bf862e02fa069c7a31b0102fe186800c8173187c00b8317244e019412c8d41005502b6175805480b717cc0d04051861a011403240158a4237b400a402f8082058c0bb8dfc801b02c402880bf0176013406b80bf06061a640288269001a016c0a0847b07ca472c3c991d50eee211c42a802f015a26bc29091a50e2a02e44c480af133502fe02880b1009a035c134820d038e004c04985210d560cca028c0b1009a015487384c908f607ec02881c7037202fc08c405180aa013487380510991) (ReplayFast.packedGroup 5 0xc5f386150daa4dec0fb86cb10a256542be809913b9004600b800300122f9c572847b0c764dec6ef89dc800b000c02a8009003a06ea001c009035a000c026800509720024380808500420b0c0a58141065a00041d9847b01ea066c00884e9131e07ec0a083c706f61bbc8af40118012387c38a80248007001400b80090a421c5c2648085002214c45c4802b282a000a008c0090e2a266c23d80050012007438a89110c2a511c034400580120044264800500b1004638b800980120054264808300f200260d380270032278400b8a4713b62bac48a80090022035c1ce85c30ca5004600b80f70ca606240c58010801300644f08aeb004e00244e4804d00aa090c05582c32c5611ea013c01913c218ec00489c9002e13ac572898c8033002400c8027122a00a44ed857f13ca00244e4847b0c6600bc4cf80af131a0f14016402f8c66009c48a802913b615fc4f2800913920f1c016c8c71002545c4b14029804e24542bf80091392005c30c802900ce210c905899f078e104423d4029805203440d34029804e245430a89e50d1a00244e4804d00aa07e40e0884319f6267c26b80e90991009e00e8ca280130024011c005034d00260d3802713ca1a3402a89bd0daa002c066800b133e279400e8017135e10dc24e8023001203dc06b806700f6210452383a712c5008e00b8022804f27944de8017044e002c4cf80cd135e037c21b849d0047026c57285c30c7631fc4f040218a620082007c3b30af6021402a80172602192a004c009000e15b405b8121067e01b2004c0b70316001c00b8653031205140c785650a56002c00893b1011614bc26886e1025200a43628026800f008c00280090016003c00094eb01c6062c0c48017000e1b842b98653099a00440c093b11a7a1b14565802705de0894023806f13fa16d4293805c8047001400b8653001e00040c5800d003a536cae9800b0312005c27393e5002215949d8808b00ae59d4101400f819e000400592710046003c0118761087e02b4044402380024d9421f400ba296008c296800b282a10fa005c00506ee14b40059433027215da005c023099a452c03e83770dc203ec002861900d604a400b86531ae616c41c9800b004d008e29680008043052c000401580f2439c02a40118ba2173c02940078c7a001c9f3867d007e14bc008801503120cfc1a18001051a003200ac0070a5e005c95990e70c7a10fc6b1806b1a05001e00380790a720152003c63d11d208ec003919a801f00bc01b40078992003c31e8015043646b433e8a5b067e0d0ca188006802b46b400b867b03cd003e31e918f095d001e153800c800300b4001816902da)) (q (ReplayFast.packedGroup 4 0x24c00f809d08f5007e00180150dc610b40cf81c7001a04f40008531035610f400480930a4221348c6820b2491005e001800508020712006c01f001a005c042853100560004a0a8b88803f11ec00181ab0012024c0e38521013a21348c6940f078a0076057819e802b000c0048093000a071402680550162052c00981f9041a071c00086ab002a068429881a6802b0cb42f380a3109a19a49a7400d800600240d480928013002403c804c8013000c0184005800608140cb801d001a013402a80b1038e001400a924f0992489c0d0847b030a04ba002c003003a02c40e3804d001a069c57180b90342060c15c847a800700240d6800300aa00740024011827a0002002c47b0012000c02a801f0616035c00882d10c6e0cd45f380050e0e1c5442689c50e42511c986401f8006002400882d100aa1c0401d832108f62f9c9bd884f0efe007c07b806501ae0b2438a89b926c2257a00fc00900061c045f3847b002e060c00f8001027a505446f8b8900b5007e008800500121c0400f8189000601545f382d108f64dec42891fd2a36005c2a3863f0a96194c02f85c30072035c38a831313ad004600480110359006641f88768023001c281800b000a000c00487151336006404d85c3002226e200cc00b1336005c003850313120f0c23d80090c6a) (q (ReplayFast.packedGroup 3 0x60c46f847a801b00040058003001a06ac004809300261aac00281a10a5218d4383884f0efe0054036830b0372040c06b400d80020024011400b8012069a002c0010012002c0d340018006004c00481a70006071c00081a1078e002404986ab0dae00140e2800d0bce2144426918d002211ec1c7812f010a063c01540118006071c0d083c70012024c29081ab0a8e0044a07400d800600246228092800300240d3800d027a000400181c70012024c00281c50a620ecc0d58017003e17e423d8637013a214400e812f2a0e068c00d8019033d00760018005038a15f43088abd0039007e001800d027a000429881ab0012) (ReplayFast.packedGroup 1 0x600240498c450002000c004809300261aac00281a10016001c006813d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32199 : (runProg 6 (evenMask 217) (s32199,get4 s32199 0) p32199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h91 h96 h104 h106 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32199 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R Z7540 u104 104),(R u1 Z4 1)⟩,⟨(R u117 Z1059 117),(R Z5078 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,(R Z5722 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z6906,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4024 u14 14) u78 78),Z7734,(R u65 Z214 65)⟩,⟨Z1294,(R Z5227 u87 87),Z1294,Z1294⟩,⟨Z2222,Z5852,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z7031,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4756 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1505,(R Z5381 u106 106),Z1505,Z1505⟩,⟨(R (R Z2400 u78 78) u106 106),Z6260,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3211,Z7185,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4841 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1771,(R Z5508 u91 91),Z1771,Z1771⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6594,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3577,Z7344,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7599 u104 104),(R u65 Z30 65)⟩,⟨Z1103,(R Z5112 u124 124),Z1103,Z1103⟩,⟨(R Z2024 u104 104),(R Z5751 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2784 117),Z6929,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4134,Z7759,(R (R Z328 u79 79) u87 87)⟩,⟨Z1334,(R (R Z5268 u87 87) u106 106),Z1334,Z1334⟩,⟨Z2254,Z6002,Z2254,Z2254⟩,⟨(R u121 Z2977 121),Z7072,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1553,(R Z5423 u91 91),Z1553,Z1553⟩,⟨(R u15 Z2417 15),Z6358,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3331,Z7217,Z3331,Z3331⟩⟩,⟨⟨Z864,(R (R (R Z4859 u14 14) u78 78) u106 106),Z864,Z864⟩,⟨Z1818,(R Z5545 u106 106),Z1818,Z1818⟩,⟨Z2610,(R Z6666 u104 104),Z2610,Z2610⟩,⟨Z3633,Z7388,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,Z7657,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z5160,Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R Z5773 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),Z6968,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4410 u124 124),Z7789,(R u68 Z365 68)⟩,⟨Z1363,(R Z5302 u87 87),Z1363,Z1363⟩,⟨Z2319,Z6090,Z2319,Z2319⟩,⟨(R u121 Z3037 121),Z7119,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4792 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1637 96),(R Z5457 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2450 u79 79),Z6462,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3417,Z7253,Z3417,Z3417⟩⟩,⟨⟨Z938,(R (R Z4877 u14 14) u78 78),Z938,Z938⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨Z2665,Z6755,Z2665,Z2665⟩,⟨Z3691,Z7450,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3986 u14 14) u78 78),Z7694,(R u68 Z168 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5200 u87 87),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2162,Z5810,Z2162,Z2162⟩,⟨(R u57 Z2922 57),Z7001,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4610 u124 124),Z7846,(R u65 Z422 65)⟩,⟨Z1469,Z5339,Z1469,Z1469⟩,⟨Z2349,Z6193,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7149,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1698 65),(R Z5482 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2470 64),Z6538,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3527,Z7295,Z3527,Z3527⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4897 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,Z5678,Z1928,Z1928⟩,⟨(R u53 Z2726 53),Z6860,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3729,Z7501,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3792,Z7575,(R u1 Z14 1)⟩,⟨Z1076,(R Z5085 u124 124),Z1076,Z1076⟩,⟨Z1984,Z5727,Z1984,Z1984⟩,⟨(R u117 Z2752 117),(R Z6911 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,(R (R (R Z4037 u14 14) u78 78) u124 124),Z7738,Z228⟩,⟨Z1305,(R Z5233 u87 87),Z1305,Z1305⟩,⟨Z2228,Z5868,Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z7040,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4760 u14 14) u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5394 u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2404,Z6278,Z2404,Z2404⟩,⟨Z3256,Z7193,Z3256,Z3256⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1793,Z5524,Z1793,Z1793⟩,⟨Z2560,Z6611,Z2560,Z2560⟩,⟨Z3585,Z7350,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7603,(R u65 Z34 65)⟩,⟨Z1115,(R Z5135 u124 124),Z1115,Z1115⟩,⟨Z2029,(R Z5756 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2788 117),Z6936,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,(R (R Z4216 u87 87) u106 106),(R Z7770 u104 104),Z334⟩,⟨Z1338,(R Z5277 u87 87),Z1338,Z1338⟩,⟨Z2268,Z6018,Z2268,Z2268⟩,⟨Z2999,Z7086,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4778 u14 14) u78 78) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1567 15),(R (R Z5428 u91 91) u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2421 15),(R Z6378 u104 104),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3351,Z7224,Z3351,Z3351⟩⟩,⟨⟨Z888,(R (R (R Z4863 u14 14) u78 78) u106 106),Z888,Z888⟩,⟨(R u4 Z1831 4),Z5553,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z6682,Z2634,Z2634⟩,⟨Z3647,Z7401,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,Z7663,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1154,(R Z5169 u124 124),Z1154,Z1154⟩,⟨(R u121 Z2128 121),(R (R Z5787 u106 106) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2898 120),Z6977,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4542 u124 124),(R Z7805 u104 104),(R u68 Z377 68)⟩,⟨Z1394,(R (R Z5311 u87 87) u124 124),Z1394,Z1394⟩,⟨Z2323,Z6118,Z2323,Z2323⟩,⟨(R u64 Z3058 64),Z7128,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4797 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1644 96),(R Z5463 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z6493,Z2454,Z2454⟩,⟨Z3463,Z7261,Z3463,Z3463⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z4882 u14 14) u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u53 Z1887 53),Z5656,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2681,Z6784,Z2681,Z2681⟩,⟨Z3708,Z7458,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z3992 u14 14) u78 78) u91 91),Z7701,(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z7005,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4668,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z5364,Z1473,Z1473⟩,⟨Z2354,Z6206,Z2354,Z2354⟩,⟨(R u64 Z3171 64),Z7164,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1726,(R Z5487 u91 91),Z1726,Z1726⟩,⟨(R u64 Z2474 64),Z6550,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3539,Z7299,Z3539,Z3539⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5057 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1940,Z5700,Z1940,Z1940⟩,⟨(R u53 Z2731 53),Z6878,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,Z7512,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7582 u104 104),(R u65 Z21 65)⟩,⟨Z1087,(R Z5094 u91 91),Z1087,Z1087⟩,⟨Z2001,Z5732,Z2001,Z2001⟩,⟨(R u53 Z2760 53),Z6917,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z270,(R (R Z4041 u14 14) u78 78),Z7745,Z270⟩,⟨Z1315,(R Z5256 u87 87),Z1315,Z1315⟩,⟨Z2238,Z5966,Z2238,Z2238⟩,⟨(R u57 Z2949 57),Z7050,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4765 u14 14) u78 78) u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1531,Z5401,Z1531,Z1531⟩,⟨Z2409,Z6306,Z2409,Z2409⟩,⟨(R Z3261 u128 128),Z7198,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4850 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1802,(R Z5532 u106 106),Z1802,Z1802⟩,⟨Z2585,Z6622,Z2585,Z2585⟩,⟨Z3591,Z7359,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,Z7634,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1123,Z5139,Z1123,Z1123⟩,⟨(R Z2055 u56 56),(R Z5762 u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2818 53),Z6941,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4302 u124 124),(R Z7776 u104 104),(R u4 Z341 4)⟩,⟨Z1343,(R Z5284 u87 87),Z1343,Z1343⟩,⟨(R Z2290 u106 106),Z6042,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3003 57),Z7097,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4783 u14 14) u78 78) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,(R Z5446 u91 91),Z1571,Z1571⟩,⟨Z2432,Z6410,Z2432,Z2432⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩,⟨⟨Z908,(R (R Z4868 u14 14) u78 78),Z908,Z908⟩,⟨(R u4 Z1837 4),Z5559,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2647,Z6717,Z2647,Z2647⟩,⟨Z3677,Z7426,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R Z7673 u104 104),(R u68 Z160 68)⟩,⟨(R Z1205 u56 56),Z5173,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2147,Z5795,Z2147,Z2147⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6985,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4548,Z7813,(R u1 Z392 1)⟩,⟨(R Z1419 u32 32),(R (R Z5324 u91 91) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2334,Z6138,Z2334,Z2334⟩,⟨Z3072,Z7134,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5472 u91 91) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6500,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3470,Z7269,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4887 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z5661,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2699 120),Z6830,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3716,(R Z7476 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4004 u14 14) u78 78),Z7708,(R u1 Z176 1)⟩,⟨Z1256,(R (R Z5216 u87 87) u91 91),Z1256,Z1256⟩,⟨Z2213,Z5831,Z2213,Z2213⟩,⟨(R u121 Z2932 121),Z7012,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z456,(R Z4700 u124 124),Z456,Z456⟩,⟨Z1487,Z5371,Z1487,Z1487⟩,⟨Z2365,Z6218,Z2365,Z2365⟩,⟨Z3183,Z7176,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4820 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1744,(R Z5494 u91 91),Z1744,Z1744⟩,⟨Z2493,Z6562,Z2493,Z2493⟩,⟨Z3550,Z7304,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5065 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,(R Z5711 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2737 117),Z6891,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,Z7522,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7589,(R u65 Z26 65)⟩,⟨Z1095,(R Z5101 u91 91),Z1095,Z1095⟩,⟨Z2018,(R Z5744 u124 124),Z2018,Z2018⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6924,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4045 u14 14) u78 78),Z7751,(R Z280 u78 78)⟩,⟨Z1327,(R Z5261 u87 87),Z1327,Z1327⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u57 Z2953 57),Z7063,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1539 96),Z5417,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨(R u64 Z3270 64),Z7206,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4854 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5536,Z1814,Z1814⟩,⟨Z2602,Z6642,Z2602,Z2602⟩,⟨Z3596,Z7366,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,Z7643,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1127,(R Z5149 u106 106),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z5768 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2822 53),Z6950,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4362 u91 91),(R Z7783 u104 104),(R u4 Z351 4)⟩,⟨Z1352,(R Z5290 u87 87),Z1352,Z1352⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨(R u57 Z3013 57),Z7108,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4788 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5453 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2439,Z6430,Z2439,Z2439⟩,⟨Z3376,Z7245,Z3376,Z3376⟩⟩,⟨⟨Z915,(R (R (R Z4873 u14 14) u78 78) u124 124),Z915,Z915⟩,⟨(R u68 Z1854 68),Z5567,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,Z6745,Z2660,Z2660⟩,⟨Z3684,Z7441,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3978 u14 14) u78 78),Z7688,(R u68 Z164 68)⟩,⟨(R u120 Z1221 120),(R Z5190 u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2157,Z5800,Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z6992,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4572 u106 106),(R Z7833 u104 104),(R u1 Z404 1)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5332,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2345,Z6158,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7141,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),(R (R Z5478 u91 91) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2466 64),Z6514,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3489,Z7283,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4892 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),(R Z5666 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),Z6848,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3722,Z7490,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7724,(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),(R Z5223 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z7019,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4751 u14 14) u78 78) u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1497,(R Z5375 u106 106),Z1497,Z1497⟩,⟨Z2388,Z6234,Z2388,Z2388⟩,⟨(R Z3205 u128 128),Z7180,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4825 u14 14) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1762 u106 106),(R Z5501 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6582,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3568,Z7333,Z3568,Z3568⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5072 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1971 u104 104),(R Z5716 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2741 117),Z6898,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3778,Z7528,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,Z7541,(R u1 Z6 1)⟩,⟨(R u117 Z1067 117),Z5079,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u104 104),Z5723,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2747 117),Z6907,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4026 u14 14) u78 78),(R Z7735 u104 104),(R u65 Z218 65)⟩,⟨Z1299,(R Z5228 u87 87),Z1299,Z1299⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z7032,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,(R (R Z4757 u14 14) u78 78),Z493,Z493⟩,⟨Z1507,Z5383,Z1507,Z1507⟩,⟨Z2401,Z6262,Z2401,Z2401⟩,⟨(R u64 Z3221 64),Z7190,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z758,(R (R Z4842 u14 14) u78 78),Z758,Z758⟩,⟨Z1776,Z5521,Z1776,Z1776⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6602,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3579,(R Z7347 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,Z7600,(R u65 Z31 65)⟩,⟨Z1105,Z5113,Z1105,Z1105⟩,⟨(R Z2026 u104 104),Z5752,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2785 117),Z6933,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4143,Z7760,(R Z329 u79 79)⟩,⟨Z1335,(R (R Z5271 u87 87) u106 106),Z1335,Z1335⟩,⟨Z2258,(R Z6006 u104 104),Z2258,Z2258⟩,⟨(R u121 Z2979 121),Z7073,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1564,(R Z5424 u91 91),Z1564,Z1564⟩,⟨Z2418,Z6362,Z2418,Z2418⟩,⟨Z3337,Z7218,Z3337,Z3337⟩⟩,⟨⟨Z877,(R (R (R Z4860 u14 14) u78 78) u106 106),Z877,Z877⟩,⟨(R u4 Z1825 4),(R (R Z5548 u106 106) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,Z6674,Z2611,Z2611⟩,⟨Z3635,Z7389,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,Z7660,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R Z5162 u124 124),Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R Z5778 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2844 117),Z6974,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4418,Z7791,(R u68 Z366 68)⟩,⟨Z1364,(R Z5305 u87 87),Z1364,Z1364⟩,⟨Z2320,Z6106,Z2320,Z2320⟩,⟨(R u121 Z3039 121),Z7120,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z644,(R (R Z4793 u14 14) u78 78),Z644,Z644⟩,⟨(R u96 Z1638 96),(R Z5458 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2451 u79 79),(R Z6470 u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3418,Z7254,Z3418,Z3418⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z4878 u14 14) u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u53 Z1874 53),(R Z5584 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z6761,Z2666,Z2666⟩,⟨Z3692,(R Z7455 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3987 u14 14) u78 78),Z7695,(R u68 Z169 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5201 u87 87),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2189,(R Z5814 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2925 57),Z7002,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4638 u124 124),Z7849,(R u65 Z424 65)⟩,⟨Z1470,Z5355,Z1470,Z1470⟩,⟨Z2350,Z6194,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7150,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1706,(R Z5483 u91 91),Z1706,Z1706⟩,⟨(R u64 Z2471 64),Z6542,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3530,Z7296,Z3530,Z3530⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z5682,Z1935,Z1935⟩,⟨(R u53 Z2727 53),(R Z6869 u104 104),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3730,Z7502,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,Z7578,(R u1 Z15 1)⟩,⟨Z1081,Z5087,Z1081,Z1081⟩,⟨Z1985,(R Z5729 u124 124),Z1985,Z1985⟩,⟨Z2753,Z6912,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4038 u14 14) u78 78) u124 124),Z7739,(R Z249 u14 14)⟩,⟨Z1310,(R Z5234 u87 87),Z1310,Z1310⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨Z2946,Z7042,Z2946,Z2946⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4761 u14 14) u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1527 96),Z5395,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u15 Z2405 15),Z6284,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3258 u128 128),Z7194,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4847 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1796,Z5525,Z1796,Z1796⟩,⟨Z2576,Z6614,Z2576,Z2576⟩,⟨Z3586,Z7353,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3858,Z7608,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,Z5136,Z1116,Z1116⟩,⟨Z2032,(R (R Z5758 u106 106) u124 124),Z2032,Z2032⟩,⟨(R u117 Z2789 117),Z6937,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4242 u87 87) u124 124),Z7771,(R u4 Z335 4)⟩,⟨Z1339,(R Z5278 u87 87),Z1339,Z1339⟩,⟨Z2273,Z6022,Z2273,Z2273⟩,⟨(R u57 Z3000 57),Z7090,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4779 u14 14) u78 78) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,(R Z5429 u91 91),Z1568,Z1568⟩,⟨Z2428,Z6386,Z2428,Z2428⟩,⟨Z3352,Z7229,Z3352,Z3352⟩⟩,⟨⟨Z895,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),Z895,Z895⟩,⟨(R u4 Z1833 4),(R Z5556 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z6694,Z2635,Z2635⟩,⟨Z3671,Z7402,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,Z7664,(R u4 Z152 4)⟩,⟨Z1155,Z5170,Z1155,Z1155⟩,⟨(R Z2131 u106 106),Z5789,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6979,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z384 u104 104),Z4545,Z7808,(R Z384 u104 104)⟩,⟨Z1398,(R Z5313 u91 91),Z1398,Z1398⟩,⟨Z2325,Z6126,Z2325,Z2325⟩,⟨(R u64 Z3069 64),Z7129,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4798 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1646 96),(R (R Z5464 u91 91) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2456,Z6494,Z2456,Z2456⟩,⟨Z3464,Z7262,Z3464,Z3464⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z4883 u14 14) u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u53 Z1891 53),Z5657,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2692 u56 56),Z6790,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3710,Z7464,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3994 u14 14) u78 78),Z7702,(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R (R Z5213 u87 87) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5822,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z7006,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4682 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z5365,Z1476,Z1476⟩,⟨Z2356,(R Z6210 u104 104),Z2356,Z2356⟩,⟨(R u64 Z3173 64),Z7167,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4817 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1729,(R Z5489 u91 91),Z1729,Z1729⟩,⟨Z2481,Z6553,Z2481,Z2481⟩,⟨Z3540,(R Z7301 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5058 u87 87) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,Z5701,Z1942,Z1942⟩,⟨(R u53 Z2732 53),Z6884,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,Z7513,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7584,(R u65 Z22 65)⟩,⟨Z1088,(R Z5095 u91 91),Z1088,Z1088⟩,⟨Z2002,(R Z5735 u124 124),Z2002,Z2002⟩,⟨(R u53 Z2761 53),Z6921,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4042 u14 14) u78 78),Z7746,(R Z275 u78 78)⟩,⟨Z1316,(R Z5257 u87 87),Z1316,Z1316⟩,⟨Z2239,Z5970,Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z7053,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R (R Z4766 u14 14) u78 78),Z546,Z546⟩,⟨Z1533,Z5402,Z1533,Z1533⟩,⟨(R u15 Z2410 15),Z6310,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3263,Z7199,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4851 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1803,Z5533,Z1803,Z1803⟩,⟨Z2598,(R Z6630 u104 104),Z2598,Z2598⟩,⟨Z3593,Z7360,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3862,Z7635,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1124,Z5141,Z1124,Z1124⟩,⟨(R Z2056 u56 56),(R Z5763 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2819 53),Z6942,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4306,Z7777,(R u4 Z345 4)⟩,⟨Z1346,(R Z5285 u87 87),Z1346,Z1346⟩,⟨(R (R Z2291 u106 106) u124 124),Z6054,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),Z7098,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),(R Z5447 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2433,Z6414,Z2433,Z2433⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨Z911,(R (R Z4869 u14 14) u78 78),Z911,Z911⟩,⟨(R u4 Z1838 4),Z5560,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,Z6721,Z2648,Z2648⟩,⟨Z3680,Z7431,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R Z7675 u104 104),(R u68 Z161 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5176,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2149,Z5796,Z2149,Z2149⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z6987,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4561 u106 106),(R Z7819 u104 104),(R u1 Z395 1)⟩,⟨(R Z1420 u32 32),(R Z5326 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2336,(R Z6146 u104 104),Z2336,Z2336⟩,⟨Z3076,Z7137,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5473 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6502,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3471,Z7273,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4888 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R Z5663 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2704 120),Z6831,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3718,Z7479,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4006 u14 14) u78 78),(R Z7718 u104 104),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2214,(R Z5835 u124 124),Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z7013,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4702,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1490,Z5372,Z1490,Z1490⟩,⟨Z2376,Z6221,Z2376,Z2376⟩,⟨Z3201,Z7177,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4821 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1750,(R (R Z5496 u91 91) u124 124),Z1750,Z1750⟩,⟨(R (R Z2501 u104 104) u128 128),Z6570,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3560,Z7317,Z3560,Z3560⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5066 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R Z5712 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2738 117),Z6892,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3763,Z7523,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,Z7592,(R u65 Z27 65)⟩,⟨Z1098,Z5106,Z1098,Z1098⟩,⟨Z2021,Z5745,Z2021,Z2021⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6926 u104 104),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z281,(R (R Z4046 u14 14) u78 78),(R Z7754 u104 104),Z281⟩,⟨Z1328,(R (R Z5265 u87 87) u124 124),Z1328,Z1328⟩,⟨Z2243,Z5986,Z2243,Z2243⟩,⟨(R u57 Z2954 57),Z7065,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4770 u14 14) u78 78) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1541 96),(R Z5419 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2414 15),Z6334,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 Z3276 64),Z7212,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5539 u124 124),Z1815,Z1815⟩,⟨Z2607,(R Z6654 u104 104),Z2607,Z2607⟩,⟨Z3603,Z7367,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,Z7648,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1128,(R Z5150 u106 106),Z1128,Z1128⟩,⟨(R u57 Z2093 57),(R Z5769 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6960,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4363 u91 91),(R Z7784 u104 104),(R u4 Z352 4)⟩,⟨Z1353,(R Z5291 u87 87),Z1353,Z1353⟩,⟨Z2299,(R Z6078 u104 104),Z2299,Z2299⟩,⟨(R u57 Z3014 57),Z7109,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1633 96),(R (R Z5454 u91 91) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2441,Z6434,Z2441,Z2441⟩,⟨Z3380,Z7248,Z3380,Z3380⟩⟩,⟨⟨Z916,(R (R Z4874 u14 14) u78 78),Z916,Z916⟩,⟨(R u68 Z1859 68),(R Z5569 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6748,Z2661,Z2661⟩,⟨Z3686,(R Z7447 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3980 u14 14) u78 78),Z7689,(R u68 Z165 68)⟩,⟨(R u96 Z1222 96),(R Z5191 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2159,Z5801,Z2159,Z2159⟩,⟨(R u57 Z2918 57),Z6996,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4578 u106 106) u124 124),(R Z7834 u104 104),(R u65 Z415 65)⟩,⟨Z1447,Z5333,Z1447,Z1447⟩,⟨Z2346,Z6170,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7142,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1689 65),(R Z5479 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,Z6518,Z2467,Z2467⟩,⟨Z3491,Z7284,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4893 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R Z5670 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2723 53),Z6852,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3724,Z7491,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4016 u14 14) u78 78),Z7727,(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R Z5224 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z5845,Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R Z7023 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4752 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1498,(R Z5376 u106 106),Z1498,Z1498⟩,⟨(R (R Z2396 u78 78) u106 106),Z6238,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3206 u128 128),(R Z7182 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4838 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1763 u106 106),(R Z5502 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6584,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3572,Z7339,Z3572,Z3572⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5073 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u104 104),Z5717,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2742 117),Z6901,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3780,Z7531,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,Z7542,(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),Z5080,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z5724,Z1977,Z1977⟩,⟨(R u117 Z2748 117),Z6908,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4028 u14 14) u78 78),Z7736,(R u65 Z219 65)⟩,⟨Z1300,(R Z5229 u87 87),Z1300,Z1300⟩,⟨Z2224,(R Z5866 u124 124),Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7037,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1509,Z5390,Z1509,Z1509⟩,⟨Z2402,(R Z6270 u104 104),Z2402,Z2402⟩,⟨Z3228,Z7191,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4843 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1782,(R Z5522 u106 106),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6606 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3581,Z7348,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z7601,(R u65 Z32 65)⟩,⟨Z1113,Z5114,Z1113,Z1113⟩,⟨(R Z2027 u104 104),(R Z5754 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2786 117),Z6934,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4178 u124 124),Z7761,(R (R Z332 u79 79) u87 87)⟩,⟨Z1336,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1336,Z1336⟩,⟨Z2264,Z6010,Z2264,Z2264⟩,⟨(R u121 Z2981 121),Z7079,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4776 u14 14) u78 78) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1565 15),(R Z5425 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2419 15),Z6366,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3339,(R Z7221 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z882,(R (R (R Z4861 u14 14) u78 78) u106 106),Z882,Z882⟩,⟨(R u4 Z1827 4),Z5551,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z6678,Z2613,Z2613⟩,⟨Z3637,Z7392,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R Z7661 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z5163,Z1151,Z1151⟩,⟨(R u121 Z2125 121),(R Z5782 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2846 117),Z6975,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4491,Z7799,(R u68 Z371 68)⟩,⟨Z1366,(R Z5306 u87 87),Z1366,Z1366⟩,⟨Z2321,Z6110,Z2321,Z2321⟩,⟨(R (R Z3050 u91 91) u124 124),Z7123,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z645,(R (R Z4794 u14 14) u78 78),Z645,Z645⟩,⟨(R u96 Z1640 96),(R (R Z5461 u91 91) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2452 u79 79),Z6478,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3422,(R Z7259 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z4880 u14 14) u78 78) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1879 53),(R Z5585 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z6764,Z2668,Z2668⟩,⟨Z3696,Z7456,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3988 u14 14) u78 78),(R Z7699 u104 104),(R u68 Z170 68)⟩,⟨Z1235,(R (R Z5205 u87 87) u124 124),Z1235,Z1235⟩,⟨Z2194,(R Z5815 u124 124),Z2194,Z2194⟩,⟨(R u57 Z2926 57),(R Z7003 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4662 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,Z5356,Z1471,Z1471⟩,⟨Z2351,Z6197,Z2351,Z2351⟩,⟨Z3158,(R Z7158 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4814 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,(R (R Z5485 u91 91) u124 124),Z1712,Z1712⟩,⟨Z2472,(R Z6546 u104 104),Z2472,Z2472⟩,⟨Z3531,Z7297,Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R Z6871 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,Z7503,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z7579,(R u1 Z18 1)⟩,⟨Z1082,(R Z5091 u91 91),Z1082,Z1082⟩,⟨Z1986,Z5730,Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z6913,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4039 u14 14) u78 78) u124 124),Z7743,(R Z250 u14 14)⟩,⟨Z1311,(R (R Z5248 u87 87) u106 106),Z1311,Z1311⟩,⟨Z2236,Z5958,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z7043,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4762 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1528 96),Z5397,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨(R Z3259 u128 128),(R Z7196 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4848 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1797,(R Z5529 u124 124),Z1797,Z1797⟩,⟨Z2581,Z6615,Z2581,Z2581⟩,⟨Z3587,(R Z7356 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3859,Z7627,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1118,Z5137,Z1118,Z1118⟩,⟨Z2035,(R Z5759 u106 106),Z2035,Z2035⟩,⟨Z2806,Z6938,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4244 u87 87) u124 124),Z7772,(R u4 Z339 4)⟩,⟨Z1340,(R (R Z5282 u87 87) u124 124),Z1340,Z1340⟩,⟨Z2275,Z6034,Z2275,Z2275⟩,⟨(R u57 Z3001 57),Z7091,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4781 u14 14) u78 78) u87 87) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1569 15),(R Z5430 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2429,Z6402,Z2429,Z2429⟩,⟨Z3353,Z7230,Z3353,Z3353⟩⟩,⟨⟨Z899,(R (R (R Z4866 u14 14) u78 78) u106 106),Z899,Z899⟩,⟨(R u4 Z1834 4),Z5557,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z6701,Z2639,Z2639⟩,⟨Z3674,Z7412,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R Z7667 u104 104),(R u4 Z153 4)⟩,⟨Z1182,Z5171,Z1182,Z1182⟩,⟨Z2140,(R Z5793 u124 124),Z2140,Z2140⟩,⟨(R (R u120 Z2907 120) u128 128),Z6982,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z387,Z4546,Z7809,Z387⟩,⟨(R Z1415 u32 32),(R (R Z5317 u91 91) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨(R u64 Z3070 64),Z7132,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4799 u14 14) u78 78) u91 91),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),(R (R Z5467 u91 91) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2457 64),Z6497,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3465,Z7263,Z3465,Z3465⟩⟩,⟨⟨Z970,(R (R Z4884 u14 14) u78 78),Z970,Z970⟩,⟨(R u117 Z1900 117),Z5658,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2693 120),Z6798,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3712,(R Z7474 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3996 u14 14) u78 78),Z7703,(R u68 Z174 68)⟩,⟨(R u57 Z1250 57),(R (R Z5214 u87 87) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2210,(R Z5829 u124 124),Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z7007,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z436,Z4686,Z436,Z436⟩,⟨Z1481,Z5366,Z1481,Z1481⟩,⟨Z2359,Z6213,Z2359,Z2359⟩,⟨(R u64 Z3174 64),Z7173,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4818 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1734,(R Z5492 u91 91),Z1734,Z1734⟩,⟨Z2484,Z6554,Z2484,Z2484⟩,⟨Z3543,Z7302,Z3543,Z3543⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5062 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,(R Z5708 u106 106),Z1945,Z1945⟩,⟨(R u53 Z2735 53),Z6885,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,Z7517,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,Z7586,(R u65 Z24 65)⟩,⟨Z1090,(R (R Z5099 u91 91) u124 124),Z1090,Z1090⟩,⟨Z2003,Z5737,Z2003,Z2003⟩,⟨(R u53 Z2762 53),Z6922,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4043 u14 14) u78 78),Z7749,(R Z276 u78 78)⟩,⟨Z1319,(R (R Z5258 u87 87) u106 106),Z1319,Z1319⟩,⟨Z2240,Z5974,Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z7058,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4767 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1535,(R Z5415 u124 124),Z1535,Z1535⟩,⟨(R u15 Z2411 15),Z6318,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3265 64),Z7204,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4852 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5534,Z1808,Z1808⟩,⟨Z2599,Z6634,Z2599,Z2599⟩,⟨Z3594,(R Z7364 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3864,Z7639,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1125,(R Z5145 u124 124),Z1125,Z1125⟩,⟨Z2083,(R Z5766 u106 106),Z2083,Z2083⟩,⟨(R u53 Z2820 53),Z6943,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4358 u91 91) u124 124),Z7779,(R u4 Z346 4)⟩,⟨Z1347,(R Z5287 u87 87),Z1347,Z1347⟩,⟨(R (R Z2292 u106 106) u124 124),Z6061,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),Z7103,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4785 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),(R (R Z5451 u91 91) u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2435,Z6418,Z2435,Z2435⟩,⟨Z3373,(R Z7242 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z913,(R (R Z4870 u14 14) u78 78),Z913,Z913⟩,⟨(R u68 Z1848 68),(R Z5563 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6722,Z2649,Z2649⟩,⟨Z3682,Z7434,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,Z7679,(R u68 Z162 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5185,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2151,Z5797,Z2151,Z2151⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z6988,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4562 u106 106),Z7827,(R u1 Z398 1)⟩,⟨(R u96 Z1431 96),Z5329,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2342,Z6150,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7139 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5474 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2464 64),(R Z6510 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4889 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R Z5664 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2705 120),Z6836,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3719,Z7480,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4008 u14 14) u78 78),(R Z7720 u104 104),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R (R Z5220 u87 87) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,(R Z5836 u124 124),Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z7017,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4722 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1495,(R Z5373 u106 106),Z1495,Z1495⟩,⟨Z2377,Z6222,Z2377,Z2377⟩,⟨Z3202,Z7178,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1760 u106 106),(R Z5498 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u104 104),(R Z6578 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3563,Z7321,Z3563,Z3563⟩⟩,⟨⟨Z1023,(R (R Z5070 u87 87) u124 124),Z1023,Z1023⟩,⟨Z1969,(R (R Z5714 u106 106) u124 124),Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z6896,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3775,Z7526,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,Z7593,(R u65 Z28 65)⟩,⟨Z1100,Z5107,Z1100,Z1100⟩,⟨Z2022,Z5746,Z2022,Z2022⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6927,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4047 u14 14) u78 78),(R Z7755 u104 104),(R u15 Z289 15)⟩,⟨Z1329,(R Z5266 u87 87),Z1329,Z1329⟩,⟨Z2245,Z5990,Z2245,Z2245⟩,⟨(R u57 Z2955 57),Z7068,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4772 u14 14) u78 78) u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1544,(R Z5420 u91 91),Z1544,Z1544⟩,⟨Z2415,Z6342,Z2415,Z2415⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7215,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4857 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z5540,Z1816,Z1816⟩,⟨Z2608,(R Z6658 u104 104),Z2608,Z2608⟩,⟨Z3613,(R Z7383 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,Z7649,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,(R (R Z5154 u106 106) u124 124),Z1134,Z1134⟩,⟨(R u57 Z2095 57),(R (R Z5771 u106 106) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6962,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4373,Z7787,(R u4 Z353 4)⟩,⟨Z1355,(R Z5292 u87 87),Z1355,Z1355⟩,⟨Z2316,Z6081,Z2316,Z2316⟩,⟨(R u57 Z3015 57),Z7114,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,(R (R Z4790 u14 14) u78 78),Z599,Z599⟩,⟨(R u96 Z1634 96),(R Z5455 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2444,Z6442,Z2444,Z2444⟩,⟨Z3412,Z7250,Z3412,Z3412⟩⟩,⟨⟨Z917,(R (R Z4875 u14 14) u78 78),Z917,Z917⟩,⟨(R u68 Z1860 68),Z5570,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6749,Z2662,Z2662⟩,⟨Z3689,Z7448,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z3982 u14 14) u78 78) u87 87),Z7692,(R u68 Z166 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5192,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2160,(R Z5808 u124 124),Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z6997,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4582 u106 106),(R Z7837 u104 104),(R u65 Z418 65)⟩,⟨Z1455,(R Z5337 u124 124),Z1455,Z1455⟩,⟨Z2347,Z6174,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7143,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1692 65),(R Z5480 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2468 64),Z6526,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3493,Z7287,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5673,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z6853,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,Z7492,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4018 u14 14) u78 78),Z7730,(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),(R (R Z5225 u87 87) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,Z5846,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z7024 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4753 u14 14) u78 78) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1499,(R (R Z5379 u106 106) u124 124),Z1499,Z1499⟩,⟨(R (R Z2397 u78 78) u106 106),Z6250,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),Z7183,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1764 u106 106),(R (R Z5506 u91 91) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6585,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,Z7340,Z3574,Z3574⟩⟩,⟨⟨(R u117 Z1056 117),Z5074,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1973 u104 104),Z5718,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2743 117),Z6902,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3782,Z7535,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3791,Z7561,(R u1 Z12 1)⟩,⟨(R Z1070 u87 87),Z5081,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1982,Z5725,Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z6909,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R (R Z4032 u14 14) u78 78),Z7737,Z225⟩,⟨Z1302,(R (R Z5232 u87 87) u124 124),Z1302,Z1302⟩,⟨Z2225,(R Z5867 u124 124),Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z7038,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z517,(R (R Z4759 u14 14) u78 78),Z517,Z517⟩,⟨Z1518,Z5391,Z1518,Z1518⟩,⟨Z2403,Z6276,Z2403,Z2403⟩,⟨Z3237,Z7192,Z3237,Z3237⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4844 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1787,Z5523,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6610,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3582,Z7349,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,Z7602,(R u65 Z33 65)⟩,⟨Z1114,Z5131,Z1114,Z1114⟩,⟨(R Z2028 u104 104),(R Z5755 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2787 117),Z6935,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4182,Z7763,(R (R Z333 u79 79) u87 87)⟩,⟨Z1337,(R (R Z5275 u87 87) u106 106),Z1337,Z1337⟩,⟨Z2267,Z6014,Z2267,Z2267⟩,⟨(R (R Z2998 u106 106) u124 124),Z7083,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4777 u14 14) u78 78) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1566,(R Z5426 u91 91),Z1566,Z1566⟩,⟨(R u15 Z2420 15),Z6370,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3341,Z7223,Z3341,Z3341⟩⟩,⟨⟨Z885,(R (R (R Z4862 u14 14) u78 78) u106 106),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5552,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z6679,Z2623,Z2623⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,Z7662,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,Z5165,Z1153,Z1153⟩,⟨(R u121 Z2126 121),(R (R Z5786 u106 106) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2892 120),(R Z6976 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4502 u124 124),(R Z7803 u104 104),(R u68 Z372 68)⟩,⟨Z1367,(R (R Z5310 u87 87) u124 124),Z1367,Z1367⟩,⟨Z2322,Z6114,Z2322,Z2322⟩,⟨(R u64 Z3057 64),Z7124,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4796 u14 14) u78 78) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1643 96),(R Z5462 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2453 u79 79),Z6481,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3462,Z7260,Z3462,Z3462⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4881 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1885 53),Z5586,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,Z6776,Z2669,Z2669⟩,⟨Z3707,Z7457,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z3990 u14 14) u78 78) u91 91),Z7700,(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R (R Z5211 u87 87) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z5816,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z7004,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R Z5363 u106 106),Z1472,Z1472⟩,⟨Z2353,Z6202,Z2353,Z2353⟩,⟨(R u64 Z3170 64),(R Z7160 u104 104),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4815 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1720,(R Z5486 u91 91),Z1720,Z1720⟩,⟨(R u64 Z2473 64),Z6549,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3538,Z7298,Z3538,Z3538⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4903 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z5691,Z1939,Z1939⟩,⟨(R u53 Z2729 53),Z6875,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,Z7509,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7580,(R u65 Z20 65)⟩,⟨Z1084,(R Z5093 u91 91),Z1084,Z1084⟩,⟨Z1995,Z5731,Z1995,Z1995⟩,⟨(R u53 Z2759 53),Z6914,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,(R (R (R Z4040 u14 14) u78 78) u124 124),Z7744,Z264⟩,⟨Z1313,(R (R Z5255 u87 87) u124 124),Z1313,Z1313⟩,⟨Z2237,Z5962,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7044,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4763 u14 14) u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1530 96),Z5398,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u15 Z2408 15),Z6298,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3260 u128 128),Z7197,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,Z5530,Z1799,Z1799⟩,⟨Z2582,Z6618,Z2582,Z2582⟩,⟨Z3589,Z7357,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3860,Z7633,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1119,(R Z5138 u106 106),Z1119,Z1119⟩,⟨Z2052,(R Z5760 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2817 53),(R Z6940 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4246 u87 87),Z7773,(R u4 Z340 4)⟩,⟨Z1342,(R Z5283 u87 87),Z1342,Z1342⟩,⟨(R (R Z2289 u106 106) u124 124),Z6038,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),Z7096,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4782 u14 14) u78 78) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1570 15),(R (R Z5444 u91 91) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2430,Z6406,Z2430,Z2430⟩,⟨Z3355,Z7235,Z3355,Z3355⟩⟩,⟨⟨Z901,(R (R (R Z4867 u14 14) u78 78) u106 106),Z901,Z901⟩,⟨(R u4 Z1836 4),Z5558,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2645,Z6714,Z2645,Z2645⟩,⟨Z3675,Z7414,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,Z7670,(R u4 Z158 4)⟩,⟨(R Z1203 u32 32),Z5172,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,Z5794,Z2145,Z2145⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6983,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4547,Z7812,(R u1 Z389 1)⟩,⟨Z1418,(R Z5319 u91 91),Z1418,Z1418⟩,⟨Z2330,Z6134,Z2330,Z2330⟩,⟨(R u64 Z3071 64),Z7133,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4801 u14 14) u78 78) u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5470 u91 91) u106 106) u124 124),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2459,Z6498,Z2459,Z2459⟩,⟨Z3467,Z7268,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4886 u14 14) u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R Z5660 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2698 120),Z6826,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3713,(R Z7475 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4002 u14 14) u78 78),Z7707,Z175⟩,⟨(R u57 Z1251 57),(R (R Z5215 u87 87) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,⟨(R u121 Z2931 121),Z7011,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z440,(R Z4698 u124 124),Z440,Z440⟩,⟨Z1485,(R Z5370 u124 124),Z1485,Z1485⟩,⟨Z2360,Z6214,Z2360,Z2360⟩,⟨Z3178,Z7175,Z3178,Z3178⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4819 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1739,(R Z5493 u91 91),Z1739,Z1739⟩,⟨Z2487,Z6558,Z2487,Z2487⟩,⟨Z3546,Z7303,Z3546,Z3546⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5064 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,(R Z5709 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z6886,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,Z7518,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,Z7588,(R u65 Z25 65)⟩,⟨Z1093,(R Z5100 u91 91),Z1093,Z1093⟩,⟨Z2014,Z5741,Z2014,Z2014⟩,⟨(R u53 Z2763 53),Z6923,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4044 u14 14) u78 78),Z7750,(R Z279 u78 78)⟩,⟨Z1325,(R Z5260 u87 87),Z1325,Z1325⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨(R u57 Z2952 57),(R Z7062 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1537 96),(R Z5416 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2412,(R Z6326 u104 104),Z2412,Z2412⟩,⟨(R u64 Z3267 64),Z7205,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4853 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,Z5535,Z1813,Z1813⟩,⟨Z2601,Z6638,Z2601,Z2601⟩,⟨Z3595,Z7365,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,Z7640,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1126,Z5146,Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R Z5767 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2821 53),Z6949,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4361 u91 91),(R Z7782 u104 104),(R u4 Z347 4)⟩,⟨Z1349,(R (R Z5289 u87 87) u124 124),Z1349,Z1349⟩,⟨(R (R Z2294 u106 106) u124 124),Z6062,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3012 57),Z7107,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4787 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),(R Z5452 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2438,(R Z6426 u104 104),Z2438,Z2438⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨Z914,(R (R Z4871 u14 14) u78 78),Z914,Z914⟩,⟨(R u68 Z1853 68),Z5564,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6728,Z2658,Z2658⟩,⟨Z3683,Z7435,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3892,Z7682,(R u68 Z163 68)⟩,⟨(R u96 Z1219 96),Z5186,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2154,(R Z5799 u124 124),Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z6989,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4563 u106 106),Z7828,(R u1 Z401 1)⟩,⟨(R u96 Z1432 96),Z5331,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2344,Z6154,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7140,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5475 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2465,Z6513,Z2465,Z2465⟩,⟨Z3475,(R Z7280 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),(R Z5665 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2716 u124 124),Z6845,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3721,Z7483,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7723,(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R (R Z5221 u87 87) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,Z5837,Z2216,Z2216⟩,⟨(R u121 Z2935 121),Z7018,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z464,(R Z4727 u124 124),Z464,Z464⟩,⟨Z1496,(R Z5374 u106 106),Z1496,Z1496⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨Z3203,Z7179,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4824 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1761,(R (R Z5500 u91 91) u124 124),Z1761,Z1761⟩,⟨(R (R Z2504 u104 104) u128 128),Z6581,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3566,Z7329,Z3566,Z3566⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5071 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1970,(R Z5715 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z6897,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3776,Z7527,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,Z7594,(R u65 Z29 65)⟩,⟨Z1101,Z5108,Z1101,Z1101⟩,⟨Z2023,(R Z5750 u124 124),Z2023,Z2023⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6928,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4048 u14 14) u78 78),(R Z7756 u104 104),(R u15 Z301 15)⟩,⟨Z1330,(R Z5267 u87 87),Z1330,Z1330⟩,⟨Z2248,Z5998,Z2248,Z2248⟩,⟨(R u57 Z2956 57),Z7071,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4773 u14 14) u78 78) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1551 u78 78),(R Z5422 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2416 15),Z6350,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3317,Z7216,Z3317,Z3317⟩⟩,⟨⟨Z859,(R (R Z4858 u14 14) u78 78),Z859,Z859⟩,⟨Z1817,Z5541,Z1817,Z1817⟩,⟨Z2609,(R Z6662 u104 104),Z2609,Z2609⟩,⟨Z3620,(R Z7385 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,Z7656,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z5158,Z1135,Z1135⟩,⟨(R u57 Z2102 57),(R Z5772 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6966,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4375,Z7788,(R u68 Z361 68)⟩,⟨Z1358,(R Z5296 u87 87),Z1358,Z1358⟩,⟨Z2318,Z6086,Z2318,Z2318⟩,⟨(R u121 Z3036 121),Z7118,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4791 u14 14) u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 Z1635 96),(R Z5456 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2449 u79 79),Z6450,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3413,Z7252,Z3413,Z3413⟩⟩,⟨⟨Z935,(R (R Z4876 u14 14) u78 78),Z935,Z935⟩,⟨(R u68 Z1864 68),Z5571,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z6751,Z2663,Z2663⟩,⟨Z3690,Z7449,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3984 u14 14) u78 78) u87 87),Z7693,(R u68 Z167 68)⟩,⟨(R u120 Z1224 120),(R Z5194 u87 87),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,Z5809,Z2161,Z2161⟩,⟨(R u57 Z2921 57),Z6998,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4586 u106 106),Z7843,(R u65 Z421 65)⟩,⟨Z1458,Z5338,Z1458,Z1458⟩,⟨Z2348,Z6182,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7148,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1694 65),(R Z5481 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,Z6534,Z2469,Z2469⟩,⟨Z3498,Z7290,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4896 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5677 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6858,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,Z7493,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4020 u14 14) u78 78),Z7733,(R u65 Z213 65)⟩,⟨Z1288,(R Z5226 u87 87),Z1288,Z1288⟩,⟨Z2221,(R Z5851 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z7028,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4754 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1500,(R Z5380 u106 106),Z1500,Z1500⟩,⟨(R (R Z2399 u78 78) u106 106),Z6254,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z7184,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4840 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R (R Z5507 u91 91) u124 124),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6592,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7343,Z3575,Z3575⟩⟩,⟨⟨(R u117 Z1058 117),Z5077,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u104 104),Z5720,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2744 117),Z6905,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3784,Z7536,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32199 ok32199)

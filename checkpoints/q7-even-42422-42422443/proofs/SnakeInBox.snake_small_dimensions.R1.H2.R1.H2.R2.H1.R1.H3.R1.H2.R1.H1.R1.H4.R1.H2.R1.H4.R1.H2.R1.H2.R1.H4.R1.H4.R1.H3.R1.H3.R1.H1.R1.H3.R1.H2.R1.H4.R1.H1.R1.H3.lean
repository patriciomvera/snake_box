import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s31300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 981902372551442460) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 9298140915524447191126) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1153024868229808142) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 9371972904725949218860) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 124804099981326) (lf 14698537163) (lf 14698537163)) (node (lf 1958119) (lf 792721501656055840) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 1008905281637974068) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 126455917625396) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 1022425978070679588) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 140750239809598) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 1135032459349426276) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 8265123241897275113548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 1044959922616074328) (lf 53332690034775) (lf 53332690034775)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 125352379449372) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 9371954915616207143002) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007725) (lf 693635712783958036) (lf 1007725) (lf 1007725))) (node (node (lf 81000834017446539126980612) (lf 229381) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 113261375242286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 140754333892628) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248886961) (lf 140748226543648) (lf 17248886961) (lf 17248886961))) (node (node (lf 1237015) (lf 13690830855) (lf 1237015) (lf 1237015)) (node (lf 134702859493557) (lf 9371954894725486215220) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 1022420481317765168) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072827)) (node (node (lf 1946329101) (lf 1135001672419213340) (lf 1946329101) (lf 1946329101)) (node (lf 8389107757) (lf 138552290541646) (lf 8389107757) (lf 8389107757)) (node (lf 53332690018385) (lf 666609716973174796) (lf 53332690018385) (lf 53332690018385)) (lf 3195163))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 8043591158634331406380) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1153022669609173012) (lf 1958091) (lf 1958091))) (node (node (lf 11745222795) (lf 138546786828295) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221903) (lf 9371909855430677545006) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 1022408385213284378) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 1153022671488221232) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 15033171973) (lf 5972893719) (lf 5972893719)) (node (lf 16577405079) (lf 9371909862027747311674) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882121) (lf 140754334187576) (lf 66526426882121) (lf 66526426882121)) (lf 14093884496544902398014)) (node (node (lf 104464343285902) (lf 12482723868) (lf 104464343285902) (lf 104464343285902)) (node (lf 8523341883) (lf 9371972923417646891086) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214162190496) (lf 1153009474932572172) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3375405))) (node (node (node (lf 1253511) (lf 3539315) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 125355869110316) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 2072813) (lf 720660609083113498) (lf 2072813) (lf 2072813))) (node (node (lf 10805715087) (lf 918829990421299246) (lf 10805715087) (lf 10805715087)) (node (lf 11879702701) (lf 8043618184630142189620) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502259728) (lf 1130506871300915232) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 1153025970560024632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 117656670634070) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 927853681478058060) (lf 12416622745) (lf 12416622745)) (node (lf 137453652033738) (lf 1022435875822960708) (lf 137453652033738) (lf 137453652033738)) (lf 3326211)) (node (node (lf 11476983971) (lf 963883575726948380) (lf 11476983971) (lf 11476983971)) (node (lf 4228259873) (lf 126458870415456) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 882782499087351820) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 1144031961552699420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9371954913417183887446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1153035863346249742) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 9372080991117006307372) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 1022399588717477908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718439) (lf 1153022670414479392) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 1135006071070359604) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8043744285419708792884) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1044959919126413348) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 1153035867104346182) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025429) (lf 138547391594616) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 9298167931624653324364) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701911) (lf 140753059471464) (lf 69825498701911) (lf 69825498701911)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1135033558256893980) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9371972930014716657754) (lf 118211393167559) (lf 118211393167559)) (node (lf 909387) (lf 6789122476433113088020) (lf 909387) (lf 909387))) (node (node (lf 112711552868493) (lf 117656804573212) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994343) (lf 9298086850338686091310) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1022408384944848918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153052362330144944) (lf 7969840206738331500580) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1252047976952643590) (lf 963883579015348302) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 6936804533563976614036) (lf 8265069188806141919290) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1022431476434206768) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 10805797007) (lf 1144009971319816220) (lf 10805797007) (lf 10805797007)) (node (lf 68723570745373) (lf 8412679181188222074958) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510288929) (lf 6936651388628737638412) (lf 6510288929) (lf 6510288929)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 9371783753541599313964) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 855765299369590804) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 837764097616855084) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 9298140893534214635566) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 1130506870898262042) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 1153025970023153712) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 15301910628) (lf 3825475609) (lf 3825475609)) (node (lf 855785096216887446) (lf 8486511182484352008250) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622509769) (lf 124807186989116) (lf 123709622509769) (lf 123709622509769)) (lf 9445881521099734106302)) (node (node (lf 6509830173) (lf 102262634922012) (lf 6509830173) (lf 6509830173)) (node (lf 1564859) (lf 125358687682646) (lf 1564859) (lf 1564859)) (node (lf 843875) (lf 1153018271025725452) (lf 843875) (lf 843875)) (lf 3457327))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 139649520484396) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1044959917515800588) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 1153018271965249562) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 963865986829303854) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 112162266251316) (lf 11879686289) (lf 11879686289)) (node (lf 114912858316945) (lf 1022431475360464928) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131061) (lf 1153025970828460092) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738724379) (lf 1026940568519524359) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665770) (lf 119860458373196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020317460381850) (lf 140754334285892) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 55528894341157) (lf 1035941170838618140) (lf 55528894341157) (lf 55528894341157)) (node (lf 3825606689) (lf 126459138850916) (lf 3825606689) (lf 3825606689)) (node (lf 9003074083391570215076) (lf 140746884366348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 119854821228572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 9371972927815693402198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659625) (lf 1153049057485979662) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624270987) (lf 94560953008133) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 102266258800686) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448837) (lf 1022413882368851988) (lf 5436448837) (lf 5436448837)) (node (lf 17114718383) (lf 1153024869437767712) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 963872583899070522) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 8265123228703135580212) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1022420480646676518) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 1153040265822011472) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4093878299) (lf 810742494416699420) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 1144026463994839116) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451407) (lf 5682263784414951669772) (lf 69825364451407) (lf 69825364451407)) (lf 3326229))) (node (node (node (lf 172037) (lf 3244383) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 1144052852273938460) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1144034160576233562) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 8560009907512451268628) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891447050372) (lf 125353251864604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 125356003328046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 1022431474689376278) (lf 1695823) (lf 1695823)) (node (lf 1153051262549885104) (lf 140748494979108) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1237139) (lf 1035941173053407310) (lf 1237139) (lf 1237139)) (node (lf 9002857884217955877012) (lf 123157785346106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 140752723509296) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153060609606975724)) (node (node (lf 12819112079) (lf 1008905279020367900) (lf 12819112079) (lf 12819112079)) (node (lf 139100905971885) (lf 9371909873022863589454) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345441489) (lf 1153006176397639692) (lf 141302345441489) (lf 141302345441489)) (lf 3195173))) (node (node (node (lf 139269) (lf 3391851) (lf 139269) (lf 139269)) (node (lf 15637881001) (lf 918828890037256236) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 140747421237268) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 1008900883457245228) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 9371954891426951331886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 1022435873004388378) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 972874282844225584) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 983047) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974287171734) (lf 8486529196882861523002) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123159866687640) (lf 1022424880303865918) (lf 123159866687640) (lf 123159866687640)) (lf 141304359002337)) (node (node (lf 15100813465) (lf 963882476215304220) (lf 15100813465) (lf 15100813465)) (node (lf 1564847) (lf 139652339056726) (lf 1564847) (lf 1564847)) (node (lf 1859779) (lf 7010609501709550452748) (lf 1859779) (lf 1859779)) (lf 3473717))) (node (node (node (lf 1384593) (lf 3539321) (lf 1384593) (lf 1384593)) (node (lf 26941055131661) (lf 9371909854331165917228) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214723) (lf 1022407284896333838) (lf 5302214723) (lf 5302214723)) (node (lf 15906480301) (lf 846761398649716762) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 837768495663366196) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 113261777895476) (lf 3557187619) (lf 3557187619)) (node (lf 14027448465) (lf 140752723378208) (lf 14027448465) (lf 14027448465)) (node (lf 16980549861) (lf 972880879913992252) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426366930954) (lf 1026943869403299936) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 94905178124557991190806554) (lf 13691191372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389353549) (lf 1044959921408114758) (lf 8389353549) (lf 8389353549)) (lf 3260681)) (node (node (lf 88255274414894044227608580) (lf 14362001436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1441185969377509408) (lf 15436021862) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798886) (lf 6936669404126758780942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 1035951066443415580) (lf 11745435815) (lf 11745435815)) (node (lf 1026932878649892996) (lf 9372081014206750490710) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241449) (lf 1153003977911222292) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 98965106622492) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 8043699246124900122670) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315496973) (lf 1022425976996937748) (lf 7315496973) (lf 7315496973)) (node (lf 17248936113) (lf 936836689732173856) (lf 17248936113) (lf 17248936113))) (node (node (lf 83572884127876) (lf 1135009369739460666) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593222676) (lf 8412724202890844700724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641372183) (lf 1022431475763118118) (lf 52232641372183) (lf 52232641372183)) (lf 1024123)) (node (node (lf 33537319477261) (lf 981879282806915100) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094074925) (lf 123159127523406) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 6789068428839538032652) (lf 1843297) (lf 1843297)) (lf 3277079))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 8412499018511429255212) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 1035951067651424352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 6936723450620822208532) (lf 1941707) (lf 1941707))) (node (node (lf 9961448974183116652550) (lf 8926461980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 139649654702126) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104501263) (lf 140754333909014) (lf 52232104501263) (lf 52232104501263)) (node (lf 974947) (lf 855775194974240806) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (node (lf 12819308695) (lf 138550948364346) (lf 12819308695) (lf 12819308695)) (node (lf 1108004270018969750) (lf 1022431476971077688) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1139548161054703804)) (node (node (lf 12819030159) (lf 1135006070465789980) (lf 12819030159) (lf 12819030159)) (node (lf 138551150198956) (lf 8486511193479468286030) (lf 138551150198956) (lf 138551150198956)) (node (lf 140752589619408) (lf 6936696424625011425292) (lf 140752589619408) (lf 140752589619408)) (lf 3211559))) (node (node (node (lf 598041) (lf 3482023) (lf 598041) (lf 598041)) (node (lf 3959808043) (lf 8265069181109560524844) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 1022418279878557708) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 1153022669743390742) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 1135001673023848492) (lf 3288604689) (lf 3288604689)) (node (lf 3288719405) (lf 1135002771931463726) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1022408385615937568) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 7969840217733447778360) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 17046757502) (lf 12416393365) (lf 12416393365)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 140752723623998) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 2617548835) (lf 112158239719452) (lf 2617548835) (lf 2617548835)) (node (lf 4228358193) (lf 14630715482) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 1153024868095590412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955))) (node (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 9298140892434703007788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1022424877082640398) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 140747823890458) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 15101206729) (lf 1022418281489170468) (lf 15101206729) (lf 15101206729)) (node (lf 8523817079) (lf 891817186132803646) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111115) (lf 1144037459715145824) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8265105227498765598796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510190621) (lf 1044959922079203408) (lf 6510190621) (lf 6510190621)) (lf 3195149)) (node (node (lf 125905692565667) (lf 15435874332) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 17046683768) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394310) (lf 792711606051405838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 1008923970718318620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 9371927891819419615318) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 855762000834707470) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 9371981911925203976236) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1044959917650018318) (lf 13893197963) (lf 13893197963)) (node (lf 2089199) (lf 1153018272367902752) (lf 2089199) (lf 2089199))) (node (node (lf 14161191059) (lf 1026919680013271092) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 12080578612) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 1022431475628900388) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 936856480941473860) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477275) (lf 1144039658134208519) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 981896877006602316) (lf 1548349) (lf 1548349)) (node (lf 53332690034767) (lf 140752723837016) (lf 53332690034767) (lf 53332690034767)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1135032458745249820) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 8486529214475047567450) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 1153006176934510612) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 1089564) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 7896134300734210031662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1022401787874983958) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638077617) (lf 6936768495413189017636) (lf 15638077617) (lf 15638077617))) (node (node (lf 1252013892092182534) (lf 112159112495180) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1022421580829409328) (lf 119311441748167) (lf 119311441748167)) (lf 2089211)) (node (node (lf 4093878293) (lf 1144008871808172060) (lf 4093878293) (lf 4093878293)) (node (lf 8389107741) (lf 139651802185806) (lf 8389107741) (lf 8389107741)) (node (lf 53332690018337) (lf 8559955859918876213260) (lf 53332690018337) (lf 53332690018337)) (lf 3244315))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 8264952087519248678956) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1144039658134372452) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 7674692292762348781588) (lf 1958059) (lf 1958059))) (node (node (lf 13892706443) (lf 139647037456412) (lf 13892706443) (lf 13892706443)) (node (lf 105015105904783) (lf 8265123225404600696878) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 1022413882771505178) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 7010609521500759752752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 15033475168) (lf 2214797333) (lf 2214797333)) (node (lf 12013854871) (lf 981886981401952314) (lf 12013854871) (lf 12013854871)) (node (lf 66526426882073) (lf 1022424880169648188) (lf 66526426882073) (lf 66526426882073)) (lf 14093884496544365527102)) (node (node (lf 104463940632718) (lf 981886979388424220) (lf 104463940632718) (lf 104463940632718)) (node (lf 8523341871) (lf 9372081009808703979598) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214162190496) (lf 6789140486433576091660) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3457325))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 126455380754476) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 1022431474018287628) (lf 15638012101) (lf 15638012101)) (node (lf 1941709) (lf 1153009475872096282) (lf 1941709) (lf 1941709))) (node (node (lf 11879456911) (lf 927837189676056622) (lf 11879456911) (lf 11879456911)) (node (lf 11879702697) (lf 8264979113515059462196) (lf 11879702697) (lf 11879702697)) (node (lf 12396644407632368042000) (lf 1022421579755667488) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 972878680890736696) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1144031962157006934) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 9298086866831360507980) (lf 101716906541208) (lf 101716906541208)) (node (lf 137453652033690) (lf 124807723860036) (lf 137453652033690) (lf 137453652033690)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 981897974504865820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 15033368672) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229092) (lf 936825694615896076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375425)))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 8412526040113757855876) (lf 1008926169741606940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940561512800755716) (lf 8486529212276024311894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282128667113555558440) (lf 972855591146553358) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 98967723868206) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1022401787740766228) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7674692299359418548256) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 927843786880041018) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 8265105214304626065460) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 140754334023716) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 972886377472131142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378261) (lf 138547525812344) (lf 1946378261) (lf 1946378261)) (node (lf 8389107771) (lf 9371972922318135263308) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701903) (lf 140754334580840) (lf 69825498701903) (lf 69825498701903)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 1144040757645852700) (lf 2751782949) (lf 2751782949)) (node (lf 127007486189767) (lf 1035947769116541018) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 6936696429023057936404) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 119852807454725) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 117659421818926) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 1022413882503069718) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1071986469257216176) (lf 846766896207855652) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 118207768879251) (lf 981897977524863054) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 9371873833230728282170) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1022435874480783408) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347516)) (node (node (lf 12819112091) (lf 837768490630152220) (lf 12819112091) (lf 12819112091)) (node (lf 103916399665325) (lf 8486466157483194499150) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510223393) (lf 5903651734897633214476) (lf 6510223393) (lf 6510223393)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3211625) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 112161729380396) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 1153025968144105492) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 918828890909671468) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 9371927869829187059758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 1022421579353014298) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 1153029268558086192) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 15301927012) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270054) (lf 1008908579166224442) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622509721) (lf 1044959920737026108) (lf 123709622509721) (lf 123709622509721)) (lf 1153061709118619838)) (node (node (lf 6509830169) (lf 1135009369000722460) (lf 6509830169) (lf 6509830169)) (node (lf 17114325179) (lf 126458199326806) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 6936804511016068513804) (lf 811075) (lf 811075)) (lf 3309873))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 8043744281021662281772) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 140752723214348) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 6936804518712649908250) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 1026916381478387758) (lf 14026940557) (lf 14026940557)) (node (lf 797232803100295312) (lf 8043699249423435006004) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448521) (lf 1022435873407041568) (lf 14027448521) (lf 14027448521)) (node (lf 8389566565) (lf 1153029269363392572) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707979) (lf 1135026961791287386) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 123158993305676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305357) (lf 1022431477910601798) (lf 6510305357) (lf 6510305357)) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 113257751363612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969646010416) (lf 15301804132) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892455) (lf 6936642382528994508814) (lf 1892455) (lf 1892455)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 1135026961187029020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 9298194958719975735382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 5903633724897170210836) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 94566925828124) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 8264979110216524578862) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1022418280415428628) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 855771896439357472) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 1026922978548154426) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93091568025198314593337380) (lf 981883682867068980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 1022421580158320678) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 140751447769168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888187405) (lf 837764092583575580) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 9372081008709192351820) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418639) (lf 5903624713299868942348) (lf 69825364418639) (lf 69825364418639)) (lf 3162391))) (node (node (node (lf 303109) (lf 3277151) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 7600842279266732589100) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 9372081016405773746266) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 1153009475469443092) (lf 1958125) (lf 1958125))) (node (node (lf 918828891648401540) (lf 125353386082332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 126455514972206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784583) (lf 1022435872735952918) (lf 52232238784583) (lf 52232238784583)) (node (lf 974965) (lf 792724800190939174) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 113258624122958) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424645268) (lf 125356808634426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 140754334122032) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445872513900345131196)) (node (node (lf 10403111055) (lf 1026919677798285340) (lf 10403111055) (lf 10403111055)) (node (lf 103916332548268) (lf 8265123242996786741326) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709622460577) (lf 6125039685380314759180) (lf 123709622460577) (lf 123709622460577)) (lf 3260709))) (node (node (node (lf 204817) (lf 3457387) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 9371864818334892130348) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 6936669408524805292054) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 1026915281966759980) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 8486529190285791756334) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416656526) (lf 124804905287706) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023635) (lf 1153040263674527792) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 16912523388) (lf 12416393367) (lf 12416393367)) (node (lf 1107989973884518550) (lf 9371972912422530613306) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311374549144) (lf 1022431477373730878) (lf 119311374549144) (lf 119311374549144)) (lf 17249067233)) (node (node (lf 15100813457) (lf 981896874993221660) (lf 15100813457) (lf 15100813457)) (node (lf 17114325167) (lf 123159932829786) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 7674692288364302270476) (lf 1859747) (lf 1859747)) (lf 3277113))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 8265123224305089069100) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 1022408384407977998) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 1153024869035114522) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 918833288956182580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840803) (lf 7896134304032744914996) (lf 3959840803) (lf 3959840803)) (node (lf 14027432137) (lf 140754333990944) (lf 14027432137) (lf 14027432137)) (node (lf 16980549813) (lf 1153040264479834172) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627475) (lf 1035951068658057312) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 138552156323916) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107537437) (lf 140752723689542) (lf 6107537437) (lf 6107537437)) (lf 3293449)) (node (node (lf 95119098552483) (lf 14630469660) (lf 95119098552483) (lf 95119098552483)) (node (lf 1441184869865881632) (lf 138553901154406) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108203214782563297027211302) (lf 1153011674090078222) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 123153356161052) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 5903651739295679725588) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217805837) (lf 102263507337244) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 8265060175009817395246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 1022431474555158548) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919761) (lf 1153035864554209312) (lf 17248919761) (lf 17248919761))) (node (node (lf 810731505810817156) (lf 927853682484691020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 8486511179185817124916) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 124805710594086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1040507)) (node (node (lf 2214830093) (lf 1008900880973791260) (lf 2214830093) (lf 2214830093)) (node (lf 4094074909) (lf 125358150811726) (lf 4094074909) (lf 4094074909)) (node (lf 6510338137) (lf 6936642381429482881036) (lf 6510338137) (lf 6510338137)) (lf 3293463))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 8486285994806401679404) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 9371981940512506298464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 6936768486617095995412) (lf 1941675) (lf 1941675))) (node (node (lf 9961593089371192508422) (lf 9060679708) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524477583) (lf 8043744282121173909550) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 1022405086678351898) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974931) (lf 1153025969352065062) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 14630469637) (lf 1677910037) (lf 1677910037)) (node (lf 16577454265) (lf 139650460008506) (lf 16577454265) (lf 16577454265)) (node (lf 1108003719927611542) (lf 1022435875017654328) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089087)) (node (node (lf 855771900466610318) (lf 1144013269854748700) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 138551150149804) (lf 9298167932724164952142) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709555343520) (lf 7674566187574735667212) (lf 123709555343520) (lf 123709555343520)) (lf 3227943))) (node (node (node (lf 79791760605869320014184452) (lf 3359091) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 1022420478901846028) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 1153024868766679062) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 1144008872278605868) (lf 5436088337) (lf 5436088337)) (node (lf 3288719401) (lf 1144009971320422446) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 1022413883174158368) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 846777891324133432) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 981902375571374166) (lf 14563877013) (lf 14563877013)) (node (lf 8120639513) (lf 113263388508236) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 140754334236734) (lf 6376087579) (lf 6376087579)) (lf 3187075)) (node (node (lf 11208532131) (lf 1135019264605519900) (lf 11208532131) (lf 11208532131)) (node (lf 4228358177) (lf 138553095848026) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076771388835266596) (lf 7969849200743446724620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723))) (node (node (node (lf 7379454317793767374980) (lf 3416479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 9371927868729675431980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1022425976594284558) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 6789140497428692369440) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127763) (lf 12080021511) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (node (lf 15101206673) (lf 1022420480512458788) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 936853182406590526) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 1035953267547095140) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 8486466156383682871372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402653) (lf 140752723771472) (lf 8389402653) (lf 8389402653)) (lf 3244301)) (node (node (lf 125906229436579) (lf 983068) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 139654889193596) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1153018271159943182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 117655797940252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8486511197877514797142) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 1153025967741452302) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 1135001672419835948) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 140752723230734) (lf 14698504387) (lf 14698504387)) (node (lf 1958095) (lf 6936804522011184791584) (lf 1958095) (lf 1958095))) (node (node (lf 10403111059) (lf 1035926879268028468) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 138550545711156) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1022435873675477028) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 140750642462788) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214830107) (lf 126452763656294) (lf 2214830107) (lf 2214830107)) (node (lf 4094124085) (lf 9298140910026889052236) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701915) (lf 127558583386206) (lf 69825498701915) (lf 69825498701915)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 1144039658134208540) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1026940569861783642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 6051252713483388846100) (lf 892971) (lf 892971))) (node (node (lf 95117487743115) (lf 229383) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 8043708253324154880046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697860) (lf 1022405086409916438) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248690353) (lf 7010555471708161441828) (lf 17248690353) (lf 17248690353))) (node (node (lf 10256777027746147745798) (lf 112159246712908) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 112162668904506) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1022424879364341808) (lf 119311441748119) (lf 119311441748119)) (lf 2056411)) (node (node (lf 4093878285) (lf 11677319196) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 8043744299713359953998) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332689952801) (lf 1153002877862707212) (lf 53332689952801) (lf 53332689952801)) (lf 3277083))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 102266124582956) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 9372081021903331885156) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 846758100114833428) (lf 1859787) (lf 1859787))) (node (node (lf 13892968591) (lf 783720902088310828) (lf 13892968591) (lf 13892968591)) (node (lf 105015105872015) (lf 8412697177994545545262) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 1022418280818081818) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 1153024870511509552) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 15033171975) (lf 3825410069) (lf 3825410069)) (node (lf 12819161239) (lf 9298140900131284402234) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769417) (lf 1022425979681292348) (lf 66526963769417) (lf 66526963769417)) (lf 115457101795695841518534718)) (node (node (lf 1318945) (lf 1008908577555300380) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 119861129461846) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 6936714439023520940044) (lf 1859683) (lf 1859683)) (lf 3522861))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 11543707692) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 1022435872064864268) (lf 14564335817) (lf 14564335817)) (node (lf 1941677) (lf 6936723453919357091866) (lf 1941677) (lf 1941677))) (node (node (lf 14026940559) (lf 11678031918) (lf 14026940559) (lf 14026940559)) (node (lf 11879702673) (lf 9297996781644673400884) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 1022424878290599968) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389599349) (lf 140749837156408) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437539397651) (lf 1008926172224684122) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 9371873843126332932172) (lf 1531963) (lf 1531963)) (node (lf 137453651968154) (lf 1044959921273897028) (lf 137453651968154) (lf 137453651968154)) (lf 3514795)) (node (node (lf 1351717) (lf 1008919572671741980) (lf 1351717) (lf 1351717)) (node (lf 4094107681) (lf 138553498501216) (lf 4094107681) (lf 4094107681)) (node (lf 8707908163813707907236) (lf 1153035863212032012) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1026940568519524380) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1026938370838528086) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196222757233557544) (lf 1153040261392826382) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 8264952088618760306734) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1022405086275698708) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7969840204539308245024) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 12483338298) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 9298122882434240004148) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 1022413883576811558) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 140750776680518) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 139646433427463) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 9371981929517390020684) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938767) (lf 5903597691702104670220) (lf 52232909938767) (lf 52232909938767)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 138546787581980) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 9298194960918998990938) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 7674566191972782178324) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 119852807454727) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994319) (lf 119858445107246) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 1022424877619511318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153052362329948336) (lf 1153024869706203172) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1253527) (lf 1008919575289135182) (lf 1253527) (lf 1253527)) (node (lf 9002857885867424759956) (lf 117660227125306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 124806381682736) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719037)) (node (node (lf 10805764239) (lf 12080021532) (lf 10805764239) (lf 10805764239)) (node (lf 139100906021045) (lf 963883578008715342) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 6789095450437302304780) (lf 53332287299617) (lf 53332287299617)) (lf 3277089))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 7896125292435443646508) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1153035863748902932) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 11543814188) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1008901982096457774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416656582) (lf 1022424877887946778) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007219) (lf 1153030368069730352) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 15436128358) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270038) (lf 9298167921729048674362) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159866687688) (lf 140752723607612) (lf 123159866687688) (lf 123159866687688)) (lf 1148555360443678910)) (node (node (lf 6509830161) (lf 1144016568389681180) (lf 6509830161) (lf 6509830161)) (node (lf 12819325103) (lf 14362280022) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 828739303558807564) (lf 1876195) (lf 1876195)) (lf 3375413))) (node (node (node (lf 1646725) (lf 3473785) (lf 1646725) (lf 1646725)) (node (lf 6862972516324592599178) (lf 8265105209906579554348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 1022399588314824718) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 1153022670011826202) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 95665565057031) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8265060178308352278580) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 124805307940896) (lf 15101206735) (lf 15101206735)) (node (lf 8389566517) (lf 1153030368875036732) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404368996933625331722) (lf 1135026961925505114) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178124558541550600218) (lf 125358016593996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402715) (lf 1022435875957178438) (lf 8389402715) (lf 8389402715)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 1135020364117164060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969646010400) (lf 138553766936676) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731273252903) (lf 1153002877996924942) (lf 57731273252903) (lf 57731273252903)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1144034160575987740) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026930679425286276) (lf 1135024762164019286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257833) (lf 6789077440436839301140) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 95666437472284) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 112161863598126) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 1022420479438716948) (lf 5436448781) (lf 5436448781)) (node (lf 17248936169) (lf 1153025968949411872) (lf 17248936169) (lf 17248936169))) (node (node (lf 10182836929063844724740) (lf 102263507845178) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 9298140896832749518900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775720983) (lf 1022424878693253158) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 140751984640088) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477269) (lf 11543085084) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 117661569302606) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913153249393756520526) (lf 6051198665889813790732) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3211543))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 8043564137036567134252) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 8486529217773582450784) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 6789140490831622602772) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 126450682527751) (lf 1171471) (lf 1171471)) (node (lf 97318524510375) (lf 11677925422) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 124804636852246) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 1153018272770555942) (lf 958547) (lf 958547))) (node (node (lf 14429642899) (lf 1135020364855738446) (lf 14429642899) (lf 14429642899)) (node (lf 12819308723) (lf 126456320278586) (lf 12819308723) (lf 12819308723)) (node (lf 1108004270019068054) (lf 1022420481854636088) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153060609606975676)) (node (node (lf 12819062935) (lf 1035926877187244060) (lf 12819062935) (lf 12819062935)) (node (lf 1135011022429913260) (lf 9298140911126400680014) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345441441) (lf 6493974566855176880140) (lf 141302345441441) (lf 141302345441441)) (lf 3309861))) (node (node (node (lf 335889) (lf 3506539) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 113261241024556) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 6789122477532624715798) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 1035922481221517356) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 9371972905825460846638) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416623758) (lf 1044959918455324698) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023603) (lf 140749300285488) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 16912539772) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 1135009369001230394) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 104460249186366) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17249050849)) (node (node (lf 123156108083344) (lf 1026932871938015260) (lf 123156108083344) (lf 123156108083344)) (node (lf 2089151) (lf 125358956118106) (lf 2089151) (lf 2089151)) (node (lf 57731139018789) (lf 7969840193544191967244) (lf 57731139018789) (lf 57731139018789)) (lf 3359035))) (node (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 8412697176895033917484) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214667) (lf 1022413881966198798) (lf 5302214667) (lf 5302214667)) (node (lf 8523735143) (lf 1153035864151556122) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 927840488210939956) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 8265069185507607035956) (lf 3959840787) (lf 3959840787)) (node (lf 15101206733) (lf 1022408385884373028) (lf 15101206733) (lf 15101206733)) (node (lf 16443547829) (lf 140750105591868) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111123) (lf 1135030260460388448) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559963) (lf 139651667968076) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389353501) (lf 1022435876628267088) (lf 8389353501) (lf 8389353501)) (lf 3326217)) (node (node (lf 125905424130211) (lf 15033171996) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 139653412798566) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 747675609777618958) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 1135030259721961500) (lf 15503532199) (lf 15503532199)) (node (lf 47834058006599) (lf 1008926171352268890) (lf 47834058006599) (lf 47834058006599)) (node (lf 909421) (lf 6789095454835348815892) (lf 909421) (lf 909421))) (node (node (lf 80999653353768227677749252) (lf 112159112134684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 918829989548884014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1022435872601735188) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919729) (lf 972865486751203360) (lf 17248919729) (lf 17248919729))) (node (node (lf 98966046916740) (lf 13690830853) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447589) (lf 1008905280631341108) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1044959919260631078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007707)) (node (node (lf 4093911069) (lf 1035922479140667420) (lf 4093911069) (lf 4093911069)) (node (lf 8389107765) (lf 126457662455886) (lf 8389107765) (lf 8389107765)) (node (lf 6510338129) (lf 7231790286609372577804) (lf 6510338129) (lf 6510338129)) (lf 3326231))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 6862999537914772619308) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 1144037459111116896) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 1153018271562596372) (lf 1958115) (lf 1958115))) (node (node (lf 9961593105863934074886) (lf 138546786828293) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 131403519221927) (lf 8265105211006091182126) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 1130491477735243802) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974899) (lf 140748629196838) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 12416508055) (lf 8265105217603160948794) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (lf 14093884496544902529118)) (node (node (lf 87971266216078) (lf 918836583665713180) (lf 87971266216078) (lf 87971266216078)) (node (lf 1564735) (lf 9371954909019137376334) (lf 1564735) (lf 1564735)) (node (lf 140752589619360) (lf 720652912501719052) (lf 140752589619360) (lf 140752589619360)) (lf 3260711))) (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 11611234467) (lf 119858310889516) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1022421578413490188) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 1153025968278323222) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 810743599364210734) (lf 5436219409) (lf 5436219409)) (node (lf 3288719377) (lf 9372080992216517935150) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412361) (lf 1022418281220735008) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 1153024871048380472) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 1035945570965700694) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 8043708269816829296716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107586587) (lf 1022425980218163268) (lf 6107586587) (lf 6107586587)) (lf 3195139)) (node (node (lf 11476967587) (lf 1144026463994478620) (lf 11476967587) (lf 11476967587)) (node (lf 4228325425) (lf 139652607492186) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 855760901323079692) (lf 134705812644005) (lf 134705812644005)) (lf 3506491))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 9298167914032467279916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1022431474152505358) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 6936714450018637217824) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 981883683739484212) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 8265082710607389065360) (lf 1022421580024102948) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 972881979425620030) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983751221386) (lf 1035953267681312868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 963882478497087564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389238813) (lf 140754334384208) (lf 8389238813) (lf 8389238813)) (lf 3260685)) (node (node (lf 99517413531813) (lf 16912449564) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 8265123247394833252438) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 1153022669206519822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260743))))) (node (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 1135024762163740700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 9298167937122211463254) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 1153030365788028942) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 1144008871808794668) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 140754333843470) (lf 14698504331) (lf 14698504331)) (node (lf 1958063) (lf 828750298675085344) (lf 1958063) (lf 1958063))) (node (node (lf 14161207443) (lf 98964972961844) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 139650057355316) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 124805576376356) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 1153049061109858372) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 1135033558995271782) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 9371927886321861476428) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 17181925470) (lf 53332690001999) (lf 53332690001999)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 126451891093532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9298185953719744233562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 6493974571253223391252) (lf 909411) (lf 909411))) (node (node (lf 112711552835723) (lf 1105948) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 8265069182209072152622) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1022407285433204758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153052362330144976) (lf 1153018272636338212) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1252047977019793414) (lf 13825515598) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103915996881045) (lf 113262180548666) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1022425978875985968) (lf 135804250415303) (lf 135804250415303)) (lf 2056379)) (node (node (lf 10805797015) (lf 95665565057052) (lf 10805797015) (lf 10805797015)) (node (lf 68723570810925) (lf 8265105228598277226574) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288977) (lf 5903633720499123699724) (lf 6510288977) (lf 6510288977)) (lf 3178785))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 9297996777246626889772) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 124805308178464) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1153024868632461332) (lf 1859755) (lf 1859755))) (node (node (lf 7600842263877932630150) (lf 810742499852582956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 981880384332185646) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 1022420479841370138) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056437) (lf 855780692532379696) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 15033491552) (lf 5972893717) (lf 5972893717)) (node (lf 16577257623) (lf 8412724206189379584058) (lf 16577257623) (lf 16577257623)) (node (lf 12691792317210438467608) (lf 1022431477239513148) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153061709118619886)) (node (node (lf 2214830097) (lf 1026922976333217820) (lf 2214830097) (lf 2214830097)) (node (lf 12819325103) (lf 123159664394326) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 6936768482219049484300) (lf 827491) (lf 827491)) (lf 3359023))) (node (node (node (lf 1187973) (lf 3408249) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 124803965763596) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 6936768489915630878746) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715085) (lf 11678048302) (lf 10805715085) (lf 10805715085)) (node (lf 11879686313) (lf 9371783757939645825076) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 1022425977802244128) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 855787289602146364) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437539397643) (lf 1026940568519524357) (lf 32437539397643) (lf 32437539397643)) (node (lf 34638710399003) (lf 117661435084876) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020317460381850) (lf 140752723673156) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3547567)) (node (node (lf 55528894308389) (lf 1026933971449659420) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094042145) (lf 139653010145376) (lf 4094042145) (lf 4094042145)) (node (lf 9003056068993060733092) (lf 1153040261258608652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 1035947767908483100) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125907840344261) (lf 9298185951520720978006) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257893) (lf 140747018584078) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 7600896323561772761134) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996941) (lf 1022407285298987028) (lf 5167996941) (lf 5167996941)) (node (lf 17114718415) (lf 846764697184600096) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 9371909858729212428340) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 1022418281623388198) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023639) (lf 972891875030270032) (lf 2023639) (lf 2023639))) (node (node (lf 1946378253) (lf 1144052852877934716) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504349) (lf 1135019264605880396) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 6936615359831718608908) (lf 69825364451415) (lf 69825364451415)) (lf 3277077))) (node (node (node (lf 106501) (lf 3342685) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 139646433427484) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 1135026961187274842) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 720657310548230164) (lf 614443) (lf 614443))) (node (node (lf 7527046280383705464964) (lf 123151744991239) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 123156980039726) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027648652) (lf 1022425977131155478) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153052362061512880) (lf 855774095462613028) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14429659287) (lf 1026933973664432206) (lf 14429659287) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 119859250413626) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1044959919931719728) (lf 135804116066455) (lf 135804116066455)) (lf 139104664527037)) (node (node (lf 12819112087) (lf 981883680853491740) (lf 12819112087) (lf 12819112087)) (node (lf 139100906021037) (lf 9298122896727891165262) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944728738332016672) (lf 6936669403027247153164) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178789))) (node (node (node (lf 139271) (lf 3359083) (lf 139271) (lf 139271)) (node (lf 15637815465) (lf 8265060173910305767468) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1022401787203895308) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 1153040261795479572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 981879285692973100) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 9298167915131978907694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936862535504150670) (lf 1022425977399590938) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056439) (lf 1153035865627951152) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 1089656) (lf 10268893333) (lf 10268893333)) (node (lf 1107986675349635222) (lf 9371954898024021098554) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008925627905540248) (lf 140754334220348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17249067261)) (node (node (lf 10625756950164750401552) (lf 13690830876) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325179) (lf 138552827412566) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 1153022669072302092) (lf 1892579) (lf 1892579)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3506553) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 9298122878036193493036) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1022405085873045518) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 7674692296060883664922) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027071633) (lf 1135002772669693998) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8412634130898297126964) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573265) (lf 1044959918857977888) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564533) (lf 1153035866433257532) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426366930962) (lf 1144034161180262490) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 94905178115550791936065562) (lf 126457528238156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305309) (lf 124807858077766) (lf 6510305309) (lf 6510305309)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 1144027563506122780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441185969645944864) (lf 139653278580836) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 108203214782563847118798918) (lf 1153003977508569102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391811)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 1026943867054456860) (lf 11342766243) (lf 11342766243)) (node (lf 1026932878448541828) (lf 1144031961552978006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241481) (lf 6936651393026784149524) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 98964972404764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 7896125293534955274286) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167947789) (lf 1022424877485293588) (lf 5167947789) (lf 5167947789)) (node (lf 17248936145) (lf 7969930276531855818784) (lf 17248936145) (lf 17248936145))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 9371927873127721943092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1022425978204897318) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466033208)) (node (node (lf 2214830101) (lf 963864884028997660) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860061) (lf 119860592590926) (lf 68723570860061) (lf 68723570860061)) (node (lf 12913288357932669026382) (lf 6493920523659648335884) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3227927))) (node (node (node (lf 1155205) (lf 3490145) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 8264925065921484406828) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 9371972933313251541088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 7231862348601457147924) (lf 2056429) (lf 2056429))) (node (node (lf 43433863553039) (lf 126452897726492) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 1044959918186889238) (lf 52232238784527) (lf 52232238784527)) (node (lf 958515) (lf 1153024869840420902) (lf 958515) (lf 958515))) (node (node (lf 1761431) (lf 1144027564110495822) (lf 1761431) (lf 1761431)) (node (lf 12819308711) (lf 12483231802) (lf 12819308711) (lf 12819308711)) (node (lf 9076770979996205891734) (lf 1022424879901212728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153060609606910140)) (node (node (lf 12819062927) (lf 98964099989532) (lf 12819062927) (lf 12819062927)) (node (lf 138551150198964) (lf 9371927887421373104206) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345375905) (lf 6789122472035066576908) (lf 141302345375905) (lf 141302345375905)) (lf 3162407))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 8043708252224643252268) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 1153018271696814102) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 94566926450732) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9298194936729743179822) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 1022407286104293408) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 1153049059767681072) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 17046741118) (lf 10805780629) (lf 10805780629)) (node (lf 8120639541) (lf 1144016568390189114) (lf 8120639541) (lf 8120639541)) (node (lf 123159866572952) (lf 1044959920871243838) (lf 123159866572952) (lf 123159866572952)) (lf 141304291885280)) (node (node (lf 1335331) (lf 1035940071326973980) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 126458467762266) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 846753702068322316) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803))) (node (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 8486484153190006341676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 1022420479036063758) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 1153040262198132762) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 12080021509) (lf 1543675923) (lf 1543675923)) (node (lf 1482931) (lf 9298086853637220974644) (lf 1482931) (lf 1482931)) (node (lf 14027432081) (lf 1022413883442593828) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 1153049060572987452) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 1144037459580928096) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 8043744298613848326220) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402701) (lf 124808529166416) (lf 8389402701) (lf 8389402701)) (lf 3178765)) (node (node (lf 99517413499043) (lf 15301640220) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 16912449656) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1153012773601722382) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3227993) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 1144037459110920220) (lf 11745419427) (lf 11745419427)) (node (lf 47834057990211) (lf 9298167939321234718810) (lf 47834057990211) (lf 47834057990211)) (node (lf 893027) (lf 6936669407425293664276) (lf 893027) (lf 893027))) (node (node (lf 81000833945388945089052676) (lf 113258757996572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 9298077843139431333934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1044959918052671508) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886993) (lf 1153040262600785952) (lf 17248886993) (lf 17248886993))) (node (node (lf 98966248267908) (lf 13691297868) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916265447573) (lf 9298167918430513791028) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 1022418282294476848) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007675)) (node (node (lf 33537050976269) (lf 94566053412892) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 13825409102) (lf 4094009373) (lf 4094009373)) (node (lf 6510338081) (lf 7674512144379207122956) (lf 6510338081) (lf 6510338081)) (lf 3162395))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 98967589650476) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 9372081019704308629600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 6936804515414115024916) (lf 2056431) (lf 2056431))) (node (node (lf 13892722831) (lf 138547391594524) (lf 13892722831) (lf 13892722831)) (node (lf 105015240155279) (lf 9298122879135705120814) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644899552838074382) (lf 1022407285701640218) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811059) (lf 828759094768107568) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 14630469639) (lf 3825410071) (lf 3825410071)) (node (lf 16577405095) (lf 963872582892437562) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769431) (lf 140752723574840) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529086)) (node (node (lf 104464343318678) (lf 927843783054671900) (lf 104464343318678) (lf 104464343318678)) (node (lf 4228341807) (lf 1026933972792016974) (lf 4228341807) (lf 4228341807)) (node (lf 140752589553824) (lf 8560009903114404757516) (lf 140752589553824) (lf 140752589553824)) (lf 3309863))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 123156845821996) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 1022424876948422668) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 6936696432321592819738) (lf 1941733) (lf 1941733))) (node (node (lf 9731956877) (lf 837765197128482862) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 102266661453876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 1022420480244023328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 855785090578890808) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 8265069198701746569292) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825607806998102042) (lf 1022431477776384068) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260675)) (node (node (lf 12013838499) (lf 13825064988) (lf 12013838499) (lf 12013838499)) (node (lf 4228325409) (lf 125359358771296) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 1153025967607234572) (lf 128108474179749) (lf 128108474179749)) (lf 3522875))) (node (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 9371954890327439704108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 1022435872199081998) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 6936768493214165762080) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 1008905281503756340) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 125356405981236) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 1022424878559035428) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 1153040264614051902) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 125353252028516) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224218816401005428890) (lf 9298122895628379537484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567305452923486236) (lf 124809066037336) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3162383)) (node (node (lf 125905692598437) (lf 17046683676) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 981902374564741206) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 7674692289463813898254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p31300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf46d185d51b39422e34085faa1133d943f1508784aa0ac2842c85910811d6e01f875a8bdf19d42f7476f90c61dbc02d505989c2416402d505b80b6416c0f550838dd6194c2e3832f065a07941c185d90e5620fc435887ca103054c03d42b98572089a40dc81b0f2721cc3c9506182ba418242ec87b10ba1b0a834c1cf20d21e5a40ec81d0f1721d43c5507fa0ce1db25dec56d0ae22daa5d8c0f702492e9e5d385810b0616145d84ba7974e2ef42c68c08974f163c2c88ba698072ecc2c98bfc976f300c2c38bb6a0fb16242c58ba4a0f72f6c83ccbe50ad62dca83bc59f19e53e5e61f8c1f0b1e301a3bccf970ef141d627d807aa0e70f041df8adca0e301240258352a0df1bbc42fc86b10be1b0a40fc78310c6207a836c7a70eff21cc3bf506b903e41a643187aaa09f41a48278c00a0d3163c2c98bb49f5f1c0c28d8faf0bdd202e405906790ea1de2832c137069d418e0af906181da01ea82fc04900960d3a82ec0ef00f5416e3d8876ca0b31dbc431880ca0af011c16a505581ca01ea829cf2707d541460b0807aa09f16445d7504d851e0ee2825c2e120931a1c1685047827e053428e503b86da40ec2af50458a0a100c21b5043846607aa820c7250d1e12043a686d30ac140fe81685670c9e1434285826104ba00b281ec307060a3f4281dc7df0fda20b240ac86b102940e63f687de909321644244fa98c623ea43ed503785b20aca441c8830faa1cfe38d873f0d7a0da281acf6510ed40ce31b863307aa3c62818c7270e661b341bc4fb18b923ec2817c6ff0cea1cf2816c6450db6159a815c4210bdd40a61268362a04f22143f1502589ce1342811c3a120430b641f7501f88ee12927ebc46300f53c86393901b06fe3c8418283071fad40763d3879f90e61e7a3b8c77100b5406e393864d04d209ac78f50198a02147280bc5f50c351da63b487c090a7214c31847478d061d1a80ac66509023fc2809c7350d9615827eac7070e8d15a639386df060a0c1c7ea856890f31c9c2b186df07011d8e3b18878a0230bfc7dc500f82c61542806c2650c9d402e7e8864ea01303142694fef9fde2052412c88510491d0e38d8742a00f10d478e50058cf61d0a801c87910f61f9241bc6851f091d963b288369e7b1c9c79e500184d605dc7e4c3c91f91154639382ff07920dea2a6c54d00ee15427ffc137037d3ff605f82ea9ff7093c1754ff98e4e0f2c78c4ff78e4e0f2c3a64ff58e4e05ec79a4ff38e1e04dc1a94539826e14ce29c86d30a653fc6342864e9fdf21ac4444fed890611fc0164feb9f6e3fa638d86ff0cea1cfa2f9c5c90be53f9e2e7868b086a1c2c2ff4fe588ee3f0a7f1c74f0e913f861e987489fbf091411f85e29fbb173c2e982269e633cc439e484f8ed2213c3184fdb8c6221dc442884e90571d944154fcf82c61c9c7e74fd990f6209a7ebc4871fab12140164fd384be3e9e39382ff1f4d3f4623e847900593f3e1e683809f9b211c4444fcb8ba2174c0164fc98e4e0bfc1c04fc78e02164c39e4fc58cda1cda3adc75b0efe02ea7e1c6711f093f0638d873e9f7f173437886670bc53ef60628fbb84ca0f341684fb98e1e04dc1a64fb79f42220a7dac6df0a753eb638d8fac908f21ac4234fb384b20ac2428c8510c613ec621085f29f5f212442c88169f5b09541e182d91f571d147cf82b09f5321644294fa787920de27adcf5b0e893e96282870f026e14ea39ec71b0e793e8e0b083629f43221443b47c990b21f227cfc7c910b2222a3b8c8570ee1041e18186e1020e0d327cec3fb08710cce01d823f03b6081a194c3290d9a0cca7cdc0ed03a902ae01b828f01553e663c58f9790ea1ea20b8c5050ac505be0b8800702dd3e5608181010dc13e4e17c83789f230bdc1a64f1d8e1a3c727c7c03902b201ea7c6c5cf0bee193a7c5c04d080211dc21b4f898b9a17442094f8788ae11642524f858e4e097c3274f838096090c03d411781fe045a7c0c0ff02b2045a7bfc25b0ce23df623d864e9ef7013422e807a9ef30a547ba4f779eea02b4338829c9eeb00dc05547b190ea1ec27b9c7210cce1bc43994f7188ce01ea7b7c8770ed21f5442d83690c5a1b0a7b6c61f0c4a1b0c1b4885f10d61f627b5c0fd02393d263928f489ed31a4c26b4f6782ea05e40164f378a0a1c9479b8569090a10e27b2c8850fa93d8e09b81c29ec310bc0164f2385b23c8a7afc201053d3d7638d83c50cfa09643a18f5b9e8a0db22edc5c70dde195c2ed4f59826e14d27abc2f906613d560df82bf037917862e685e09ea71c3c3704f518e4a11ec2b34f4f8e4219b423d87390d96159a3f5c88f07de1d9e3b387ea9e9b10340164f4b8e4a14147a4c4810ac13d1e376865b074e1caa7a0c72705fe0de23ebc71b1e821da443b8f3b0fae1d8c44387410e861acc30e872a9e770dac35b8f3a9e8b221c7a1c87b0fad3d0638d87d511060dac35e87409e7f0bbc1b44f3d85fe09941bc45db83d2176a79dc36d0c4a1caa79cc77f10e6202279bc4811e6b14142b44f338e3619f412a873f1e6318c4443885190f62142797c6e50cb21caa796c53f0dfa3cae37483570e2d3ca616c867d07860fac39f8f278fc63c9644288829e4707241cf83ee9e43159c36f837e9e3f159c285850d00593c762e7868d044a17fa78dc401087d3c66384874c9e2f161c23684210975) (ReplayFast.packedGroup 6 0x1d42ab51118c9a0a82887c0e70951443630085e2a2170be41965109840219ac2f45107870e441612b836ca2071a4c3275101905e1f6287fc25f06f143f617c86e0a1f7097c7c950f981123dd287bc47b0ac143d621a84cca1e70ffc20850f18cb60e8439550ef8c3a1cf27dbcfb70e5543b61fd8436a1d71cac81a836aa1d311a42fc50e79056223481750e5880e1fdc02d50e38cce1bc4398481390262192870c669081e178286fc3550655410e3339042a1bb1d8c43344ef89de1702866c1610aad431637386030e2942663b687bf041d425e0ac811aa10713942df506184020caa821c6f10bc140fe31c8730a07719b4398486189b62182815c66d0e65404e123820aa00b038403d4fe38a0a15827f0c53f0e253ebe12c8370900b20147d6c8150a353eae12a8834899f19042674f7787f610ea7b6c02f212d3cfe38c90829e771c9481f4f378e3e40ea794c71b1f553c7e2e690c49e2f17247d74bb18e4a3c7a442c0371eed18863108f6c90f71c6479d48758e363ca2439c703205521ae392901290d319f47d64863809a3cda430c6771e2d216e2e490cc90b31c3c7ac48578e463f8242ac7272131214e38f8f3e909b01045d845ef8b9217ba15cc04b057121161269060907f00cc821483d8e463f8a1b6c71f06d9175e2e385d6822300c408841ed806607b20f7c03303dd07ae01981ea881300d42044407806a101a050c02f01410276017809c813f00bc04f40a3805e028a092c041024904a60208128824f010409341238082048a08ac031022902e601f80b8817700fc05d40bd807e02f2108c0430421084e0218212841f010c107440b806a102a0f8c03303e108560218214822700c40894425808a1092213c045084d108e02284228e831c6c3a045f18b9217c21fcc87b07f120e643d883c8ee722143b94813910a2112407c88510251d7e42b875e8feb215c3fa47bd90ae1ef23d9c8570f651df642b877c8f0b215c3c247fd90ae203a3fdc8570ff91fce43187f28f77218c3dd479790c61e5a3c6c8630f191fb643187fa8f8b1fb43e248199072206241ac85910a520be43588688f9f21ac3e7482390d620fa3f0c7e1105d1fde3f087f690231f8441148018fc220423f8c7e110011fbe41a884c8f9720d43e547bf906a1efa3dac8350f691d7643a875c8f6f21d43f847a190ea1e823acc8730eb11dd643987b68d872184361477390b61b0a318c8550c610fe63f783f880b71dd402d476d8ee6016a3b5c76d00b51d863b5805a80231d84008475f8ebe00423aec75d00213d6e1e2867d0e3605a412c8f5a8fbf1f7c3f6888f0e39209e443887b104e157a797c71b20090da638f836886e31c7c1b8436b8e3e0daa1b7c71f06dd1d1638c8f2e8e3b1c6c3a2455f8e3a157a2ecc5c70bb1432e02690caa117173c84550bb89ce42ea85bc663216d409e3319026a08b0134822504b84b6412a3a3c7230e8d3f563918fd4815703a40554fdf8b9a3f7a7cec04d1f393ef63498fbc9f8b1c847e24fc78cf63f1a79ac7251e6905c639281709f271c9c7c94f8180723e0208bc039022d436e0438f78844f012c113443b809a10ea21fc04d087d10e60268438886f013421b443d809a10f278dc04d1e351d2e391874a8e931c8c3a4474d8e461d3278cc7231e31081601d82048acb1c942b245638e4a158a1c0c7270701158639285608acf1c942b347358e421cd2058c037016102b601b80ac83c7174c0f1411d8072047208cc0390231031e02380c68bff173c2ff4f6b80723daa057c037015d02ce01b80b2823700e408d411f8072047a2f1c5cd0bc5179e2e685e68bfb173c2fe45fb8b9e17ea2fcc5cf0bf1080e01d8202841700ec10542078076081a104c03b0411104e01e8412882300f42084417807a105a20ac03d0829106601e841886f31c9c1bc437b8e4e0dea1bec72706f90dfe393837e9e8f1c647a345e58b9a17922f4c5cd0bd11ce639087388e6f1c8439b47338e421cca398c7210e61428e33290a2a05b1c948164fdd80963f727c4c03d1f111d663ac8010a1b310ec2e884030dc1435e370810d21a14356323826b04d21b84869c5070a1200b2868c6470c8a025c7e550cf9d223b741f48ec4a19b19d42f850cb880210e2167c04700960b3a864c65703d209e2863c2ff07923fca862c5d30c8e081c14f4c138dfe1c0460950c38362170275dce0505563aea860d0c10b1616245d750c19776164c60350bf9cd206046e44ad78cfa19d456b50bd82be075285cd0b916e542ee342847709a536860cb819b1b413be67018efb096a3be285cc9fd0ae62f6a85bc68509ce1ab2420c7df0fda210285ac6eb21670964441c3c50cfa1f5638c88828ed31da43ea50b18dd6194c395c7190e551f0e42c87c2a04f00dc01e84f5095d1f1e81387c6a15f1a1427684d4a15b3c9c1f64f3f84b23cfa140c2810c9d42ae34284ed0d593e8634086a891071cac7d08882900f216440348df87860f0446f50a98b1e1cf2440c8810ece0faa7f5c7191fd61caa291c5230dc1429e17783129083223c7f447d1908221643e850a587720cc2851c03700760b84850c25b053d421e16c9086a13f190c356509d876e0a8a84dc22b1a3941fe83f805aa1330adc15f8380a12f016c83f80a2a12b1a1427686a6a1271a1c848c265078e0b52847c06700d60baa846c039006e)) (q (ReplayFast.packedGroup 6 0x3c624a8c6f52239208622e8820868701041a18dee8bbb18cc31d82d08a5f19ac2f04343808637dc0228e0706860cf46fe85dd0a5e38344c6845d12a1263637a80431bee0114703882112a117760228e070bba14bc70645dd9ed637b40218df7067a37f41a180431bee23ec1878df3066617744a8ce110e222542410c245202d1fd61fd84148e971fd44104343808a381c1a1852f82aa14a4287c45b0aa50d1e24084d2868738340218df7008a381c0248c87190a0d141a38343067a381408386e10a5a37f4201850f0e9614bc86c843f08b21204476c68509a514be0218df7008a381c2fa82251c221c444c683c311d914b6296852f0dc14a263d4878b02214a1e0748f74a33f14048cf5285860a09a41bc528382b6045a940c0e901e212a2887c0ef221d49fe331927d89ee039c25552798092011c0e1456982f615a493c527b88f6159293cc17b20360e022b4c6df0ad149de07690bca4eb058c939c5010abd3fe63418ff8a4e309440ae8362a4df11dc27390f4a447488c432420b8492082a936c66123bf0eb48ef50df8ca6180c86f526b8f0a1e92934c66124cf0eb48995265905622347e346b19f6e1cf2357c6b10c661aba931c66309ea1a9a439c5c910e51d263a78748a4c31a3c7fb45698ace121c2b4525f886a1c2c29850a98e0242a292ec223069d496e7fa817b0c9a0e0292cc66f0e71495e3368738a4ab10142eb5253a072223c7e0525188f63cd2927c17b2355493624084cc8e671d3c399524b8e12492634183d51079489e32b835703d2489a923c24705d5491617b870f0699490e0bd8550a483198439b523f9f8218ac1b4523d8eaa48f2853c357214d48f63308730a47707442a585c09fab1a0c7ea5173a2e63f02277c1d309dd48e6125820aa46f1d5481d52358782095c8d75089a1120faa919c3d50e9948c612b8368a03f139480f50df91162224842882f0bb21c540f290dea45f15d42be8aad152a48b623d817b0ac948ae36a837ea4530804335829ca347468c44452278bb21c5441cc83910cd48967928fc0a4473c9439e52218dda0e44395511d8cd64472893c727224d04ae0138021025645fa90fcf952421487618781eaa2a710ec21b8f8b22a5486e23b869323e548663f88786a42f098c11092158d1a0b32909d20d0ec112be07b8114894f12bc31c84a6a3e3110c1fb811323e2101a908c15702310b1e16391f2a41f17b4108520d8f26048a905c63b0c9a12aa051c1930145482607c817f0225481e234861b0bd2197c30d52058dea17a226ac7f10f39133e26784d48f971a243a642df8eda1f2c16f520380f201d42a752018246003410751ff82ba07528fec7090e8d47ee0af91ef23f301cc0ea51f78c66190425551f594ca14fc52d51f38ce244aa8f8c7f70f2147be0af8554a3db3d948f5c7e307d91d6e041875aa3d303f408c51e781ce42f28f2c7090ea21d2a7dac70f026e3ed47f951e38e1a1a3411285faa3c319bc8efc6f30e71477624d84a10c9d476e11a8033008204fc3b8435186a21b541a451d98a2e04928ebc9270b2224f28eac4c5018d474e2ad89e2a3a3042437051cf81ee044a8e6c2f70dc1077e0ef8206a3970444003809ca39303fc08c477d8efa044a8e3c5df082947163878534a3871e1441951c1810e02b28dfc1130f121e4c42651bd80fe02ec04f90670f0146ee0889155024946e6181802ca32346443c147a381f605b409287970f4546de0b6879f0eed1cfe7928f650e7d46d63f287e31e863c9439f51b38dba1b441a751b18e3e1ae441a87db11161cfa35cc6b90d7e46be7e091ad9e8a0da28d5c4810acd3d86869917f0a6204cc7b051a9848e081a8d3c2490409469609e919301f61e0c3cb81249faf00f47eb51a3905e1c528d0c6ef0dce2c0a8cfc6fd0a7e160428d519d8c3a3f028cdc6bd06d1466619d83372115465e07d8122a32b056418f8362a327020c05d51918f2e048a71bc031006a00cc71b518f8e1a17fa7adc3891eb5463633e82590fa9462e2288d78a313076410951878b9a17442548457082946163018bdea30730f43018c36a30314045ee47c78f8e0faa8bfd0d30a6945f637f8fe91f9a17ba8bdc6df0a6945e612c82b29eef115c7bb517784ba193a8bac6ff1fd243148b9c82f111145c60ec81eaa2df0a34102516d870a0e641cd8992a2d70e841c5839d147945a601e80370951148620d8520a287097c8b09142a2cf1c9c17f8f52a2cb056c08f516384be0df28b0c6cd06fd457e2368faaa2bb0bfc8a4515b87c63a22802d00505a1456607380b2a2af1a2c11185fea2ab1e2c3ca51538d16193a8a8c0df0165453e33e871ca29b08dc3b8514185fe0f2c8a087488efb1df43c7514b85de0e141b55149878e09941c051478df21d028a2d0d506f1450e33783af0e65202e11283528143035c271880b01411d2638483cb0e9145063218380a27f0e2c43d513d8cde1cca794c67d1e5144ee345870b086a17e289cc1e90dde176289bc62f06e144d633e8742a2671bcc39948578e121a4442b51318602089a897c25b054144b612d82d0a257096c327512984020cc2893c2f921aa3e4a892cfed0c9d418637a9060a24743541bf512189ca11dc87ac68b21e9447e042802ca23b08042f1511b8e1617ea88cc2f906f53eae33f8faa8ee71dcc43b51178ede1e0a88ac0792227) (ReplayFast.packedGroup 6 0x2c662e685cf1432180c1ab8b1894330d5c58d4a1791fe26cc2ae83af076218f42e685cf0cde0d546f6897119ae24046778a1714322d2461a8b1b0dce17546728b470d4e30ee22f929c968f0bbc1c185cf0e9e30ec1e083ed0fce44743f24a1991fe19bc1d88ded0aba240467789b3075e17343018b4719e124062e685cf04a2186c03b836291ff26cc2ae83af07620e0c33788ff1f1224024b8c5cd0ba637f2480c55d136623fc50b89710762240250bc5cd0b9e28643018a1692030714924819b18ca1c4462c48ff92e2468c4d9855d076219bc6348d39202e34f41ab890111fe30e44d85017849a465464f819313e934e632385cd0ba60a7c6fe929492e3468c0e289b30aba0ebc1d8866f006e0a541478971202e362494b874f1a71405e1c18f898b9a1b243988f890c062d1e5a3874f23060f0480b4f8986aa17342e78b49186a2c6c50c86e70e9e30ec1e082ef032e061418a914b0f9b3d943e649718c7a173c94a89710c062c6c50c835722261aac94680771f1125c62e68b19142e25c41ab8197030a324c60e8cc4a34726cc2ae83af076217342e7866f2516186c03b83630c021b2439886a10e9e468a945c6c90cde1cc43a7824f04a201d42ae860113660ebc1d891a39a72444e948928b030a045c6624d398b9a173c50c8a171362287c4e286fb0dce0f04671c35723463fa24d9c5cd0b9e34e467184651366444c30d52c1898a10e295bc5d519c94a8619991b29e3f04f409249b3876217342e98d3919c611942ae855700ea081c0b091650ba2105496086c90cde1cc49508f1f13664a34649819713ed4a866778c9f25424ada4d9c5d10b9a105432289b3095a0a3c78f8357256e0fa464852b7832e26b278fc5cd19ca335c6f985d515fd26ce2e885cd082a3c7c32386a5053e02b404392b719ca323466b8cbb1be617540c589b2a56f0d5c0e489ac99c74b0469c855d076217342e98ce300ee01e4233845f06c6081c08f92b7258a1c449614f89893e3e22682c0ad0042046a671c5d10b9a1054960866f076234e478f855d0c7a191c682806b00ea4b2429f92cb258a1c445e592bf0b52339466e8f83049a092419c8cd919b6335c67182cd0baa0aa455852cba59634e2964d2c11a72157467592c91b024b2e34f8ac6a5930ec403a811f193a17342e78197258f27e430189f69a0b17442e684150b9e174c103861b258e33ac6b08d051b0217540e489f6a58f14fc2e785cd0c364b1438892c317960d8c0a992be979717342e78bcb0c062f22962c5a919dd4b0e2d48cdca58319bc1d88d391e3e15742e685cf0ba617446f690bd03aa01dc03a815102ae081c30d8415257e4adc29f8bcb15f22f2430192a0a56f4adc6c052bf8da21b6c29a52b78b9a35846828d3b193a17541878afe9a7315741d885cd0b9e174c33792b71bda4a7c58e90bd03aa01dc03a82070c3619142e685d1082a129495f8d391ac234146ba84910baa2db269cc7110b4e34e295fcd790b4e360295cc4690c354ade95c92b6a57b16ac6bc52bb817e134a95cc5ab0b3e35da95bcce9256b167467652b3a5624abe9578ceaa56316ac2d48d74a55717342e9824b040d4a8e125829ea53b17342e884149e3f019c03880eb01e23c7a44cc2ab05bd225e44b889900f52d0e6c18d7b0b5a33c2563c07100ea0b9c12881d51a61286e22f8412936f0b9c12886a88abb286c1d783b10d9219bc398874f2556157494e83830aba0b9c2bc856f136e01d40e48cdd19b60f745638117191a068462882951be62c0a563cce30c8a1b6c2e78567162630c46158b431fd2221c1e88f4310a62b1a4dbc2e700e201ac31e86450db6191c2e6825104924a5c355829f0392335c4db8567184a2e0c2ea849f19c926de04380ad093e4a8a2aec6450db617142e685cf145e26dc4e48a21144e1c6c1e082ef0dde1bfc7f48889110e217c7a1914b02c6159c2ae8a10a53b17342e982072556173c2e8929d06c601dc034861b252e10540e492a38b9a335c9518ce4a53b4aac94e505f8da21b7482f52af8b4e33a260ec03918394a7658185cd0ba6081c32286db253a047407f8567255b15bc5ec52ab9bda4aa694f8b1d254f075403a8151254b1b4436e85cf0ba60d341a783d1044d4a8e2ea8beaa543342464f830f1a794a7e033806903a94a760e48df2a537056408f436b910e3d0c1b55299823603f41a7529799de06140cb8c3919aa327c0308116a523065c94852959a7a0fa469752938b9a17449475291a516324a947c46108294a2e0c2819707d24a2a946ccf90baa34da945cc91022e330a924d24918a206140cb8c4f2506312a924c19b031e068465d9283191937b66f6815d00ce075288ec7cf1e860c540c5914aa02f191436d85cd0b9e2d1c58c8a17186a3fa44438f432296058c0b48567183530e60c28c389c23058403d824d04920a7a706c0eb09f938160bc81751f9537f6124820698071cec5d38c029be7337466b830f191934fe364866f0e6134c66788d3f07d234c26f7cd6f1afe145c65a4ded963a47fa643c2e10d5130f63648730987333540cb819b193e31a460ec0ff1697021c7e54b1d80e203b40738f1e959b01c40ea4a1b875e2d2c50d83b1163a173c61c86d10c8a1b6c5669249187a3fa42b08887183a3d0c0b4914a959b0ef41df83c1159a30f43488f18931b1bc439c468f8d1e))) (q (q (ReplayFast.packedGroup 6 0x1be45f153bd88f63f8a9ddc38b078619f412c873f10ee42c45ef88650e523f04445888710923d0c987836d06d22bf40b186b705da1bd439590f10cb2297c5b58951040218043078be117c617c438a820d06aa0cbc9b6814f17a60d3c23d86d30acd41461269050a5d7056497553b988224d8420a53b781d602ca9dac4650aa5212e3db884a8bbf118c2ef52eba5d64c9a9d9c51701f604929d8c07900e61a1c17553af83b207b29d6c6850d564eae31c84d2a75303e40a3818b02254e9e2d084b709bd4e960a6876ea747199435553a181d24de29cfcf3909bd000e321864d09ad0006000800302d94e7607781d4a737419c9b1539987fa10429cbd36d13e54e5607790bca72703940634f71849e3dc29c8c0950126193a9abc0eb26ad4e3e17d802ca71b039427e538b8d0a11dc331864ea0bb054482e474b8e96101a87ec72721f94e2622c8438a70f464c07d919085a71dfc3c980bb000e048a165c2d30c860b2a9c2c47b0cda15843658738931b199c4c653838c761ce29c0c88f0e854dce9b984a4a6ff07e40f1537d82ae04648e481030acd4dee0739379810e3dd29b6d36d0ade15b44fe53778dca1ac29bac261012d3c2e4fa857d16d5382e7058f0f096a3c2a9b9c6711eea129a9b8c6810bf14dbe7928fc6a5b303dc96c536d93ea15d45f2533188960fdc2599330a39f04ec8e7536b88224d0c1fe84cca6d3197c2f153678ab628028e8c437263e10ea085c10b23a14d9624a81a126c701fc9b14acd80ea2b329b1c0cb013d4d8633485e28b2b16742ad8594a6bf0764107535da3ba02b29adc45b00f54c5e04193168ef31de404f53598916137a9abc49f015939fe0cb8e7e854b1e64091429b853618ec15253558a2204929a9c4d5084d4d4621387f10f3a04929a7c15f2621177e2ef861a8e971d2c2a35289a512073a9a6c187267d4d2e23184148a5f117421d4207840614bc103534982c211a42a9534781ce02b29a2c0e71ee94d0e1fd845708214d0624f84fca38711842a7459781a212dc2ce855b0176470c2cb533f8102027a978c14325e141a609e906902494bde128807aa5b304ec97b92d8a67b01fc99dc0cb01754ce632f86a8a66f116c21b52f181ee4bc299ac08501be02b2999c3f726631464211433586760cd4370532f84a20d8a996c08711094bf607f92fca657005400e807aa653004c00d807aa64f3e5408c5325888a12cc26f51cba0ce472a991c06f00e6155a990cf892179439623280ef09f90c9602283f721c90c6e128861a8237046c18d83250dc14c7e34585faa413050c904531d863e3e0298dc0890116193a98cc4b70175471e23191c6a62f12d405d5315855602e296ac03125a910961fb85ed08494c4e06f8f74a62300dc073807a898f1304263864ea61f0e141df8852a61b1b9439551e18782095c39f507b876247822bbd30d20f62f4c2bb8b68a61b2ef483d50b9a1724c2e98589f30afa2da2985c5750ae2273a160c4c90996193a15bc2b70582193a984c0f9031647c2983c0f9061e044213fc02b0862089a13bc2770c4a09fa835c1cf20d6151a982c7bf042545360198141008211548a65303827a03ec8348122a60303e40c5881d828e044c40e8546a5ff009406352fd82b6046297dc22b03b207ba97cc13b01ee062c8df52f7a2aa044a97ac4fd25e7198c25652f1832e3e660e78f9902253dc60788f70a5df00d42268770a5db020c05c52eb864a4a6a974c29d054603a405652e78a2e32da972c3e107b63482051c0d301454b8e3c4879f02d946960468fca9a6b1b6c8d54c93819a46925a5d28b1695323e6478cf91a6a0c4464952e1819a31f296fcf250e814b760a78ca4a5b704ec96cc0f702454aa636886dd036206b41a9509ba55235942258d7899eb33d484d8d08a5af0c448b852d58ee21e3c08952d3807600dc15152d181a64b3e040809ca59b4b3469a83e71a3d4b361f283e91a4146a62e685d3235147e60ad8556a3d301dc8fc414f829e47a264ac0ed02ae0752647d2cd192a0c2c64752cd861a0c3c67d52cb82ae039c0ea52c999ba337c1f18cda8abb19bc364855d0e714b160988fca99eb08dc1188cf4a58700d40198cfea553114c2278d5ea0b7076482d5299a53206540c18c8aa53332540bf8cc6a52f05648e452918b9a174420b528d81a6036c63151cb8f16472a5e5cbcb17994a2e00d805f015949261918970a43b021406351a387a20b528c1c16108b6155a88ec7710f5a073a889c7990249405e672817f1999322664c851719113e26038806f06c537f603b807906c537b60c28cd29a7f12cc69cc513172931962db8730969306ac0d3834c968f055c08f4b1d96e22dbc3018b6c9637050428a8b19824a286640d85468abb28642ae4ac78eaa1cc250cc7551a7d285e8b28cea9367032c3b848ff81fe04723bcc779039d15761d886450b9a173c33789b311fe285c58c92a919de157430d846708c633a467284a509222daa2aec8ff163219bc1d88a17255233bc36886dd00ea091494c88ff0cde0ec42ae89b3142e2c649548cef2556335c1228cd903b2010c1278cdb19ba08d401985cf143209bc6468df3028a48743d787b107ba2b1c3ba869f0e9e083c6748b2105ba45f4222876a9633285c47f89b30aba0ec42e685d30ba219bc58c8cdd253e2c740ea807700ea081c20a928d17bd) (ReplayFast.packedGroup 6 0x508627294208eb7137c3ad8808a90b11b441a54838c02478aa40c163220d51fe025804d0bfd1ef610787bd0f3151f60b18ffea8f73ddc266547983b6089aa3bc3cb21f541b683681ce8ef3020406981810ef151d633485e0a51303e40a19288a8e70f543824f959f2a0472875c30121d551c62408564a8df099c131802ca8db1204804546b82d25192a34c3d11015519e1e88fb8a8cb0efc12c836ca8c704dc0de54618a0a1b82a2fc3d1280d18be317836ca8bb1a4c240864ea8b7021c0be5459882a129aa2bc225069551561e88350a8a7042c0be54518f8609eaa27d27b27ba3d9aa26c2430595512e1068355069550b63008950a2af0bec12e9156a83f18e432682a2a79b11dca1643ff87fe5112335c25b0cd619c412d85cd221208049e6466b8b9a19ac884941f28893c6601d803705350f4e34883d31e31510e90294430bc551261c483871341511e23085baa88b44244a8944388c61042a20c4e5287f11dc25551298dea44a27bec6631ef950f6385908aa877026c32e827aa8730f2487d54378cba20d2a1ac24d05d550ce1218362a863097c17c83ab06fd43ee1d590faa85f11cc2af542d89ca134aa15c64d06fd50a61cf8a789e9b1bd47a65427829e0702a12c49d0946193aa11d31b0159508623b9008a83f0ff4327541d81d202caa0dc6330c821292a0cc66d203d505e3b38870a7074e0c1bf4f4d8cd217847a685e283f707ec0164f3d878e3cf2a0ac3cd27d5504e235864ea823016c40084dea81f0134219802ca1d3154c28790e8a81b19042b3540b81d64de2a04c14f065d501e112921490171c3440554058092011c0e0540382f621e643c864d0ac950062a9815502c20d427efcfdf044d4ffe03a824302320cba7a6c1fb1e994ff637c870117994fee331868508ee42ec26693130fea12a2804c69320114fe617c914902ee05cc7e583cd218e3ee4387821f0642434c87e53f788ee198c85d931309554fd604380b0a7e70e1c1c48994a7e3199435653ef85ee07dc87553ed844a1c348f1834b0c020d5438a53eb84ca3e4a9f4c0bf099d43ae131821f03c51af685888771eca3c94375865321d60db435e862b1f814f9e32986eb0bb14f9632b82d904f606041f7519d8df21b943f287e30ec63c948ce872aa7c710c426653e18ac61594286848700594f7e11181e2a7bb142c2428560a2af07dc0f150f58e1a04dc21a90f50a76455c2848feca7b7198c23d90f70db6193a853c66504be0a723e6c38503d248c43e690a6a7b30e6416c825521914f5e343825b05c21994166833305394f2e43b862b27954f5612f8f40a7a7096c332864ea7a33c748f193b388ba10da41bc665090220da974c6550cae292a435c7370c7221aa6e2c02304ba4ba21d2c09b074a3712818c66f04be40c27dbcfb71f8141d627c9074a4630bbc1c69230a4a70e2492951238e4e448a8a2c72722891d2e226874a9f33050c7cc432588860c9208dc1590235489e3779226a74f14fc8c250d58e4e435286cc04d21b142261c29088a6ef11449d351e1870e4782834c0fb20d1165e0418596a62b1be49bb52f18b3e4bc2903c083262904ae034812a8d73094490346278c4e1ae28c3c66d230d4c860a093b2a0bb012482e5307828a4c1a98bc0d1262d4c660689318884b113c21251d98282476296bc5b52641483e11592d6969700dc5a549b78cca26da8dec0cb23794316118920e8b971bec86243f98b960fe22efc24b0bbd43962d990e4a2e308ac8b852d183024b42439c67710e5450e1d79142a2af1c348ab516f848e45ba42dc6ff10b5213609d884c8bdf1bfc2f742b984820ae241ec68310794c4e0429312a43b055c8e44343807e0d0a3fac4570fe91f2e06f921c8d1f0f5434747058e0a1f2a884c6f5221143b622b90ec9f3b115c7ce53cf8d26031416a538f87963d0217ec2fd271d429e37490a6a79b47cc24e829ea1130efc844930ea7973d941b4434986924f1e5f393c58d064eee1ea8f18a2670ec48994f3b829e0d3a3a4d36d17a519463418748869327d41a4865107460e6c5f2907b15f919464fa83490c3a18949e28b31278e4f2c35e82ef24a62bf45e9847b0ca241ec5f246518782189430e93cb0d7a3f044438f4306da058c1a48651128e250c9dd8aaf0d0e3cea9e5c3c127954f1e9e28b3107824f1c57e82ef27974efc9e153c9a68617e29e3cb6b0cb22f9483d8348a78b0d249e28b6b0cb23f3c5f253c5a78a4db49168bd2a78b0d247e7c3af1fa50d2630e862514be196c32e865717ca2dac5ef86f1278e1d3c5f18be70df227d41cf8fcf155e0b641e188751f820d541ab888b15fa1f2417b82b1041a4f1459883c9075a0d240a7832ca78b18747e088871e861894929836d17a6058c93d4fcf8d0e297c32d8be5278e1d3c5f38be30df2195c5ef85cd0e4219745b5861d0ca218944a38943073e3f3c5e9847b0c9e0994131826716620f047e088871e860db40b18bb09f9f297c1cf86870cb62f949e3874f17ce2f8c37c865717be1734390865d16d618743288625128e250c9298b3104ca4e2c3278b99207a16449e288871fb23f3c312861d0df2494c59885cd0de2188c2af84ff0a02459c5e35253878205a4929836ca78f297c32b8bdf0cb6438c5f253c58e7a3f1c2c88bc717a611ec7fa53c38c3a18948d753c188d2155a9ddd3bb277f)) (q (ReplayFast.packedGroup 6 0x564e14793a0ab23118401e804701c6414208bc157022d3b861f08ee0ab1f198c35586a909ea1d5aa62d4c5216136de6db81a11c51563623b84e70949562e34c931aa07b198c8a486dd207a4032881c265220556260f286011f7d41fe83f92d09053198c414558781ee4b52806c72720190f3e1e78568aa071c84a81543b873e50eaa24c38b28915176392945c9efb1c947be48ed89da23b29bbc0d126ed481e06792068257018409551878c8a461aa37c65f28dd55463809550a2d3409c8b445f38dfe17caa5fc663297d44ae390912aa943191ca5053df86024f7a89cc657227140c61d79030ab0b16d493b52138086484a86fc6eb21bd560e33186a8ab03195c3019139107320e42e54dbd82864b526d0cda11c5e06846de466b8d0e0b84335557f88ca13f2931c4f50956129c8fb84792696498aabec47b0cda54ea414c4f50d5918b6414882d10be40e4316836e8d23139c266461f8c3e4882333c6670d2155ee30785e4aaf301bc27e5577818a3da2abac0830f4546ee07b91baaae709641b4557187120e2c51844358e1610d2ab7cbe50b0a2f6aab6c389070a26b2ab5cbd30a7e2f12189c385062555a61c483851371559e1fd8412a26f3d0c7ec9136aacb1804643c6650d0e321aab1c0bf01e551be340946ea4ab1aac252860124a9449634291249633050458c5137a26e157aa42c659290955862e386552abf1c7c33e82591069557641787d8aa7b1c84a9e555b89da16fa899c66f2265556612d829caaaf096c34382e105991f7681c888f0fba20ac280858f0e3a18a6314855eaaab19843aa90aa886b10d429d55538cf6164438e503f8ac61594365903eaaa319ec2c9871caa9b19f4aa6554f9c8e38cc0c181991c4647046d253b58b7a4ed42df554d8cf62aa2aa5c6010d5d552634092628bf3184c3858681085a17e2aa3c4f50b7d551633d9436aa874f74a22440d8cd23f44016840d0949550612f82ea83f7197c37a81faaa7f4f0c7db553d8d2644aaa9dd53b0e6145a6331803d006e52fc8b4553b8d961582914c25b2451499e1d68f930c76499aa1bc71f04ae11b4a1b5537826e1c3c36586cd2a6d524637983ad224d4fee27393faa68f1c34a4847d1810e4d1a18bc1e922721f4418b5539a1a614da8d7c3c50cfa09648d75537a3063ee2a9ac0c50d2654ce804864d05a154c605a82d4aa5f03140e04fad9f5a2222a96c643054154ae33e93148bc3197c2f0552985de1b0aa93c665053d48fe7928f65247d549610695238c06216aa90c665054117ce33a85f291070e5412b865b1105547e79e9285044d460e29a91830a751dce177877324415476348807aaa3314f47acc70f0a0a3d628dcc30123712d36337872504b61a1c170912b059e0a749eb855d0cde1c9437881f90dc20c0ca8c49c5969a54744e247d787821f5aa8ec38b1439546e7798ef70e223b72a8cc64d090a121c969802caa2f4edca0e86acaa2b05ec0b851e1a3c21f02a89c6610e9e1cc2a6ec3570df25372a88c65d2a0907ee34881faa85705eca158ff4aa1f42b47f4550d9e4a1f02a85c6f929f954261e1867d29ad541e01d80390661541633d846d2361540e37991cc907b1c2441e550187aa53fe341874ca9fb0f0ca7454fb8de653daa7ad4f529f54f2634093c8a9f729f41d1899aa9f31bcc39a4f6387a23d8a9e4c60f27921782a7bc6610e71531e1e88acea7af0f449eb4b4d87460e245a654c381ce47fa571d4c715c52c7ea618b1f07362872a7ac3a1073e2872a79c17b229153c634284e70d551b0e38d86c2a5bf4b7c432485d8e3e3d0c42e54efa98e0e6c57154ed905e4fb2a75c0c5217553a633e8fc0a5eb40b497a8566a9cf0f449f654e58e1a422aa71c23f044d2a9e33e8aa6a9c30e7c12a93e4a9bf0f447c84f7f8e4a1a1c7bf54dd873221d2a6dc6f30e611f663ec94da8d87189c361885f2072536e444923e8c4f18b431354cf873e21d2409c6030b96204c42d4a93a99e2d3c1e18a92a9b307040df808d018d402e02587270cc61a1c8ae8265043e05cca50900a954f19ec553500d8d0e4032a6bc65b07423eda9fcd3f928294f4e34393d2a9ab11842ab54d38a6a14cc2838438a9a31f2c0de54cf87820efc56853c184820baa097c12f27815336379903aa99713cc20a54c7870a531aa64c1691e6d531e1c489b0a98b400c1f654c387460e744d85493a9260e029fbc4e727ed217635f885ca8df183c35552f58a161434a37864ea2d301b401e803700ce4bd48b454c18cc6139ca1f54bf89ce11dc25454bd875e4f52a5dc8710ece0fb2a5cc32b25d60cc2a29d39128a5510e99190bca82f505c1f9512b8cde1574895441988c210628f6d1ed261d0f5e38383d68d2300f401d85e883f707eca2143d78d220f5c3a654b79bfa4332944c17f251152d60ed829ea967198ca58c47b095552be1b9948aa95b097ca4554518cb643c416c825528a221faa55c1350a120432825c3d1209552a6386834aa94f183c8f154a58e1e41925c6c6031719528e3078950a9431b4417f83c91f9205dc83881731f95527e38790d4a93b054c814543b84aa0b64a1d549ba63602c2a4cc0d904764472a4bc6450dc152561e48568a927097c1dd54918d1617e235fc62d0d7e0da21bec38106fa0be41dd548f88a61dbaa46c265291705ec7e4548987563e9aa43c1631f91) (ReplayFast.packedGroup 6 0x1bd637183210df20f3c32995b10dea42ce550867d07863edc1d189de8deb1b8c19086f92a4a1b2c87b83cf0ca656c485986f50d9249bc9fd83c3155a15d44d253fb89ca11dc1e7865306421be437a86e30d921b1c7e0888b210a198c9fd938b0d0a51041419254a4df19cc33e9457152142ce1c583c121663edc7f58aad0cf62acc2c78aa124de2aaaad8c3cf0ca60c8437c86e3284256c41c583c12b7742c47db8feb10fa19ec5ce882f2b7556c636590f7284254de1e895250d9a1b1483895370b22164c49e8b2f27f22f12a9bcb97164e249c2c793f91729549619086f9079e1bd437195252b62194ca9b94952b8642c4358887d10ee19d433d867d105e3c943a083bd2b8a5084add8b9cab8b2a4455090fb27f5570ead883a107460f3c1909495138250e44ca5537864256c41e795c30cf6194c98a95c5071654dc59855c5864256c41e795c30cf6194c98a95250de61b2cae283a3272d57160bd8f50ab8756c4ae18b990af6277aae1d5b10de61b2c7a4936d17a656fe2bd9396ab771b8c36694e6ab630c8437c86f32b621d04a7e902f07822adc5f995bb167156c6a9283210df21cec1e786f30d8a222c3e495b10c02180c5f986812116563c10682d723c62adc33e83c310d23ecc5339439167156c6444882f11160c8437c86e30e2a1bcc42483552b622adcadf83c91672096433e83212a4a1be436590f72b8556fe33e95250cc61bcc4aa895306421be436686cb0d921b1c36295bf06963e445f9820d02621a0411188691fa2299c327825f21ee094c59c95c397b6494c4fe55b186420f3c37986cd0d8a0f44ad8834aaa4b570c19086f90e360f3c37986cd0d965494ae094f302f650c48d5954d0e7a222c8afc5c716e62adc9748a6722be2e82a92d5250642570c37c83cf0b8e1bcc37186cd16e62ce45ed865508de0f043a0888b1112557c41795c6aa4b5494ae255c7956e0f44adf93ed17e5549619086f907821d04444882f11162124ae183cf0b8e1bcc3658f4916e62e8432a867b08da50dcaaf8a67156e0f44a9255c58de62ce4ae1c321079e5704a4a95c32b8a42c41d189c0ab8b5704ae183cf0642525437c86cb10fa21dc4178f25205e1cf43a08b35077a3d2437c86e30d9a4fb454755c386421be436686cb29e605ec8d595c310ee3c9439e94fd0cf62a82ae1c17b079e42c41c18550ab831bcc85c54958df20e2ca4a4fab8cae3eaaadfd02f28962222547c67b0cfa2a3aa25c82f108e0c841e786cd0d8a548ca2585ca91db120447655bd88da5582794c2591e51525685888771e4a5252ad8c20d044a548c5f9552586421be41e786f30dc61b349f695572a4a2fcaad7c3a3139d54de2bd89c0a92b0f043a05135878644d25fbc3c1233524963808a0492470e2c4e443298d963a44194921d0acd18764fd857d16e10c8630e8bd906422cdc49188bb11725252491cbf70afa48b449189252929515e7f293fa86434f14a9b8bf917ee0e2c1e786530dc60f048c683211569466e3a187410c56466a190cbf7079e0e2c1e086bd0ca61b8c7f583d117b22fc42ad945706423b9a264c64d09920b52a9bcbf707160f3c3659537078256bc35e5537a78a2fe23a3c7530e8d2fde3798bf6a81b1b2c362853a97d713b4a364be98d963d225e4c3d12a6d252ea1090b88c3b1bcc5fb857513f50f3e37a8beb0dea0f3c5ea95bd2b610f3e37a8be9166618745e48ab1129625241e78bef07861bd45e48ab12b621b8c37c867d1f6e0e8c4fb4be98c3a1bd45e48ab12b621b8ca068bef078a2fa48c6540d8dea56c4a068bd50ada2f7ca3bc75323f95036a3b81630d9650349dd54778dea56c45e48ab10c3a40d61c59465206a4c3230ec6f52b622f2455886cb0c3a21dca3b8b332b820efc32c8b6d0df253f44438f43227e058c7a895bea8ef1bd4ad8865b2872298230ec65b14c23c9430e8b3328ee542c5f7461d8c3a18941df838b0e7e57069e28beeab7f2f540b489f697931bd45e48bef2b62215c3a98bdf0af627daa76c87d105e21fc42486fb0dc61b3436285f128961c525f4c39713ed2f261e886f517922f54ad886c929da2fa4530865904b62db47bec6871ef92f2637a8bc916661be41e88be90c4a187492989f697d356c437a8bc916660e2c1e086f90dc61b345f4930ca9db56c437a8bc916660e2c1e086f90dc61b3432d90f117d33fac43e94ed17d12f2637a95b10d9a56ec79e83c717d20e0c19083ab0cea298432d931529e63ee45ea858f179156f62ba89f6886b04dc21a55bb878e3cf41909456a4bf20bc1e393ec825f44ec92f812f0869515e36686c528ad56e602280430be556de217853a8433555c33282e104321aa435684670c3556d6331900ca33b46741f655b38a9a3bfaa80c6c52a0156c637a86f317d956be0b18562ab5b53f47a29464ab5719ec2c8873ca6df4dbc43255a9899a569e22d843aab4b0d5c1f555a389ea129a97bc46725ed56861ab86e90e29567e3aa957cab3b1204abb559b8a7e3caaaccc6f90e795176131945caa6704dc3878693018a0f447b181c12a66566410f82192b3645fc29c8535012610a436f82d1108a0d32acdc15f00f6116c23284ceab330f447da8ff3279e10bc13391b8aa67031434980ef01da54caacbc023004e05f2900c6ab0d5e19843ab505b8456416a3ddc7970f764802acac07f0171)))) (q (q (q (ReplayFast.packedGroup 6 0x56aca7e8a331476204c51c865f27161a1427685e90bc628d6231936a90b7222c424899514c615cc409885b149629843009360919f1be41e4901106aa431c106870f05fe41c492d88cf293e3f240bb90d3043e088c0ed8a3514ee53f4409888b14ea212432f910d10b5571e2e785cd2942234c40988d4ab8b297c4ca82ff0792496c2b78a5c9ea746e47a94f0989ca133a704ce0909723c22ae1cf131e1a12d470750258d0a01340238477204937966f28e75030e3932accc67b2b313ff68048ffcab83116c23284ccaaef4024a929576ab771a34112942b22554f869ee8f6727c140de12a903686530e8432d83c329d20b6412a832911161f0ca57c19b04f521e6921817b295e21e2ad8c17b207d5106024804d0a7520d620b87f509ca510498984ce893312642478834aae302b4059866526354d6e24a84b723794416026935a87270e4c8825531841a54c2ab7cf8923fd557e1e092308ed34c3c3b493d8aa7f0e5412b83c522c319f43ea47dd8e021f7289bc66f075e097c8b087388e3b0dd41a6462b869606d41a743718b1e14043ee913706e2221c315871ca85f1404a1755379fd23f3442d47d98f9e1f62a92c459087554063a78856a9db1adc3954fb18e063ec2a4bc725292e159aa5cc46d2ac2222aa44c6ff0e395186111918ea8af48c47a295508c5f0f042c787010a020e240b4855f0fba18ba7edc5c70ca63f6c858544b8b9e173430d51ad84ae0e541e087d58faa512c35b91aca8973f0435987d48c63171c32a846d0c612fde415888d105a40e45fb542b8bfe17ec20093b2a7ff092c1025225860a09a41c05023a63602aa194c67d20460ca43f186b324494fee23c95b4904b08949e746299e4a2094280858f0c5242a2894c27318a13ec633b8fb0a0c30eaca1882f922524a5c83053cb810e00b29e1c67d07861c727d7c72528c11f7e1c383688d771b0435d83c50fbe3eba35ac6c10d761ad41c5912187824f0ca9f93cb0e55400e0df808d03813fd6ab889cd07462d6279ac70d0d1651fc11283d1018a51b4a3482cb025a3dc25dbc253007600e419744e989d24aea473cba7176d1bd612994b88de708fc9ff469188ee1a422ebc75310ad094ea808252879f1b042af437786ee406a1e5c3cb29fd0ca6878900320450c864f9857b17a5094e3798f3506420ee412988e716ea44845ee847b0dea1b8c5fd83cf13fe0e8c858865310fe42142eb840527ce079433183288643094c4738b7522422f7423d83cf0de62fec32986f50dc60c844ff83a3216221fc84285d7080a21f44178be91fea50aa79ac2530de62fec4ff93fb07562cec79a90358aea2f7279ac3cf0dea094c3798bfb064227fc4738b750dc61b2479a8f7f15713cd623d8653074642c443f90850bae101443e882f206a058c5f48f3528572f9c7f08bd0a7f7094c4738b750ce21bd437186f317f60f3c4ff83a32162194c43f90850bae10149f381e522422f7423d832997d22f9c3ab81c91d220ca488791fe97d72fac5fd4fe18dfa3f82937c45d08713eae2e38faaa2bf07741364be98cc613d423d84a48deb0f3c190860304a62fd45f486f511cf239c129857d13fd2fa61298be917ba4486473825317d542ce76585d51d4d2fae2ba89fe97d31b2c87b4bc9a06a2ae24a1c58713dd239e12986f317f51bd6129947316e917be30185ee8d7b0e2c1e08fb68ad30ef4a76425384a61bd4473894712861af41de83c10ad22cc235ec8e704a60c8437c86f50de62f945e48aaf06920f3c37186cd0d9653cc598838b1f6e1af433d816323562e625e4c3490dc619f41e18fb7074627d2473c6f50642549437c83cf0dc61b34365858b0b12239c3298bc91e922a845ca867d07863edc1c1838b28562c9a5e4c8e72a4a162c37a86cd29e62f2459383c122412f265f486f491cf54942c586f50de61b2c7a48ba08deb094ca9286f32ade239c1e786f52161239e12983212a4a1be443b8f2529fa239c55785851559239e129952511ce16142c78bc9178d239e129952517a616245e48bc48deb0e8c379939704a71bcc37a90b917d22fac1e782530ca60c8437c86e322be42cc5f583cf04a6194c19095250df21b8c33d859324de3edc1de83c307822a4447288e70ad149be366838307160e8c4e0942b13e1457e5f583cf04a6194c37a83212a4a1be4371926f16b615c45cb4beba2be2fac37a95c0a2bf094c8af93fb224254da9fdc3c12a6d457e12986f50d9a53cc8af83c1164a15f44e0515f879e194c19086f90dc6448459389c10cf60e8c7db5121879e194c19086f90dc60e2cadd42538642549437c86f30d9a094c8908ba10cf616442c98bdb179e53cc59c83c11f820f4409b880b1112512c5f951218de6094c4aa89532a4a2fac5ed858f2a662f3a129c3210df21bcc55b94fd11160f3c37a8b730caa549438d85c70d9a094c5d0915f0b2211b42c98bdb2abe2f3c59c83ab2855094e19086f90de62adca7e88871e86222c1e186f516e61b2c1298bdb2356058c0bd89fd16720e24a3242538de62adc33e83cf0caa0c8437c871b0b8e11bc799955f10a2299c59c825329111bd61909525079e1bcc36590f70dea2f6c2c8858f17422f3c23b942109ca448455b8bf30786180c8be841b0d0a133237ac3cf0ca6549436590f706421be437195b10dea49be33d8591155a0f0c7db83a313e5) (ReplayFast.packedGroup 6 0x12a45248a8916b22e4c1c38c5b1a86124c6a34a498c8a18d42548a4919f6316c6a18d470926294c1398d4d1a4129261c583a1149133166348d091a9609d4544838b1491320e1518b87076a1b7436490a4988b118c30d4c2997de2fd45fc8c2921612c8e3228635095235ec6358b231acd0a8e1a28b87076a0d841af86470b9a18d42e782a3053e0c7c17482e1188a186c23486a10d4601940368b3b15720efc6ac8c8303aa2d0e5a18be69907430c86b85c0988b191c31a8b87076a0a8c1a2831f26d609bc184936d18d2342468e8cf5193e45c40ec87af0f261dd41078c450672320c6ab83bf139a4aa40c98cee988b4b6c65b43b5868a4db4323863512e2240484e83b5188a45ac6a5483990724f9a614d0dd0b952e1e4ab94a09647124c5ba471d98a2336c1398cd687c7069c1a943458c8e1b7431a83e3068a2c8c8b3871d053e0eec1dc8bb729411c761a28b2307c6459c5c3803720be1b4436e85d30ba21b2460e8087065e00b41db81050e392e1e1a28b2322ce0e0c5c34beb998633141f48cba970f18f432286db0b9a18d42b38beb185230cc50a86530dd642c42be857b10fe2e1c610908509ea4952647c3e92252335a5c8c245044d2c8e1f1936d23662e4436486dd06563dac64789bb16460e8c7884b9187c61b4436e8d3d051e4dac1a583c917213cfe234944a97231b7469e83e317222edc1db4d3da3660f8c36e86c928120eea1a2c5cf0ba634f48d990710482089c17083450772069c8ae43459a7a41c42e785d30482089c17091b3068a0f8c9b686470dba1b241958f41188a45ac788cd4b1a9b1a846a64c458b9a2a245918b59070e311467d4d3d8b9e174c8388d3d2922091483f4d3d8da21b7469e834d02a24a7c0ea807300e23c4269ec345159a4a9267cc07300e2512a62ccd1f19f209cc62c43e3a6da0f8c8d492ab0c7a18d4a4943e380761b4436e85cd0ba60f8c123820505c23f74868834a87c73cfc9b683e30496431c8b343e39a7a34bc1f18d4aa9271aa43ab9295292233ba79fd36d064e1b742e686c917f63cfc5f754918c7a18d435485b70d5541fe83f82269e23417c83883451e214fe601d86470c6a0a840fe80eb00f533de67b85d51a494eae24f8412a72f0e84a2851838b9e1744294843aa1a3173c2e982b92366417c36886dd0b9a1b248d4910d22de0cb407e81b90c5643425c8d05f0da21b7417082e7051e3f748c1834a971b2e345c84a8784e6317a541ca870c062a0a9b6c5cd26da2fba512c5cd074628929b6c5cf256f2fd43018bf89103220485851b38da21b742e785d3069a0ae48d951a5a56e335a8c1c6d10c8e1b7431a829f26d60b84173834f230604c48d2536b8c8e18d414f82e105ce3f72966cd0904e631a2622cc4503d22a22964c3d11aad435e36886db0dba1b5c36481af0356435a937c5cd0ba24d2a930c5cf0ba249ba92dcd8517a22e8c2c68bdca34b06e486851838da21b742e785d3044e18aa8b3d2cd2591449e36886db0b6a14c2886c5cd0ba60a2c87ec2470409431e8388fdd20ff18f432383d1254a06b416850718da21b741a581af069d41562da90bca04f19142e686350ba2117c808c4ab082d40166728c5f199a034c0a1907e9f7704148d24f118c7a191c8028fdc9907320c6ab82af1a3939fe233944a950b28bc5128603145529de31d86430d5128ee3438fba946728cc731818f1b8128ce0c2819b1b611f1e3e38e33033636923e3c197150917ce07694348797119482a426ba18e0f2480881370e1e0bfc838885b07960584135817702e628ec0ae80770be6070429994d3098a16ea135c3c9202205640b0885b218e090c38782ff20e204dc1c08a33295609ac51d45f387920bfc92d85f30e931d24adf936d17b517ce863885b02ee1c3c17f83c920e23c44869821f2022090c09b83cb02c205cc51d951f070617cc1aa820d24b652f4ae287c71cfe29da788c70f026e0f248c19010950b06846e04a3b8e1e088ca0795388be70f2480883cb02c201dc09b870f0be64984a6945f387920bfc92d8a3a8797216c86383c92022090c38782ff20e20d8ca4885f3150a0f2c5fd4a858e1e0f24a7f83c905fe496c2f9903513fd1d1e32d930c8be7431c42d83c92022090c1b1825329421c3c87e82ff20e2527c7e4817721a6088c87d93f906aa083409b8a851e222ad437287470df243c443f887d109220bc38b853d156617cc20d85329e23431c42d82530e1e0bfc1e49071224e0e0c87d901106aa08343e3874714c92a16863885b04a61c3c17f83c920e2449c1c190fb29224fe48088355041a2adc3e38747150939fe4d2856f155929de52f87c7155d29d61dd8fa694772f745f38a398ade27fa519d149244a089a4b5d49306f5259601582230871233e31993aa90b7216c1e482ff24b6259481388ce92cb0f2417f925b2172216e1e4885b1e7a01a4863901104860eb41b143a9874e0ea444b48db9cfe38ea467d36d272e25ac2bd896490b70f248088355002e431c12182270e0a01a41b190fb10b51f1e33e83c305b21f1c843485b92ae23344a788a311ca1be4a6748138b5616a47884747879240441aa90c7041a1d1c8b3863d29424eecae388da8e8f571440995c50e1e1d1c5344813919a233c37c86db079240441aa90c7041a1c3c17f90710e4e527c7e4817721a6087c11181db10b6)) (q (ReplayFast.packedGroup 6 0x83c3d880bd1a2a0f643c58047158e33fc5518ce50286028c01b80851f9603d45448d430622065408840a3817a345410787b107b22b1c1098aa319ca050c8338c5f171609bc41c80a2971733fc11580e3049a0bac1538b8a958f011c126820f20ce17342e9803b12e208148b7831d061209bc62f8d43033e472c967813b199a3eec6564aa3817a4aa21eccd5f0b9a174c06e80d101ae349463c8c5f151245bc5638d4319fe09bc90740bd8426357c1218fdd017a03740688d25057631e2109c441042502f605e833d195a04ec5e080310ee21e6496d40bd84863f7415385cd0ba630a43cc878507b2349415d8c792b2a02f462f84b1096a45bc6ae8cff24c208dc6b243d9866e35442e6823319fe0ccc18e83d91a85083e3ca8c29041d0c6e65685cf0ba2110410988031aca11246ae843b053b144442642138b9a173c18d909a841f345402187b900621b4431e85cd0c6a174c60880490672054c3a682a31ace2a8c6b288610462084c2f68d5d187a083c0ec8cff007625c41248205063a15743ab829d20ea116c6af86ab1ac245bc0a38c5f01ae1daa61ecd510da218f43a683c30545085606d81ce842735442e7821504260aa41e281d91a4a2cd467f91a921f613da551cd631aa21b4431e8d671a2a191436d86470b9a173c34f831b0d42357c22e84691a4a0b346ae84cd0a623584154851309662a8a608c795182130de28885cf0ba2145428c8d612b4e3572614c33d18234b6c6564beb808608c43b54bc18086010468a833d19592e36106835520e12e2e0218cff2586076484c4b878c063592430c44110c211245acd1831ab92d4e36e86c9221a0cb48d44b4395aa35943888d61164716d46b34ad58d42359a563c085250d2a2604280aa950f49244b88c970612064c0a18110950b443427b8d4304de066404e4a8380fe173c2e893192676357c25884b927123572540c22f041d29fe1f48ce494a71fac7f44a49819a036463a4a25848a39fa2e2c5c5009618f432383cd20ae171636e85c4937700e42e985d1011a03fc01649a9837204324c1cca9196e17b4657497792ee35aa461c8c319cd25e64bc845508a635d24bcd18b1b0125de6bc85ed1a3124060ae8f9a918733642f68cee90c3113c22a8d6090a327fc5f3857b17f517162e29148853b18d432392d30c7a01ec17493a327f20a7238ec31f25351ae68d28cee8b8b05cc0bb8fca85cb18d461e42a385460b9438e86b90b8a0d1442845c585461c7435c85c526da0b942ae89a3068a218434f8d2f19de0b641f092c91351218615186b9143e18f431a86ab11860a8c35c92b110c1230e15186b90da21b742e685cf08d20c6ca258075048a41942aa471da6da1c7435286a11af20a8c3aa85c505ca287c1a285ab19dd1c7631a8c3d0545171615186350d922b1c2e246b98eaa18f431a86c910a2319435645c5a6da0b941a2871d05ca0d142e282a30aba17342e993ff0d7221840e48185033629fc5f5937918ae323c62c486190a21a7c67492b517cd1ae617283450b8a214434f82a30aba17342e993ff0b9e1b2448086b917ce072495748518c7a18d435486ad1a62200e1288e7e8b8b4db42e286058d4a1a8c6c445c585ca0d149b685c50c0a1c7667781c912ee25e461c4605849e512a2e2c2e526da0d1431e86350b8a1a9c2348b428b8b01b403286a1187233ba27bc5cd0ba643f21a2d1ff254d0b96151855d0c7a17142e686350b9e174c2e8807300e2019c06482050c360d1417286ab01d613ec27b80ef09e2104c96188c3130631045408c43186e2e2c5e0871d0c0a181c0e5865d0cee11b43b894a10f322d4c38f825710a2200c4308c11024e04dc6268cab04e6329a461c5cd0ba201cc20985d30aba01c410285cf15062e3467b88c318a6026c54248c38baa2a1a172c0730b9e173403885d30546157410286450c6a03a407882e5253a4a045c688390baa1244681483998be12546af42e58b9e173403880f105ca3f7407180e901da0b5c2e982a30aba08142e28c4115022b5412a86791072311c66b8c5118de336413a85ed055e339c1f791870fd212645c548398b9a0a8c03985cf00e2186c31a863d01e21a9c3aa8c3703922a121dac35721110d1603985cf0b9a01c430d82a300be019c31e8635068a03b40788cef0d4e1d541da8c39143d0ed603985cf0b9a01c430d92bc868b01cc2e785cd00e2186c151855d0c7a18d43558d2f09f603bc1a28cef14fe07244d143458b9a174c03880eb040a4b32151cbfb068a4db415183b506aa17342e788c304a2186c8ca8065137620e2461c6d10c7a1b6c36e86350b9e174436488c300f2018c1268c1d0d561aa43ab85b109da10e4a4b853124b5230e8ca8d4b0746230c4ddc6470dba30741bf8ff4920317342e7825118890ed61da890107060d141aa883892030a8c9b6863d0dba173431a85d30d92352c1ce83a313760cc48b786a90d5634bc3ab85b707ce33ba1dac34506aa0ed41c188398b9a173c61443b5868a4db41aa86dd0b9a173c3648901066207945f78bf510722fe2151c3450c8e173431a85cf0ba62e1c1da835f0546081418e82a1144a177c5244a2597f60d145c383b505460c740f2835526da173c6a5838b144a2cd441c8b56949339fc3508b2285470d145c383b506be4db432285cd0c6a173c1518c83232a331430d8e7f08c6) (ReplayFast.packedGroup 6 0x73a05ecd63000a325c36886db1ac202f42cd921d029e339429a819b140507be0ab939c821f011c4dd40bd8a22144c051cd5d013b173c2e89524800b028c69b80bd1a4a29fc0f7810f18be039c04e80050c8a18d418d84a5158d07be0878c5f01ce0d12087c0a3013a00140c38ccd0326339436886dd169102f604e8005017a068462f40bd814634dc01b80e9021e2e3468a804b048202f48d984e102a2357c03d831b23d1043e04e800519ca405c0ca95931a8502f607480bd014634dc0878b5319fe0c3c04e81450062173c2e982b91aa246cc0f787710fa60d741ef8ce502a22d0c0ea41ef90c2084c6b286a31abd02f6021803f12e102760518d37021e08e411a8d2516a633fa002c0bd1abe028c69b8145000a32b407b81ef18be0824088809d01ba46cc6924209814634dc2e685d306120c3c1868cff1a860a5410441ef800a32b407b80bd1abe028c69b81450b9a035c04e811106120c3c9508cfe813b03dc0208d5f014634dc0a280310b9e17443c4878f0f261dc422084451aba4d5421d4005817a357c0518d37028a043c01886dd0b9e1b24024821307b21f4c3c784e1000a31e401f876b0f62027467f832f061e4c1c0888ccd01ea00340f581ef041e317c1398d25136a0d7456a8b86841f174c2e880372795027605e8d5f09c200c410980a31a6e05140028c79007e1dac83383d90f1e0124087863d0b9a18d42e985d100762d4c1078309022203d400380f9005a33340438c5f013a09bc9ff86aa841f028c0878b531a4a00fc69b8145006217342e98333041234541378898800b02f46af84e107b21e3c1098049014634dc0a280310b9a174c5428d25000a33fc01d8fbb199a03e40888309061a0ccc95582091a8634546b2826f052a2fac62f9067041d00161ec878f150a349405e8d5f09c2084c02480a31a6e0514018830f260e04446668005001a3eec3b580370f62317c13981ea950b028c69b810f16a633fc98381b31999138606880db18f206b467243d9817a357c3d984e101ba03441ec8d2512e331e468a883f84820aec7ee44e1817a357c10980a31a6e0514018863d0c6a1dc40228043007e357468a8c7909c201e422e8fdd05761aaa270c031017a357c10980a31a6e05143b880451aba1ff42e785d10872460c2588d611ac616842704233a66a317a109c44108a211145ac8d60841f020406a809c817b02f467280ef06360d1205ec0a31a6e0fa411940a3841e419c05182131a4a25c4672819701b226a40a180bd0f621e2c1f083e71aa2350c1ba8a8526f2436c137855d19fe0edc184883f001a0442542c0bd042634944b88ce507ce350c1f08d5106ea03640cb8143041e1e2c83386470c6a317c542809d2396001c1848a87053e0eca4d4c0eb01ca317c63c8a8500fe02724b8c0a301de05740ea831b8b6e359a109c213014502f64b8831b19ca083c8338ccd017a317c0c389a91a4a03e4051878b0c7a19140888053028e04ec9a692cf1ac232b4245826f08ca43948c184d7018a17ca4b8c20f20ce333405e8c5f030e26a44b88d249353035454292ce92e30c6c672830907c70574814431b999a02f462f80a3041e419c9688a8504673494109c6a51acd02f666680f91782028c107878b0426339480b814302220c244b88cff063602f411982371a4a1a8c6b2431b8146173c2e8844100ae200c6b2886108920c6c6ae879908721e1425884c5232631e2109c0a301d6083c3c591ff0b664ea46b040bd814603ac66680f9041e1e2c672901702860444184897119fe0c446a180bd1a4a093414782eb22ba0eca05ecce50286333401880d90ede1e0c05e8c7925da0aac1568d15066e354205ec03119ca050c06c876f0f56405c01b80a3021e1b6c36e85d30ba2011c042802d021a054c6b181cf0b32168c6b084650aad028e10787b1021e00c436d86dd0ba6174405e8d1500860f640518d25045a0f8c672814307c2354455182ab18f2011c5c58213006e02144d4802c84272e2c1f180bd1a2a028c692822d0086084c0188c5f150a40125c5c0a31a4a02f468a80310086083c3d883d9045a0f8c672814307c2354455182ab036e31e2551c2130ede1e0c322863505be09bc5428c5f262631e49768ccd094a4fd21f1c3e30146349405e8d1515463544154863d0c8e0b343228635094a2694563c18b034233348e08c5e87c7028c69280bd1a2a2a8c10787b107b2419c36886dd01ce038462f8c79150a01fc04e818707c63332551c0bd1a2a028c692822d041e1ec41ec8043042600c40d58ccd035e06c46568c790276445c9034a858b9a174c1378273234e33fa051c20f20ce028c63c8aa318be2a146728ac7171620e49b14b8b830e06ac6664ac7950a33940518c791546317c03f820f0f6202f468a83d920ce18f432382d50be609bc0d0809c950b028c63c8aa318be01fc10787b1017a34541ec80430426357c833803102862a140c98cff26c608ac3b787ab0f0602ec26d81ce9547028c63c824d041e1ec405e8d1507b2010c10980310c7a191c2e685d30d9245bc0748cff04562a8c147959305d6333415382d501062b1c67281430ede1e0c05c4ac782ba07548ac83cd246e0ee2551c5d30b9a45bc67f80a3017a345410787b10f1618f43238d430622483c1379287010e333407c81890222050c09d8ce5195a17cc19c82d48147))) (q (q (ReplayFast.packedGroup 6 0x419c27b8cbb082e4d3227bc83f19b2011c2e985d1011a3eec0168ca501ea484a20bc48b082d138e64684e3028e13da271c0470ba2174c01e8085005a03d46468ce919de063466b85cd09c6037466d883f19b2076456a82a7057e2d2c7dd8cbb03162d6408887890eea43143ad4b59861252746f94b4b907e1b4436e835295ab20fc02385d10ba600f4042802d0da21b6c36e87cb15aa04345a4c1b706a52b5631e86450b9e04cca3d44e3a66a33bc0c68cd7046e00cc674845315aa1dbc406848b2526114c67585a709c52b562e680450eb513de9498cea831b33bc56a8cdd047a30ec67484530b9a174c2e8929319d605345a18b5322de443427b810f18a2337c13784170fea32ec06b848b19ce06340228f6c968718f431a86aa95ab30ec2e685d30492081431e86450b9a18d42e99291095645bc9d140bd817a33c2542c2511f1d02f600280bd252616e440085cd0ba22a14231841315aa0752591c41315ab191431a927c958f13147ce4aa38db61b740d681a902192a1631a863d0d4d02f661d8004814700142e780a309623e7494e845f017929fe09d91ba89a312c42c58c028467318425c8c668147028c11984d08eb71fd467344d1800a30ec2e685d1000a4d2c05a863d0c8a29fc2688d710b9a173c3ad4233814602d4002863d0c8a17342e7841b046649bc61d84d11af21d6e4f4875b13cd26a609d95868f47156c28c87a28f0f111c9d24233814608ca3adc60313d508ce322841b0c7a02d426c84d113bd028e00286450db608cc0518cbb135226d467480d10ace4a4c67585a708a21e1c245875b19ce12d45424a878ca61bac7f5475b81a2173c7ce84b10eb51e1e4da8ce9016a18f432285cd0ba2104c039845701661344673855d0f0d26a665d818f18a1028e00280a313512a0e03081d494ff17343fa4787896a1e1a4e9c56f04e5028e05a80050c7a19142e789b50146134c7ce40a38466028a400c07725391e1e3c38b630aea2d723c3c5730afa2ed2051c005136a274c53f9293150e1e1c24580a28f0f1b6c36885310dba1b24a4b86450c7a02d426887871ad635b45418f3926ed1e1e3c38d750a26156c5d2478781a24c5c3c388010b3a4c92543c6db0da214c4322863d016a13446688d39199d2a169cf931694ff334c0c88d491ade26d46bb844501a2274c2e685d1252635fc2d38a830f0e200426f848b0826118c53f4a8381a2464a53fc0e70c7a18d4059828f0d55274e4da85cf09623e7405e49b58b9a174422f93aa846702d4002863d0c8a173c11989b5010e4d5c2698f9d017a1b444da81050db6173c002863d0c8a02d4043935709a63e7429d937b0aba274c2e780051f3a4a4c41c49d38c7a191405a84d30db615845d28575175d26ee1e282a2936b00144d4d027253924b62d9939490c341f460140bd817a35dc25a8d6e907337bc41c85130a2a32ba41ccd6d0a3232ca119c839016a001431e864519da323443084d319d212dc2e78f9d191a21846748ced0c8a1b6c2b081a10b3a3144119944725390416024810484671b4436d8233125a14ec082c105041d21862e685d108be104c24f81a118a120e600280ff06374a7403b811884671b4431e8c0324660a8a05ec4b7097235aa051c5d1000a173420b4005814602f4666800525fa325a05ec0a3017a0c6c41c8ce5030a08cc63c8d630ab61b6c32281630ace18f46af84d3096e278a41cc0a3164602f22e1d26b02d908ce6b188390c6a19142e184a5008e001464b89bb199a063c1194839808e001464b89bb199a156c31a86450b86129436d8567266a20e44e945c3814602f418dc5b11acd028e05e8005192e170c43080ff199a028c0c2831b19c9028e6b086db000a325c0a78cad0b86028c322886101fe159c66686d11ac614d49b340a38a22145c05148618db6001464b814f0b8632b46b086452422339495f809d1aba145c4308ccd0ace0614500855b1ac521866b08005192e053c65685c3257e02746ae85172422339443089f08b8735840028c97029e32b40a080bd0b32191431a8d5f094a26a467280db0b8603fc0878861169631e40e78c5f10724e6c3d445c38db626a405e85c30c6a191425285670eaa42e24d4c6350c8a12940028c9726fa487490890b9199a00842ae80b118be20e46b1818f0ab6274a4b8c6d10db6012402685369133011c88f4861800a325c0ce819b1a86317c98e905f18391f4e0ad84650aa9138623291f887b303f47e5435d977a41e2109c5790af62e1205ec6450db618d46b18561017a33342ad821318be12b40c78a0b13a6166c2cf88391ac24e5467242139ac602f4666855b0c8a1b6c2b08005192e00e436886350b9e174c2e88213008e02149899335005a157425280fd195a30dc139853b08b24b02139cbfd140215ec6004213800a325c0a780bd000a325c96581bc817b191436d85611ac6001464b86d10c7a03fc08780bd18be30740438049009a51040be8cad09ae3fdc61b8ba712b502f60028c97021e026405e86450c6a12b463c8d630c7a357c26988390b3a12dc5af40bd800a325c0878c790196358c05e80ef01e23394692859f03362a0c3c0877f20ce1e9c4d481cf029234da05ec005192e02f40ad84650c8a18d404c84ad021e31e4065807f1ac618f427e84b109ae460c65680bb0efe1e9c10481d519c908262cf819b027a) (ReplayFast.packedGroup 6 0x41462781c7019a312441f8c55251a1a8c63481eb18c217b402380050b9a173c0b5910d18a6175415f897b25890afe08280d3038e0334624883f18aa314c0ec8005251a1a8c6348c4b01f205fc0f58c610bda0fdc0278057006a01f4008875f0fe21e94212842702da1634633416b989e312c0bf883f18aa1a8c63486470dba316c1bf816b057e1d6e0dc8c5c857f173c1b38b350bda030c4da8c6082d720fc62a86a318d2011c2e781b918ba0d9c44d8b351f9617b4099809d18c104160e380db02d61dd45448047107e351c68c81050eb60afc0dc83db1aa51d6e2e985cd22de340c60e8c9b241e09bc9d042bf81b605ac0e380050ba617348b78d0310aa17546bc8775107e011c01b80851f96032436886db0dba04341a9824f006e1b4436d85cf0ba20afc3ad852f1ef6056c29a410581b605ac2e981c70b9a45bc6818775008e00dc0428fcb01ea2a2402987af0f661e3c082920d196104166a380370209215606d85d3038e17348b7816b1a061dd441f8d19008e00dc0428fcb01ea2a246a3805310aa1ebc3d9878f12ee32c4082c10507b24a6464d8311022125de029920c90ab076402a81ed04de4a1a0b5c0cd02d6071c3528c848e3b014c02b871c8c0b1b4436d853520a246ca0f5c4c5136905ae0b586d1020a071c36e883f169105ae0238037010a3f2c0e3883f0d46174c2e6916f009e032436e81eb12ee031c15388550c0a26d409880f5000a191436d85cf1946329c6548caf130607641fb90c5166a159c0b587b8936b173c2e893888c0b18140e34977838e1a8c4bb86a51b1125de2e981c70b9a45bc0f584b1098a25dc41f80050da218f432386dd0b9e330465f8ca3199e10940ec81b90bda1ffc3a6838119962cd43df82a3078a43124bbc5d3038e17348b786a3010a011c01b8fcb01ea07ac25884c512ee1b7436486d10db6525c41f8a49037226d2524c0050b9a173c65389830baa156c61149b5810a011c01b8fcb038a04c40df416b800a00d42e685cf03b217543ae816b184525de36e86c90da21b6ca4b81c7107e013c00280350c8e17342e78d1b1a0e334c65a8d6f1b0a07641fb85d50bda109461187f903721d741c0816b16a107ae0e38085008e00dc7e580ab0ba617348b780f5107e014c02b80c9000a25dc06384b1098a07ac68d8d1707ee146438ec71d024907ae07a80530246071c02b80550f361e543cc87b50f421fec4da8185149235bc6808d450ab607640b78387070a07aa524c00507ee108c21285190d4636124dac00519a64ccc667497987ee108a4bbc085008e00dc7e5897701ea014c0914977838e0afc1538085015620fc2e985cd22de01543cd87bf12ee0f6c67e935f1a2525de688935f19f51ef63de81228e3b1e643fd8422838f03645248b5912ee071c32286db0e3a348c0db8cc30ace34b42ad89f28e3b0f7c9728d1f25b21c746484977808e00dc0428fcb026232aa40ec0f91f31028e2248770800b001494980a28f1b0604834453783024cfa27bc17f01f24b52051c0051876028a18dc2511fad028e00285cd0ba218d405186452021028e0518005136a0c6c06d80d90eea34a404280ab1a8e067493789b5107e17342e787f512ee27e218dc0a3000a26d495885cd0b9e13dc4bc831b2522122c94e87f500ca14dc5b18d811af235c464f89f9103a0634210810509be3354406878d2411207640e930101ea083c66a4b638a6e2d7e2e685cf13ee27e430189fa968727c44fc842113bd14de002831b253a01942e687f509ee028c01e8c390a6e06140cb8c8a8a6f1b6c36881050a6e2f2c56a819719112b560cb8c9c86372d7c8e48b5f023e0c6c051831f15aa06145b14ad58c6a1b2418d831f0e720c249248005136a13dc4bc80a325622e2c56a814f16852b5631e8635000a26d435580e9049a1b74323831f06fe1b2439c83092492028c56a8b8d170e011c9898f8f05c2115c3ad4b8798e231cc5c38c76971b20fc19e930318d92e2e36e864706fe334465f8cc702962e1c660833707b6332a5c3c0330086416c1d0838713950f6602483d886372e1c27b8005136a18f436e85cd0c6a174c36486ab22de0cac055802106352e1e5af811e96c706746634b5f900200125acc0d901a6315a5a1c14b027a32ca591c1491a752b5601f80a3000a173c56a81cf054e1e9c3d6877f232612c47ce8b230ee200cc68193171a012c8e1148fdd19e92b5683692ec8eeb036c970476da30a2f823adc63d0c8a13343e542c58da21b742e785d3044e0b141a6418d9b024b9c6b840a3800a063427b80a3100203840ea9491017b20fc95440a3800a028c05e818d0eb620040ea92910c7a17342db85b518fa31fc64093cd0fea31ec8938d3e8eb717342e88073164513de9378004882f03ec58c418d814600142e685d118de4d2c61d8b43082e33a4023803d0ba617440c680d718a2021401680fd2366105c02385d10ba600f4674818d01ae3144042802d01fa32949498ceb0b4e20fc07186d10db6173c1268f8f08ae339c46185370a2e16ec60244e387822cd20c6c18d107e105c66c804319de33a42298cd7046e00cc271876d0f7e336467782370b9a1fd4461918889c74a4c675814125b9105e6778ce908a632342718c5101ae2d0c20b8145028e3374ac88cea882f063466b883f19b2010c6778237006600f42e685d10ed6)) (q (ReplayFast.packedGroup 6 0x6ee017803f136505ae8b28253264d02763908727076d004626c85b8801b00340dd81050022329406481d500ee01d4a25400d8022003400284050c8a18d40b581bb020a004465280c9217a004465b81bb020a329400680530192001465992bf013a02ac657855d276e4de42458ca3179607bc9848c88837704140088ca5001a03240dd8005080a191431a86c90aba319425280b2837700440068005080a191431a810f02d732c40688c6d094a4cd2087c6450db605aa027c5612171004632286db0c6a1b24008804f021e31940b5c56109ea42e2087c0c9068a0042055c6450db615843a4404f802200340648005080a191436d8635094a45648e0855d0ace42e2008c00d020a1b6c36e85cd0ba6071c65d80fb021e04140e38cbb01f605ac00680c90c8a1b6c36e8011003a00840868f750ace013c66d80cf18de06ec0558467150a0b74082800d02d6071c65d80fb00221b6c36e810d019200847ba86450ace013c66d80cf18de06ec66b801d0156083c66c81d903d6339c137805319ba2a0490687bf0f5e1e6c8b893210612285a055c105000a101435c80aa841f119c1228f8f058906ee0f5829519be064467386d10db633b429d851926cd02ae36d86450ace1734055857517a902ae2e689f6809f008465d8005080a17342e9916f0d4602ac35c8cdf032227da008c1051976003401b80c90b9a174c05e8c6f019e020c66d916f0d46335c0278011009a027422c8604809f174c05e85cf057206ea008c005020a339c1fb8cef009e015401a8cd911860764008875d0fe21ee421280b70421071e0068105000a10142e685cf0ba6071c6748233041e02f4025804d18de033c66d916f0d461ae4461897c846704140e38ce9001a17342e980ff06fe31bc0678cdb22de08ca1bfc005020a00340e38ce901fe323436d80f501924704245816b00a61b4432281eb19ce33b42b0853b23e2146415fc575178908ce0028c8d080a1734ac986a319be1ae40d189f6838f0414119416b820a05ac0e38ce90467034406e8c6f19b606dc5a541c7801a03240b593790aba041400284050dba173436481c701fe32345f689fd0346337c14a86b910060cbc6f98b04838f04142e7820f017a012c026898718de230c06786a319b505ae006816b017a06f20b5c16b020a32ec00680c9000a101432286db00423dd42ae85670466071c35c86a310061a7c6984233820a00840648f750aba0a5466f819113f9071e2e68c270ab633b20b5c105197603ec00686db0dba17342e9810f99d2034406e8c6f19b602f4989916f021a09bc087810519ae20fc66c8053061245c490687ae821f4a6c8d940bd806e174c2e88898801b05ac06a81c7057e02f495f809d001a349c65580d51a56145c00283f7019631d40828cdb0da218f436d86dd0d920dfc0878cc301f606c438e82331a590dfe06a80cb18ea041466d8c9113e2061c0d48cc2801b46cc0e3816b01960414064800d107e47fc637400d817a1a8c15f92bf013a05ac065810500a6015c02a800506fe0e046758cd91186339c1fb8517084e4d443ff800d26090e0635292a919090dfe0b580cb020a1b4436e8ca518da06c41a942bf82d6035c15f8d7b01ae041467480d52b0a34a215fc1c7019242f40b580d5019604146378cdb03d60414351883f118633bc6738047194a11940648005080a1b4436d85cd0b9e33b429d8519181625748d29051048e2d4c0ad83ca838f05ac06a80cb01ae041400284050c8a18d42e781c706fe0afc2d9809d194a31bc66d8ce719da1a8c41f8519092e230c2568b7a857f035c08282be86ff0afc36886db0b6631bc0f5853a857f33a42da8d7a838f1b4436d853502d600140e382bf000a10141b3c6450c6a12b215fc839057d02f60b580d50196035c08280bc857f125c5b341c782d6035406580d7020a027405ecce918fa02f4694416b820a31440b58c61038e0afc63180d101ba312405e8c56857f16cc95f809c838f05ac630810518a21b4436d85cf0ba20d9c29a81c708b610e415f8c49019e315cac28c6a857f01340828c510ba6174455180c3018a00b403582be86cf1b4431e86450dba1b5c2e785d10d92027421f90d909a6402403c82bf9fba4aa20e3c10518a2055c06481d482d731340b581c718cd08ce3a6949709a20a8a0e3c519189603dc00283f708360414628871d046631240d492f9189d05ae6268367000a0fdc626816b18c60344624810f189e03ec63384b30e3905ae0b58c49019e315c63386a318d2312420d86d10c7a191436d85cd0b9e12e429d84d717522eac3018bac82d7106c36886db0dba1b240878c4f18ce14eca4b855b1789041602b800501a603340e38105251a3124351883f18d231540f58c6107ee17b40b58c4d057e313c07d837f084e135478f437f83d631841b3c51918cd0afe00281eb18c20fdc0878c4b18ce14649a9884c82d7034c08281c7251a1a8c63480cd189220fc62a81eb18c217b415f80471f7605aa15fc0050b9a173c01d82bf12f505ae08280d3038e0334624883f18aa4a343518c6903d631842f686470dba173c627816b18b60dfc59a83670eb50afe2ea8c5282d705ac01c83d9020a034c0e380cd189220fc62a928d0d4631a40f58c610bda00148868c530baa06e4368863d0c8e1b742e685cf18ba0e0459a80c10e9a26ec569416b81a6) (q (ReplayFast.packedGroup 6 0xf0c1ab94fd111e1d9c33383ea87530e9441c83810752231c46b82ef0df246bc1c788928753005441c83a5074e198496986431e320b5c01b803b283e0f141c083d90cfa00f41d48903120e1be4a7e888b0f9245e405a83b50d4a12a4479956108da134c47a43b5874a20e400a9241074d0ea616b8839078a0e9433e82ef21120e149878357235e1f6c81c86f70e021bfc3e4888f12c226148bc8fb30e8608348458fe70d421a8c49984b71ddd0e9e46c89891e32199416b92d30702097c48483b5122d0e9600a83a511b2262433283831072005401b803b0df20e9c48b825f07560a7c48483c329fa0b5c1ab9052874f1be41c188390cfa005401c8037007600f41e28259235e1cfc8da94e90d6e0bb41778865110e24247a19109176e0db44c088bf06aa0fac1f6871505ba07240c0928910a90e961c183a5074e0ebc48688f910720bbc44f91ae874f235c41c83c30422423c00a8825074a231c377866107061be41ab94fd1112223c41787670e2a172c1f6860111aa1a0435488930eaa072446843a58cc20e0c41c867d002a08441d883ad211e209444988df1192096439f91b510ca0bdc5db88d706aa1be437387150b960fb430088d503921a0446887550d5101761c58019878a1ffa00ac6eb0cb2084401d803d10b6005444d80190cbe179442788f9129e239446685e90c0225341d38f470df219f42b48fb68033005442d86eb0422006446e88c511d607a410888c511ba1ca401b803b074a225200cc85b119a00544a4806900ce01ac03683a904aa19f4375871b00d2019c035806d21623f6c43f90850032026c24685db112d0066858887f0f861bac12a865904fa07a447c401590b61bac245801511021ca43ad401580ba0054009801903f5220610888e505f22edc1aa8253007200ec7ab83830dd6220446988b110ea026c359945091030f0c17c8bb706aa094c01c803b1eae0e0c44082d91199216e01c803b10b6094c44183ab1ead220e42d803d22121bac32c821111060e0c1c0485b8dd6196444c88391136216c1c5918c90b7199442d838325a6097c1ce88f090b7226c41c867d11321bac32c885a91371bb447c483984222392375c6eb1136247c4668839113308441e188e4907320e401d803d1132194c47c86ed12921794427894f0c02253437c8ce2913323e401b803b0dda227c44c88870ec61cac1c1941f22d1227e37c894e91371bac01d803d10724814466838107060eac44d86531291226e108888391ca252485a890c8fff09648b046eb8dd6226a3eac3950fa91bae129891f0ffe2524375821111ca0e8416c83c311062204486835505f22eda44dc65b0422239447c867d04aa1bb41d383c30faa216e7db890d0e02216c49c4899842200dc01e94e91f82238433d94bf11c52156300908d1b29213e01d803d2af520e633186651195209646c83d911a51ffe01d803d0cd217a23a6d0530e85199e1cd889a8c0b0b5c7de437f808226a2108c211129e0dfc43e882f0c0a199a1bfc37f1072196c4a786e50e560e0c79e83811049084641c874d06fe253c37286f900d2019c035806d21e221f443b882f1e4a084481791472b320ef41e0884f0c021c541ab87ff0cbe21523ffc91312f61ffc4974855807600f4a5392051209213e01d803d23c625ec32f85e49073428c466437f929e20e442a837f109e233242ac83907b2213c42a90a31191215642a8948907320e4427c953109e22644a7806b00d2227c184836303d200e401b803b06ae38d46e181a11145227e4a7889f070223cc47e8f3d11e123f63a686f900d2019c035806d078208443a088871e86441c0b18f4f11fa05a444b489f90aa23e41d6890c91330f644a4484f92a6253c1ec8949109e523442a890c8ccf1b9c3a686f90ccd2156373874d0df201ac034806700da084430283c10e82222441786678e2a172c3008666909f228c2b9893c907f0f043e64839a14623621d2c3bb074920967a3872b072a23c221dc35508751ffe13288248f7f162cacc47b98b1619ec35847b38cbe17a23d2c5c720dd1dd673d83111d091d7e1c595688eb70ee41c046b992260f6448b4667a3c62532302c35506ae23e421dc2f7176d0dfe1d7837e84230f4c108807b12ae1814108807b0cce10ec49e858f12710b46062869307a20b44165864d044a55da268c5c7109e1f04864443b818a0f4400c946d2b3a10ec8f1822509a1199e30280c5042201ec994932b1ec63d2c3334605842201ec3ad91d7042201ec00c83d10ebe04dc3028fa50872173c35c91e28ebf1d6c108807b124e164c49c475b842201ec3a6c3d312ad1ae621f932e8ccf216c0be46058e1e0d341a886df044a10e429d44d18d460b2a21fc70f04a60bdc7d743d98de2199a1c0c25305ee541a1bfc25b0cde4b4a183c3852a5108461e98047009a084418389371ed20f441194307809a0f4c108804b07a23ed44b1858d12de08cc2b082c58096012436f86d306a508ce02580470c9a190416a4211809a3c7402580470092084411983d10596070493c82d7038a0c1c49889290b1e24ac0bd889f058a242a183c1c50b2616444af895b02f622a448882c587120f045294233809a012c024870f0a761b7c1e883528423013402580470d26000c8d1420f84a6197c30b951c83d7115cab341d982e60c1c8a441c781ca116426292ff0871) (ReplayFast.packedGroup 6 0x4edc945807b004a07fc50d49d981d6117c9a049bb829641aa4dac0f71e3d1dce38c87728dd70bbc1c286ed0dd518be5fb862e9367411c1f6813d029614721b8c16906e125ee39d898912f629ca4d4ca030b1e282a4d3cabd0b1e2b0a4c4c9890b0a1624535498994f616045384985a00605f24c1c04900960d424c0d279038606fc070807a92ff012c122807a84eb39247738ddd033e09d24bdc58f14d925e64bc85850b122c224bccb110b1e2c2a188cb21162e160458742759c923b9c7578275062125de2c7859113c125be36a837886230c444c8427d960e29a413e8b3a90c32e9c4304881a6524cac0be486190c22204610496384a60be41d6938292c31be4ad0495f871e00524aec259078a0db24adc75524d1255e0ca8dc092a71b9c411882f0bb21c540f283550655253e722830f1d5525361258251065d2526abb83d10c9a228c10f93ce8f4b0bbc3d2492f844a24ba49ec3c11f823d148a5493984ba4dfa49bc24d04920a6a499c0ed0516491a3dec49f08211eee07582870ddf4c6c9ae43918b52052c3a540b987221bba004c2f70655001e11687bb0f0602e400380090f7924c60ad91c2925f1a2c8c78431018a0f4416a826704c623f4016813128d124ae1e2914e9253091c19544c588b213149c649278b0a22343a1867d0e821c047979147124e15bc494439382d20e4a13acddd04ea3aba494ca2713d6281480389a6924f19d4a44491f87aa479248bc23f28f1245639086810cc2193a489d00311f913c627892ba8c2b087430a94e485a31a2c8f18f1d044a401c21883d105a2031426486a309a524460e881d300f520164398fcd1f8d1c0e338872508f645dc47144bb8e06108433b858d08e6140440284ba87970d741098c1e8027004c1e545c580261712486c0132209242e0098f529213004c9f0437780260dda483c0131e692416009903c9207004c892440d8026103247ec013237123e60098f6691eb004c97a48f38026527a478c013201523ae00994a091cf004ca0748e580263d32471c013289d238600990f491bf004c83a48dd8026417217ec01305f92366009905091af004c7b848d5802630e2469c0131c0923460098e10919b004c7b048cb8026448a464c01322fd231e0099144918b004c86948bf80264352422c013108922e6009901a9163004c79048a380263fb244fc0131fa122760098bb09137004c7c1489980263dea016c013005901ee009807a8913025424448979f623f34aa84895802654ca449c13f0245082606982088f0f01143c348838e1a56ea1b8c70106e122062cc88e68de7094c379452f82fe14ba43fc6d902d5216e3939102842715bc10948558c8250aa35dc67d0d7513a623b84e889931a4c264411182760442427c44312f11d1e1d08746908717449fd483b860652aa363c25322150cae129832a8663094c198432d84a60cb208dc6c70d921b2c362811a9073094c86f48258cc6498a189c2ef0625207638c94849037197c9e447ff8e4a4f6a192c03506491f160098469049e418a3b4d3190b4a41b2088c0f702211d6e14693a08def04ec07b8519095a444a268c3a309a11bbe3b18f4305de488431283688dd71c0489046b98af622da333c14b02921c5a2f4c5a71d31179687b927b08f64ef4876904508b2116c7c384a70b7619c49bd4285852e0a14160432f84a60cba2edc01323723fca2b8c6151f4115a600992f68a6f1464834452f819a2072033c067145a30bc2b98b8e80cf019c2be8571142113461ce83a1132112b63c287fb0176002c21144a9805e032c3b0448f82b65352246d3b7015a0a4c98d443b8842467a1ecc35122620d321dac0c50d2642421d4c6f90dfe30aa1c6c6e517b10dbe37286ed16050c5e069853682d7056c0b5427d97de07a4377865705de095c1c683a922720c5c41d88431eca1f141b7827d030e27fa1d4cbef0c021da455c91e3256d0e9e72381931bb10e96012802902f90e061b98e9507ba3a221b9c3e91dc1039607291d484f705040924211828e14542a3881b109901b6200852e80d7004c024908080d3061c983406793b215d45c14013a78a004c4ab403d8e6219bc1d9403b9c4e06846da40398d0a13b49264037878a0964a644017830e39a200ac2ef235d004e1d28839002a00ec00986f9002e24241c08383087621d200bc839078619f41d280130df253f444587c9206e223c3b388871e8600ec1378211211e0b6400a8039006e0f6400b890307020eb41c188b10d720fbc791819b220e03349448d96802f00ec1d2806900ce01ac036801707060e7c1c08896802f20e41e183a500261be4a7e888b0b8e195c799866104aa0b6444787670f860fbc13d819b08d600dc01e84ad091e2272009c03b10720e941e18255002a004ca7e888b110e223c3e18f430ece26241ec897f120e0e041d68383117224549f28392802700544c486ff0cc20f64390803b10720f0c1d2825504de19f41088013002e25fc4c289070cae173c3408381075a0e0c48a826d282646c201dc3a504de0844847883905b20f0c12a867d002a1c6c01d839929ba0e9c37f89890e420f64330897f130a195c3b481e90b9e1a0426889151d463a9423583730c9d0e9e41c83a529ba0054a7e888b0f864f644c483d912fd0e9641c8015074a0e9c33083810752233478c92d305ae097c48a88f10df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a478a4ce388d6157a66fc59b0b3e3a3266dce8f0b523bc266cc59b0b3e3a7a66bc75719ab3bcc2d48e9099a70334836919299671a5c6594cd18cca3fc2635c6390c821ab2058d31301624edc04584d28d1336849bc8c6a861b4eec09b86890619333e1448e0d0936193a666c8a309e1332e73c8de9030e3942664c3c3215a53f2663c6972835331625586970c9d318e00284970922318a661c13728a9330637c83c105de55747954cbfa4623d148a34cbb80322aba65ac161205132ce34d864e99633c041ee8ee489af1a1426b4caf88d211943574cad8e1e537a655d039270132a6023804d099d329e111802c99470b9c174807a9227244c1a64c9d82c624f264dc6590031325e8fb86aa9923198ca784c8f877e55ca645cf45125532261e183bf139911e623c84aa990b10bc016447988f25162641cc831d36167c7894c838b3a16ac7504b138dca2c4a640c6cd069531fe75d82a9055a37da00bc0171c7931f60418768884f0fdc221842686e70dcc63e4193832638f263ecec107be3b2263dc0fb1e3d31e647e834c929b03340e7476981b61da2483c90723c51e36069878c89e31a1427844a9807e12a2257c13b095d1ef622f87bc922b173c48a422b84564eba348c6850d2121fe369887e84331a1c10c48398df620e2107c24f041d23d639288f485fb01ec17e894c98ef085c1a74c71a63631c254cca99153615cc5614a998af215bc54c4c7582e21d22639c4cf0a52070a14ec13b0539314699191c087030e046288ec893cb1c841d789e498b704247dc4a1f82be155a505c56f0af22da24f2cc5b02f9070629581c08b0727942c189ef0b0a278a2c1c5830b1628524f2ca1f13ca164450542158b560852638cc551ee93166871846118b21062637c9df174215d45cb4c6d87a217721ecc3d91d7e3b7c1f08e8692ef31b44bb89e30b262802636ca09142a16344f74c618ba2173c322863d2b5131366268de10922378a626c495092e3c0a540c8fd295126a60798c6092f326a450f8979141126a64d489791501178e6368c4d0bc6064470d4c6d989a178c7154c6b98d639840c58e2e98d706140cb8e208a3f1c0439e8fef0a3d313e0ce81851991235646a8cee9823313c6088dab0342386a608c18f0316364a605cc0b182238b2241c48326e9302e0cb8c0a9897062c6254885804607844424c6781fe05f2334c6691d052a165428e092b85317e1dc83b7052a0cba62ecc5d18be38ca62ec19718b92f2e06880dd1bf52ef68e081bc81af2f2c5de8e3081ab035406b8ece874f0e9c748403d807a0eda0cac199032a3692003cd8d1b4e001c6d94c61a54601ea62fc19d1c8d31760d18e908a9f05842a741938326372262dc55d021531360d185e30316397a538cc4d14e206147114c59894e19b487184ab08f210524c9d44913260e844e54c5782fe06547394c558ce20a243274c538276051472c4c47988e3b5a628ce8307be3b02627c197030a066c6c84b8781b22e1a626c19714e329c47314c4b8342068c6d74c49830e06246ec4c479d6a17b47664a3da2da0e7c51e4c3b819e30ea622ce4d031639d25c6cb8d219e3a0c1f28ec098871b540864c41a1663b5a61ed01d02d90df61be83b88cd338f40bf8e688bc7065c0ce81851c3d0aee15d835083bb19a42f1947503ba509261dc13f000d02be04380ae812f11f404b4c1d833a307261cc191034a36aa61bc38907460e7c523403b8076066c0cb8d96937318d432284a4879713444d083991371084e10983cb0afa15d45c04c2b84ba2422614c25d1139308e9ee9336852301e414842fb85f60cba037c07300de154a148c0750aa50a06148828098430e744e54c1d833606146d74c11834236ea605c19b1b3d301605380a926e5300e31c911097d718cca964bb797d62edc0d181a51b25248e4918a2c97d706740cb819b1b352ede6dc81a11c552eb65d68bb69797065c0cd8da297830bdc1974bbd834236fa590cb210f110f661ec83dd07d23a4a1eccec707be3a02186c3d307aa0f62185c30d1c4a38a41858e2a89ef050c27b4207806200d40178d9c83bf081c0ef8bbc976f2edc709813f1c510f6638483d8975b050c5d64bbd8ba61b823bac04b048201ea186c775061a0c3c73e4bb7828a050c09d8e549763012c03d457f8ab615fa5d6c149027a38525d5c04701be01ea5d4c5ab1d9d14be6fd8e831c7a14bc7344ba7827e38625c6c2d7171a433a5c7c68d28fd2e361f3915a9717013422b807a963703ec58d4b87819e03546c640a3808a028a5bdc08302d92d8e2b6857b14292d66331958c92f316242c08a14862325e4188429d808200c43b08793053a153a5a9c45b169714a40aa855496431e4c96d4b0f96422d2c2cc8b0e96a31b64367815102be14d25a5c59d1b0d2c862cc8d7d161f1c84391875695a712d498b9219109d2a8e06b87610ede1dfc3bd933d09b6027a4d5c23d291d23ce17f88f2932345b44d583871321001e15580068def111425986f69513125c0d089ce950b570c25b84b31c0d005e00b8dc8950316145004a71831638ca1cac39504ae196ca76836890b7171442d4a6b84a6173c38691cc94a7227c7e14a49875e3f122b4c15d01de15a23eac2570fa9285e32d953e8027011c0094287827e03dc186811483bb0a1c0ee8202940b114420b4a03893e03ac22f815726ae) (ReplayFast.packedGroup 6 0x2a4e2ae87011526251c1a48aaf16d60e2412c94e92a0a221c5cc8f4319ca5194130816318513496557895f15f9348e49789489a4306142af4d1baa2e377a65dc2ef0dd218b638f862c971f05a4a1744ff966213fc5f247738d021c3430993a308b24dc227fc85109fe0e5c1e88cba89ff34841cb8be316661b9427f82f70b922f841a486750d79172637294a7044a4fb4aab88670ec6348a27fcbe30dca2ccc6908397171e2bf45f08bc70692172433a85750ee61ac45e984ff1e92346a5c7c6e50e1a529c1128b8f2aae24bc69188771e4a2f1c7e38b989a4742c4395865b14c134861cb8cba9a3b486c4304d1b8b262e6268cc42b268d333eab88665051e31c46678c6a9a2f02cc7ba8989284a198c04584a496671be45994d1584ca5502689c903043e0ed2688c63909491a2643086889a130f44a974957833e255a683d165076e178a681c68705c24fc2645ce471d2205fc7394853878a322c4294c1ba17e3a0a5fecbfd0e02340a3a1c8870aea1d8c60d421b843648521b5c3c106d61d0a681cb8114e62b0c9e1950d28753406561832914e51a9e3539550983742c460d4cff97fa15d4603494f929e3b6a67ec08713ca4de2489d4e90d4f3d144ae430588f64bca15dc269060a078a071c08d01c606cc15d80c68c83501448942ad855a0abc75946398c7219043534cfb8c92134a671cdcb1c7e061c7354cdf930631e266dc24906a130ae5cf853f172924de6158b66864724dc14d832306c5335630c861700f532fe7ef8332992f18e432086aa9437198c64b44e789ce1a1499c8a1a98ef1b4c36f8c7698cf18ec32186aa985714fc5b84c298e4a12046148cd0981307cc0f14ad18dda19f435849a7934e2b425efc08718cd2d3e5e38be70b1e2f4a5a6cdb9031e397a599c6fd18112c067858be495df27ec52dc53f13e126260758989276d291eab58bd89473267c29f8996931343e48ee48f596b20c6c648483f8cda52c23ddc0eb23811e9611283508deb094c8e6462991fa4972313cab50a7e2aaa1f3d58b250d0f6e34388f487331be49118714860f1b9c38a420b84161b2431a87390e92082c150c8d3205909f66c185a919e1082e37a820b04fa0a84183866117c62f9c8ef8afd14be537479e8aae860f263492c913720f6097c366816321fe2f8c5f393fd077a2f4c5e38afd17be1404314858f06ae21943a085cb110e2f847ec8ce312290a86150925920f61b8c5f393fd17a62cc45e38afd0a020f04183427d9162082c37a827d05432634a7b8be317ce094c5988afd17be20fc52f427da4b241ec36286cb17c62f9c37c8b4d16622bf455783850029082e37a820b04fa1c84330873723be291c2f486970d4a0a841cc898923ea3a741f38ed087330e641cf89ac8543097c85387bb054109f6458820b8dea09f41ed8b3b07b62cbc10582530e7219b42b58b2484170f6c59683db131a189c5228adf16662cdc0f483990a7e0d5c754820b1db1189e4c6870115be2cdcacd886527ae3c94a7e8a9087b70f6c51c8a47070a0e1c58b907b14f50f6e4c683c107b619b439c86c50dc6094c3d285850c4e30ac52d8af9197e2f32313c3c1124e20642c287010a021d044448887105e217457f8b03233e3f8420d86010c064dc458043db95de53ec4c687a507b615ac5b343db8782161438085010ad61d0444488871e860f6c3138ae895df496483d86e30f4a15ac5b3858507821c042808741110e2ba442ec2ef070a21723d2cbc507821c042c48741111220bc57d959b17b1189e38f87a487b72bbcaaf8a6084fb0f6c313898d29ee094c13e4627967641ec3138b0687b72d3c1ed94f70d96094c7a48cd487b74e14a7b86cb0dc6094c1ed8af90c4f0e1452343db9e920f04380858907b61d04313888b19b62ba451f954515e1336e2c483c10e021d044438f43111220bcaaf959b14c92d3e92c907b0d963d245a78cd5965a2b7c3808b37164e30fe9b7959a969f4e1483d898d169e30ae57c838527fa00549eb8aaa969f49643658f4920f616241e087010e8222343b28b4f15d22bc458189ad09b614fc0e485ae969f16241e087010e822224417959b16e215e44fd43db8b120f043808741111a1d947a483850b121c045748af11606136c29f83db0b5d2cf65e8853f17f10f6e1f283db25be1c5a37ac74911621bd250ec725090230ac66849c58cb646b237ac6f51662271437a8be5143a2142594c2631ef928761e08cd514be0d245cc867b0fa9266e527857d133527164e286f50e92242412e8ce5143a2cf45a78b290b261d5c77a4a1d8e92271437a8a1d10a23c2c7bf8cba943b1d24484825d19ca271437a8c07187e2eec1e090c1143a3b9caa88e8f110e06147a18cda99770d2465d4cdba8ca531a66ad3f71e1530de7a187630729271637a89c4932730dc4c946f58e9222c437a45e999f617a2523ccdf19b51bd637a8757148e335267bc0772af1291ea248993073e15ec52346f58e921bd4458c17b1161335e12e802c8deb1bd466b4cf589ce4e2ca60864305064fc2409c8131d3e169c74d45e999ee17a474e4ce58e4a405237ac7490dea19944848dc503ee33d237ac47b0ac21b4c36f872512121bd467a4cd999b2339267dc59b0b3e167474b4cf78b5216ac78746f583ee1bd267ac75f138215ec1cd8b0499db4fdc4304ce988e6209caa94ce59d42)) (q (ReplayFast.packedGroup 6 0x29741f784f512a20b5ca3783f98c0220145eb405b984a259c4b483ed07de26cc1ac82dd00b610742a0851a80b71d8402d87590fee107c20583f88133026459c809917f602645e780990c2e2e842c983d10d0e0e241e08ee707720edc12d82e127de0b3c484461781322ce404c8bfb0e06122c5d08843157e305412c83c50df20e24a7e950512be221c32e8655161a3d0c5378c0f06da254488481630c2e43cc49748438e062e84aa68ab7071211b47e3888b2ac21c044af83c5110e3d0c42486bf286e2c145f68a6712a21804307887317e51c0e4218abf16fe305437c94fd1e8a1c0a421cba11f8e221c7a18b73156e1c0e93d81630712257204cc0990e062154421470381322cb459d88430e02198c5f490f708f6179493d84f50d961b6c28584ab0f962a44593890f07860ca42c988e3150a3be452281ab0e0616ec34a928f03f24da2421c57d16490266421809910aa15f45b34843813221544ba80991086215634387250cc643dc23d84f50ffe1b6c9e984ab04c643e402f88e290871c94421857d0b2619ec3808b7107821bac372949529ae2ba45b6866b8cd6292a421c57d16b5026604c8aab17a20e5c1e2856524f6058c4ae9039111e2f34353c6f929d115961cb8c9b16cd0b361e286a68133159404c8aa115720e5c2c987d70afa058c93d8a9481330e5c42a887b17f225645fa86e50afa2dd433190f708f649ec47184f50dbe12ac0b1809928ca210c9cb87db0ca629a44248bef059a3ec243dc3970e02006450b895f0b2619643298f5d02c649ec5b68a4b2a862ba242acba304b20e5c380867d078a0064a74873f0cb2221c43b8f4310f6058c48245658d020e5c386947f10aa2a842b28ab890ab1a0442a870d28fe173c1cb89450aca25d62be8b7490ab1c34a3f85e528c2238a2b2c70d0b261f5c4848163044621542b24945872e2e8c00c8a170cb229543818b5a92830e24a3549399f0e10f2166c20d1271038e10f82cd01c60b52497d3990acd241693d8b5a917315d455d484397922fe23f5c39b1de917fe34682210bfd1ebe2ba8b2e8b1b16345c74743962a257c56446898a0205a42c68cbb171d18b61c7885289ff0bbc3164311a97e3ddc3484233a78a08cc4fa427991a63dfa119cbe704f208cc188866323be1ebc1888233277e09e417c872709fe1d0ca7a86890b8a099442195b522924e2c235816319ca1fac6038941183d1fae32d8575176619ec98a8be28d13339434487eb183e2b3c280825507860b64a7e888b110e223c3e18fd90ece0fbc6908623295d1fae2ba8d008e874efc87d906128620ef40b181b70e8242ec4438fd90fd60e8c3a147eb980e307ca178bba89ff1ebc1888233277e09e443094eb217613fc87d81b728611ebe188823304a609e43d783ad24ad1ebe13c823302f650c417c94f3277e297c557832917c90c46119827924da09e411983110aed1a266038a6d06522af227fcf9712f60ca44d34311a77e0be40bd94f328620c443f588b8862305eca3884ff11161f0c1888b89065215f454d4311933629f2119c2790e4e1ebc344892f0622171413283cd108656d49c5846b04662184482816317a62f1c4a0c5010abe20ac4468fc7205e4f445dc431184f21ebc3448fcf125e0c444a0894517c628dc4ba8afc946f29b45218a370e020e6c1e194fd1112223c417876706ae56841f5860105ae32424a2caa717c62ccc39e8887111e3f643b38945073e25d45858a8d15ea14041e182d908e634841f74975a9ba2aba4a2caa70e7a221c7ec8a6d1486296451b850107360d5c2398d21199125065888ac3128229ca497c17b08f644dc81695b517c62abc52f94dd15f91a264a287af04f224bc4ba8a4f0d0e198439385c529362f8c54983cd201a08cc0ec8265162229cc5c083570136344c6e690971f1247fc3444a93879a1714806823303b209943938d1310c1293e1888bfd0ae62a645768941149d0c46188897b1282269a4bac2791f9e1eba434c5c503b20f34434900c8fd705ec33087270d0a12048d586db0fd6193a45cc4ff11161f0c54947eb928e22e23d7c2790a9a2c7c3d783bb1a4a33946938d2919fe33b43808ad112ea2b3c10582d9078653f40e287ea9a5317140ec83cd2b6a4a14119889e9a4f1ebc13c85771a4b0eec9214b89971250ec5674d1b910e3f64a43855e89ff2a9c27f8fc090d34894434483782f634d441b4ad18cb615d45888ad115851486090852099cb29f42ba8a72985317141328f7c969f0eb47e9485b875a490a23bc47710b525162b98b6a928353745f14869890e1214434492f84f205ec4a388839172522a434c23300591ebe13c94ad0e9113fe1de940288eb3bcc72d85151de909e65988be704f22f1c5e98b4f08e30e243174349841a3cea13ccbe709fe1984441847b17c62ccc4a38bc7128225141a48389078224bc9fb8a5f1732095c33d859328ae3f1c8da873f2362221c3e0847508e23d0c1b6836902c6059417983db0eb22abc3d782d910d2538497d8278925f1c842ae907b27a63492441cbc709fe19842a6888318521a1c5f183d1128e0d245b58a5f07120f0404d82572a0a346c5cc959d28da24bc058841b26861a7c5f08ddb22fa410c9d34c29955e297c549867d23c12a4e5578b6b2876297a441c4ff0e42157454993d309020f444418b9917c2555c1e0820d112d) (ReplayFast.packedGroup 6 0x93c66485430a820b5c16e82db032e51bc3b5831917ae1ec41158fb083db2b141e18701184a25a44b383571e56093c66485430a820b7416d81970ed60c5418c87b105e207b2171cfc717fe542c55d41f383e601b2159c3cd11e2555a0f9d22d18dd01b6a5690b8807300e43478037856608cc01b803900da07cc04c80c509da1984aaa9095215e32a4171845d05d50266330955501324252159c2330eaa00da0f9c1f31659093e1cd95a483e71d5489981f3165e2cec167866f0aba1c84276909519ea1a142c79571146a3c4c6f48b2509263c12036c0390d1e01b204cc2cf1ff501b601c803704660fe43aa86612aaa0b3c84a824f09da01b43aa82a30e4233d404c82b287f308cc01b8039056613b433087552aaa425412782cf27fa01b489982e107f22be44af8aaa87f30e242c7862e85d72444aad42b387f22f7415984ed0cc21d54aaa9095049e0b3c036c2eb018a0b440369008856709bc9fe87552aaa0acc170895f15590fe67a486cb24790dc697e8e6880b723fc8e0805a859f01bc27741f39e9221ac365803c82cb1f1c9418a32807300dc119891f00722cec1198037007205945968b27166e1d542c7867b059e48dc27a94cd1f8a438c3718adf104a0ecc1ab828f2a960e620b2cb2d164e164c0b28b37165e1d5481f886b247a05d41c18253023a2b7c0f98a9106ae39440cb8cc8859f15cc5924039806e08cc48f8037007208ca166c09917b900e601c82bf84a648f201cc2cf057e00e45e842bf859e0b345ca867b057d0b3616782cd15e22bec0b4c67b02d10b3616682cf05de0fe43aa83710b2619ec5ec83c106ae1ba4a2b83992aca29721fcc371172d0b3e16681f3a7ba1984343875510aa4904a9d8731207e438c1d9864d0d8a0b8464393f1059e119c3dd8909086e0a7c2ff81f30c350e3e1e88f0080732c1c5fc8bdd17460e3c01c42bf978a05a60b484730b220afa179cf1d27a2100c53542cd859a0fe455c8aa1155a0bcc55543f9859a0fe45d18bd117ba46040b4858d0eaa20b4415903908162dd491b94cd1f8a2fe43718b0707061bf427f440b97ba05a45d1867f04b21c7c3188bef1ee60e0ca3243f987f21d5427a9241299a438c1d98825051e20a435786812836118c30d82910b710fe6166875521c60fe41e28259081605a423985910d760e2479b440b878a2da45e28bd5297255421fccb5b0ae62e5a166d59f059a2ae41668755207e058c550867b27fa198449e873104a62a2a166c2cd07061d5443542cd859a1d5481f90e302c6096438f8ba316ea2fbc33f846d0caa171c7d49464859b0e241e28755207e058c16686f912250b3681f816312ba1f6c87186612a7611ac1fc82cd16fa56f460643f996c255845df42b395f644cc52e40398dfa1a2201bc3f9167200dc347803884ff37640c78e7280b7553c4ab83a6807300dc01c805b046500e601b823309da00e4119803704fe074c0e890b90d222d647bb8615171509fe01c8233006e0fe413f907317f62b5c6098fc1110e3d0c205831100ce0e2420e946b0565102e2dd8c6100de107c1a3c6852ae24cd467d427f84fe53046548615079e1a2c13f84e900f642ec0618691086223f438685bb025a05840ad8cdf18be06dc2f1427f80ce10742058bda807308cc01b803928e206a44764039846600dc2dd8ca9068e0a44240868511da00e4ae080c32b4e00ac13f889d036e50021a3c48119521a2c38690e9068e13340968161018610c431488f911390dc61e08370883f1a447bb8b5885672e141df825907122b5c609873f0e8653f43e0888b28761f244248a7909da1a14332841f215e133405a933508d61934159956105ae3d7c613441f985a106c7bb85ef2212309a205c3bf04b20e24a35840b183219f437c9252883b2b242b98a9e881705a43ee857317250fe601b868f07f101b603690ae87f300dc1fc8233206a10744ba43f9806e08cc276840b07f251b43d743f98f5e05942768ca9083a0fe2205c037046613b420594eb28da42e2205c40b083e107445c82590cfa4ff49298bc4883f102c2b28aaa8817102c3318691083a15d49fb901f0dd61fd47bb94a315f510762768ca90d0a1ffc471825d27ed102e85c870109da32a41fcc57d28e22a544698329143a292a1e7c6131a310b16372871282cb1be43808b3e80b7016c4a540998ae62dd202dc3d11e921b7c286850b058a241c4a44037846651dc1198099006e016c0b28bfa872f3c74290880a82cb059459c41679f622cd20b2c16502d2413c0b38baf0cf611cc15fc38917ee0f3c1b54167a09e11c20b2d04f168a30045da838907825544445884907a205941dc8ee682cb096c1709557280e08347d88c2c80b702643d7857502ca15d404c82bf07a20264637805b05ee164c38083970d0e3f1c443888f0ec61d9c85890b902ce0f043eb818507de0b5c1fc958e82cf529c2e48c2480b71bac57d403780b62ce402d8233013200dc56e8c19178630cc2c6882d20723fd4a35403797b605a48278167175e2afc23986bb071200da0b3c70102ce0bce2c6882b111a0f04aa841679eb62aa202dc23301321ebc2ba805b02cb02645ee405b8aea02646378bc5155a0e5c16681850cf6164c380892b111609641e288871e861afc40e957305e61b0444787670ec6222440a816502ce214c00c8a172162188c02d8b6915f6))) (q (q (ReplayFast.packedGroup 6 0xeca152c2a515f10b6e1c19384854b072421883af0e022a2c1e18cc927862224443888d111e20547a187650ece0fbc16e82db160614fc1ad85af15be23ec47b8af1191e137436082f50ee20a9428e446386ee1074343847b225610c61d9938486ef118c27483770862118c2748377099a0f24a5e84d0899b118c27483770e020e6c0e485790ade2e0c1ab959b10ca21c479287671f8e0fcc3028b5c86ef198427f817b099a142a115c481249e1a14a01822b0db60ddc327451f86ae1be4664450b8af244dc5be8a9729ba2932266c70102f615e489b850b1f8e2224447882f0ece566c2668a5107863c8a285c17b28e2246c44144ff82f621a2277c6f906ae0bbc1e0923f23d513a6231842b073613a429f8cc10af22c92274c57916e1118e2748463245a13bc26841f39e4e07ca268c56f155a2974a6e8bd888c713a4614846318520a9c33087010ade4ab461f84d089df3f3c274c39b0b3213a42c284ef07664e1428544ef89d216242cc87210aba13fc7bf8d1c89d313bc27444ff8736147a277c4ff073613bc28fcb2d15564ff400a44ef8ade13ba27fc4ff09d1142e5ec8a4719822cba274c3b30ade4e1427444ff8ade13bc0e48701073613fc3168cc906ae2cda27fca910c4e330455a44ef8aba3dfc274c39b0b322cbc9568a47198111de336847689af0f0c0f98f2729d113465568477172d13369168579291a2a7225fc56f162d11f62b78bdc88e315e42b78aea88c715bc5e244318af215bc5bb442b8af22d9a20fc1871ced10762b78afa88172cd48f18a8e87f30f146559572879b1c6c33e82551e610ed62cc89d2875f40942ae8a1c869b0314825434b8af22ba2166c57b05990c462bc8b7485e715ec582895f16710b362bc8b7285670e944c1817d026231e2115c047009a135a037c25f0455016e03682f3007208cc02d8fcf059a0c441a590e3247a1b34371834d08e64ff438d82b315fe56ac2b9888b15d23eac27a8825151601bc8a442b3a7fa0acc2b98b7116da0d5ca6e95ab2b022a54444925f16dd0d369fe8b9f15e22e6c1ab94dd244e5604550860123c62e721a5d0e314c2468452a8a65147e19ec2c88357073215cc3008603149655245314311a1c656c452e8afb178a2e5c5ec8bd529ba1ba42c9867b06ae2ab41cc95810c02478c5eb42cd846600e403682f321c656c47e782cd056713d441282b300df4de403785b885e701b43aa823285e343b4252847d1f1601cc7ba40999b6e065c0cd8d9880b701b401c926d046600e4036805b0eaa13b4083809885d70d4c1a68dfd11350b3e6588ed480b71d541d79031228629240d582cf00b50a1647f8bb6825b05eca384107995223ac393828481c70f0ca748f9f210d01b6127803900da08cc47581070622038a083c3c921f602c4083812c81631a1498990bb01610a1613281d9018a0ed410f88cf120504b62768ca90c2a0f3c175410789da32a41e4870d0c2a0f3c08389110d42558c03d8361025a3e42083c70d200223ac1e482530e4e0bc41798361020d093e142823300da00e4276868519520fe41a585cf0c2a0f3c1e482ff2002093c488896b21560f342e0817308fe228c65a822315010fe641b83bb11610f362698f851ff90c666ec81a11c8d0a16142806d00720c641a5c8eb062242e218cc8371a490c4634290bb06223f949894285846600e403684ed19521a2c1e482ff2002093c30a83cf12d624440b982f10d420a141dd8fa7250a19349f1802c850b0f3c38682ff0d16173c393825f27aa240c9ef822328c20a54142834b06a6054c4d442f38e1a40049a3931f05e210ac10e817302622602178c70d268e4c7c2188ca680db08cca3b806c85c70bfc1cb42b389ea40047e4864324164a1c414424f8c76199453a41ed8cee10844038849097e54c47d840e390f242e2036c03900da038c0f68bfb0ab2413ca1c8ba1179e11cc17c85011f8e221c4478fd90ece157c6908163032245245338ab703e70f0c81041ed8aea038e036803903da2fec17c943910f22ed4600896d209e3f1c4458807109207cc0718bb50cf6413c5c2846d18022ed439382f3185a10847d884bf041a02d484941f39f8e222c3e48a79073e1c0433d8ac90786421c43a820d06aa30bc1e48351069604843868c2d100a1084388851e83db00e40f68bdd245a25d20f6c1ed007207cc12782b281c71a1c17c9149282a0f340ec82650b8a56d4478889f03c60c7407142b390f22f12127cfc7110e1d8c1278a5d071a43c2127d22d0afa18743a38a4a83e721e463741ed80da50e401c406d807208cc03681f303da2fec1dd8559209e0acc586824f15ed0ace2ac904f07762e841278a6f1e7a2afca6e8c14849f14047e38473110e3f64807855e83e708cc01c81ed03e508ae1c18fa683e72fec0368559209e2e845e7847304be140468d8fc683db08cc01c857500db01b41dd924303da1344a1441ed80da0eec92181ed14f22c546198c2f29ba3cf456441eda4862f740f6867b03e62904584865b0e02164c58986b083e707cc79e82e283e71bb4443876321e229720f6cba514ae1c041948f3d154901b603683830746490c1cd8b1480db097c036948b17b501b6036922d03e62f7491684f505660b8c4458889110e223c42487cf105e1d8c3b390b115f61bb45e2826f0e0207b45568bd9127624fc1e183571e56) (ReplayFast.packedGroup 6 0x16c387811c81273efc23c8a0b0c4d022e179902280771c84074941d0aba55c2003c05b0e1e001c2828f591f4a3d2c7f1817127ba510422d8439090e242430a88fd04463e8c315400780b61c3c09b80070076022c96b815d0a6a1b7ca198ff28117016c003803b04d61c3c09b84cd13063ee42da815f0dbe0c041818acd23d242f429d8ccd13020e941598095012610e493f8915042500ee003805b0e1e04dc0d8803b24e24b5c8cc956f24e216dc6fe80988077016c039800700760f440d881ab04d6022c1d983b70eaa510c332870f026e14cc29a86df20ca0284290833326ea120c130809702ce325a050c1e12969022e02d8073000e00ec0d881ab04d61c3c09b80890eaa04742da85b703a2074c15282cd0a6618140a28415011601e41228099a75a534a045c899143642e2044c7490cc207d201dc1b1026e039c01d927125ae47fc8cc88590a6616dc2838dfd275a10e201dc0e707a206c4135870f026e00ec1d983b7051241543aa853505ba2b348f486df20ca0224011808b122a089a044c5330e1e232405690bb12c900ee07383d10e1e04dc01d91e7159a0d140ea85330b8214d45a886df20ca10c4011808b01120ccc1138cb30d02480201dc0e707a206c438781370b6a16dc42c85330b821b6436f86db0a0e4194218841500462e4411393ad00f210e2003c05b04d604dc003803b280a06fc80183a50a16176c0b094328077001c02d826b0e1e04dc01d9597036e0264142809d07660edc2af86650e5a157400d802101263e246fe83af12062344a69409984d60e94387813728b6021c00e8509026614ec7d1845b1f12185421c90bb238100ee02d870f007601f608e8c108077016c09b81bd008e001c05f84bf266a037c2f1815911e9001e02d826b0e1e04dc00381bf074a1902003c05b04d61c3c09b83d1061602741d983b704de19942ae872d017e0474608803b01322eb4acb81b70abe185c1d78b8700fa024c34b869523ee0a7c60580d7197e0fa42168453000e125405040bf84d60edc1d9855d013a1c3c1448573017e021c2af40bf826e12fc0de938b017e0d1a185c52707a2016c135870f026e01cc1858755023a178c1d29597036e0c340438521021214242a485b120ca14ec19993ad08721a049d1958f27e90cce2fa8b908617016c135870f0e9219844c68739023a1b3483283330736236c1eb83e90616107457e442d8af215bc21684708ae71984390862e873753bc1cd841c83eb1ce4a2185c0814f029c0fa85728c5f1a5c316c0eb0ddd11f629a85c10dbe232a231c69713110ebe2e786810c2d061e28285330a6a1c2c431414588c60ebc1668ce3028a18b423e81871b1e36a425b93868c5b385c71c8deb187638ea314c25d0bdd189e57e835717c5187638794d28c0b033c06e8dfe828b051430246178e1e09aca294605827e385a2ffcf6b11fe06f214cc2890532193a2f7c02d118a56da2e4cca9190a133a290c533009a2322217c42f01860b0412e85208b8b06ac0d3812b0a69170636286cb0a69163613582a48afb2acc55b8ab9150e2ac22b9c4a7113e3012216c35717051056026842d043a2442206c40d031e062c6cc440d9b5a068470e41f5809a4d0c22b83fb17163e7420a840d0c2207d22b2c4dd00b507d60fa936082571b7c284812a8a4f2edc47f8c1d18722d32291c5270a45157e39689e50765142ea0281370e1e142a2a1c08726463dd2290c8c5119a310c016450ba00604ca27fc70f099913a609b805a8267565c464813302f913461cd838915c6134457344dd84d60eda25fc137097e06fa268c58515c1133609b917b1f7112fe09b83d129a111f67298df118763992231ce6f1c86061c6e94431a0ca1b8402588c503b622121f9c5ad14090a961cd82a487af3a140cb8e3e8257021c1bc817c823b047c08e916502550c361db817d010e2eda175c389147901ce02d868f07aa04dc1eb870700e653641f985b503a214d436f82ea80e70f54382868f026e1c1c039807129a63e8c18643f3959a55bc18643db964212ba1d7ce711c8a061c6eb4377a28200e21a5ce411cda061c6e742f3900226e213cc2791ce50b6e31a8645000a0d14202910e859b38ec6e381871ccd09e66248e46849f15342f4405ba78a016a0b3ccf72739016e02d824f0af6059c02d8bfa82cf016c127816704f10a961c483a315c909e62bd8b0482cf016c12781670b1209e20b3c05b049e16643ab805b02ce0eec3f5416780b6093c15194ad02ce016c12782a38b321d220b3c16700b60b34127416780b6093c0b382798af62f3a0b3c70108f619942bd82f312aa2adc13c83da80b7016c152816705b612fa0b3c2a517a20b6c1518167054a3f3c1cd81c90ade30c45658a7b06ae1bf4acd82d9282d0b6e15282db06210b7602f8a8285b748b40b342a38cc2059c27f82a282cf059c152831082cf059c151c2a508f9059e1528b07054a0a8c0e4839b270a0ecc7bf81671682305c5608357077e47b20b3c2a3270a0ecc7bf83af08f61c8416d82dd06ae14fc37e959b10da21bc43888490eca1d9c1f981670d02315441f84d90b5e161c5d1416795720efc154816716550b765ab83bf15b50b6e16d86fd17f10b6e5fc83572976566a152c37706960a941bb922d08390a96152837706950a961bb841d08c60ddc16d82a50b1616249c28af3075e)) (q (ReplayFast.packedGroup 6 0x33ca084c6990501035e77985a71ddd030e645814501ae38ca05ec0230405029e6258d9b031e387a050c6ad0d5e1a0430d4099a9960c1204bc07100ea341203bc70f069d016e7c38438800f01dc04b815d000e016cab7932f1bfa3e2481481370e1e226ca1e86af0b6613b4a694097800e025c0b2805b00ee025c00394b71f1204dcaa38098813b1be48b9871681334cd45de409780b61c3c09b85350b82001c135809d012e00f45db409780b6025c043c087026e1c3c1358f590131025e04b805b026e1c3c25f883b037a14cc29a80bd008e4c4c99a86d90ce210ba04cd5970a41025e02d8f6b013a4712044c231014501de044800700b609ac03b809703563ee4366811e812f028403b81d303a2016c3878137023a001c044859904d61c8408484b1012e0d2c09780a70a9224b46548de521c60b940ee8c5912220ecc01e872f040e08a43668099281a41940d888210eea0432053c05b000e0224050870f026e047403b8109012e20ec13585390b8213fc29a804d0852029c0d889110766120c63b85ee812f12c42cc870f026e1c84061866f0aba045c2a4892d1952438c0ee80970e6224441448295051e1b34a068229058241943fa88211c6e04bc622810d82560432097cc53174d04ae229844b1e0d045e061855d0cde074c09b85c1207631941a3410d86862f2c82c4109814201dc0e981d100b61c3c09b811d000e022413581090a9224b487181dd007a1b34a06906510421dd43574109800e016c3878137014201dc29985350dbe141c8328415087203a622c85b8814f44f4086407780b61c3c09b80a1023a001c1358077022e0e9432083d1014e420c3e3826b2b2e1c3ca2d928b23821eec084807111c2089c83240a7800e016c387811d0f8e028402d807704d6045cacb83a50e1e04dc00380890e42021c053945b0a42157408485090a92152c832853b087217dc10e932b01d202a424482991719028602d80a1025606aca2184fe8257016c05091e90256287c7ac412b800e02845a3805b011204ac6658fd504d604dc268944304f2170401e412b826e09ac8f385c1023f00f439a40a180b61c3c09b8007022e047c0508d090f8e3d2c043826b0e1e04dcacb945b0a420424284911520ca04bc11340a180b604dc3878117023e001c3e38117010e016c09b870f023e09ac044800702660acc09580a0826755f46288f588257022408b808700b604dc387811f000e09acacb945b05661484084850907a24454832853b044e17dc22d8c5d264615743908cce823f02749418534822f016c003870f023a29c2086c2eb04f1030e9a29159004a40ec33694190de220d2053d40b0b7d0286044800700b606d4050813327ea150c2e0902a81430dd41d940998d9a1b2c36292790386503408680c30c520b0204bc0a71c8101de044800700b655f403b85bf207e1eec3e340779ed623fc8b2811f00ee061a044c4e90aca022405081d1013203b402d81170a921dd404b81ab06a1025e04b800703b9045e04c80a101da02240e8805b000e16e435184f909da1dd4a1e861c8143016c135805b000e026404480a1076e067c0e340898132045c93b805b0112060a08bc11700b613740038c5c822f065402d409980b6137404c40a7831639b204cc05b026e06240b3800703ea02640538117063206940d18da4814f001c5a381dc8133016ca8a81d303a2001c5a38213013224b40ee81ab035205dc0b9937b0fa24a141bc812b0b921b3436a9441014e14ea0eec1dd0322068c71140998a6601344588213013206ac4b785c48427097c87c41f58312001c15281f50632001c08b827e83eb062402d81f503561f449de8c5b28b507d60038189168e0a940eece730316391a04cc533009a02620e3c0071a0e16f20cfd5470b7e1eec5db41678aca016c2c68189000e3b7476281830356059a0cac09d22ca47120c4c0070aca2e320c1cc7500b5059e1ee8ee8814323fc050414598ae062473140a19ed63d54050413382660e9a050cf6b023e17fc8b2811d247602842994133832a37040cf8e3281af060c711408b81163b3a05fce3d032e3a0a050c70b038d027636586d90da61b6c7ca409398fe3b2475a82af1bf5022e7668dfb1d962b4c734407d8c76427a01dc30f1d81001e003803b07c6016c003803b026e32d434e869900fa01ce38785c11eb214d436c86db0c2d00ee003805b007601ccac28089835613fa039c03b000e1a7434c805b026e1c3c13591b300e60a1404e83b727221cb42af850527ba5104485407380b609ac38781370076001c35280e927424704043828d051e0b9c9de817d2b2e2f7c28485210a7624342a5839b07ae189c03981c90b3a3a2a039c94f083900ee003869d0d4a016c03e80ed2b0a04dc387826b236613fc2998535077a06c41e886df20ca09049e0803b00e61d540e88415076e2e2c15c84a703b63712039c05b026e01f4003870f023a46cc350958509fe0ef40d883d10a6a1b7c832803b081a05c434e86a500e647a43ab80891266024a01dc00701da0904106958500b604dc38785350db21704299826b038a05c434e86a10d320b5c0399023284600ec39c90bb03ba10541528c6f0afa0fbc33f87e90f923ecc3d78b38807703b434e86a50d3207545a8875703ea022c01d407d80b61c3c03e805b0e1e05c405f811d0bc50266915847c812f) (q (ReplayFast.packedGroup 6 0x395c292852b05ee081a122c30f017e3b4c1228e571daa14541bf8377a52e38f2122ced30b520dcc05f81c51a660ddc288843104a60bdc1228ecd088e3b4c2d480bf036637ec06689ba886316f44d8442f81b6033476780131bf50ce619c833d036610bc764437386120c3c05f83731d920dd472b833d036610be75a8dfb05960abc4d243778b7a08ca1bac30f1f0238f496d8e3d017e1e543c591ce86e70c2476a830f1f020c3c19c8e571c7a050c05f92db0f261e9c1bb81b71bf50c3e1b98ec1029202fc0db81b51bf6395c76a80cd06ee1e9c8fe87931daa0b4c09384b10972144428a89771d9a308c769419da5fa38f20cdc14f1cad02fe0e280bf030a39a40ce8ec5263a001c0cd8dc906e60dd45ef8ed50b3e0b0401c40eb9a6603ac24f82b8850f3b542cd8168817b057476081511cae057c76981571c7a01d40738ed50a2a047c426830f0f2a3a9c3c584af050e0c247628f79052a02f21d7c25111310dde2cf894c80ff1984152405b86ee0eba01fc07f007e034c017805b22390d6e333835b07d910b637c955f2202568208fc11f109905a60b48b3104d608ca20fc2f929e505a69e38be3083e2bf437c8169085a2f4c1608232885b2abc12c867d24a627d20b4c41f15fa251c4fa8233058222545e98169173110ae106835507cd107e184800713e9107634682250bf6463c3d2825108ba21140ae889901c20b2a1d7c3af00d9101620e841f16fe1d5420244298612001a202c41d0b32101420f8b7f24d2001c4e8441f8e5210742cc806d13a110765bc842b13a110360d59430880b00e44e843f9a9ee1d5a1f3c007006e0bdca5243e38e0242a42c785011f590f76374835701390f5e0c48a090dfa28ba1d7c00712c600da1d3c26119ad0e6e06884b509590dfe0a080f7237d0876332821c86f311544dd43678c02478c507434f8de21c3440d408d811a4e4a002c0050c5904260028108869700142914347800a118a1a2c0051a2d0cd6002945c86330014594430d800a0f9a185c00519650c160028cd085f7001437a42f3800a3312175c00518e10a06002828085cf0014a2942e5800a294a16dc00509190b3600295b4858f001443f42c1800a10fa0b5c00502d50ae60029570856f00147d742b3800a240a152c00520190a860029502853f00149e94299800a4baa144c00527150a1600284c684ff001415b410b800a042a13ec005264d09e60028334848b00142964239800a487a117c00522a508b600282c6845700148f94223800a477210ec0051f09084e002864e840f0014370420384d627c20efd06117a904d609a8520834711fc691419f82c656b20c6c6e513f5062637c8924830755b44e04181870a13ba0bbc67d07f1038e33e80e282cf3c6c49c416589ce1aba0a6c727045504be0c091bc821f04dc6564105870a3302055c2eb1321016e01f8aa2809f260c540400d8cb61f52002c04f001a18f42e686350b9e47a4566861b000a07bc64a86aa800b013c00682db009e003405591e90b9a173c566861b0aba05dc64f800d000a45645448c68801b001420285cd0b9e174c027800d00c6012c026812f00b6230c677897312fa4694102855d0d72261a02dc00d02ca00340308065009e155c0c681830b52251a006c005080a05344dc810f08ca013c8fc8005020a059c677844f021e10140a689b908ca122c02786450c6a173c2e88c8d0aae04e40b0815519ba00346528b59047a0c9402d818906fd059e0828005080a05344dc869f19e104160028405029a26e40878465009e47e40828601000a10140a689b906ce03ac0878465009e1b4436d86470dba1b5c2e686350d9244542ab816102aa059c39c832d0e92077c81691b32659059e0028405029a26e402785cf020a17340b3859f06ce03ac36886c9033e1d2467e8ded16bd067e32286db0ac104160028405029a26e40878465009e47e408291150aae3cfc0aa8c9f196e4bc46c2414d809e05340bbc5cd0b9e059c101857916bd0536087804f0a9a4c8c88a8f3f19de05346bc84652afe155c7a581610aee0b943529294829b001424885ab16d5043e0028405029a0d9c02785cf0b9a043c0b392b30ba213cc5ac843902ee1574a05902d0322067c2e685cf258d067e02786d10db615bc0e485312ad633aa0c8d2ad13f505de02781a2829b013c2e785cd021e059c10185790ad627ec1508bd50c062f5a087c10f009e2354677819113e9043e0278005080a173c2e8810f091626e42798b590d3e1a8c4018a25087209f40a6819f17c22e646b983f7064a1084082874b19d5043e027810f0d3e0b9413e8b00821f013c9598b6b18c62c0467c8176809f1b2491e810f000a10144dc804e840717342e78b1c83eb2db45438b6e831b25c4097804d009217342e788a9117622cc45b860303190746a4e8352838f4f143ab419f833e343411c8d0e834b0f044e4404f8c8a1b6c02741a385421d220cfc22f045a347a0cbc8af22390656511838b138d06462d48d80829b05345918cea8313339c0cb8c98830f414c3a0414d829a052c66e418395aa33aa0bbc55d0165059e3b68be282cb00740308118828b313c65e819119c104ce330873280133e4400483510e1a538a097c06500c6512a095cde7083e393a08ec2f71f2204741a8411fa2aa12ba08ec70d28f20cba08bd15f05f609b2086cca1032e) (ReplayFast.packedGroup 6 0x3f6022800f09fa12c48c987830ede1e1c0b34001815e002c76680fd1cae00047348045045201c403c800f01664cd405685771bf6009489980cd08223dac7658e3d088613da07ec121008605240e280af1cd2002c7668071017e000408d80b3266a44cc6fd809701fa14bc2b589f28237003c2bb4001817e010c0a480af1cd2002c7668045045201e4007855928e238347678ba9088a036c0cd911d0f4e1e7c00040af8236002c766807500e2003c8e08dc902ca3a0c057844702cf110c76994d51d9505966e48ed501a600bc72b8043045214640b281b71bf612e499e87830f2e1e1c4da819d1da505960e2813f80860d541c0411b80860d5400b813e80173b3402183550016005c08d8e69027f06d41c0411b802e3a0c05f80430292122c1aa82290236081c00b8e830ef2073c6e487ad0ffa04fc76580eb1d9e4c9476a413f808a00d4221911c8237005c74180cd1bf606e41c0400b89163b340218d331cae04fc0a38e83017e016473480fb1daa167c28c87a30ef214dc0058dc901b61c7476784b1058503f672b8229001e033407e8c7b192641a43ca84b11752419c19283171d9627646e440fd9cae003c288851724063b4a057c043002e395c09f8229035237ec76a80cb095212e41694043845201d403880791d82226c1248251028e3a0c0cc8165015e059c7668215188e3b3c06d8ea700663ad4021800f017e2ea488e813d0296050c72b8ed31c7a03f4247811b1882506c2f385fd18690856767825102ca0924753807100f201d444d8eb5045201c48e08e69042a04f40a182091cad085606d803300861d843bf93170521059e76081471d0602bc767816704923a9c019822904a206640b2807100f201d444d8eb50086036c3b887ad033702fc10a4167801e04f40a5821a815f3b04128819902ca051c74182491d4e00cc038807900ea226c75a80430452003c0758ecb188202bc706848b0942560c2b886870f9637ec066819b2712059c1fa851108120e443db8ed30ed614a409e8e5683373b5c7668c4707ee182c4258408815f3b040cc80eb028e3a0c258824904a23b2c0b28ea7006601c403c807511363ad40218ed70452003c85b8685136e02bc0cd91511cd237ec8c987830fda1dbc212813d02963b3410dce5716a63b4a075c00f13b21a1407541659dae003c229844f08923b3c7658ecd13b20fec0b241999d82051c0cc821b1da906666e48e830326306c0cc931d1d89086e76081471d06372406982491d4e00cc038807900ea226c75a804304a23b5c114830f04363b4a14ece57053a38f2187c14b08aa168c88e42c9824e08be28a8ed4843701e403a800f0aad051e0078acc822b47e471e41139c7a1104232845f08b23b4c7658ecd028e0fdc25c851308461fe43c581130852045200bc00f035a37ec0a881d50362069c76a80e701de372400b935b1d9d06c607e921082230d040b5405982223a0a007c00f1cae04dc0078e5703623b4c02c8155276901660d88ed31daa16cc767800f1cae069c734855b00b238f40c580f9035a37ec5e58083096e08462e180ba8363003c72b81b10413053c71e41ff88ce25fa0d8c53d0b7a3b540078e57034e39a40c593a901f2156c3c4879f035a2dec6fd40a3847a028a0cdc0d3019a37248a88dfa824b00e40369267000d027e0a1817f18f901660cd800f801e0822029c90d1d9900ee37b822f2649003e00785b903fe38f40ab803b1cd203ec0078ecf0b323b542ad809f1b92039c1088ecd08b6243402c80530a22143a02cc0e71d9e12c425b8dfb010a4cd498987cb0362096c10d8f9d21964dca029c0fb0b2a20c441987970ffa1e14092805900a6464c26f822f9bf6122c99a421181f6111425985190b2a20c441987970ffa0e6c0928dfb00a64d6499a41ff827600ec73480fb0316044c3c887e1001e3b3c2cc8ed525f215fc28c848b09223b3408fd3431d9500ee0078ecf04223b2c0d48dfb179600ec90e8e3d027603dc18782c91b921f4476a86f71d9a179463790e30fe900ee01d80bda43a38f201dc4b1001e3b3c0d48bcb1bf6084476580410b3234cc018813b01ee0b246e480e726f61f4405e849d0946122c2698f090c86115c1fd8b8b045e08a42889411023e1fd422981ff1dae3a9c1d7803a8217042ca2d42118352003c767830f0422112c2cc8dfb1796137c40688090fe61dfc203800b01750c3e0d48dfb096e3b52164c1a10efa4d92108c48b09260b22007c5990b663b5476981410a2a0844765844d163639a458c800f0e96122c24b82c98fa23722108ced50b663b4c28a82111c7a4be473482c91b9206841bf4211842216cc7698ed501de16640ab8b8b061e48745638e69163611543fa86111dad0c3e76a821107f616cc7698515028237ec90e8e690ab655d40c787bd1b910b2624f87d084233b542d98ed30b323b3422382111c7a487476a85990b663b4c76684470a2a105c73442099d0616fc0888e6901f63a0c05f8ed50ab60b246e48209010230f2164c1211a660c3c27282c3837e06f43e582c30592088a187c5991d0602fc73493031d060334148d3351bf5027e06a818f010212548db809e848b39a4088c111040f167c76a4111861e0ddc05f830f02220dd419c8e568223050c122830f02c20dcc05f82070672395c088878b0f52073c148842e840f094c699851114fe))))) (q (q (q (ReplayFast.packedGroup 6 0x12c00e85990036007c39488a7009a011c8578a8500da06ac0b88c6e809700742cc801f0e52229c026804b1f6a01b200ec2dd0037006c00f857b114d006e02f801f0e52229c03688a7000e007400d826b058205f202fc047009206f200fc8a700be0b7400f8047009250140de8163278a263c1e4807107a224644c388ef13160e2437d95ac80bf017c0308599114e013400e801b008e012401c81bd1f4a05f202fc01f009a011c02f4061803e0134023807900bf42bc49a88a70b320134023804900da14cc49685b51509007e02f88a7000e0b04453800704a648f416e8661280a006c83d873100be022c3908061003e01942aa82330bd201d418583d104d9017e453800704a6022c030805f008e01240318065110248f416e81bc8117229c003895b05ba01e61e4940480eb017c032848108f613f2038c04d00961a048c740698cf6271202cc65b00322692029c92307460e245aa4043930a06fa01fc3ff221100ee2818dbc80631f6c445919a801f194c1d1930c80170614834400180163a0c12280311bf6010c767800b1d0600ec6e4805320ce0004769803f1cae003c18b848b098a3b3428b878d0b463b52021c0011da6002c741803f1cae003c021403b80760004769803f045e395a01dc03b0f3a20440008ed300163a0c01f8e57027a016473483f31d9e03ac765844d0b52151a029c79500770004769800b1d0600fc72b813d05910006000800b040e3a0a000c03f1cae00c46fd800100763b3c009815b02c238f496d8e3d00163a0c3ca878b00a648247344053806237ec00581b7070100ee0058e83007e395c09e80311bf6000406d80691c7a3b5403881b71d920f7c760816100ea21343cc87930ffa1e9c0e7819301be00ec0294075801e14441194071807e395c034800b1d06036c7348669260501a676a837102b6002c741803f1cae04f400780691b921e343bc8511092624c47654069807e395c0188dfb00163a0c00080df175624342308ecd1d96146499884d518f500fe1048ed500163a0c007803f00d23b4c2d1816880d3002c741800102aa10ba01fc03f006237ec0d98e6900163a0c0bf81431daa06e400081cf0702168c2d281531da6004c767403f8f5200c46fd81b31cd2002c01f8e8280b3002c02c403180163a0c0188244808704f42d684510466144450c8126806302d40058163037a053c0188e571c7a03e40058e830286058c33480cd001e010c8c9877f0f4e3b540e7809f0b463b3c769811302aa155a021c00b1d0638f40a181630cd200c472b80cd001e010c0e78ed5013e12e42d18ecf1d9a3b4c22c8b4a8087002c0b18669010638f407c87a70f3e05b42ad8ed4806338f40058e8300621e5401fc78b241100c60058e83027a465a005c00b1da9005e00389a48017005c72b800100623b4c0af803f1cd203ec0058dfb008e0384009890d00f63b3c76684610a323b2c99887f10f3a04a2005c0311da6005c72b800f0016144428c8ecd08b647ba005c0b5007e00c4769800b08ca118422d808a8017005c72b803f1cd200c4769815f0002003c005807b125a032476784b723261e0c3cb884d0229002e01f80171cae39a407d800f009a017c76684b900861e6400591ff1d81010e3c287fb267a4c5c4278dc91d9e03ac765403f817a06a46fd803f1d9e12dc5e580311da6005c72b8001027603dc37b8ecd009a116c9a78dc923224cf201fc1ab1d9206a46fd80311da6057c00b8e57000203bc232890d176201ec7668eb5059614641578fb511d100c600782868003003c038807503aa04fc0008e6903560162000c069040e00fc01880ad093e3b2c01a80bf00f237ec0668343008605240008229001e08cc88e8511089a41a476985291cad02b603c8dfb0086052476780bf01061da476a4079808605240e2803f006200041aa822900e234cc9898671010a3b3c05680790f96132c1758b8c815b036c007849d017e3b2c2d580350896065a03cc0c50002010c1aa80791a6608ac116868d198610f2042c08509360a7c072403f8062122c0b1804306aa3724040803f028e3a0c60d8149062e1de43bd87770f2e1e7c1c081b91cae3b5407d8f1f0b0205b201fc0691bf63724018848b02c6000403c800f217e04bc25886630ae210f49288fd50b063b52018c1630002010c0388079001e34cc05783431bf6051c7418149006213f407e84b118363b542cf8cd280633a0c066814902c608a403a807100f23b3c06a803f015a02cc01084b123261e0c3b78031023238f201fce831b92306c01f40b39d9e3a0c0a48083016602b401284370a22046c72b85291daa3b4c4099319103e151a08dc0cd01f63c7c3cc83e523b63b1414a8ea681fb383426182b881ab112c08f40af80ea01c400780af03aa3a0a057c001001e1314767804300ea01c403180af0b4a3b52057d33502c642fc0a4800f098a372406a802f1d9e1de40e788af09261eac4d58ecb1dae33540f54001800201a60a38e828017005c4498e56800301e4031807100ea08a40218ecd001602bc73480011b9242fc07e8dfb01a600bc0228ed502363b5c1258cd51d4e01a422384431da61064765406981a600bc0a4800f223a1dc42d1878f1da601a408a411b808607140228355045201d403c800f08920c3c769838123f206e414e40fd81a600bc0a4811b01fa3b3a08dc445007d) (ReplayFast.packedGroup 6 0x764235915d0226058c4ef926524e5066e0cc80370b1e001c10141998ca2065e00389fe832709ac0c4417d88de0f320a5c2171811051e4d78357142104fe1f08000827b0f444d2413b95de08ca097c04d0115049e77d85ab1d25038e11f8cda81171c3c17d405d800e25e200ad3c5024e01740458a9516ea038c5b98015164a0f0c09d812f149504ee02e808b152a2dd40718b6f0cf21bfc1e18b731f82221c3b1874716e104be83095af03e9038e0938b75002a49b4592408b824e022c59286872776038a045c41f0116003c936812e81172c9404580e3802a2dd2045c08b2a022dca045c5d70e5215da02ec12700ba2dcc330808b00ba2dcc05cc2532a25022e5ba801523be2c9202ec68100ba022c9dd8b7481171c2c1298015164a0be415b930a80bb2dc43728b670dfa0174a398b75002a2c9417c817b29e650c454a95091495017605c800e807f41ec00340158276038c300808b16de478c00a8a9516e60174329803e811704ec0718b710c0600fe01f8b6c802b2dc41e081470276038c30086f923c62a5412c867d002a56b4a7e91b50e7e2ba444387c11e86273c0458b6d29c2052a09dcb710df20f0444494e9027e2a52071c03f16da038c5b98653027a017454a40e396e220bc37c95a115d200fc5b6830706aa1b9c09d870d05ee208c83d8a4b25d2176409e81e5152a0cbc1a480e2829741ec52541478712273a09dcb71105e1be401f8b6d060e0d544238b6f0cea17c410695a115d20bdca52813a827f2dc437c83c111123fa47e08b6f0cf60b445ad413d96e200fc5b686e70df220bc490891d02662ba417b813d29ce2dba09ecb71007e2db437386f9105e1c541aa8847124224740998ae92a460834087813b96e200fc5b686e70df21c541aa87130e760d9449b83e7139d04ce37386f907820e141778357030204143e68015247e059c0a587e310ca079c1f595a101b2182416f403f807e003c099812f96e602e62ba89ce807f0f0401f8887017204bc5b940b987820e2c35a8fe916de1c3440d86e304a62ba45b882ef0df21b0a01fc3c11e861d8c0998b73227e02e41ca816315d2292c01f9445090a159a099c127069e2dbc1e08fe9110e3d0c045412f869e3fa45b7408b939e0f04390808b001e0e4c4a0812e811702bc9ee8023004e022a097c66b1529049e00389ce824304dca344039a2ae0132007c00f02d200dc097400f801e51dc5ee400f806e2f6c09d8383001e2cbc5ec838d0df206640a38bc515f600e409e8bd4806f2f6492589f3024e003c09d83b3006e0afc0b4403797ba049c52e80370df2003c09d8383165e0f040e484d7155a04841c7403797ba049c52e813b0e5a1be40078383165e0f040be8afb13e604cc1aa803709ae2ab491e816902420f44087854d2ad63bf201bcbdd001e072401b83e7021e04fa099c13b13e6003c59783c1024e297439686f9070621d45568133111e1d9c1f681c9247a05a20bec00f165e0f040938a5d0df20d5c3e686e9085a059cac48bd4824f04ec1d881268277003c597813b17b6064c52e925920f619bc3718afb17b20e14177835702fa2f7437c91af02ce2ab40f282e12ab105f609d8bdb0326297433787370ea205f20c9c13b17b6064c5ee874f2481064e0078b2f078204ec5ed898d17aa003c597866117b21ce43e6825315f504ee0078b2f02a604ec52e947717ba285c0cb89c48277003c597838b0e52064c5ee814715f604ec329803917a9064ea3b81528277003c597838b0782006455682e104b648a45ea8a8728be2f5a090c589024104ce37c813b1f81003e00789f2809701f407e8a76801f001c0ce8aad17b2012c5ee86f929fa221c3b1813317b60ca400781df14b904ce5ec804b17ba1be40ce8aad29fa222c3e1800704a6066c0998a5d2876495c5b44133969e001a025c00705f2094c0cd813317b6064c5e2870700964e3a099c00704a604cc0cdc9f30336001a0cec9f3000e50540cdc3ad17b609ac2bd806c83331ca4375838b15f600e45ea865300ba1af40cbc13b1559064e2888729054601b44f9417fa8ee05f6925874882cf0bbc1e083850fb20c4a0b2c6b70d660e1c91a41538e521d220a3c309024d04fe10680e3155900e601c812f8b3204ba01ccbdb027e2ab40a38365007227ca0a3c13b07a20bdc09b8ff3101608341e089c517ae2974a169536827f0d9439d8bdb078a19f450b825914ba1cfc3a4895110ca166430089f30c1e2f641c683a917ae1c542159536827b194c1e08019150e2ab45eb83d105ee04dc405413b8cea19ec5eb82d1172d04be1908bda824f001c4f94121978a162c0568b96823f1be4162886710ca3d0c3b18f25227e156c3a0411b85de0e140bb401b8036107208ac01b074d044e00d81a281fb006c2b440f780362442075c01b19a9039600d820a81bf006c65140d580360bf2064c01b05c902fe00d831a817b006c3e240b38036083a057c01b121102b600d8894813f006c159408b803607ea03dc01b11f901e600d88f280eb006c47240718036237a032c01b11b1018e00d931080c3006c46b405f8036231a026c01b1189012e00d88be8093006c42240478036228a016c01b113d007e00d802c803b01ec00dc047003a166400d801f0e52229c02680490b6a012a023c01d0b32006c00f8729114e013402480470b66012e299806c808f)) (q (ReplayFast.packedGroup 6 0x28e206bc73b019e03e40ae81c50df20d5407d8f3d134a53f4447876707e20b6408083631f120f2443c826b20023f4c12480d71332265c7ba858f04e904064ad89a1081a43ea07dc0f9038a1be41aa838319920fb44d287e3078e4574792810303523fa41d68a29044a424a07cc73b020203ec06780f881f71ca40ae81c50df21cec1aa80fa82031ca40ae81c50df21cec1aa810101f747fc7cd80e101f6044e1c18cc914762692080c6e5038a1cec1aa80cf233a0e0c1ce89ad20c2057437c83551e7a0d7c4d285f329fa222441787150c0201c46338fa681f705743ab8f9b00963e9a07cc355038a46741ce89ad07420e0c372815d0df23cf44d294fd1112223c41787670e2a0fc43008fd305ae0d7c1aa8a6122ea01c44ce8c6723323e4a029c355038a01544d6873b0df20bdc029899307da467466487e71446269441786e722ea1c54a418a2880ab06044e5839d2339014e06781c506aa0d7c83d8053038a015407b4053945a014ca628a2080ab1be402a89cb144645d4514870d0bf21a0430983cf0ee617ec4f891e313da0b5c10689a50b263ca202ad19d07060e2c0ca865300aa0fc416b8773166a20e47f440558df21f9c3f1882f12a63c942e5860129d23f0459a89a505a2015205fc951017e4422067c9ff01f203ec1de90fb02024fac13283ad06fa06a408980cf280623c485c411381f60ef408093eb075a43ec132837d03524122088c3b9001503160629009099e070c19e84c881f703ec08083bd22ba040e0ae81a906c640a4a264101934a0f0c4ff40fb93fe03e61e089c081270b2c04989a480f701ec0908f1d04c6099c18188e681b7063c0c58da481af3e0484b810106f5034e331846108d23442068c0071359033e02485f327620b52066c021004e1c3c09a40cb826e491400340c3837225e205ec3b90eae002a05dc75521c5026683d89ac812f19ec21083e2811306f400340859d723b1c1558e02810702b408940818d3a0c3203dc3d100f5018617b81ce80371c3400d405b84ba052a02bc0992965015633a840a80a3056419140458cc61292020d0f9068900d605e80610b7100963628c8080231b3c36c85348017002c72380451cb600440058e47008a4b6472d4011800e0c241ed400b801602ec0228e5b01f6002c0088eef01de009401a85b308ca04e40914035808a396c779847504f500960128ef3001600444968eee804b1e543d080251c02010477587b70f4200447778d4f006a37649899335010a122c10a8eec806b011472d80fb006901060228e5b01f60044777820f1bb200d6040818f02da156c77a4025808a396c07d800b00223bbc0778157010600d402a805700a2032c0678dd91d8a01840208eeb08be127c9ab801d22b2025c0128951082501060088eef0016055c0308ef70a7a1e6c3f7879501de011472d80411d6e016c7768459003a0124123951b1d5a1754306405b8bda0822020c00b00223bbc0778157008a396c0208d4f0eea090422c8eed07ee08243ae85eb03ae089c15e82b504460b6a01ac083008a396c0a087990f0a1e5407d800b00223bbc077815700824bb4153805b1d8a018477b914d1d5a091c00e845f08b23bac776803507ee0824044875d0bd63adc0eb822680b7011472d81410f0a002c0088eef01de055c02092071d6e07fc77b84550476453497781bb1d5a3bac5018dd88023030c73980111dea156c1638563001d004626c80d700b6004411940c3a43a002a05dd21d1ce5016e0058d4f2422040c0458b4680173a4477a800b0b3216942d18eef09c23bca005c16900b6011472d8e91019a02ec28892fd001639ca05dce91019a016c77a815b008a396c7488d4f02324bf40b580291ce602ec77681850a6d02ee22d820b2b4d016e2de8168808b011402d85bd01a60342022c155026e154c06980c300b63a446a7844108c2116c23284691dd63bb47778ef7006a011406d80bb223a05240a18edd0222391a069c05b1d22167c77a40bb847a08c405d40cd81b6033477740c3826e016c06181b50249034609b8232819b036406980cd01a23b146ec8e0109ca086a068cd4f01b2034c0668ec51bb2380499a87cb0936128413f40bb842e3b7202dc1a71ce6016c7798ef5035a380404181b11ce6391c07c81dd2752156c971405b9dea04c42cc85b31dde053c0d38e730ab606b40d7805b1c023ba404180d1096e165c05d87810f420f040b7414f9dea04c42d98eef0a523bb425981af034e06b46398171029e39cc0ee91d2826304dc09881a7035a08449088e468423479c73980f91c02020c77a8dd91892032c0b489f10b0e160410840c3829e030a09cc139159a007210dd1511a9e0a0c149828505c21f2a0c2c185239239ca10bc33d1d6d08561fb8443080d083e24f933484171c2c2a94209a3b2135428b8426840f19ec2c584bc84071be4374835705de060449e84f7062907ee4f68fb1145107d69ee957683d702b42c141e797c6162c4f5407b8d1a089478e812105aa10cc060807a83cb141421a41dfa05e138a0ecd1e309c507568f189d6839f29ac8f18f1d02420b4420193b2837f16643948850837b1984a6d41b9a84225da0d1c3c104ae0e1ca88419d85c2096ca93419ba4fe07520ccc9af13325374508407f85b2268a01bd26d006e06640cd8007135a27ec13589f11f9e2654a6e89a500fe) (ReplayFast.packedGroup 6 0x30ac4ef8b9f172a07242c49147111a1d942bc85af002a136483d80d70bd101d6003807481371b4c9b84057804601dc1e08003007a015c1608007135a00ec1c281e7023604f4773405785820e0c9de802300ee0f0405d8003007a001c4d6803b05de2dc40f389eb02ee00c433d84db08da2694403836b040e058c05a8f628047008c02b885b00eb26b401d89fa80af2704011c66101761c84003825301ca11ec81d907b23be02bc9ee8023004e0c64070809b068e1a7c03a805681cb02ec2bc801480ef00f40b480770173492c4ff409b807a02e203bc09b00ed035e93d937b107d02e69de824e813702e40034077800e0b0406b839f04de07240038253000600f42a68b3d01ca495c74691591de2375404d807716c903960018ba3062200f400383ad167a153406b826f039211eca66927b015e05e40ba831901c23a742c38bd081c319b401e8721268a066c90882f302ba045a06bc00720f629a2029c9ef145610845044003825a3d2c0298481007a1c840688f4928e202bc119817927ba06f483d86df0da61434330868509e20cd4109854d03c2035c2f484eb0d3e474400181b31691035e01e921123fe045a029c309000e014c4d2803b0cc21a3c0a680d713920e1417791af0dfe06240f28a2681af00ec517405386121204a9e803d291a0ecc8b6868f000e05a401d8f4b13e204ec2a68a2f0b123bc201dd24b007a0c2400380d70df2014c070826b01ca222441795a10c0200ec03d913b134a160c08d89c080770c24003803d02d2035c37c805301c20394444882f1e561514ad087cf11162124443826b007619d4adc860713820e140c081cd040500ee1ab86f90dd2283c45a8b3509c60bbc1c2818102ce217418a81cd046e00ea072c26b007a1be4a7e89a503d601ec0ef914681c30c24029803d00ba001c4f8803d0612001c0b480d70df2014c29f8f2d020a2194792880f29fa1efc8a3902f134a0ef407089e3137e27a428082e281c30c24003803d02d2035c37c8f2d10ca3c94a7e89a500a60b4450784e30ad611dc4eb405390f202ec1ab8309000e00f406b80e113e2153452d858900a63b8a070c0d70612001c4e095190209035e1848196818b439c939405380a6071401e94b7000e02ec7ac8cd902762704082874f13fd014e0038183000e00f405d94b71eb227c479688710ece219c7a1956f02763a742c3858906ae014c1f6930f077a273482089be80a700f405d94b71eb255bc4d2813b13e20f4c74e8e8d00a60d341d940bb82d200f63aa91fd007902261d980ab001500f601e8559006e0afc062875501760afc0cb80d7011227ec45088a5026626b206bc08913ed017e02f801c819f074c07b805f8de6017a01ac5bf0b7231ac31c815f006900f63aa803d037a065a01ec0bb0eaa00f4ad882bf000e28343aa95b1000e26bc1e4826b206206245088199028e26644d2958106ce489a01ec755019e19f433d82bf000e003c43589a5007a02bc397833513bd033e3aa81bd019e035c00389fa81af001c3aa86f9001e26b464e903e819f0afc062c007138102fe1e088412abd02ce4c98110811b0e2c372871f0c423dbc9864085817e021203cd23920261aa203bc5870809014e2c489428027161c2c089e2801350540468ff900f2004c7d383c90aa209a402980770096069c004408d9ff2004c06280790166505406786c7018a154404683c9284d033e06784fb09f20142067cff90026031403c80e4818b0be42db80ef03de47fc196407980f20f247c9407984a601e205fc2ad1bea0aa46fc405385f203c40298d14817b33640b440b389da039203bc5bd01c9017e028807680ab090c11f832a80270f2488c92fd0792119417c8253065a0cc40b08249003a01c400980ef0aaa070402f4053849a24a2028c35f06c2007200dc15d038a1be439d835501ae0144067801b05ae03b4024902907e2094c3f287e31e861d8c79294e91fd23f044d2867b00aa014c05980bf21c207548f189930e8a28a202ac3d10e4241ec030899d166a27a427c910702c6031200dc73b00a2033c06b81c50df20d5400d805507da1f8c7928fc10cf602f4aaa89be817b1d540c081bd1359015600d80510eaa006c06b81c500aa26b40c089c080ab0e0ca7c401b8e76014406780d702ba071437c835500aa014c4d6801b134a33241c18993017e0804073829a80370f441aa873b00a2033c0e280d700aa26b4029815d017a03840d680bf00360ee44c993131d8646741f68dd1139628a44d082710cea46d205ec15d0bba074c05f83b91326002c2db868701d61aaa028c0d702ba071437c873b06aa47fc7cd956f01ce03840288383063a33244d283d1059631b419f80f9214202f207cc0e107a20b2c1128c6d04a603bc07391e9159a0a8434386ab2092186c90590f30f6501468ff956f04a60384073815d1f36035c39d8051134a31b489794f70eae264c0054051a3fe038407780e72ade47a40ae8f9b02d2071437c8355078653f433e888f0ece0fc416c89950536014460181f7040203e419d81ab26ea2c3c17d804d13ee296c373809c81f30f0c12983090e7603e4288813720f61d5c7258a7f1cb903e61e181690e7615544f8853f07f23bfa06bc15d038a1be439d835501ae05a48ff8f9b23d255bc07083c904d643ec2aa81131e7a15444d2817b078625e477e8ec705b2))) (q (q (ReplayFast.packedGroup 6 0x25444f3401993e2003c1e889c113f6001437c83c10d6a023400682ed0716096c33d95510b264c5444588890c4620541cb868703da27e2002c00502d200644ff8857001d00663a989fe802b00341a6800f800a05a4a3b89ff134a27ec00a86e513821ad437c83bf0d4e00dc4d6838b0032194c05f89f7000a05a400689c122122544007840f0c02186427a811f0a7a03dc2dd4015938226941c58019000a05a432c8015134a2704018819f24f500164fd93c500b226941e8806913824f1400283c116c500162cc93c5017227041c580fb00a601644d2800d1ab60012034d3c500b226942cc89c1071603ec02980b9001a1c94034800580c2001403dc201043101a69e2813d00b3166406d859913820e2c07d8053058227c42cc89c1071603ec02986e5001a03e400c80f10ca621944fb942d1fc100369e28995001227041c5811113fe0f04006806900b230dc3398675110e0f44087807b015e4f741318221242e4f3c350911b27a101ee05f942113d601ec0619146821f27a4a10810f017d044605989c1071603ea087c4811e9607d2078c259078a19f439f400b805e03c400540058d0e199412d8d03000a0672082c4ed0b75040e37c887d111243bc986410184d6002207ec5a1025503ee05c800a81f306fc03c40018002071a078c001079503ae00081fa81cf0004826406d800201b2072c00118bd019e000806681c300041ae40dd8002214206dc0010e91035e000958e817f000485c40bb800222f205cc0010ead02ce00083b8815b000455f40ab800228b2051c0011425027600089a0813700045034099800227f204bc0011451022600089ec810300044ed407f8002230203cc001146101de0008ad880eb000456e405b8002288a029c001076d00fe00089ad0ebe0f2c8b18c20807b00044c9403b8602016a01bc2ef0e322224443885f0ec6187a018c001277a1664380806d13e100be00083ba8047036c71181a11b61004e00083b504e615b45034009800202ca001c001000e26b41db800b0ebe3082000c003001e000401e856f02d10006000803f1329000605c80bb000200fc00189f1001e00dc2c289c104ae4fcc1e080310f92002417b89fb0df2451c4438f430fbe1adc00989a5015a043c03d89df06aa27e433d8022802719f40094009800600dc4e0800113e202ec00489ac804702742d4950e80270b641588875041a0d54a5240098006003c2c2803b017e046c5f8807b156900063308053001200bc0098023077a00fc0008075134a1a1c35686a901360ef407e82ce80eb0f0c03f4053a3fa0026009800913f5004e01e81690a22000c4bc868f00250026330874f004600f401d89ad02d214fc01783bd0e420024300869f00ea32244d280612a6a14440018077142a28ac4f780530a0219dc78b40778046000c1e084e31386025c4df4075807649b44d64009807626b40178023077a01d41d68f930012319a03ac023007a05a429f802f007e000c3908c89134a1a1c8f186ab09b20d1c03a8a15145612ec4f78c9100ed01d629f83c103b2270c04b89bf0ad653044de402f80461444001803d005e01e44bc86610d4201d401d8081135901d65178075034902060118079005e1a943508721007e020434c86610a22000c01e8979077a05a429f94fb075a32244d291e3011228545158077298212ac90589ef08d607b440b843a8113008c03c802f0d4200f464489a523c61a94390803f0102198400181690782138c4e18097137e50fc04c40798e9e00be0118511007e000c01e802f0d0e1a04342868327622694430843d0786014c7864075942228bc28083c3134a478c152915d144e11ac0b18827205d00be01f802f037a0222017c023077a00f40b4800324ce26b401d8a110b02438c01f9267135a00ec4cf8661144201e40f48eb08047144403a803d000600bc0518a1102d214fc288897900463bf2051c023107900be01e8169004614444fd853f2b6627ec01e81690a7e16040118511007a3bf48fd81270d4a11942a783d8804700fc1e48023132a095409e4023807e008c1c194fb0155008e4e080a3007a05a406b89270e0216243a0888b0f8622844478767110e3d0c444882f10321d9401f836913f614044d9853f233e00bc80c802307de03742d740d7800600fc4cc80a3007a05a42c487010e82222c508853f07a2269416c888f0ece222441788150f86035c1f783c9138600bc8d740d7807e000c4cc83870792270a051c3d513fd026e780813f1d4102662b589bc80ef15ac4ee4075807a153201fc03f00ea00ec04c4075807a05a4001819080af100400f403384c20974097402f8396073436086b70a3a146c38b802307d200cc01782771121008e35b82f51fc21c5c09180a30f31000e03b807500460f0405d80d70b163cbc4438f43000627ec2bc801520f6026c5324003804601dc1e080bb01ae162c79788871e8600f403a8057000604ec29f8579080a41ec8fa809ba90249ea001c07500ae03844f8907b132a03840118077078202ec06b858b1e5e221c7a18889105e205433d805727fa000c12b81a302ca1f7c88380151fc21b040b186010a363d4420d809b168503860118077078202ec06b858b1e5e22343b2803d00ea015c2a68661000607242bc85af002a136483d883f26260bc470540d7807a01dc03a80570a9a008c1e080bb0006) (ReplayFast.packedGroup 6 0xb1c29d400b80164f140068015817205a483b8d86801b002c00380b902d2320c0068013858e022c3e9400d817202f2005c00b0c763e9c332803d206603ea005c1571f3647a4566806303de003403e8fa700150036003815704a601dc05c872304f9002e3568beb00110016002800b001a21e4051400d8016004c03c8015134a0f0c00681690b0a0f240124015801a002c009807902d2161400a82f90e4e45240b1826b00c2026c04b902f110e03847ec82cd08d649ca006c26b0016026c005802b0146004c03c858f002a0be400b805b0cbe00344d29149294e0a940b1809708d60312006c01300160f24055802b0146140403c858f0e02166401b809d017601fc33e83c304aa0b649e1888b1112223c3e488150ece40dc05a80190112023405b8163007e0fac00689b306b244749818541203100661e4800b002601e438d80371aaa02c485d8ddd0932020200bc013002a002c01580a300f2163c38082f9006e02742e38657002e022427680b1020e53044d2817d0101005e0058037013a195c2e3801300f2163c38084731f8e0f3444389a51fb249d48a440158016004c03c8037013a26b4017807529ba02aa009cff90009002e0028017132a196c0c6803902d200ec0098589006a001439d80b900160be40c4804729e6269433e80190d61004e01d803902d200d4002801703122f344cb80150dca196c3dc89e1025a004a023c153007300e40028017132900e6015803b006a06240028039140228443a388771e4a53f47e389a5009e278a01cc03b006a06240028047179a1d1c43b8f25007253f44f089a5009f13b408340478076163c00a8035000a00ac01d82ff0312196c4fd80bf0dca01bca959315105e269433a867b2842539c5ce403b800a3fe406e947713fd00de00b8004806b09ac002402d82ba0eba005c00b013100ae43c8036803f007c9c9808f0615009605c8f008017005c005401f812213049c94017a95a05fca1c80070792097c7d38017051652b413583831f92058c0b98297003e2694aab868703b600ea00fd439000e0f5c0688025003e011a012d439000e097c393805d12ee42ac342802b013d007e4ff867d00ca188c00f836f0d61007e33e873d111e1d9c444882f017602ac03f83c31e5a1ba41ab851f12c20d6c795804f0e99005ea1c800704d60f5c12f8fc902c63e9c1c183c9295a034400f820d004a00b400b8035008e50e410e846b13fe019633e873d1112221c447882f1fb21d9c93980a3142222ac45681470786024c1b7851f12c20d6c7958187009f1504a4c4047979a026c5048a01078615b437483570a3e19f43a683dd073203641bc403587ae19cc3428681006a2f3404d8a09140227841e1856d0dd2025201ac9ff0e7a222c44388491fb21d8c075836f0e56188c93989e3141e0f0c44b402d84be3f240b983c921d60b84343825f019244b499a9526804b097c7e4817304d652b47d39439000e1c9c4bb8025134a020c7de869305010096a1c8007295a09ac4bb805d07ae097c7e481731f4e0e0c1e480d10e4e00944ff86650d0a0a24a7e83c3013e223c015876705ae0fac1ab8066804b097c393830509da00d200fc25f1f9205cca1c800704d652b417f872703c6007c4bb80470609007e800825f1f9205cc17f81e3003e50e400383c91f4e1c9c3329557013e005c027959305d20094063806b13fe042435286a1005a0ff4a7285e1189a275c040806513a901ae75e8f01055e383a027d5572a4e1f2c04240258d8a0744012403b84be3f240b980c9017d00ae12f8fc928063f4c10e80b90cca00ac01d86ab01ae13b4244403b807600ac12f8fc920020bfca1c800713fe500c05c86010d3e02b414a81f903b602bc309870d009e0d4c7c4806a815f177c30d92b9094e37f42448351034e0412056d439000e064c068825f21d64f7c15d8017041a53f41e188892a6e20bc4b08a268143199405040759e7a01d2032c3c300c902660038004806f00dc002409586ae005437c8591233a061c33d808d01b20e641ee850106f1024e7968589105e01ba03bc709017101d603a922f134901d61358ff9134a01dc056807500da16642c481c90a7e02e478a91fb1d41005e87d8016811b1644674407380620f9a026c3d1009901be00a8102802716640094065802a2a1a02cc13700e5015e7c6809500ad01362cc800700da0bdc7ff80cb1ec63fcc00180c1043e013442c4053823a038c5e0403f8706446401f400f80965482001d44300a6003c2da81d300a2000a007c5990a92003a029c0531fa60162029c059288616640af805301da019481485490756003a029c0592886057c029836307560014034c59901ee1524036405386be090ca2185b500b2001c029825f07923f240d4809280b3510c2da800900b209240af8363063a510c2da8f3d0be632bc07b4059a88616d408094430b6a16cc02c80ed00ca17cc06990eb015e02fa02cd4430b6a16cc9a486ae8017001c00540398b22566201bc599000e0b04036403184d601b200ac3a10746265403780148037094c13c8337007100661c19242802b0e8c002400f80da0012006c1f32269001604c89c113f6001437c83c10d6a023417789ad05da0e2c00a86e5001e00341e880310cf600647e08fb728ce221c312801b1e8651f41b6403184b60b84aab9407041a27a4a9b8a870c02)) (q (ReplayFast.packedGroup 5 0x4dc17b80cf0b6e117422b801f0d55003e066870f026e14d428381150a6600aca9386a112a21fd400b400b800200242cc8031016601b4066870f026e14d428381150a660044332800705ee0c74193829503ee519ca528917082a015c6084003801216640368137000e0bdc001808b0a12002c29985bd01d2033a005c0010012166401880b300da001c001808b0a12002c09b802b05ee15242a580cf00be010c0078bc1003602943e3400f8012166403680070006022c284813700620bdc2a480cf000202cc00582950f8d000e00380010012166403680310166002c09b82f70022000c19780e503fa01a43e340038012166403681370022001c00080310166002c001810c801709bc09b870f0a220bdc1298309064e0c7c0069467294a002c008815b0a920464014802701ea0ccc9dc8d691972342c6a08d8b025208d42ea879b0f6a07c2005c16b047216f2004c001000e002400580b300260f5405c80150012001c000800b0166004c0d582f701662b348f4801902ae3e6c031800e803305a40598acd23d20064a6180e48033003c6f28ccb24ee03f200ac009000e000400580b3002606ac1ea82f701de07bc8ff80e50172008a009c013159a47a417b93c50172005407781ef23fe3e44029832f0e1a01ea00acd030032003c7cd89010029003e332800e8033530c031801582ae014a009c665159a47a446e81511f36018c9e280b9001f01f47af80a080170f24a0180da801300249e2826b0172153405e4009a78a001c05c816900120054641801319b100269e280b90002001c17b80090016003c07287c6801f02e465790cc80174f1405c800101ce1f1a004c169278a02e466c4001801600640128019000e0bdc005832d23d201240008fa71ff202e40254001800e0bdc005832d00320d84198824923d2018c0248001001e0022012d3c50172317200cc00705ee002c198832d04920d841298599005601b4018870f0032000c03885e3176e0e94085875b0c6e18fc32486ab238e011405f40198b3201b409b8533002200c4015800705ee002c198832d04920d8412980710b76074c0168b8b0bc200643198665007a08140209597014d00662cc806d026e14cc00382f700160cc4196824906c201c42dd81d31716006434380590099006609b85330b76074c01680190b72007e0158cc7017d00660e9802b0d5650d41468017ab4602fa005c00705ee094c0058599005601b4018870f026e005c066801124220a642de85bb020a519c34d8697003e0b9ca314017801651dc2cc806d0e1e001c17b816b25fa005c039805500d2051200bc00b0b3201b4387816b25fa000c0a2400d8a66) (q (ReplayFast.packedGroup 3 0x2cc00182950019000e00080090b3200c4059806d00161524001854b01be16c42da8007001e549c18e832703fa032c608801d036e03ca007c64b00650036004859900da002c2a480030b6216d409b870f006200ac0038253001e003429d8bc10db2014408593e9097d003e00080090b3200c4059806d00161524001854b01be16c42da86650056001c17b8253069618fc32486ab001e00a4010801101fe035405480be8023009c00494770b3201b40008007009a20ec199831f00e5003e09b82f700be516c27884be801700040048599006202cc001866500da04dc00380cd0a66002c007828f010e004408284be8023) (ReplayFast.packedGroup 0 0xa000400485990062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31300 : (runProg 6 (evenMask 217) (s31300,get4 s31300 0) p31300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h78 h79 h91 h96 h106 h111 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R Z4868 u78 78),Z908,Z908⟩,⟨(R u65 Z1698 65),Z5794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z7000 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,Z5182,Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R Z6090 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7431 u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4288,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5377 u42 42) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),Z6374,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R (R Z7795 u64 64) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,Z4686,Z654,Z654⟩,⟨Z1499,Z5680,Z1499,Z1499⟩,⟨Z2402,Z6682,Z2402,Z2402⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R Z4891 u78 78) u124 124),Z956,Z956⟩,⟨Z1782,Z5822,Z1782,Z1782⟩,⟨(R u53 Z2723 53),(R Z7065 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z251,(R (R (R Z4009 u42 42) u78 78) u106 106),Z251,Z251⟩,⟨Z1126,(R (R Z5258 u42 42) u106 106),Z1126,Z1126⟩,⟨Z1966,(R Z6168 u64 64),Z1966,Z1966⟩,⟨(R u120 Z2903 120),(R (R Z7487 u64 64) u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z493,(R (R Z4475 u42 42) u106 106),Z493,Z493⟩,⟨Z1327,Z5402,Z1327,Z1327⟩,⟨Z2215,Z6454,Z2215,Z2215⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u46 Z670 46),(R Z4766 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u32 Z1515 32),(R (R Z5715 u42 42) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2459,(R Z6745 u111 111),Z2459,Z2459⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z5080,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7127 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4043 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1165,Z5284,Z1165,Z1165⟩,⟨Z2007,Z6242,Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z7642 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4561 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1377 91),Z5558,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2250,(R Z6532 u64 64),Z2250,Z2250⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R (R Z4816 u42 42) u78 78) u106 106),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u32 Z1557 32),Z5742,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2505 u111 111),(R Z6792 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z5151 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7304 u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4206,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1212 120),Z5332,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2055 u56 56),Z6312,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2945 121),(R Z7704 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4610 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),(R Z5660 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6610,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3327⟩,⟨⟨(R u65 Z849 65),(R Z4850 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1614 32),(R (R Z5769 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,(R Z6860 u111 111),Z2607,Z2607⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R Z4875 u78 78),Z915,Z915⟩,⟨Z1735,Z5801,Z1735,Z1735⟩,⟨Z2680,(R Z7026 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,Z5192,Z1110,Z1110⟩,⟨Z1919,Z6102,Z1919,Z1919⟩,⟨(R u117 Z2843 117),(R Z7443 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5382,Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6394,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7822 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z658,(R Z4722 u124 124),Z658,Z658⟩,⟨(R u32 Z1503 32),Z5691,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2407,(R Z6710 u64 64),Z2407,Z2407⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R Z4896 u78 78),Z970,Z970⟩,⟨Z1796,Z5827,Z1796,Z1796⟩,⟨(R u53 Z2728 53),Z7071,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z270,(R Z4016 u78 78),Z270,Z270⟩,⟨Z1134,Z5266,Z1134,Z1134⟩,⟨Z1973,Z6182,Z1973,Z1973⟩,⟨(R u120 Z2907 120),Z7526,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4520,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1335,Z5535,Z1335,Z1335⟩,⟨Z2224,Z6470,Z2224,Z2224⟩,Z3158⟩,⟨⟨(R u79 Z733 79),(R Z4783 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1520,Z5719,Z1520,Z1520⟩,⟨(R u46 Z2467 46),Z6754,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z5114,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z7142 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨Z1175,Z5290,Z1175,Z1175⟩,⟨Z2016,Z6256,Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R Z7659 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4566 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1388 91),Z5567,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2273,(R Z6558 u111 111),Z2273,Z2273⟩,Z3259⟩,⟨⟨(R u32 Z774 32),(R (R Z4823 u78 78) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R Z5755 u42 42) u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R Z5156 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z6022,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R Z7342 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4220,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1224 120),(R (R Z5353 u42 42) u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2060,Z6326,Z2060,Z2060⟩,⟨(R u57 Z2950 57),(R Z7740 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z609,Z4627,Z609,Z609⟩,⟨Z1469,(R (R Z5664 u42 42) u106 106),Z1469,Z1469⟩,⟨(R Z2347 u111 111),(R Z6628 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3341⟩,⟨⟨Z882,(R Z4854 u78 78),Z882,Z882⟩,⟨(R u32 Z1623 32),(R (R Z5774 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2611,(R (R Z6882 u64 64) u111 111),Z2611,Z2611⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4880 u78 78) u124 124),Z940,Z940⟩,⟨(R Z1760 u106 106),Z5806,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2696,(R Z7036 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z214 65),(R Z3977 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,(R (R Z5225 u42 42) u106 106),Z1117,Z1117⟩,⟨(R u46 Z1935 46),Z6122,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2847 117),(R Z7452 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,Z4388,Z461,Z461⟩,⟨Z1305,Z5390,Z1305,Z1305⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3072,(R Z7836 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u46 Z662 46),(R Z4752 u78 78),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1507,(R Z5706 u124 124),Z1507,Z1507⟩,⟨Z2415,Z6732,Z2415,Z2415⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3753,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4903 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R Z5836 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z7080,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4026 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1151,(R (R Z5271 u42 42) u106 106),Z1151,Z1151⟩,⟨Z1977,Z6210,Z1977,Z1977⟩,⟨(R u120 Z2911 120),(R (R Z7565 u64 64) u111 111),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4536,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1339,(R (R Z5544 u42 42) u106 106),Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R Z6490 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u79 Z739 79),(R Z4792 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1544,Z5724,Z1544,Z1544⟩,⟨Z2497,(R Z6778 u64 64),Z2497,Z2497⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3803,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1016 68),(R Z5135 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R (R Z7171 u64 64) u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),Z4162,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,Z5297,Z1179,Z1179⟩,⟨Z2026,Z6274,Z2026,Z2026⟩,⟨(R u121 Z2936 121),(R Z7679 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1392 91),Z5572,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6570,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3293⟩,⟨⟨(R u79 Z791 79),(R Z4840 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5760 u42 42) u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6839,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3864,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1079,Z5164,Z1079,Z1079⟩,⟨(R u53 Z1883 53),Z6046,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2789 117),(R Z7359 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4258,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R (R Z5363 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2066 120),(R Z6346 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2977 121),(R Z7760 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z623 u15 15),Z4652,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1473,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1473,Z1473⟩,⟨(R u46 Z2356 46),Z6646,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3355⟩,⟨⟨Z890,(R (R (R Z4859 u42 42) u78 78) u106 106),Z890,Z890⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5780 u42 42) u106 106) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2635,Z6922,Z2635,Z2635⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z948 91),(R Z4884 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1764 u106 106),Z5816,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 Z2705 120),(R Z7052 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z228,(R Z3988 u78 78),Z228,Z228⟩,⟨Z1122,Z5250,Z1122,Z1122⟩,⟨(R u46 Z1944 46),Z6142,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u120 Z2894 120),(R Z7476 u111 111),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4416,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1314,Z5397,Z1314,Z1314⟩,⟨Z2207,Z6426,Z2207,Z2207⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z666,(R Z4760 u78 78),Z666,Z666⟩,⟨(R u32 Z1511 32),(R (R Z5710 u42 42) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2454,Z6737,Z2454,Z2454⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z5067,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,(R Z5844 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z7097,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4038 u78 78) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1160,(R (R Z5276 u42 42) u106 106),Z1160,Z1160⟩,⟨Z1995,(R Z6232 u64 64),Z1995,Z1995⟩,⟨(R u57 Z2920 57),(R Z7602 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R (R Z4554 u42 42) u106 106),Z546,Z546⟩,⟨(R u91 Z1373 91),(R (R Z5549 u42 42) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2240 u111 111),Z6510,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u79 Z748 79),(R Z4797 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5733,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6783,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z5141,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5986,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),(R Z7247 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4182,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),(R Z5310 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z7692,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4588 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1412 32),Z5586,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2295,(R Z6598 u64 64),Z2295,Z2295⟩,Z3317⟩,⟨⟨(R u1 Z814 1),(R (R Z4846 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1608 32),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,(R Z6847 u64 64),Z2582,Z2582⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3874,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,Z5170,Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6070,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4274 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R Z5373 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2073 120),Z6358,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3000 57),(R Z7779 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4672,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1495,Z5673,Z1495,Z1495⟩,⟨(R u46 Z2363 46),Z6666,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3373⟩,⟨⟨Z897,(R (R (R Z4863 u42 42) u78 78) u106 106),Z897,Z897⟩,⟨Z1680,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1680,Z1680⟩,⟨Z2660,(R Z6979 u111 111),Z2660,Z2660⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,(R Z4869 u78 78),Z911,Z911⟩,⟨(R u65 Z1700 65),Z5795,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z7006 u111 111),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,Z5186,Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z6094,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7433 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4290,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),Z6378,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),(R Z7805 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z655,Z4691,Z655,Z655⟩,⟨Z1500,(R Z5684 u124 124),Z1500,Z1500⟩,⟨Z2403,(R Z6686 u64 64),Z2403,Z2403⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),(R Z4892 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1787,Z5823,Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R Z7067 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,(R (R (R Z4010 u42 42) u78 78) u106 106),Z254,Z254⟩,⟨Z1127,Z5259,Z1127,Z1127⟩,⟨Z1969,Z6170,Z1969,Z1969⟩,⟨(R u120 Z2904 120),Z7502,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4502 u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨Z2217,Z6458,Z2217,Z2217⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u46 Z671 46),(R Z4767 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u32 Z1516 32),(R (R Z5716 u42 42) u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2461,Z6746,Z2461,Z2461⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3783,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z5081,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z5861 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7131,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4048 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1169,Z5285,Z1169,Z1169⟩,⟨Z2009,Z6246,Z2009,Z2009⟩,⟨(R u57 Z2929 57),Z7643,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4562 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1381 91),(R Z5563 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2252,Z6538,Z2252,Z2252⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4818 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u32 Z1562 32),Z5752,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2506 u110 110),Z6795,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R (R Z5152 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),Z6006,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7306 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4210,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1215 120),Z5333,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2056 u56 56),Z6314,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2946,(R Z7724 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z599,Z4620,Z599,Z599⟩,⟨(R (R Z1446 u96 96) u124 124),Z5661,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6618 u111 111),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3331⟩,⟨⟨Z859,(R Z4851 u78 78),Z859,Z859⟩,⟨(R u32 Z1617 32),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2608,(R Z6871 u111 111),Z2608,Z2608⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z916,(R Z4876 u78 78),Z916,Z916⟩,⟨(R Z1738 u42 42),Z5802,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2689 u56 56),(R Z7028 u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z5198 u42 42) u106 106),Z1113,Z1113⟩,⟨Z1924,Z6106,Z1924,Z1924⟩,⟨(R u117 Z2844 117),Z7447,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,Z5383,Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R Z6400 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3039 121),(R Z7824 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4724 u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1504 32),Z5697,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2409,(R Z6712 u64 64),Z2409,Z2409⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4897 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1797,(R Z5829 u124 124),Z1797,Z1797⟩,⟨(R u53 Z2729 53),Z7072,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4017 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1135,(R (R Z5268 u42 42) u106 106),Z1135,Z1135⟩,⟨(R Z1974 u110 110),Z6186,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2908 120),(R Z7528 u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z523,Z4524,Z523,Z523⟩,⟨Z1336,Z5541,Z1336,Z1336⟩,⟨Z2225,Z6474,Z2225,Z2225⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z734 79),(R Z4785 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1531,Z5720,Z1531,Z1531⟩,⟨(R u46 Z2469 46),Z6764,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3794,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5128 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),(R Z7144 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4142,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,Z5291,Z1176,Z1176⟩,⟨Z2022,Z6258,Z2022,Z2022⟩,⟨(R u121 Z2933 121),(R Z7666 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4568 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1389 91),(R Z5569 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2275,Z6562,Z2275,Z2275⟩,(R Z3260 u111 111)⟩,⟨⟨(R u32 Z777 32),(R Z4824 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u91 Z1592 91),(R (R Z5756 u42 42) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6829,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z5157,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R Z6026 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2786 117),Z7343,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4230,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1229 u96 96),Z5355,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2062 120),Z6330,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2951 57),(R Z7747 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z619,Z4642,Z619,Z619⟩,⟨Z1470,(R (R Z5665 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u46 Z2350 46),Z6630,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3351⟩,⟨⟨Z885,(R (R Z4856 u78 78) u124 124),Z885,Z885⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5776 u42 42) u106 106) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2613,Z6891,Z2613,Z2613⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z4881 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,Z5809,Z1761,Z1761⟩,⟨(R u120 Z2698 120),Z7038,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3978 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,Z5228,Z1118,Z1118⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨(R u117 Z2848 117),(R Z7458 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4398,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1310,(R Z5394 u124 124),Z1310,Z1310⟩,⟨Z2194,Z6414,Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R (R Z7841 u64 64) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z663,(R Z4754 u78 78),Z663,Z663⟩,⟨Z1508,Z5707,Z1508,Z1508⟩,⟨Z2418,Z6733,Z2418,Z2418⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3754,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z5062,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,Z5837,Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z7081 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4028 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1153,(R (R Z5272 u42 42) u106 106),Z1153,Z1153⟩,⟨Z1982,Z6214,Z1982,Z1982⟩,⟨(R u57 Z2914 57),(R Z7575 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4542 u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1340,(R (R Z5545 u42 42) u106 106),Z1340,Z1340⟩,⟨(R Z2237 u111 111),(R Z6492 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3206⟩,⟨⟨(R u79 Z742 79),(R Z4793 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5725,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2498,Z6780,Z2498,Z2498⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3806,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,Z5137,Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z7178,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4166,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,Z5298,Z1180,Z1180⟩,⟨(R Z2027 u111 111),(R Z6282 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2937 121),(R Z7681 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4582 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1393 91),Z5576,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6578,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u79 Z793 79),(R Z4841 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u91 Z1597 91),(R (R Z5761 u42 42) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6842,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,Z5165,Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z6050,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z7361 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z384,Z4266,Z384,Z384⟩,⟨(R u57 Z1253 57),Z5364,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2068 120),(R Z6348 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2979 121),(R Z7762 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4656,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1475,(R (R Z5670 u42 42) u106 106),Z1475,Z1475⟩,⟨(R u46 Z2357 46),(R Z6650 u64 64),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3357⟩,⟨⟨Z891,(R (R (R Z4860 u42 42) u78 78) u106 106),Z891,Z891⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5781 u42 42) u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2639,(R Z6958 u64 64),Z2639,Z2639⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R (R Z4886 u78 78) u124 124),Z950,Z950⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨(R Z2716 u124 124),Z7053,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z248,(R Z3994 u78 78),Z248,Z248⟩,⟨Z1123,Z5251,Z1123,Z1123⟩,⟨Z1954,Z6146,Z1954,Z1954⟩,⟨(R u120 Z2899 120),(R Z7478 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z490 u106 106),Z4472,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1317,Z5398,Z1317,Z1317⟩,⟨Z2210,(R Z6438 u111 111),Z2210,Z2210⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u46 Z667 46),(R Z4761 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 Z1512 32),(R (R Z5711 u42 42) u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2455 46),Z6738,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5068,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,Z5846,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7108,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4040 u78 78) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1161,Z5277,Z1161,Z1161⟩,⟨Z1998,Z6234,Z1998,Z1998⟩,⟨(R u57 Z2921 57),(R Z7604 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4557 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1374 91),(R (R Z5550 u42 42) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2241 u111 111),Z6514,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3211⟩,⟨⟨(R u79 Z752 79),(R Z4798 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5736,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6787,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3833,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5148 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z5990,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),(R Z7256 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4186,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1187 32),(R Z5311 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2032,Z6302,Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R Z7694 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4592,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1413 32),(R (R Z5653 u42 42) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u46 Z2299 46),(R Z6600 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3318⟩,⟨⟨(R u65 Z840 65),(R Z4847 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1609 32),(R (R Z5766 u42 42) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2585,Z6851,Z2585,Z2585⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3875,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,Z5171,Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z6074,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z7400,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4275 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5374 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2076 120),Z6362,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3001 57),(R Z7784 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4674,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1496,Z5675,Z1496,Z1496⟩,⟨(R u46 Z2364 46),(R Z6670 u64 64),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3375⟩,⟨⟨Z899,(R (R (R (R Z4865 u42 42) u78 78) u106 106) u124 124),Z899,Z899⟩,⟨(R u65 Z1689 65),(R (R Z5788 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R Z6981 u64 64),Z2661,Z2661⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,(R (R Z4873 u78 78) u124 124),Z913,Z913⟩,⟨Z1712,Z5797,Z1712,Z1712⟩,⟨Z2674,(R Z7008 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1107,(R Z5190 u124 124),Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R Z6098 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7434,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5380 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6382,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3036 121),(R (R Z7816 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4698 u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1501 32),Z5685,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2404,(R Z6702 u111 111),Z2404,Z2404⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),(R Z4893 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1788,(R Z5825 u124 124),Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z7068,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z257,(R (R (R Z4011 u42 42) u78 78) u106 106),Z257,Z257⟩,⟨Z1128,Z5260,Z1128,Z1128⟩,⟨(R Z1971 u110 110),Z6174,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2905 120),Z7503,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4504 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1330,(R (R Z5522 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2219,Z6462,Z2219,Z2219⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u46 Z672 46),(R (R (R Z4774 u42 42) u78 78) u106 106),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1517,Z5717,Z1517,Z1517⟩,⟨Z2463,(R Z6747 u64 64),Z2463,Z2463⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3784,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5105 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z5862,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7134 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z327 79),Z4122,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1172,Z5286,Z1172,Z1172⟩,⟨Z2010,Z6250,Z2010,Z2010⟩,⟨(R u121 Z2930 121),(R Z7651 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4563 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),Z5564,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2259,Z6542,Z2259,Z2259⟩,Z3237⟩,⟨⟨Z758,(R Z4819 u78 78),Z758,Z758⟩,⟨Z1568,(R (R Z5753 u42 42) u106 106),Z1568,Z1568⟩,⟨Z2507,Z6796,Z2507,Z2507⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),Z6010,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7322,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4214 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1218 120),Z5338,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2058,Z6318,Z2058,Z2058⟩,⟨(R u57 Z2947 57),(R (R Z7731 u64 64) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,Z4622,Z605,Z605⟩,⟨Z1447,Z5662,Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u111 111),Z6622,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3337⟩,⟨⟨Z864,(R Z4852 u78 78),Z864,Z864⟩,⟨(R u32 Z1618 32),(R (R Z5772 u42 42) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2609,(R Z6873 u64 64),Z2609,Z2609⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z4877 u78 78),Z917,Z917⟩,⟨Z1744,(R Z5804 u124 124),Z1744,Z1744⟩,⟨(R Z2692 u56 56),(R Z7030 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z212 65),Z3885,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,Z5201,Z1114,Z1114⟩,⟨Z1931,Z6110,Z1931,Z1931⟩,⟨(R u117 Z2845 117),Z7448,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R (R Z4382 u42 42) u106 106),Z436,Z436⟩,⟨Z1300,Z5388,Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z6402,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7831 u64 64) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,(R Z4727 u124 124),Z660,Z660⟩,⟨Z1505,Z5701,Z1505,Z1505⟩,⟨Z2412,Z6716,Z2412,Z2412⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R (R Z4901 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,Z5830,Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z7076,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4019 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1137,(R (R Z5269 u42 42) u106 106),Z1137,Z1137⟩,⟨(R Z1975 u110 110),Z6202,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2909 120),(R Z7530 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4528,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1337,(R (R Z5542 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2230,(R Z6482 u111 111),Z2230,Z2230⟩,Z3197⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4789 u42 42) u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1533,(R Z5722 u124 124),Z1533,Z1533⟩,⟨Z2472,Z6768,Z2472,Z2472⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z5129,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7162 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4150 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R Z5295 u124 124),Z1177,Z1177⟩,⟨(R Z2024 u111 111),Z6262,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2934 121),(R Z7672 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4570 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1390 91),Z5570,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6566 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u32 Z778 32),(R Z4825 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u79 Z1593 79),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6836 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1070,Z5158,Z1070,Z1070⟩,⟨(R u53 Z1874 53),Z6034,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),(R Z7352 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4243 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,Z5356,Z1235,Z1235⟩,⟨(R u120 Z2064 120),(R Z6338 u111 111),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2953 57),(R Z7753 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4644,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1471,(R (R Z5666 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u46 Z2351 46),Z6634,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3352⟩,⟨⟨Z887,(R Z4857 u78 78),Z887,Z887⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5777 u42 42) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2623,(R Z6900 u64 64),Z2623,Z2623⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R Z4882 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1762 u106 106),(R Z5814 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2699 120),Z7042,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3982 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R (R Z5248 u42 42) u106 106),Z1119,Z1119⟩,⟨(R u46 Z1939 46),Z6130,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u120 Z2890 120),(R Z7460 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4410 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1311,Z5395,Z1311,Z1311⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,⟨(R Z3074 u64 64),(R (R Z7847 u64 64) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z664,(R (R (R Z4758 u42 42) u78 78) u106 106),Z664,Z664⟩,⟨Z1509,(R (R Z5708 u42 42) u106 106),Z1509,Z1509⟩,⟨(R Z2423 u15 15),Z6734,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z5065,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,Z5838,Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z7084,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R Z4031 u78 78),Z281,Z281⟩,⟨Z1156,(R (R (R Z5274 u42 42) u106 106) u124 124),Z1156,Z1156⟩,⟨Z1984,(R Z6222 u111 111),Z1984,Z1984⟩,⟨(R u57 Z2917 57),(R Z7577 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4548,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1368 91),(R (R Z5546 u42 42) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2238 u111 111),Z6494,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u79 Z743 79),(R Z4794 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1548 u96 96),Z5730,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2499,Z6781,Z2499,Z2499⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3808,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R Z5138 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z7191,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4170,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,Z5302,Z1181,Z1181⟩,⟨(R Z2028 u111 111),Z6286,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2938 121),(R (R Z7686 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4584 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,(R Z5584 u124 124),Z1394,Z1394⟩,⟨(R Z2293 u124 124),(R Z6589 u111 111),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u120 Z3304 120)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4843 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5762 u42 42) u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2576,Z6843,Z2576,Z2576⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,Z5166,Z1093,Z1093⟩,⟨(R u53 Z1887 53),Z6054,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2817 53),(R Z7387 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z4270,Z387,Z387⟩,⟨(R u57 Z1254 57),Z5366,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2070 120),Z6350,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2981 121),(R (R Z7767 u64 64) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4668,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1476,(R (R Z5671 u42 42) u106 106),Z1476,Z1476⟩,⟨(R u46 Z2358 46),Z6654,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3359⟩,⟨⟨Z894,(R (R (R Z4861 u42 42) u78 78) u106 106),Z894,Z894⟩,⟨Z1659,(R (R Z5782 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2649,(R Z6968 u111 111),Z2649,Z2649⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z952 91),(R Z4887 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1770,(R Z5820 u124 124),Z1770,Z1770⟩,⟨(R u53 Z2721 53),Z7057,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z249,(R Z4002 u78 78),Z249,Z249⟩,⟨Z1124,(R Z5255 u124 124),Z1124,Z1124⟩,⟨Z1957,Z6150,Z1957,Z1957⟩,⟨(R u120 Z2900 120),(R Z7480 u111 111),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4473 u42 42) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,(R Z5400 u124 124),Z1325,Z1325⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u46 Z668 46),(R Z4763 u78 78),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u32 Z1513 32),(R (R Z5712 u42 42) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2456 46),Z6740,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5074,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,(R Z5851 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z7117 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4041 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1162,Z5278,Z1162,Z1162⟩,⟨Z2001,Z6236,Z2001,Z2001⟩,⟨(R u57 Z2922 57),(R (R Z7631 u64 64) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4558 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1375 91),Z5552,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4814 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6790 u111 111),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3835,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1056 117),(R (R Z5149 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z5994,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),(R Z7264 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4190,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1190 32),Z5312,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2035,Z6306,Z2035,Z2035⟩,⟨(R u121 Z2943 121),(R Z7696 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4602,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u27 27),Z5655,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2302 46),Z6602,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3319⟩,⟨⟨(R u65 Z843 65),(R Z4848 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1611 32),(R (R Z5767 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,(R Z6853 u111 111),Z2601,Z2601⟩,Z3595⟩⟩,⟨⟨⟨Z175,Z3876,Z175,Z175⟩,⟨Z1101,Z5176,Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6078,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z7401,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4282,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R Z5375 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2078,Z6366,Z2078,Z2078⟩,⟨(R u57 Z3002 57),(R Z7788 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4676,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1497,(R Z5677 u124 124),Z1497,Z1497⟩,⟨(R u46 Z2368 46),(R Z6672 u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3376⟩,⟨⟨Z901,(R (R (R Z4866 u42 42) u78 78) u106 106),Z901,Z901⟩,⟨(R u65 Z1692 65),Z5789,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,(R Z6991 u64 64),Z2662,Z2662⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R Z4874 u78 78),Z914,Z914⟩,⟨(R Z1734 u42 42),Z5800,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,(R Z7021 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1108,(R Z5191 u124 124),Z1108,Z1108⟩,⟨(R u117 Z1917 117),(R Z6100 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7441 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4302 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5381 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z6390 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),(R Z7817 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨(R u32 Z1502 32),Z5686,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2406,(R (R Z6708 u64 64) u111 111),Z2406,Z2406⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R (R Z4895 u78 78) u124 124),Z966,Z966⟩,⟨Z1789,Z5826,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z7070,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z264,(R (R (R Z4012 u42 42) u78 78) u106 106),Z264,Z264⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R Z1972 u110 110),Z6178,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2906 120),(R Z7511 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4514 u42 42) u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1331,(R (R Z5532 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2223,Z6466,Z2223,Z2223⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z732 79),(R (R Z4781 u78 78) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1518,Z5718,Z1518,Z1518⟩,⟨(R u46 Z2465 46),Z6749,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z5113,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5895,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7136 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,⟨Z1174,(R Z5289 u124 124),Z1174,Z1174⟩,⟨Z2013,Z6254,Z2013,Z2013⟩,⟨(R u121 Z2931 121),(R Z7657 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4564 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1387 91),Z5566,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2264 u42 42),Z6546,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u32 Z772 32),(R Z4820 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u91 Z1590 91),(R (R Z5754 u42 42) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6819,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z5155 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R Z6018 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z7333,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4216 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1221 120),Z5339,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2059 120),Z6322,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2948 57),(R Z7738 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z607,Z4625,Z607,Z607⟩,⟨Z1450,(R (R Z5663 u42 42) u106 106),Z1450,Z1450⟩,⟨(R Z2346 u110 110),(R Z6626 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3339⟩,⟨⟨Z879,(R Z4853 u78 78),Z879,Z879⟩,⟨(R u32 Z1620 32),(R (R Z5773 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2610,(R Z6877 u64 64),Z2610,Z2610⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z4878 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1750,Z5805,Z1750,Z1750⟩,⟨(R u120 Z2693 120),(R (R Z7035 u64 64) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,Z5224,Z1116,Z1116⟩,⟨(R u46 Z1933 46),Z6114,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2846 117),(R Z7450 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R (R Z4384 u42 42) u106 106),Z440,Z440⟩,⟨Z1302,Z5389,Z1302,Z1302⟩,⟨(R Z2131 u106 106),Z6406,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7834 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u46 Z661 46),Z4732,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1506,(R Z5705 u124 124),Z1506,Z1506⟩,⟨Z2413,Z6721,Z2413,Z2413⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3749,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4902 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R Z5835 u124 124),Z1802,Z1802⟩,⟨(R u53 Z2735 53),(R Z7079 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z277,(R Z4023 u78 78),Z277,Z277⟩,⟨Z1146,(R (R Z5270 u42 42) u106 106),Z1146,Z1146⟩,⟨(R Z1976 u110 110),Z6206,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2910 120),(R Z7536 u111 111),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u91 Z529 91),Z4530,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1338,(R (R Z5543 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2235,Z6486,Z2235,Z2235⟩,Z3202⟩,⟨⟨(R u79 Z737 79),(R Z4791 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1535,Z5723,Z1535,Z1535⟩,⟨(R Z2479 u64 64),Z6769,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3801,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),Z5131,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5966,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z7166 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4158,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,Z5296,Z1178,Z1178⟩,⟨(R Z2025 u111 111),Z6266,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2935 121),(R Z7677 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1391 91),Z5571,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2290 u106 106),(R Z6568 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4839 u42 42) u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u79 Z1595 79),(R (R Z5759 u42 42) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3863,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,Z5163,Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6042,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),Z7356,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4248,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z5357,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2065,Z6342,Z2065,Z2065⟩,⟨(R u57 Z2955 57),(R Z7758 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z622 u15 15),Z4648,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1472,(R (R Z5667 u42 42) u106 106),Z1472,Z1472⟩,⟨(R u46 Z2352 46),(R Z6642 u111 111),(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3353⟩,⟨⟨Z888,(R Z4858 u78 78),Z888,Z888⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5778 u42 42) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2634,(R Z6916 u64 64),Z2634,Z2634⟩,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z945 91),(R Z4883 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1763 u106 106),(R Z5815 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2704 120),Z7043,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z225,(R Z3986 u78 78),Z225,Z225⟩,⟨Z1120,Z5249,Z1120,Z1120⟩,⟨(R u46 Z1942 46),Z6138,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u120 Z2893 120),Z7474,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z487 u78 78),Z4414,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1313,Z5396,Z1313,Z1313⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,(R Z3075 u64 64)⟩,⟨⟨(R u46 Z665 46),(R Z4759 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1510,(R (R Z5709 u42 42) u106 106),Z1510,Z1510⟩,⟨(R Z2425 u15 15),Z6736,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3762,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z5066,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,Z5842,Z1813,Z1813⟩,⟨(R u117 Z2739 117),Z7087,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z291,(R Z4032 u78 78),Z291,Z291⟩,⟨Z1158,(R (R Z5275 u42 42) u106 106),Z1158,Z1158⟩,⟨Z1986,Z6226,Z1986,Z1986⟩,⟨(R u57 Z2918 57),(R Z7596 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4552,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1372 91),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2239,Z6502,Z2239,Z2239⟩,(R Z3208 u110 110)⟩,⟨⟨(R u79 Z745 79),(R (R Z4796 u78 78) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5731,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2500,Z6782,Z2500,Z2500⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z5140,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R Z7237 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4178 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨(R Z2029 u111 111),Z6294,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7687 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4586 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1407 32),(R Z5585 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6594,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z811,(R Z4844 u78 78),Z811,Z811⟩,⟨(R u79 Z1599 79),(R (R Z5763 u42 42) u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2581,(R Z6845 u111 111),Z2581,Z2581⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1097,Z5167,Z1097,Z1097⟩,⟨(R u117 Z1900 117),Z6062,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),(R Z7391 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4273 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5371,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u120 Z2072 120),Z6354,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2999,(R Z7768 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z639 79),Z4670,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1487,Z5672,Z1487,Z1487⟩,⟨(R u46 Z2362 46),(R Z6662 u111 111),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3372⟩,⟨⟨Z895,(R (R (R Z4862 u42 42) u78 78) u106 106),Z895,Z895⟩,⟨(R u1 Z1663 1),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6970 u64 64),Z2658,Z2658⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3727,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z954 91),(R Z4888 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1776,Z5821,Z1776,Z1776⟩,⟨(R u53 Z2722 53),Z7058,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z250,(R Z4008 u78 78),Z250,Z250⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨Z1963,Z6162,Z1963,Z1963⟩,⟨(R u120 Z2902 120),(R Z7482 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4474 u42 42) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,Z5401,Z1326,Z1326⟩,⟨Z2214,Z6450,Z2214,Z2214⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z669,(R (R Z4765 u78 78) u124 124),Z669,Z669⟩,⟨(R u32 Z1514 32),(R (R (R Z5714 u42 42) u106 106) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u46 Z2458 46),Z6742,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5078 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,Z5852,Z1817,Z1817⟩,⟨(R u117 Z2743 117),Z7118,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4042 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1163,Z5283,Z1163,Z1163⟩,⟨Z2003,Z6238,Z2003,Z2003⟩,⟨(R u57 Z2927 57),(R Z7640 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4559 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1376 91),(R Z5556 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2248,(R Z6530 u64 64),Z2248,Z2248⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4815 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u32 Z1555 32),(R Z5740 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6791,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z5150 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z5998,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7297,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4198,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),(R (R Z5330 u42 42) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2052,Z6310,Z2052,Z2052⟩,⟨(R u121 Z2944 121),(R Z7702 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1422 91),Z5656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2321,Z6606,Z2321,Z2321⟩,Z3323⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1612 32),(R (R Z5768 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,(R Z6855 u64 64),Z2602,Z2602⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3877,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1102,Z5177,Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z6082,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z7424,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4286,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5376 u42 42) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨(R u57 Z3010 57),(R Z7790 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,(R Z4682 u124 124),Z653,Z653⟩,⟨Z1498,Z5678,Z1498,Z1498⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z6678 u111 111),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3382⟩,⟨⟨Z903,(R (R (R Z4867 u42 42) u78 78) u106 106),Z903,Z903⟩,⟨(R u65 Z1694 65),(R Z5793 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6995,Z2665,Z2665⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31300 ok31300)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 105014166282395) (lf 139648580960286) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 9372026979807314968678) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394278) (lf 7969714100451206758426) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1384601) (lf 3293529) (lf 1384601) (lf 1384601)) (node (lf 3288670247) (lf 11677630510) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 1022435872735952918) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 1153029269363392572) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 10604290078) (lf 11879456909) (lf 11879456909)) (node (lf 26941189316623) (lf 139650460008506) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432137) (lf 1044959920468590648) (lf 14027432137) (lf 14027432137)) (lf 2023651)) (node (node (lf 14564139161) (lf 16912539772) (lf 14564139161) (lf 14564139161)) (node (lf 103916265447589) (lf 17046683768) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564262040) (lf 1153003977508569102) (lf 14564262040) (lf 14564262040)) (lf 8523800639))) (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884619280) (lf 9371927861033094037534) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1432213954964602910) (lf 1022420478901846028) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 132506789404873) (lf 7969786161343779700768) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3539301) (lf 11476787339) (lf 11476787339)) (node (lf 12416589993) (lf 9371981913024715604014) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 1022408385615937568) (lf 15638012101) (lf 15638012101)) (lf 1974511)) (node (node (lf 10403111059) (lf 11678048302) (lf 10403111059) (lf 10403111059)) (node (lf 7010555477762724118670) (lf 13690994764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 1130517868833275972) (lf 14698569875) (lf 14698569875)) (lf 8389566549)) (node (node (lf 12550627467) (lf 1026938371845161046) (lf 12550627467) (lf 12550627467)) (node (lf 12819308695) (lf 119854821228628) (lf 12819308695) (lf 12819308695)) (node (lf 8523620439) (lf 1153022669206519822) (lf 8523620439) (lf 8523620439)) (lf 3227907))) (node (node (node (lf 1351813) (lf 3309887) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 7896017206044386557996) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 1022421578547707918) (lf 13624729795) (lf 13624729795)) (node (lf 811083) (lf 7969786163542802956324) (lf 811083) (lf 811083))) (node (node (lf 13758505101) (lf 3391859) (lf 13758505101) (lf 13758505101)) (node (lf 6862972516324592599178) (lf 1026919677798547508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 1022421580024102948) (lf 14698504331) (lf 14698504331)) (lf 132507191877809)) (node (node (lf 1237015) (lf 98964099989511) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 14362083414) (lf 132503030833297) (lf 132503030833297)) (node (lf 7986667591) (lf 140754334449752) (lf 7986667591) (lf 7986667591)) (lf 17114783975)) (node (node (lf 1548443) (lf 125353386082400) (lf 1548443) (lf 1548443)) (node (lf 1515577) (lf 9371927891819419615318) (lf 1515577) (lf 1515577)) (node (lf 811075) (lf 7969732111551181389844) (lf 811075) (lf 811075)) (lf 3293453))) (node (node (node (lf 598033) (lf 3457357) (lf 598033) (lf 598033)) (node (lf 8412526037914533249156) (lf 139649520484396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1022421578950361108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056363) (lf 1153022671488221232) (lf 2056363) (lf 2056363))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 8855473082258443518004) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730767) (lf 1044959919260631078) (lf 16040730767) (lf 16040730767)) (lf 958547)) (node (node (lf 5972893719) (lf 14630469639) (lf 5972893719) (lf 5972893719)) (node (lf 1466531) (lf 983136) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 1153018271025725452) (lf 1777753) (lf 1777753)) (lf 1007675)) (node (node (lf 18144022421519) (lf 94568603549726) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 9371981937213971415130) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074085041039229124) (lf 6936696430122569564182) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277079)))) (node (node (node (node (lf 548871) (lf 3375405) (lf 548871) (lf 548871)) (node (lf 87421577519247) (lf 9298077834343338311710) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 9372081028500401651824) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500755045) (lf 1153024869035114522) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 3825541157) (lf 125356003328046) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1022407285701640218) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 1153035866433257532) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 1026907585385365534) (lf 14027202705) (lf 14027202705)) (node (lf 91277957943849737030778894) (lf 963872581281824826) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 1130517868296405052) (lf 132505178579145) (lf 132505178579145)) (lf 2056403)) (node (node (lf 50031738707987) (lf 17046757502) (lf 50031738707987) (lf 50031738707987)) (node (lf 134702591025317) (lf 8486529206778466173004) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569931) (lf 6789122473134578204686) (lf 14698569931) (lf 14698569931)) (lf 141304358887615))) (node (node (node (lf 1335435) (lf 3227961) (lf 1335435) (lf 1335435)) (node (lf 1297089471455625232) (lf 8486529181489698734110) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866527) (lf 1022431474018287628) (lf 140200551866527) (lf 140200551866527)) (node (lf 1080992019110461640) (lf 1153022670414479392) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 1022421579755667488) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911023)) (node (node (lf 14161240211) (lf 1144009971319816199) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 138552156323916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1022431477910601798) (lf 48933972254741) (lf 48933972254741)) (lf 7852433461)) (node (node (lf 120409073868947) (lf 1135024762902249558) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577405079) (lf 8053850196) (lf 16577405079) (lf 16577405079)) (node (lf 6107619359) (lf 1153025967741452302) (lf 6107619359) (lf 6107619359)) (lf 3514795))) (node (node (node (lf 188423) (lf 3490115) (lf 188423) (lf 188423)) (node (lf 88255274414891845003001860) (lf 810742498980167724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1022435872199081998) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 7969822192339821985828) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3539315) (lf 1171471) (lf 1171471)) (node (lf 33538393350181) (lf 963869282746941492) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 1130517866685792292) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507057660081)) (node (node (lf 10256777031044749778950) (lf 918836587491065914) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1080961229026328720) (lf 138552827412566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 6051198665889813790732) (lf 119311441748167) (lf 119311441748167)) (lf 2023655)) (node (node (lf 1319053) (lf 138547525812320) (lf 1319053) (lf 1319053)) (node (lf 11511308765289616048152) (lf 1026938370838528086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859747) (lf 1153022669609173012) (lf 1859747) (lf 1859747)) (lf 3244303))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 10846892702916925472774) (lf 1144008871808499756) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12027736542807803314182) (lf 1044959918052671508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194661) (lf 7969876242132420296752) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957263) (lf 3539325) (lf 5435957263) (lf 5435957263)) (node (lf 130304007577741) (lf 9372026952319524274228) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362766901390) (lf 1022424879364341808) (lf 114362766901390) (lf 114362766901390)) (lf 974899)) (node (node (lf 3825475609) (lf 786439) (lf 3825475609) (lf 3825475609)) (node (lf 1482805) (lf 131956697071716) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1153025967607234572) (lf 66526963769429) (lf 66526963769429)) (lf 2056379)) (node (node (lf 2214846479) (lf 102265185058846) (lf 2214846479) (lf 2214846479)) (node (lf 9224227824150620029082) (lf 1080989262411497568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 8560009908611962896406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3359023) (lf 286739) (lf 286739)) (node (lf 7010483411371519295630) (lf 8043744273325080887326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091061) (lf 1022398488668962828) (lf 16980091061) (lf 16980091061)) (node (lf 66527500754985) (lf 8560226083593100328986) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812062219) (lf 3318163) (lf 1812062219) (lf 1812062219)) (node (lf 7046897705) (lf 138550143057966) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 1022424877887946778) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 7969930293024530235454) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 1144001175831429150) (lf 3422724115) (lf 3422724115)) (node (lf 97318524477583) (lf 9371927876426256826426) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 140754334220348) (lf 5839167571) (lf 5839167571)) (lf 1728691)) (node (node (lf 10404369013426501148690) (lf 125353251864660) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9002857885867424759972) (lf 1035940072535146572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980336845) (lf 8560009904213916385294) (lf 16980336845) (lf 16980336845)) (lf 1148555360443678910))) (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 9371981904228622581790) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 140754333827084) (lf 140200551768223) (lf 140200551768223)) (node (lf 1080992019110232232) (lf 7674728328156437577760) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797105876965343236) (lf 3506539) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11611234467) (lf 126455917625396) (lf 11611234467) (lf 11611234467)) (node (lf 1679563) (lf 1022435873407041568) (lf 1679563) (lf 1679563)) (lf 1974385)) (node (node (lf 46732801155093) (lf 918833288956182580) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 786516) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308434414017740820) (lf 1130522267685158992) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 138554908639412)) (node (node (lf 10805797005) (lf 119855827910746) (lf 10805797005) (lf 10805797005)) (node (lf 16577454231) (lf 1080990361923141716) (lf 16577454231) (lf 16577454231)) (node (lf 6510288977) (lf 1153040261392826382) (lf 6510288977) (lf 6510288977)) (lf 3227913))) (node (node (node (lf 1237127) (lf 3342661) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 11543412780) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 1022399588717477908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 6789194543922755797030) (lf 1941675) (lf 1941675))) (node (node (lf 9961448981879765196806) (lf 3408249) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 90673421238059478307651620) (lf 8412697181293080428596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432133) (lf 1022413883576811558) (lf 14027432133) (lf 14027432133)) (lf 141303419117745)) (node (node (lf 10671546515) (lf 13691314252) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 6936696424625011425292) (lf 118211661586583) (lf 118211661586583)) (lf 66527500640313)) (node (node (lf 1548437) (lf 1035953267547095140) (lf 1548437) (lf 1548437)) (node (lf 1531963) (lf 1080981566367072342) (lf 1531963) (lf 1531963)) (node (lf 64328208785445) (lf 1153040261795479572) (lf 64328208785445) (lf 64328208785445)) (lf 3195157))) (node (node (node (lf 1646727) (lf 3473749) (lf 1646727) (lf 1646727)) (node (lf 11745435815) (lf 981879283209945132) (lf 11745435815) (lf 11745435815)) (node (lf 15503794375) (lf 1022407285433204758) (lf 15503794375) (lf 15503794375)) (node (lf 8389501029) (lf 1153035865627951152) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 117660227125306) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130855441318030) (lf 1044959919931719728) (lf 130855441318030) (lf 130855441318030)) (lf 679987)) (node (node (lf 10805780631) (lf 15436128358) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286613) (lf 131956831289446) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 1153002877996924942) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1711436586065756220)) (node (node (lf 2080595991) (lf 117658348077086) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 131949449314400) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798918) (lf 1153025968278323222) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553)))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 9298122870339612098590) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576082975) (lf 1022407284762116108) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500738633) (lf 7969732118148251156512) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3391845) (lf 10403029131) (lf 10403029131)) (node (lf 15637749927) (lf 95665565368366) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 1022435873004388378) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 1153040265150922822) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 918828890909671468) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 9372026955618059157562) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 1022435875420307518) (lf 14698602707) (lf 14698602707)) (lf 8121131109)) (node (node (lf 12550660251) (lf 981902375437156438) (lf 12550660251) (lf 12550660251)) (node (lf 9002857885867424645268) (lf 9372081008709192351820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16913219788) (lf 6936768483318561112078) (lf 16913219788) (lf 16913219788)) (lf 141304291885296))) (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 12013854883) (lf 95669054717996) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 1022407284896333838) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 892971) (lf 1153035864554209312) (lf 892971) (lf 892971))) (node (node (lf 11610988683) (lf 3441009) (lf 11610988683) (lf 11610988683)) (node (lf 12550791339) (lf 139650057355316) (lf 12550791339) (lf 12550791339)) (node (lf 1663171) (lf 1022408385884373028) (lf 1663171) (lf 1663171)) (lf 13577312605488510992432)) (node (node (lf 10182981059645284720644) (lf 981883683739484212) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11216124826914795094032) (lf 983124) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7986683991) (lf 140754334384208) (lf 7986683991) (lf 7986683991)) (lf 8523800679)) (node (node (lf 12684845205) (lf 1144034161046044762) (lf 12684845205) (lf 12684845205)) (node (lf 1107989974287270038) (lf 1144046255204073556) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1585320401054597152) (lf 7674566191972782178324) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178765))) (node (node (node (lf 139271) (lf 3260743) (lf 139271) (lf 139271)) (node (lf 125906229469349) (lf 125355869110316) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 1022408384810631188) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958059) (lf 1153022670817132582) (lf 1958059) (lf 1958059))) (node (node (lf 10671480971) (lf 3187075) (lf 10671480971) (lf 10671480971)) (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1022424878693253158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818464107209818288)) (node (node (lf 1253401) (lf 1106004) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 139652607492186) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 1153011673955860492) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 13872496542763149099064)) (node (node (lf 18144022454295) (lf 1144040757645852679) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665770) (lf 1144034160576036954) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705812644037) (lf 7969687076654419230742) (lf 134705812644037) (lf 134705812644037)) (lf 3326229))) (node (node (node (lf 1646725) (lf 3178841) (lf 1646725) (lf 1646725)) (node (lf 15503581351) (lf 1035922480349102124) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 1022424877619511318) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 1153024871048380472) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 8926167047) (lf 10805715087) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 126456320278586) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 1022424879901212728) (lf 62128917192721) (lf 62128917192721)) (lf 2007267)) (node (node (lf 12416393365) (lf 1089656) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 16107110512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374549144) (lf 6936651389728249266190) (lf 119311374549144) (lf 119311374549144)) (lf 17249050813)) (node (node (lf 2080563215) (lf 126454441230366) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 1144052852273938528) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805324288199) (lf 7969930271034297679894) (lf 135805324288199) (lf 135805324288199)) (lf 3195173))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 88521357582479) (lf 8412634118803669221406) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107381) (lf 1135033558257041510) (lf 12685107381) (lf 12685107381)) (node (lf 9076870067985174806694) (lf 1153009475872096282) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646745) (lf 3359067) (lf 1646745) (lf 1646745)) (node (lf 3825541159) (lf 117659421818926) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1044959918186889238) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 1153030368875036732) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 10604306462) (lf 14026940557) (lf 14026940557)) (node (lf 34637904994319) (lf 102261024522298) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948557) (lf 140752723574840) (lf 16174948557) (lf 16174948557)) (lf 2023635)) (node (node (lf 7969822190145161576596) (lf 17046683653) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 139654889193596) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 5903651735997144842254) (lf 1794139) (lf 1794139)) (lf 8523735103))) (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 1297089471455674392) (lf 1026907583170740254) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819325103) (lf 1022421578413490188) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 1153018272367902752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3359079) (lf 13624270987) (lf 13624270987)) (node (lf 15637815465) (lf 102266661453876) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 1022413883174158368) (lf 14564335817) (lf 14564335817)) (lf 16175194287)) (node (node (lf 12013723795) (lf 95666437783598) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 125358016593996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 1022435875822960708) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389566517)) (node (node (lf 14698111115) (lf 1035945570965700694) (lf 14698111115) (lf 14698111115)) (node (lf 16577454265) (lf 125351037239380) (lf 16577454265) (lf 16577454265)) (node (lf 6510272543) (lf 7969840194643703595022) (lf 6510272543) (lf 6510272543)) (lf 3260675))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 8043591158634331406380) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1022424877082640398) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 8560081973902582349860) (lf 811051) (lf 811051))) (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 98964100251700) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1022424878559035428) (lf 1679437) (lf 1679437)) (lf 141303419347177)) (node (node (lf 10256524826167014998022) (lf 1144013270325116980) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 797232803100295312) (lf 125358687682646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839052823) (lf 140753059471464) (lf 5839052823) (lf 5839052823)) (lf 17114783959)) (node (node (lf 10805747853) (lf 126450683084807) (lf 10805747853) (lf 10805747853)) (node (lf 66524279119897) (lf 117655798022230) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876195) (lf 1153011674492731412) (lf 1876195) (lf 1876195)) (lf 3326221))) (node (node (node (lf 335897) (lf 3490125) (lf 335897) (lf 335897)) (node (lf 8412526040113556504708) (lf 8412634126500250615852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 1022424877485293588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 7969840213335401267248) (lf 1663147) (lf 1663147))) (node (node (lf 1140973581) (lf 3441021) (lf 1140973581) (lf 1140973581)) (node (lf 130304007577765) (lf 1035926878395613236) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 140752723427366) (lf 13624729743) (lf 13624729743)) (lf 958515)) (node (node (lf 2214797333) (lf 14630838362) (lf 2214797333) (lf 2214797333)) (node (lf 1466515) (lf 16912449632) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 1153022669072302092) (lf 53332287348821) (lf 53332287348821)) (lf 2072827)) (node (node (lf 34636831121431) (lf 95668115193886) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911276699) (lf 9372026973210245202010) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229092) (lf 7010483406417541988374) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3440941) (lf 155659) (lf 155659)) (node (lf 105014032031895) (lf 963857187447930910) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091067) (lf 1144052852273938552) (lf 16980091067) (lf 16980091067)) (node (lf 57731273498697) (lf 1153025968546758682) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 7046766629) (lf 126455514972206) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 1022408385213284378) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 1153040264479834172) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 1035914784774340638) (lf 1204243) (lf 1204243)) (node (lf 105015240155307) (lf 8412679170193105797178) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579089) (lf 1022435875286089788) (lf 132505178579089) (lf 132505178579089)) (lf 2056371)) (node (node (lf 50031738707979) (lf 117656804573268) (lf 50031738707979) (lf 50031738707979)) (node (lf 134702591025301) (lf 8855464088253328293964) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569883) (lf 6936696425724523053070) (lf 14698569883) (lf 14698569883)) (lf 1153061709118619886))) (node (node (node (lf 1597579) (lf 3277113) (lf 1597579) (lf 1597579)) (node (lf 10805829785) (lf 8855464062964560855070) (lf 10805829785) (lf 10805829785)) (node (lf 12819226783) (lf 1022435872064864268) (lf 12819226783) (lf 12819226783)) (node (lf 1080992019110461608) (lf 7674692299359418548256) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 3959791659) (lf 119858847760436) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1022424878290599968) (lf 1663051) (lf 1663051)) (lf 2089199)) (node (node (lf 7748434236364146507923) (lf 12080685108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 139651667968076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623812) (lf 1022435875957178438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16980549861)) (node (node (lf 120409073868939) (lf 1144031962022789206) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819259543) (lf 1035953265466703956) (lf 12819259543) (lf 12819259543)) (node (lf 8523571231) (lf 1153029266276384782) (lf 8523571231) (lf 8523571231)) (lf 3383707))) (node (node (node (lf 319495) (lf 3178821) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 9371756731943835041836) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530505183301) (lf 1044959917650018318) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941731) (lf 1153022670682914852) (lf 1941731) (lf 1941731))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055082509) (lf 963869284357554228) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 1022435873675477028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303419314385)) (node (node (lf 10268893331) (lf 102263507550266) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026295952) (lf 139652339056726) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748119) (lf 1153002877862707212) (lf 119311441748119) (lf 119311441748119)) (lf 2023639)) (node (node (lf 1548449) (lf 139646903238752) (lf 1548449) (lf 1548449)) (node (lf 12416622761) (lf 9371972927815693402198) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 7969840197942238478356) (lf 1876069) (lf 1876069)) (lf 3260687))) (node (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (node (lf 88859811084653856798556166) (lf 8043744281021662281772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 140752723279892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 1153029268558086192) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 1144013269855305780) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074081079438) (lf 1022425978875985968) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1007667)) (node (node (lf 5972959257) (lf 1106016) (lf 5972959257) (lf 5972959257)) (node (lf 31339638579221) (lf 15301804132) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865689) (lf 7969930265536739541004) (lf 66526426865689) (lf 66526426865689)) (lf 2072701)) (node (node (lf 4228128799) (lf 9371783745845017919518) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150619963546) (lf 1080990361923141728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 1153009475603660822) (lf 1892455) (lf 1892455)) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3457327) (lf 548883) (lf 548883)) (node (lf 720663361889681550) (lf 963857188119035934) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16980091053) (lf 1022399588180606988) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642341) (lf 1153035864151556122) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885902347) (lf 3490145) (lf 2885902347) (lf 2885902347)) (node (lf 11342766245) (lf 139649654702126) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 1022425977399590938) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 1153040264614051902) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570207763) (lf 810742494416699399) (lf 5570207763) (lf 5570207763)) (node (lf 131403519221927) (lf 102262635233338) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 1022424880303865918) (lf 6107603027) (lf 6107603027)) (lf 9224480056518695862450)) (node (node (lf 10404369013426501148682) (lf 8926462036) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9002857885867424759956) (lf 9371981929517390020684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794253) (lf 1153009475066789902) (lf 1794253) (lf 1794253)) (lf 141304359002353))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1080950780041494558) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 1022398488803180558) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1080992018976014504) (lf 1153029267484344352) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 131953475846196) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1044959918857977888) (lf 13758980291) (lf 13758980291)) (lf 62129856913489)) (node (node (lf 10182836929063844724740) (lf 98964972666932) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215841098488869093392) (lf 15301640276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486509076) (lf 1044959922079203408) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8523817079)) (node (node (lf 12684894363) (lf 1026940570734198874) (lf 12684894363) (lf 12684894363)) (node (lf 16577257623) (lf 126451891093588) (lf 16577257623) (lf 16577257623)) (node (lf 6510288929) (lf 1153049057485979662) (lf 6510288929) (lf 6510288929)) (lf 3260681))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 117659287601196) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 1022401787740766228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 8560081975002093977638) (lf 1958115) (lf 1958115))) (node (node (lf 9961448981879698046982) (lf 3424633) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 90673421238057828838834188) (lf 9371927873127721943092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 1022418281623388198) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464107210014928)) (node (node (lf 14429642899) (lf 688133) (lf 14429642899) (lf 14429642899)) (node (lf 3557187619) (lf 131956025983066) (lf 3557187619) (lf 3557187619)) (node (lf 135804116066455) (lf 1153009474932572172) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466164312)) (node (node (lf 1548429) (lf 125352379449351) (lf 1548429) (lf 1548429)) (node (lf 34638710399003) (lf 9372026971011221946454) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076773038304280644) (lf 5903651740395191353366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227925))) (node (node (node (lf 1187973) (lf 3490133) (lf 1187973) (lf 1187973)) (node (lf 15503532199) (lf 9371927868729675431980) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 1022408384944848918) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 1153040263674527792) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 140752723509296) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 12416393367) (lf 15436144742) (lf 12416393367) (lf 12416393367)) (node (lf 31339638464533) (lf 15436021862) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048106303450790821912) (lf 5682272792713718054926) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 14020088513050675347516)) (node (node (lf 34636696870927) (lf 119857371365406) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504365) (lf 1144046255204073568) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798886) (lf 7969876227838769135638) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 9371909846634584522782) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 1022408384273760268) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500738601) (lf 6936723457217891975200) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3424613) (lf 11476770955) (lf 11476770955)) (node (lf 11879653541) (lf 8043744282121173909550) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1044959918455324698) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 1153040265822011472) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 1026915281966759980) (lf 10403094675) (lf 10403094675)) (node (lf 105015105904807) (lf 13690896460) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134467) (lf 1044959920871243838) (lf 14430134467) (lf 14430134467)) (lf 8121131093)) (node (node (lf 14698143899) (lf 117656670437462) (lf 14698143899) (lf 14698143899)) (node (lf 12819308723) (lf 1026938369496236116) (lf 12819308723) (lf 12819308723)) (node (lf 6510305367) (lf 7969786151448175050766) (lf 6510305367) (lf 6510305367)) (lf 17249059056))) (node (node (node (lf 565253) (lf 3244349) (lf 565253) (lf 565253)) (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1022408384407977998) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 1153040262600785952) (lf 909411) (lf 909411))) (node (node (lf 13758472331) (lf 3457393) (lf 13758472331) (lf 13758472331)) (node (lf 11745452171) (lf 9371864822732938641460) (lf 11745452171) (lf 11745452171)) (node (lf 1794251) (lf 1022413883442593828) (lf 1794251) (lf 1794251)) (lf 13577312605488510795824)) (node (node (lf 12147925139) (lf 98964972765236) (lf 12147925139) (lf 12147925139)) (node (lf 11216124826914660876304) (lf 16912449620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401623) (lf 1044959922616074328) (lf 5973401623) (lf 5973401623)) (lf 8523800663)) (node (node (lf 1269909) (lf 1144034161180262490) (lf 1269909) (lf 1269909)) (node (lf 1107986675349635222) (lf 139646433427540) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859683) (lf 7969714097152671875092) (lf 1859683) (lf 1859683)) (lf 3195149))) (node (node (node (lf 204807) (lf 3293511) (lf 204807) (lf 204807)) (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 1022413882368851988) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 1153024869840420902) (lf 1859787) (lf 1859787))) (node (node (lf 11745222795) (lf 3219847) (lf 11745222795) (lf 11745222795)) (node (lf 95119232770189) (lf 8855464075059188760628) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415751) (lf 1022425978204897318) (lf 14027415751) (lf 14027415751)) (lf 9445818464106941382832)) (node (node (lf 1677910037) (lf 14362386518) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 15301640288) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1153012773467504652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024123)) (node (node (lf 18144022454287) (lf 1144040758250029158) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550600218) (lf 1026940569861783642) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134705812644005) (lf 1153006177068728342) (lf 134705812644005) (lf 134705812644005)) (lf 3162391))) (node (node (node (lf 1253521) (lf 3211609) (lf 1253521) (lf 1253521)) (node (lf 8486285992611741450374) (lf 98967723868206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 1022425977131155478) (lf 15503909063) (lf 15503909063)) (node (lf 7315497005) (lf 7969930289725995352120) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 117656670355463) (lf 11879456911) (lf 11879456911)) (node (lf 8707709976289488437388) (lf 131953878499386) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632368042000) (lf 1022425979412856888) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007251)) (node (node (lf 14563877013) (lf 983047) (lf 14563877013) (lf 14563877013)) (node (lf 93091568025196665124454420) (lf 138554572243056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564376728) (lf 7010438366023221690382) (lf 14564376728) (lf 14564376728)) (lf 16980549821)) (node (node (lf 4228112407) (lf 131951999451166) (lf 4228112407) (lf 4228112407)) (node (lf 1423171021246464044) (lf 1035953266674679908) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 128108608413863) (lf 1153040261929697302) (lf 128108608413863) (lf 128108608413863)) (lf 3227941))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (node (lf 105014166282391) (lf 8486421095098641645598) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021045) (lf 9372081023002843512934) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908841) (lf 7969786158045244817434) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3391835) (lf 1646761) (lf 1646761)) (node (lf 7046766631) (lf 119858445107246) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 140752723296278) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 7969930291925018607676) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 981871589245796382) (lf 11879587985) (lf 11879587985)) (node (lf 34637770711055) (lf 1144016568389894202) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 1022424880169648188) (lf 16174948553) (lf 16174948553)) (lf 2023603)) (node (node (lf 1269787) (lf 17046741118) (lf 1269787) (lf 1269787)) (node (lf 134702859493557) (lf 8486484170782192386124) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107521051) (lf 7010456380421731205134) (lf 6107521051) (lf 6107521051)) (lf 14093884496544902529086))) (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 1297089471455674384) (lf 86869472444446) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12819325087) (lf 1022424876948422668) (lf 12819325087) (lf 12819325087)) (node (lf 132506789388489) (lf 7674674284960909033504) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3408231) (lf 11476885643) (lf 11476885643)) (node (lf 15637881001) (lf 112162266251316) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 1022418281220735008) (lf 15638077641) (lf 15638077641)) (lf 17114718439)) (node (node (lf 14161207443) (lf 963865986829303854) (lf 14161207443) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 126457528238156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 1044959921273897028) (lf 48933972369477) (lf 48933972369477)) (lf 7852564565)) (node (node (lf 14698373275) (lf 1035945571099918422) (lf 14698373275) (lf 14698373275)) (node (lf 12416508055) (lf 126450683084884) (lf 12416508055) (lf 12416508055)) (node (lf 8523620383) (lf 8560136005003482988558) (lf 8523620383) (lf 8523620383)) (lf 3326211))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 810742497369554988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 1022425976594284558) (lf 14161633475) (lf 14161633475)) (node (lf 614443) (lf 1153018272636338212) (lf 614443) (lf 614443))) (node (node (lf 13758734477) (lf 3473779) (lf 13758734477) (lf 13758734477)) (node (lf 26941055131661) (lf 1144013269855010868) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1022425978070679588) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856721)) (node (node (lf 84023517438318590189256710) (lf 12483338298) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328744) (lf 131955757547606) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 7986667543) (lf 6936615359831718608908) (lf 7986667543) (lf 7986667543)) (lf 2089207)) (node (node (lf 1319061) (lf 131948912312327) (lf 1319061) (lf 1319061)) (node (lf 1405154423310975000) (lf 1144031961552781398) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892579) (lf 1153018271562596372) (lf 1892579) (lf 1892579)) (lf 3162383))) (node (node (node (lf 598041) (lf 3178833) (lf 598041) (lf 598041)) (node (lf 8412526040113757855876) (lf 963864884029325356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 1022431474555158548) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 1153024870511509552) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731791) (lf 3473789) (lf 2214731791) (lf 2214731791)) (node (lf 103915728511117) (lf 9371981916323250487348) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040648847) (lf 1022418282294476848) (lf 16040648847) (lf 16040648847)) (lf 974947)) (node (node (lf 3825410069) (lf 786437) (lf 3825410069) (lf 3825410069)) (node (lf 12550824099) (lf 17046683744) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 7969840193544191967244) (lf 66526426882133) (lf 66526426882133)) (lf 2089211)) (node (node (lf 2214846487) (lf 9371729702649489375262) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1135026961187274842) (lf 105015911211163) (lf 105015911211163)) (node (lf 8707908163813707907236) (lf 7674566193072293806102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326231)))) (node (node (node (node (lf 286731) (lf 3457325) (lf 286731) (lf 286731)) (node (lf 105014032031887) (lf 86867861733406) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058221) (lf 127558583541864) (lf 12685058221) (lf 12685058221)) (node (lf 57731273498665) (lf 1153029267081691162) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812045835) (lf 3539291) (lf 1812045835) (lf 1812045835)) (node (lf 3825606697) (lf 131953073193006) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 1022420479841370138) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 1153049060572987452) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 1134993976442454046) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 9371909862027747311674) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823225868432) (lf 1044959920737026108) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1859795)) (node (node (lf 10404224882845061103626) (lf 8926265428) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134702322458773) (lf 1026932873280389196) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698504347) (lf 7010483402019495477262) (lf 14698504347) (lf 14698504347)) (lf 9445881521099734106302))) (node (node (node (lf 1335443) (lf 3309881) (lf 1335443) (lf 1335443)) (node (lf 10805829777) (lf 1035914783767707678) (lf 10805829777) (lf 10805829777)) (node (lf 17114325167) (lf 1044959917515800588) (lf 17114325167) (lf 17114325167)) (node (lf 8855486620552901755048) (lf 7969840204539308245024) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217707533) (lf 3391851) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959808043) (lf 12080382004) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1022425977802244128) (lf 6107537483) (lf 6107537483)) (lf 17114718383)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 14362001492) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1044959921408114758) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16980549813)) (node (node (lf 8043618172539877081226) (lf 1144031961552699399) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12013854871) (lf 1080989262411497556) (lf 12013854871) (lf 12013854871)) (node (lf 8523538463) (lf 1153030365788028942) (lf 8523538463) (lf 8523538463)) (lf 3178761))) (node (node (node (lf 581639) (lf 3227973) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 102266124582956) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 140752723230734) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056429) (lf 7969840206738331500580) (lf 2056429) (lf 2056429))) (node (node (lf 9961376916589078724614) (lf 3309943) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538393350157) (lf 9371909858729212428340) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124496039062568972) (lf 1044959919126413348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 141303419314353)) (node (node (lf 118208171548823) (lf 1144016568860000314) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961228892078224) (lf 14630518874) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 1153003977374351372) (lf 135804250415303) (lf 135804250415303)) (lf 66528440295513)) (node (node (lf 12684796045) (lf 139646433230855) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 1035945570093285462) (lf 12416622745) (lf 12416622745)) (node (lf 59930430971941) (lf 1153024868632461332) (lf 59930430971941) (lf 59930430971941)) (lf 3326223))) (node (node (node (lf 1253511) (lf 3375445) (lf 1253511) (lf 1253511)) (node (lf 10847144904496058220550) (lf 963864884700430380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736550504451858438) (lf 1022401787874983958) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7584194637) (lf 1153030368069730352) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 112162668904506) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855844003982) (lf 1022431476434206768) (lf 130855844003982) (lf 130855844003982)) (lf 811091)) (node (node (lf 5973155865) (lf 15301910628) (lf 5973155865) (lf 5973155865)) (node (lf 33538661834773) (lf 138553766936676) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769417) (lf 1153035863212032012) (lf 66526963769417) (lf 66526963769417)) (lf 1711436586065756268)) (node (node (lf 17044242358287) (lf 112160789856286) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 126451891093600) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 65427989127239) (lf 1153018271696814102) (lf 65427989127239) (lf 65427989127239)) (lf 3277083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 8412679154799943008286) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1135011022429913260) (lf 1022401787203895308) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454227529) (lf 1153040262198132762) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5033385995) (lf 3514795) (lf 5033385995) (lf 5033385995)) (node (lf 11879653543) (lf 963865983540953134) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 1022431474957811738) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 7969930296323065118788) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 11543814188) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155279) (lf 1144016568389992506) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933395) (lf 1022431477373730878) (lf 5704933395) (lf 5704933395)) (lf 2007157)) (node (node (lf 10671579283) (lf 8053751815) (lf 10671579283) (lf 10671579283)) (node (lf 9002839869819446395028) (lf 1080976068808933452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2072795) (lf 1153011674090078222) (lf 2072795) (lf 2072795)) (lf 141304291885296))) (node (node (node (lf 106501) (lf 3473723) (lf 106501) (lf 106501)) (node (lf 11476967587) (lf 9372026940224896368670) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1022399588314824718) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 7969930276531855818784) (lf 909421) (lf 909421))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11611234443) (lf 12080578612) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 140752723378208) (lf 14698520779) (lf 14698520779)) (lf 62129454063665)) (node (node (lf 10182981044251920580612) (lf 98961684070407) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 15435874388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1130531063778312272) (lf 1761367) (lf 1761367)) (lf 8121147495)) (node (node (lf 1319067) (lf 1026940570868416602) (lf 1319067) (lf 1319067)) (node (lf 855785096216887446) (lf 1144040757645852756) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510223393) (lf 7969687075554907602964) (lf 6510223393) (lf 6510223393)) (lf 3293449))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 99517413531813) (lf 119858310889516) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904068) (lf 1022405086275698708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056431) (lf 1153018272770555942) (lf 2056431) (lf 2056431))) (node (node (lf 10671497359) (lf 3449251) (lf 10671497359) (lf 10671497359)) (node (lf 97318390292645) (lf 1026919677798645812) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432077) (lf 1022420480646676518) (lf 14027432077) (lf 14027432077)) (lf 9445818464107210014896)) (node (node (lf 14429708439) (lf 1089620) (lf 14429708439) (lf 14429708439)) (node (lf 3959840787) (lf 14630715482) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068102) (lf 6789140486433576091660) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 13872496543863466164280)) (node (node (lf 846764701211852940) (lf 1144040757645852677) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064487963) (lf 1135024762164019286) (lf 33539064487963) (lf 33539064487963)) (node (lf 107598678076773038304280612) (lf 6493947550754970746902) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277077))) (node (node (node (lf 1253509) (lf 3539285) (lf 1253509) (lf 1253509)) (node (lf 11745419427) (lf 1144008871808598060) (lf 11745419427) (lf 11745419427)) (node (lf 14430036163) (lf 1022413882503069718) (lf 14430036163) (lf 14430036163)) (node (lf 7315693613) (lf 1153049059767681072) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 12483035194) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 140754334122032) (lf 62128917192781) (lf 62128917192781)) (lf 2023669)) (node (node (lf 14563877015) (lf 16107217008) (lf 14563877015) (lf 14563877015)) (node (lf 33538661720085) (lf 138553901154406) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 5903633721598635327502) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17249050869)) (node (node (lf 2080595983) (lf 10603986974) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 138546787582048) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 1153029266813255702) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 53328528793617) (lf 981871586628550686) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216705567) (lf 1022413881831981068) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642313) (lf 6936768493214165762080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3457381) (lf 13624254603) (lf 13624254603)) (node (lf 12416524453) (lf 963865985822670894) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 140752723329050) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 1153049062452035672) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 1080958476085460999) (lf 12013707411) (lf 12013707411)) (node (lf 105015105904783) (lf 117661435084876) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1022425980218163268) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 12550627475) (lf 117654187327495) (lf 12550627475) (lf 12550627475)) (node (lf 12416606359) (lf 1035945568885194836) (lf 12416606359) (lf 12416606359)) (node (lf 8523620443) (lf 1153018271159943182) (lf 8523620443) (lf 8523620443)) (lf 17249042672))) (node (node (node (lf 1155205) (lf 3277117) (lf 1155205) (lf 1155205)) (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1022413881966198798) (lf 13624713411) (lf 13624713411)) (node (lf 909387) (lf 6789194542823244169252) (lf 909387) (lf 909387))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550758563) (lf 963869282075836468) (lf 12550758563) (lf 12550758563)) (node (lf 1663115) (lf 1022418281489170468) (lf 1663115) (lf 1663115)) (lf 132507192074449)) (node (node (lf 12147957909) (lf 1026919677798285319) (lf 12147957909) (lf 12147957909)) (node (lf 132503030849709) (lf 17046683732) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 140751984681048) (lf 48934106488855) (lf 48934106488855)) (lf 7986798679)) (node (node (lf 12684845197) (lf 125353251864672) (lf 12684845197) (lf 12684845197)) (node (lf 1107989974287171734) (lf 1144052852273938516) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 827491) (lf 1153009475469443092) (lf 827491) (lf 827491)) (lf 3244301))) (node (node (node (lf 204817) (lf 3342663) (lf 204817) (lf 204817)) (node (lf 6641602578041397330052) (lf 11543707692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 1022418280415428628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 1153040263003439142) (lf 1859755) (lf 1859755))) (node (node (lf 11745353871) (lf 3375485) (lf 11745353871) (lf 11745353871)) (node (lf 103915460059277) (lf 1026919679140855860) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415695) (lf 1022431475763118118) (lf 14027415695) (lf 14027415695)) (lf 9445818463007429755056)) (node (node (lf 2214797335) (lf 14362402902) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 15435874400) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 6936768482219049484300) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1040507)) (node (node (lf 34636831121435) (lf 1144052852743716988) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178115550791936065562) (lf 9298185953719744233562) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128108474179749) (lf 6493974572352735019030) (lf 128108474179749) (lf 128108474179749)) (lf 3211543))) (node (node (node (lf 1384593) (lf 3227993) (lf 1384593) (lf 1384593)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1022431474689376278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 1153025970828460092) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 8926461959) (lf 14026940559) (lf 14026940559)) (node (lf 1433647) (lf 12483231802) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 1022431476971077688) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2007219)) (node (node (lf 12416458905) (lf 1106040) (lf 12416458905) (lf 12416458905)) (node (lf 101716973740197) (lf 139654083887216) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 7969669057857863204878) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513900345131196)) (node (node (lf 88521357615255) (lf 10604183582) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900734477227950124) (lf 1080989262948466788) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 131407143297191) (lf 6493974574551758274586) (lf 131407143297191) (lf 131407143297191)) (lf 3260709))))) (node (node (node (node (node (lf 286727) (lf 3309863) (lf 286727) (lf 286727)) (node (lf 105014166282383) (lf 918821193455861790) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685107373) (lf 1135039055815180400) (lf 12685107373) (lf 12685107373)) (node (lf 62129454243941) (lf 1153018271965249562) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379454317793767374980) (lf 3440987) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288670245) (lf 11677728814) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1022405086678351898) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 8560226102284798001212) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 86870479077406) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 8043744288718243676218) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 1022431477239513148) (lf 16174948497) (lf 16174948497)) (lf 2056419)) (node (node (lf 50031738740763) (lf 17046683655) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 112158239883340) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 1153006176531857422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304358953151))) (node (node (node (lf 1204363) (lf 3211577) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884619280) (lf 1144001175227203614) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17114325179) (lf 1022425976460066828) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388457) (lf 7969822190140798730272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624369291) (lf 3424615) (lf 13624369291) (lf 13624369291)) (node (lf 8560118009301034123428) (lf 12080283700) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 1022420480244023328) (lf 15638143177) (lf 15638143177)) (lf 1958119)) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 13691191372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 46734814781461) (lf 140752723673156) (lf 46734814781461) (lf 46734814781461)) (lf 7852564533)) (node (node (lf 120409073901723) (lf 117656804851798) (lf 120409073901723) (lf 120409073901723)) (node (lf 16577405095) (lf 131948912312404) (lf 16577405095) (lf 16577405095)) (node (lf 8523571287) (lf 1153024868229808142) (lf 8523571287) (lf 8523571287)) (lf 3416479))) (node (node (node (lf 122887) (lf 3359043) (lf 122887) (lf 122887)) (node (lf 88255274378863047984037892) (lf 8486313016404165951532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1022431474152505358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 6936804524210208047140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124898317) (lf 8043744285419708792884) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 1022431475628900388) (lf 59928551661581) (lf 59928551661581)) (lf 141303419347153)) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8855234388183685070992) (lf 14362280022) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511405016791359471638) (lf 1152999579327774732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577781975)) (node (node (lf 12684894349) (lf 8053850119) (lf 12684894349) (lf 12684894349)) (node (lf 1405189058262794264) (lf 8486529212276024311894) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1859779) (lf 7969822183543728963604) (lf 1859779) (lf 1859779)) (lf 3211535))) (node (node (node (lf 598057) (lf 3244369) (lf 598057) (lf 598057)) (node (lf 1368103) (lf 94564443127852) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 1022435872601735188) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 1153025970023153712) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 3506557) (lf 3288473615) (lf 3288473615)) (node (lf 130304812916909) (lf 1080962874669400116) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855844004038) (lf 1022420481317765168) (lf 130855844004038) (lf 130855844004038)) (lf 974931)) (node (node (lf 5972893717) (lf 1089632) (lf 5972893717) (lf 5972893717)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1153024868095590412) (lf 66526963769431) (lf 66526963769431)) (lf 2056411)) (node (node (lf 34636831121423) (lf 98966650126366) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 1035953265466703968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003056068993060733092) (lf 7969714098252183502870) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162395)))) (node (node (node (node (lf 548875) (lf 3522861) (lf 548875) (lf 548875)) (node (lf 105014031999119) (lf 86869472346142) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100905971885) (lf 1022395190134030348) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642343) (lf 7969930273233320935450) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3162463) (lf 2885787659) (lf 2885787659)) (node (lf 7046832169) (lf 11677925422) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1022421579353014298) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 1153029269497610302) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 1144001175697211422) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155303) (lf 981886979791339578) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 140752723607612) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 10404368998033136959498) (lf 6443139079) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6936804533563976614036) (lf 8855473095452583051340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126020317460381850) (lf 7969714093854136991758) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1153061709118619838))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 88521290481808) (lf 9298194927933650157598) (lf 88521290481808) (lf 88521290481808)) (node (lf 17114325151) (lf 140752723214348) (lf 17114325151) (lf 17114325151)) (node (lf 1049465172316979368) (lf 1153024869437767712) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 125356405981236) (lf 11745468587) (lf 11745468587)) (node (lf 6107521035) (lf 1022431475360464928) (lf 6107521035) (lf 6107521035)) (lf 1958063)) (node (node (lf 46732801122323) (lf 12080701492) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688749) (lf 14630469716) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623764) (lf 1022435876628267088) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16443547829)) (node (node (lf 10805797013) (lf 119855693693018) (lf 10805797013) (lf 10805797013)) (node (lf 12819161239) (lf 125352379449428) (lf 12819161239) (lf 12819161239)) (node (lf 1576329145255378974) (lf 1153035863346249742) (lf 1576329145255378974) (lf 1576329145255378974)) (lf 3211529))) (node (node (node (lf 1171591) (lf 3260741) (lf 1171591) (lf 1171591)) (node (lf 99517413499043) (lf 112161729380396) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 140754333843470) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 1153024869706203172) (lf 1941707) (lf 1941707))) (node (node (lf 9961448974183116652550) (lf 3375481) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538124849165) (lf 981883681256456244) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 140752723410980) (lf 114912724082885) (lf 114912724082885)) (lf 132506789224625)) (node (node (lf 14429659287) (lf 13691297868) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 125358956118106) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1153006176397639692) (lf 119311441649815) (lf 119311441649815)) (lf 66528440295481)) (node (node (lf 1220749) (lf 139647037456480) (lf 1220749) (lf 1220749)) (node (lf 101716906541208) (lf 9371981935014948159574) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 8560226080294565445652) (lf 57731139018789) (lf 57731139018789)) (lf 3178773))) (node (node (node (lf 1384583) (lf 3424597) (lf 1384583) (lf 1384583)) (node (lf 10847144907794660253702) (lf 9371909854331165917228) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14430052551) (lf 1022405086409916438) (lf 14430052551) (lf 14430052551)) (node (lf 7584194605) (lf 7969930285327948841008) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 130304812884109) (lf 12482936890) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855843971214) (lf 1022435874480783408) (lf 130855843971214) (lf 130855843971214)) (lf 811059)) (node (node (lf 10268893333) (lf 15301927012) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286629) (lf 139653278580836) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769369) (lf 1153040261258608652) (lf 66526963769369) (lf 66526963769369)) (lf 14020088513050675347516)) (node (node (lf 34636696870935) (lf 10603888670) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 1144040757645852768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 1153024868766679062) (lf 57731273252903) (lf 57731273252903)) (lf 3178785)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 855771900802154638) (lf 963857189729648670) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 1022405085738827788) (lf 1564735) (lf 1564735)) (node (lf 62129454227497) (lf 7674584212968361459744) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 3375461) (lf 9597722763) (lf 9597722763)) (node (lf 12416524455) (lf 95663954755630) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 1130517866014703642) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 1153040265016705092) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422773267) (lf 11543830572) (lf 3422773267) (lf 3422773267)) (node (lf 131404458762415) (lf 9298185936127558189114) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 1130517868430622782) (lf 6107619411) (lf 6107619411)) (lf 8389599349)) (node (node (lf 10671579275) (lf 139646903238740) (lf 10671579275) (lf 10671579275)) (node (lf 9002857884217955877012) (lf 9372026965513663807564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2072781) (lf 1153012773601722382) (lf 2072781) (lf 2072781)) (lf 17249059068))) (node (node (node (lf 172037) (lf 3506491) (lf 172037) (lf 172037)) (node (lf 11476983971) (lf 1134993975838441502) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1022405085873045518) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 8560226086891635212320) (lf 893027) (lf 893027))) (node (node (lf 9887797121270329483268) (lf 3408241) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11745452195) (lf 138550545711156) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 140754333990944) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510992464)) (node (node (lf 83418980840614172431630340) (lf 963869285229969460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914795126800) (lf 16107044948) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973401671) (lf 140752723771472) (lf 5973401671) (lf 5973401671)) (lf 8121147479)) (node (node (lf 10403094669) (lf 1135026961925505114) (lf 10403094669) (lf 10403094669)) (node (lf 1107989974287270054) (lf 131949449314388) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287299617) (lf 6789122476433113088020) (lf 53332287299617) (lf 53332287299617)) (lf 3326217))) (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 11543511084) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571876035) (lf 1022407285298987028) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958091) (lf 8560118003799113007142) (lf 1958091) (lf 1958091))) (node (node (lf 96217938911371) (lf 3473785) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511147) (lf 1144013269855109172) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758931085) (lf 1022421580158320678) (lf 13758931085) (lf 13758931085)) (lf 8892402629997261095088)) (node (node (lf 7895918115861830975622) (lf 688135) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 138553095848026) (lf 1482931) (lf 1482931)) (node (lf 972895731106496662) (lf 7969732107153134878732) (lf 972895731106496662) (lf 972895731106496662)) (lf 13872496543863466033208)) (node (node (lf 1302559) (lf 1144040758115811430) (lf 1302559) (lf 1302559)) (node (lf 34638576115739) (lf 1144031961552978006) (lf 34638576115739) (lf 34638576115739)) (node (lf 107598678076771388835266596) (lf 7010456384819777716246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293461))) (node (node (node (lf 1384581) (lf 3424599) (lf 1384581) (lf 1384581)) (node (lf 15503515811) (lf 8855473077860397006892) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 1022420479572934678) (lf 15503777987) (lf 15503777987)) (node (lf 8389501005) (lf 7969840217733447778360) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 8707709976289488486540) (lf 125356808634426) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 1022420481854636088) (lf 62127843418129) (lf 62127843418129)) (lf 2056437)) (node (node (lf 10805780629) (lf 16107233392) (lf 10805780629) (lf 10805780629)) (node (lf 93091568025198314593337380) (lf 139653412798566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564376776) (lf 6789077437138304417806) (lf 14564376776) (lf 14564376776)) (lf 17249050861)) (node (node (lf 34636696838159) (lf 125354929586206) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860077) (lf 139646433427552) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 1153030366324899862) (lf 131407277777063) (lf 131407277777063)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 1297054836638023696) (lf 8412697169198452523038) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216607263) (lf 1022418279878557708) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506789404901) (lf 7674638256163890004000) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403045515) (lf 3506533) (lf 10403045515) (lf 10403045515)) (node (lf 15637749925) (lf 9371909855430677545006) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 1022407286104293408) (lf 14564270277) (lf 14564270277)) (lf 17114734831)) (node (node (lf 14161191059) (lf 11678031918) (lf 14161191059) (lf 14161191059)) (node (lf 105015105872015) (lf 119860458373196) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1022431477776384068) (lf 14698569923) (lf 14698569923)) (lf 8389566565)) (node (node (lf 14698111123) (lf 1026938371710943318) (lf 14698111123) (lf 14698111123)) (node (lf 12819308711) (lf 1144031961552699476) (lf 12819308711) (lf 12819308711)) (node (lf 6510305311) (lf 6936804512115580141582) (lf 6510305311) (lf 6510305311)) (lf 3162371))) (node (node (node (lf 1220741) (lf 3309885) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 810742496564248620) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 1022420479036063758) (lf 14161584323) (lf 14161584323)) (node (lf 909355) (lf 6936768495413189017636) (lf 909355) (lf 909355))) (node (node (lf 11611021453) (lf 3359091) (lf 11611021453) (lf 11611021453)) (node (lf 12550758539) (lf 98962489638964) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1022420480512458788) (lf 14698504387) (lf 14698504387)) (lf 141303419363537)) (node (node (lf 810731505810817156) (lf 1035926877187244039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030833321) (lf 119861129461846) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839151175) (lf 140752723837016) (lf 5839151175) (lf 5839151175)) (lf 13798732086666477748310)) (node (node (lf 1269901) (lf 125351037239303) (lf 1269901) (lf 1269901)) (node (lf 1107989973884518550) (lf 981902372954128470) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 843875) (lf 6493992585651732906004) (lf 843875) (lf 843875)) (lf 3260685))) (node (node (node (lf 335889) (lf 3375437) (lf 335889) (lf 335889)) (node (lf 8412490009117514285188) (lf 138550008840236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1022420479438716948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056395) (lf 8560118009296671146032) (lf 2056395) (lf 2056395))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915728511141) (lf 9371972909123995729972) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027382927) (lf 1022435873809694758) (lf 14027382927) (lf 14027382927)) (lf 974965)) (node (node (lf 3825410071) (lf 14630821978) (lf 3825410071) (lf 3825410071)) (node (lf 1532083) (lf 16107044960) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 7969786150348663422988) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1007707)) (node (node (lf 2214846491) (lf 1144052852273938439) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124557991190806554) (lf 9298194960918998990938) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705543946405) (lf 6789122477532624715798) (lf 134705543946405) (lf 134705543946405)) (lf 3227927))) (node (node (node (lf 1646737) (lf 3277145) (lf 1646737) (lf 1646737)) (node (lf 2751782949) (lf 112161863598126) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1130517865746268182) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 8560172059089269456956) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715085) (lf 810734803271188510) (lf 10805715085) (lf 10805715085)) (node (lf 34637904994343) (lf 138550948364346) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 1022435875017654328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2056439)) (node (node (lf 14563942553) (lf 16912523388) (lf 14563942553) (lf 14563942553)) (node (lf 101716973740181) (lf 16912449656) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311374549144) (lf 8559964868217642598414) (lf 119311374549144) (lf 119311374549144)) (lf 2089087)) (node (node (lf 88521357615247) (lf 138549069316126) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423205656064065580) (lf 9372081021903331885156) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9076870068535266394310) (lf 7010483408616565243930) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p29907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c141844ffd8cea090c1684ffb86be109445a4ff980aa155a7fbc5c90cba098417a4ff5868223da7cfc02b097a3e7a7f9c4bd01b202a27f8c499093e111a7f7c6a1096213b27f6c06f004609827cdc6a10a061b6247bc6a11f3520e641c884511ed3b463ad8ed09fd73a9444b4fe988361a6c475c75b11d53c060b28f008ee71c7c338875b0ee53f9e38f86710edf1d6c3b74fe585660bd2410c821101b22f440647718eb61dc2759c2ad1d653f8e16b86649fc3099c19683069fbf1a8436a4f07884e3f32475c76f1e0e23aa768ced1105d15262a4871291ef23dc79f4fdd807e01041ac8403072d3f6e1bb889d913a22f44104fd9913623544054fd78cb21b62764cec90de53f561218cbe9fa709fc6704fa99f5201a27e8c0691f5202da7e7c07300ee0d0a7e6c69f0f193f2e34e86009f930d7c1db4fc7917a22723e2c04711b21f140664fc58eca1da418a84329f87106c68b4fc18d2e17c23d8c8cb0f6201a27c0c4fd1f0201a27dfc9e3083627a27c2c0691f0a09127decefd07753eee38f86710b7a0e541c9823d07e217543b78fb9913623544714fb78f8a23647dac7ef1ded3ece0b980869f630c3c13d4faf90f21f6e46c87da9f1705f47c548c191c223043794a4d9f5e29341fa8a3a9f5f0fdc1fc8aa29f5b14a43d9c7b300d13eae1108f919f221f7a76ec87b0fa3236c3e847bb8f763b7419d4fa99f1e1eba7d3c7f304513e9608681449f47169c5a04fa19052205a0c9c1930f753e7e23e84f09f3b014402983be9f37141c36c4f998e4e230e46a88c30de521f6465887c9f2f1fbc7cac8d90f893e4e110887d1f23232c3f94f8f91b61eea7c6c17f1f1704140434f89820e021a4e0c4490a5526d64da89b3010d26f64de89c1010d3e1e03482471f0b1fe43d747b38f6604d445987d49dff01a477f887e9f033e043d84f8390fa3e0646588668ff7232c3fd4f7f81fa021a7bec1d305e93dee0c0808687b70aac1fb83da9ef30cf435183269eef0efc1db812102e6055a1f5c199080e0faa7bac36706ca12ca7b9c839108a2232791c105045d21de46a88769157191c35b8f2311553dc64228838915322f445448eb91d620bc3c2c75d0f0a1ba41ec4f6f9d8623727b6c6b9065a0c8a7b5c1090a1a02141a64f699e4a19927b3c62b1ecb0a841e74f638942021a3f3c8d90fcd3d863fa8f5f9dfe01a2414c8cb105120b6448882c9ebb17ec3174f5b8d021b4a457c8af0c8d3d6634f878a9eaf1a0c25d8f4691bf1d0c3c544b78ed21c441b28367096e163a3d3c7a711bd3d5615c86649ea703742764f51833215ea7a6c68d1e993d3e15984071e9b031417b488391da220a7a5c47b1d41224e3508ee48f531ea4449457b8ed20d7c21283e88aef15dc041857a88531da421487909e9303541a1434985460d0a1a2c34900fa0d1245ac74b02aa0efa3d5c8830f5622d435d455d8e960efa2abc55d0e06155a7a3c6a10cc93d1625e84b900653d0e3ae876d1e2a3cfa7a0c47b0e8e180c27884e7063e03f406f4f3f8eba1ce434b87848beb16fc2fa4f3d8b8a1a9c23d87470c053c862588f209e771e4c3c64f39885a1e3279bc5c50b9209ea79ac7ab1156191a799c6831dce0bcc19e827a91171ea4445488591c22212798c4c1096f12fc01944b3896e12cc0194f2f8e263cb60538445025200ca795c4090d160bca794c6070be53c9e45388f09e4b171c2e4803290c322f44304f118d72237c47088b6902319bc78886b910223c8e47688b49e431a347724f1f8d263c763ae87849e37170c39586850bc53c662e186891dc93c5e3a5815507713c5678388ea9e271c442af48a791aa229a788c2a9065e0c1a754cea90c8d3c3e3238889117a22ba786c0c505f13c2e28c874b02aa157a784c8831e0f23b446e4813917a204a782c813117a23ca781c119027d3c061e3806910563bfe45987b28bef0d8c389812507710c4e02985f7062609ea77ec041052608cc13043998076059c2948138871f0e3c37e83989df7058c087813304463be63e8819391b61fc20c8c1930016064277bc0eb043d047608f811d0e253bd61ac83e69de71d2c0ab4ef186ae0ee2750c7491d413bbe01f8179010d3bb6119825e9dd7014c15782b104f53ba677286650ece06b2773c29505260bca18dc31b07ca08dc1604ee58ed20acc3324ee380a60a5c0434ee1851a0f1276fc2af0d1a12d43324edd91b6205276dc0550936021a76cc2e506993b5e0d781b3072d22b625286cb0c611bae37786eb0dd2191c2f988ad11c222923fcc8db0ff100060068001048a19d41244ed582fa08ba769c00f0006000403484670f5a214e46c88529da31eac3b9c8dd0ee53b3e15982f9037e0fb2766c7630d0a1cac3be4ecb894a021a31bc6370ee623743d5882f117e0f6432186f28c6f18dc31c86f307b23b2646188d510653b1e03d85789d8b1abc2784ec391da20ba760c15504313a8e751858e9d6316f439386751d613afe1ac83968bc3170c2f04ebd8fbe232c3e44ebb8e961c4a75cc18707bd3abe3b38eae9d6f1c8c33c83f90edd3ad6477883191c220c2759c35107b13ac612185d687d70acc1f54eaf89763ab628c858e9d57191c4778ea991c222b2753c75f030e0f6a752c8ed11d53a8e28f852100653a862e286a904f2180a74fc7450f2118ae03d8081069918a631480850c55) (ReplayFast.packedGroup 6 0x108c15c83eea17312b426650b78d1610243be508786be108c84350b584f20efa859c12102ad421e15c9087203d42c6159840707cd42be32c83ee9d4f0ab475350ad8d161df2855c35f0e2542a611e85d4a14f1a9c3a3847b0bfd429612187270ba9428e1fa88c4a1431c843b8509f8e5a1df2463c7450d5a231a84ec7351185426e1b0827a919b106415688cca1330abc17b5097855e0c9a84ac72f0e25424e1578664a123061c1ee507f884e0d7c3a2907f0f19423e22785d6a11b096c1cb508b88063bd2844c40320e9421e0e083eea10b3d1433250198e5e4062841d00307d941563539054a1031cbc2f0507f8cb20fbc0e083e6a0fb025c019507b8cf21db283cc25b0bc541de0dd83eca0eb0d641f4507390761f4c0994f698f6e23727b0cf61043d3cbe04280810b011e2638b8fa48357198c17b41a9835606a41f28f688f0f1e243c38f2f1dc941c60bf906f8b0201fc117506d9f420cea835c07b0a1941a61ac8392a04b101c81250678fa21eb2832c25b0d1217a2831c6af0cc94186288852aa0bf0d64389436b90de2244461852f06d61d5a82ec7a70ed9416e338871f0ed941661598ef4a0af093c179505588f6139a829c43f08b541463a086a50f15413e302904d8ac21d4a825cf150edd412643988e6a08f113c29584c9208b218443850438d4a1d04820c6030bfe0a64319503f82423bca81ec7211f4940ee228884300d140e605184eaa06f1d4c81ac869119d40ce2538e98a0630f041c84fd18d0a3f42817c09f01bd40b63d388d0a05706042c05029854a18b2813c7190c121d52812c2b307d9408e20183eca0431ebc4038268a03f0ae41f3501d8f5e206c19c501b8c123ce63398f38a033096c1c850179e121dba80ac6790edd404e14882831195404622785630a221c94295500f828e3fde3ed87a49fa31cac2f04fc18ba63eee2958fb190e6227a7d2c6770ed93e7e35588de9f170a8c3164f778e3615a43a94f418f5e206c19d4f3b8cee3d0a79cc44f0ba53cce2b387529e1b0ab41ef4f07854618c2782c6ab0f1513a632b84e89cbb39742f78e989db310ec23e4ecf8aca1d4a75cc6a71e813ace01a8fd09d471d6c7dd48ed8ed23b3a31bc75b0c6d028e02780a291c3170c7fb48db803e3e7a46ccf9d1eed2046197881091ab014c79948d38ece3a8a466c7611d71232e2df8f0491931d9478348c78eca3ce2462c7611d6522fe0248fa4917b16fc7e048bb80a63ec2459c2a11f150f6e3b083da91631a3478648a38eca3cea44cc1011db1174e2de85d2826700dc09945f18b7e17c2123c039048d092601c8248848b00e412244538076114a228c03b08a102ce01a80b2816b00d405a40af806a02ba058c035016102de01a80b6828f01240a34145809205120a4c0490291050e0248142826f00dc09b40cb808e032a067c047019d033602380cc81a7011c06940d1808e0342135c04b04d509b6025826c84d3012c1344139806e04e222ac03b08a909be025826e826b00dc09a4469809a11a2235c04d08d5119e026846688db013423645f38b7e17ca44ac8e111311ede47687b68f6b23b43da486991da228a3d1c8b30f45213e459884e8ffb22cc3fe47bf91661efa40cc8b310311f2e45987ca90b322cc4344857916621623d0c8cb0f412136465884c900b232c40247df91961f7a3e9c8cb0fa52116465885690472114411480f908a203a21cc895087121ce44a887290c7225443148af917a22ba44dc8bd1175224646a88d2903f235440f486f91aa21ba428c8d51135210e421885090d7210c435485d9086217239fc8910e7d21064488840907f224441f481b9122206a403c891100d1ffe44887fe8fd3236c3f4479f91b21e7a447c8d9111d200646c88008e7f233439f46f391921bca424c8c70de5211e46286f28f6f22fc37946479162191a21cc84908711ed6423843880d31edc03447af8f6a01a23d6c7af00d11e963d68068802b1e9400a47a38f4600523d0c7a10029403622786730e4a133405582f9047a175a794c6910b7e3ca21ecc76107b10f7e3b083de87bb1d841ee476d8eb61db22c3c75f0b0d17562de85d48baf16f42eb4ff58d063fd27f8c5c71fe13f363b28fcc9f9717147e54fef8a063fba7cdc6811f353d3e3468f4e87d71da41f54f79855e3de27acc7651eb1237e3b288de9de701447794313852a0c4a781c03f1e053cae1598f2a9d5b1d9c7564ef58ed23bd2776c2931dd90c6e052831a915b0a94456427b80a609ea23ec05508f91e3e3b2878e8f1b1d943c6478b8eca1e2a3c8c7650f213a7e3b28e9e84bf010412f43ef8ed20fba2c7c7670b1d08ee2e4823a888f171c22346038b8a180a0abc05102ad037e02780de818f00f4063413f807e04fa2f1c5c30bc5179e2e185e68c03171430045ff8b8a17fa12ec04104b90996020826484c3010413042638082098a22ec04308b9116e021845a88c3010c230445f8086117a231c04308c50f9e3b483e687d31da41f443ed8ed20fb275bc75b1d6d17962e185e48bd3170c2f4477d8ec61df27f6c0411fd93cde0298f36a0170b341648d588f3f1e7c00a40a381be02840518664a01301a409987d10f5d20be41788ed119e1d4a803c47d0b8e110c38950058e2604ac7ff50038cba0afc15e87132003146c28e80329fff197432d80a91e493c1634b85f28613)) (q (ReplayFast.packedGroup 6 0x170c2e3845e91c301cc03e81030212238219ac3010669365e69f8d370b6e32d26cac4d11ae3127422e4b0f867e0a9436a4b09999a31a41b98d00938b127408184d30a1920e620d88391189270e65e85cf19f126fe2e185c5137e270c30389c4960f040c8ad49c78f62271a4e9c29d04c1267619e86d4932b1e4c7ac497b8346067c01949358d563a7a47ec6930e663c7247cc72f20f117f62d3859d1611176658385a1161d154e24d88f8871b01241c68d80875b3bfc2b8438d8096365c0268dad075a0e946d085530e5e0ecc6d885d9093612546d9838d1b551766397804b1b2e01346d685df1b5623e46d9838d8ea217f44ca8d950a520e346b84553809a36b42a983b31b61154e7818d710096365c1d28da1075a01346d685d90a5236ac24a85528bb3012c6cb893506e6365477e85db1b661d444ca45539e0635c41d6804d1b5a10ec2ef85d90aa636ca47cc2991eb917f63a885cf13a5177e21d845e8aa70eb40258d97074a36843a88995128214a41b98dab1b2a177c22f43ad809a36b41d683b382ea153c24c857c875b012c6cb83ad052e0a646d085531b610eb60258d97075e0eb41d28da0875b0f044ce8d930096365c0268dad189e313447c807f020e01441d983ad0bee154438990070886148c2fe88fb897613b247cc99d1b2605c46d8804b1b2e01346d68051189e31341d6855112f6021c47d88fd0aca23e24bdcdb1009a36b424d855392f636ca2a8c5510aa61c4a4cec04b1b2e01346d68c4f189a26742a88553225d25ee3a8897a933b36c42d9899c938f1fcc113499d9b6226744c78565138d478e779912e9e0705bc78143658466097215ec365057a0f9a8f0c5e9053e17828efc68708b217a28eec68d05f1464e38c9192a3b7040408484d8a3b303e481751d78d921b0433251d580a2013c10c51d3834e12dc8e751d1a39a0fb28e7c1a7239a0fba25bc711096d473633182bd057e234a8e5c4271d3d468e22791a2a3930a940be83cea38f12c42819054a38b00b413046dd8cfe101484f46db8dba192436d51c382e2055a8e0c7370ace46fe3b6902d0ea546b68d686b690d321a446e44b78b1e130425b51bd8a3215528ddc47b0e8e15527d3c7b11f4d46e63098752a1571da485551b78f261df28dac29b068546ce0aa8556a36304241a151af9e3a18fc1ec51ad912222e28d5c35f07cd46a630f869d0da5469e4578846a1bf437c78e51a59f8e22228d1c5d309924686431889ea33f0a7c132519d8942118a8cdc4a108b946663b287452275465e15583d8a32b1d24389503191e623c47e388910baa1d5411e9030a30b46144794895912a22da8c9c6130ba5464644a88d0a1533f1c854518f82fe4636083822ea3170d7409d8392a3130bec17b824f056a00ca8c3c6070ba5461644d86b8a3071c8c8c0c3f50edd45fe0bd8578a0f31a2483c517d8e421db28bdc50d01fa13c28bcc30504d1048e09281230e25454e25886af22a545de42e87cca2eb459c3d2517382ea153c0ab51718a5204de0868136a2df192432b84d8a2db0d9415e83eca2d704cc1e29169905a1f5a3ecc481086e04d43ec845084d717bc13551678fb620040a1826903ae0bf406f46bd894a143436286bd0cc945961c3813ea2c7129c31785e90c6219f431751618e5e17a2277c85d0fc913a627484eea2bf1a943c843358f5e206c19a484390861f0a8aec0810afd3a76084850c9cbb397474e515b89aa143285ec081217945660a1801104d1455e3ec8134a2ab0a1475951538d1a424a8a8c5431bf51f6642187d8a29f07146e2514d8c0e2f328a5c1cf05f13c463358f10a29316d47385147890e1ec28a2c08506953c4e3a581551e2622d28a1c7490d5209e430043bd8c9e198c17943b5877a1c141da514182ce043429e8146a20703dc881513f8bba117a093c1270e2544f60868134a2770d5c38951398bb6098289bc06500c2019c12287ff0fae1f0489ac133001602ba85fc06500c2003400890bea26714d42bc513187520e74389512f875a1c4a896c7ff0f8144ae3de80aea17f02bc85f8134a253043c09a512789a2116a892c7d10269448e3ff87d6a2431f6c0a351178116445a88fcf8f0f8d447609990cd0289446e1b18032819f022c0675119a1e21f2288bc0cd0f8e3e3c05851158e1e1c041dd47858ec2444c457883511e61e12889c6e50dde444678e8eb59d6a0f62887c4bb0b1d443614d82609e233c443b650cb9e8a432a885c29d04bd44260828ed49ec7010c7b14f81891e16dc0798f80a20f17742315105949a2adc52f83f315fd440e04b80c6a20314642ac50ff94ba0fdc57e4e859d0a16d471650fd8c6a3c72764cec9118943ee3db88cea1f31d8c3b287969a1316c468450f787460e7c7e550f5822a050a879c091019939a624784891cd143c63ef8142a1df1d2430150ed854a18bc875c49b09cd43a634d82ad11d5439e2478d3298ff14ec63f50e580fa01ec1e750e3a0021562793c7391e7e3c9c45e50e18e22156276cc4951db1437e44888f0a1bb08c412250db85c2097a86ccc6906ea333286bc31501f60d0a86ac76906be3aea85dc35f2175434e288852ea1a31a9c13b8602a19f04cc866c7d10fb9432e35386649b1b07b46c650c98b2a2d4a863c28b1ebd431638b8770a1871c8480a50c18ce6423a85fc7bf0fa942f603d834aa177) (ReplayFast.packedGroup 6 0x326a009c3690b8a170c5e4821b0b8e118438786f9058607541c9818515b6004c3cd860d109a30945d9c9410b8617145d9484d8b86171c23085c5109a318c4a08bb396d62da45c7c60f16cd21364268b8e972b344c5c8c3a118f12e3e0b180eb015e002c839460d8e02194c6168d2501d6213405b80af098a022c6998c4b02120d2c18a8790802717142e18bc90b920b0c368833d127e09ec0098c2d1a4a34cc07584c5171d004e90a921b01e618340098cd9243a318a009c0f30c1a1314009460d9822306c0b1860c802703cc0098c11171f02dc426d14d0f81004e2e281630026306c306c04b050a48f2009c0b70f7a1f4c4268133000a004c75984530c3618345c84adb8b8a170c5e485c708c217241618d0d18be3414610848d02c603ac56d86d1067a341c13d84c522aa335256dc5c30b8e1184682832d0b8a25042638adb17122f9c5d584c50ad2341c68584a31d392b6e2e185c708c234144a0860f17d22e2c5d68569098a342c68387ab8302149e2518580898f25042e185c517662fec5ed8b8d17fa149c34884ad0b0e131426387aa928317144a08bb3089e2e544e1c607172125063098609171e113c5d848d58b8a170c34586f908261df41e48bc90b2e171c230865d24721c3c161876b037e02e40e782e1072e23544a0893d138648a456d8d0d1a0a2b742e78cbe95bb170c2e28ad895b748a437c870f072e48dc085892f1e49270e2e185c519ee340465e89c306ea2b6656c8add0c1e2b6a4a0c5c30b8e118463186f90e1e0e5c49e8c5d245247d249ec70d0e1e0a841e7806d02e604ac79248d58df21c3c20983c905c21a2c0e78397037e17142e1877d1792165c32e85c905861dac19f86d111aa24f40ac816902c60f3c62e493d8b86171c230893f1fa6485449e8c5718d2318c62c8c7718c924f62e185c708c224fc7e98f870df21c3c1cb923f244e012c49e8375197124fe9108d25091234ca49ec5c30b8a012c4a0893d127e18246704fd3a44a3f4c666523f8b86171c23080f3198e347c1ba91f4a44f48543d78f5f0ffe1f5491383750266004412252278df21c3c1cb8c89021e44a491b8cbd079e060466185291995482e1ba90dc9f0f48546868cbf18be341466a8d07244a48840b18c778b9e012c11880f31f0d2f2636686288793170c34586f90826165c2e384610cba48e4329870d0e1e1714161876b05ee0bcc0df80bf0172073c90a8fad079218a477f829f0d620da41c9862f00e211fc2538f25021604ac1d081510646037c9058c511792339c62f8cd501e20a049084c5182d6058c6334bc9a44e316462d828117390f261e48c7719a231445e48d0118d20a749134c5182b205ac0ae816318ce31442c083b30946484a5e4d215179231746318c5918b6274c246804b01e20da491ec7b110760ffa5e4d215244e02140378081053a3c942c08ce519f2334c0858bc919fd489e2e185c904c20da49139073021e0434636522780a23c940859072a29b20fc1ff4fad8cba48e4386870f0b861be40298efd1e4a0e4c1d2812a98ef48546868ce719ee323462f8d05051e03c44e98163021e12341b481330faa3d7c025804919aa0e9463b43c9a42a1c3c2e185c90df20f040b4839304c23fb477e8085010209f4792858102160f246868ce718be341466a8d0b179303c4246804b1f590f260b483c1242a48f41e48371244e2f2462d804b092603c47a086b1160e45321e4c3ff107620a43e983c902661d44633523d82d248546788d2518d2338469d80f106e204cc025848b20cd48ee07b809701bd48e6020803d05f148de0b1922920e741cc1ff52359ebe1d4441583c8a467343438785c30b921be41b4839107fe436c41e8c2d0f7e48c6075922f811a02ba916c5c30b924432915c17b0b01453690a85c50b8618a40b69227009645346328c6918b6124407a86b51e8145362e285c30c520dc46868d050ea214a45d94bc999fe342c1b88c6695cf170c2e28bd1229a2f22571cae715c548a69148c5f06de315a914c37106e632fa913ccd506e23162912c28b050a32e2911c03b0072330a910c491091a347a7c2c2311f09487e07580f3185145560259154a43748546328d1f185233740b1848d01d6486a90ec1632437012c14292198f621eb43de91358fa244d290bc4d708c1485601b803b18c5484e329865b09cd484601b9008a41f0e1c4e9520d9a6616dc69d520b8096011c61d43358d6a0cd2668ccd119e20a046704cd1851e0a1466849bf809626fc6705209a40e32c42d88caea40f16d42d98d2ea40b319c2db8c64a407060424c8580a4031f840a250298d9e40a28f8c0eb011a47c28ffc8af106a0f728fec083010a0f3a8fdcc610a52344a5d9c5c30b8a2edc5d7cbaf0c0e2eca8fcc1451f5e15c25b9c60716e547de2e185c516722ccc3048b3495cf181c57351f5954e2abc2278aa4a3e703ac04681d923e302bc8f7c193044147b63f787db028547ae2e185c5054a18bc04183ce93a7170c2e489d297d72fa45f3861317d52fa6304860f17d147a6761881ca3cf33f467c84c5183d47962e78caaa2b705740a24c7b809a012463d4b9d81e23d025cdc5c30b8a2e743048b9aa25f1c043868558a0f3350c69f87511a053f06253862e9ebb03542764eff8b86172414f82609b6719cc2278fc09b5b349c2948d3e9b5732ac2948cb09b43))) (q (q (ReplayFast.packedGroup 6 0x4852939c1bf02554656016827b06c646522b9c573224a21ea938c229226a1fc2937c4a108bd49b624d847ca4d7073c17b5269830215f6253857ca3db47b410f5249a49204ca933c6f507520e4a84ac3572129499621d849508b5498e24f8578a4c303bc26280b0a4bf0234058525d8e86479a92dc48308cd49660ae81d91f56051292bc2a5010d495607c822ea4a705fc1175251905a1f8a41ec15b026a1f3c3ed883ca49f07f48594b9581162e52926c67d0da9492e0918156a4931f443f8821ea48f0eac1d88712a48b1fc411452438a86119a1d1c119041e055a1cdc3a307361c4a8a3c29f1db524463a2878e921f2444487808687130a941e74021809a451a00cc0190042021a00bc017003e021a1bec38906fa1c4a89acf8f226945a60b283711dc245a409c524180f601fc2c0523f809207647b0523d887a11722fac8c1114a17d281dc04d086e40ea1c5c2a50c5d0dfe09f837f07161c4a91bc1e522b548ce3538600813b058c894409b8136027433252298bba1172913c1e9019944fe250913ea44b0c14065436585260d92910c7f3043d48760f690f28f6700dc3d94469886e17bc234521b841a40ba90ac03d01fe021a908c4dd09c219928fbc4a30a19479e3558790a2ab1c5c3b744e5887e118218cc4e309ca1992186c30d06321992896c53d028902d605a912d21b945360878373026502ce16580b2a24f0a0c1e245db8bb63bf2863c04b0f5f1ebc41683c4a0e7201c1364fad807205840248493218d3e1e0ae811503b23eac0a14edd826a3b742b84ef985120f12763c07f1d8d092613f823104913b9e152829d0bc53b2e1108ef9026936ae0848eca98ef00ec2458f5e98a712748934bfd8122032a5fdc53d19052fa677388bb07712f9e2d98d3a97b7027c7924bb3a1b234325d5cc990b6e32521e4c65d07912b9e028805322292b6e2db8cfe928348a465e8cf706ea317246ac0e5188d131e23f8b07127d0ff6087907287930be491682f687331ad4657404598aa059c65840138d161be4209877d0e021c3432e85c30b8a171c161859708c2004c022839919560f240e782f905ee305c5e4922d07fa32cc1c38caf194a1b4474e84a3092e32c465685550ea214dc57343c98026104c1cc8ca7008a1a2c37c85950b2e1df462a84c707920da41ba8371193e274c65244c78b86171c2308cab0cba17141618185037e0bdc60b832d179232cc1fe8caf0da23a744a084c7094636ac5d6883b8c1e2eaa1fec4c501de02da1e4c013073231542e1868b0df2104c2cb85c708c232ac3be865d0b8a321c0ea810f01720f2465986290d962f2465782f3194612247d6829f01ea3284317804b0502129c658816724210f261cc841303aa02e400985c30d16165c2e384610cba48e4386870f07920ff40958f2500e20ffe036858087fb15dc02881531e490f2662a8dab23ed0e6634586f90826165c32e92390efa1c04329870d0e1e170c2e285c905861dac3b181b50392071417c82f705362f24916810506d20e4c76a817d03ae2b6c13d834b0c1a1b443df83a1200a01c42c083c910761f4c3ef839918a6213463643998b86171c230839911aa47dc4a8844f12dd0f262e185c708c20f241fe87dd0fc21f441cc83ff184a347c621808d01de1f2c06643999a4a31a41cc8d3a87fb170c2e3846111aa0ffc63483fd190523566318c7907fb043c0ad81428793170c2e3846119360ffc648404580261a2c37c84130b2e197491c877d0e02194c2e185c505861dac3e0883f07fa2ecc17c82f705362f249168369008a06d40e2810519360f2446a8ed4808b0da40224bb3837e072464343fd8f7a1f4c009868b08261dac5d981c90172073c6538c55021e0ff4652893d86e2059409943fd830a197491c83fd13a624f417943fd98aa043c65387c1107e1ef43e982c306d20ff409983d302b632a41d08c6e97672ecc0c287c1107e004c34586f90826165c32e92390efa1c0432985c30b8a0b0c17c82f7182e0f2414d922d179207140be810506d230b411788d595b623525d9c1850f723e543e0883f0d161be420985970cba48e43be87010ca6170c2e285c9058602ac04682f905ee0a6c9168bc906d20f241c381d502fa041411781d715b609ec46a860d18962e5607180cc95b70cf421587910f352356082817d045e075c3e0883f0f7a1f7c2e185c708c21c04386870f0b8a172437c876b0ec609ec30687bf082e0e8480280710b020ffc5ca8c63109b056c41ec10d02850ffe1ff91f718be14a468547bf8e021c3c1df8f9d02a23ffa306c7010e1e081c10183be87931a2c32e841305ee0be491683690df21c3c00982c30ed60e4c0e2804587fe329a009c5c30d161be420985970b8e11842ca865d24721df42e285c905861dac1e48bc911aa0be414d922d002606ec1c3813b0c1a34346468d05184233dc01d848d01d648c40b482910f7a1ec4025804519aa3ffc188827a8c1b1a2c209865d11aa0be41e4922d0ed61be43be85970b2a0a6c00981bb06d2170c2e38461058618346488c2501d602341ff80af0f7e20f2306c76b0586104c1e485c50b861a2c37c877d1792197446a82f9053648b42cb8595002606ec1c3860d06d2171c2308bb30da20ffc41d883d10521efc4268c15192a03ac26280b6909b21340b482910789213660f91e701d60234059460da466) (ReplayFast.packedGroup 6 0x4bee38d92faa6a3113c8c9534f84f20eda767c7371d9d4d360799258912b225435b4f739ee64cba9a5c29706411cf639e88c2a693099c1e083b6a5f716fc39a9312911b0d6c97d46e58a261a5415687610cda4cbc6f086e50dde22329a3c6a50e8218029a2c5650a5d22363b08887111a230c7b8864307bd37a68ef933a9bc312b46f04d919b2207e46f452fb85624bea9a1c64f0cc60be29a0c041007a0bc299fc6ad085a3a7a99ec0c10176037a99bd161266e178a99dd06511f2425421f9336a673419447c93378942116a99ac02f03594cce09381aca11b1cbc846438982e60e22787c08100f60d0a6fec101018d3786787932e9bbb37f40f88ddc9bbf0a841a14d8f9bce07e46c74d899b1607e46f04d7983ca07a46bc4d779aee377c0fc8d889aef07940f48d76a0b3100482c5331a39a12dc1f651a58e4a113c8d2932f8a264cba806cfc710c24032997c4ad0b0d4cb644a86b8a6571edc44b51a5a34a175a994c6950d714c5e1298032a03f108c80f530da61a4c5c22d443d887a116a993c06910d613ea992c7370aca1d5a991c05508f200ca990c607180940e632c865d0cc640e285ac74921694c7e2898586a63b04241a6531b888a148a98cc07f01bd4c5e9868085094209742f151aba356196474f53158e6a1a4430785f3206a1d52989c75f0a262302988c32b01f60d32987c19923094c362f491e104b946161af842507dd3d4e3578f52a153184c38c8669230a23f419688f321520bca985c6830db13f8634e86d71fc23f2a82bc2b120ad4c260b98156a60f09e43a49143076e18141e08754a60b181435c530385723bd206ac0d509d147460d391d0a60304640ab52ff8ce21c7c2ea4f318e220d74798858ea5fb09dc11d52fb849e08ea97cc19925ef0d6481252f58d060acc17951ff855a1a643b091fea5e70a9431951858d2619a447e861323094b6e1548ffc9edb1aa48a182790c0a3db231fd04b11ba18fc96d52f1856646aa8eec2af0d061992449c6830976224a886c68d23ba443417b52ef8eba1a6c156841b115e20d444483df0de2161a976c19b0b1d4bae1fc82a9065e3adc7fe88e9901e23a2825d04b1e394b0e8c18f6f2145465e1a883f3232d20ee309883a8beb16fc2fa50cb8b8a432a841c769210506a63b481a89d73171475c4eab8eba3aaa2b9c1670ae540ee240903a816b09fc05a437f82f20dfa765c1631d9545ae0b2916a9f0305ac7c050038ed2400a803c055200d477e20691de816f122405b52a989264b0a830c72120c14a0e0f692a8a4b3045492c51959e6e46522fec15d250517662fe85d8a2c70a948b151138c76444a408c69510213bee01b8efaa5a705849694f8980a23e228a6c16522994ba607490f2816703b4059522781d2489a234c48d08d142562e19094a25b0584896520b84fe482a8f9c15d23e52c3e3418b0ea2e3058c09a511781c6445a813c16122e109ae142826a8f6b1cd481345c18b821ed221cc5c108714b1614f92c49e0f12947835139853e44e21d1c16f074548a62509228a1bb09fc86e48e18c9623828c9c66923250f2632583c8a2cb05e48b251a98cfa46a2868c74921a1033e07180cea1b70a6c86d50138e72404a465c739119522fe0ad88be917b1ce445e48bb852a22ea451c69f11452266150889891931d14464438d808e0e322efc4950bbd24d62178934a5cf127c6d0515f8e82457a832c72f20c93bb60208eeca5cb1abc06e832a9d5716fc7558f3ea5c7109c8d552bb86ba4aea7bac4b31eea06741f652e18f263b3276ec1671db9426619e9098a5bf3dc44748770a5bb08b41158086a5b73b0c1ec51df8e5e096c45891df056a0ac4019835d02760e5a84fc40f213d4b6693285fe9ee73dcc1ee46358c6a18e48884f7b85423dea22ec45d0056031a96bc29b04b94b5625286cf10870a8c31940b781de131422a8843016d4b4e29e8115028d4b4610486af205d4b3e02481610f61420612e908104bd4b3614285cf259708c412352c9810a01fc35792c78d420d2a883c4a1220d4b162ee8260a5870a440b687b0a58303ec81752bf8cb2198c278419383263bda85fd0bf226d2ff60ed8bfca27f0a7c2ee92bf0586097c018913ea57f3e3c14f85dd00ca018423f9135016e0da42618261006248a295ec8190fe936ae1518daa814f029c05286649e0f1b3c78352bb86b600ca95cc43b18a54ade35084b10d02199295ac677095a13227c4c1711f11417e3b4905ea567409477292b18342067479252af8d0212c47f7830d861a4ab607d80a2a55715a43ab86e70a554aa690e811522310ca67ca87db019a002c0a143218652196419052a7884a4222952c5bf0d223cd280fc35f203d461e3349186a5471a742ff52a1831e1f9c3e7483d821a20f2921c489086e490a89ec15b22794a7e22d9265087a139a94ecf8f24bd4a6e33e85e2a533216c403826ea52f020403e822e824f04a4093529581164a526aec0e31ab94a5607180b0a5270d8c095529185b61992947c43724b54a361188268a51700ec2448f5ea3df47bc05852898932021a91fc03501e6057491f5121826a44843e7528788da21740345285898602c2941c1d904414a060469260a4ff1b143194ef986e63be217dc17f0b010bc6178865105f549f62538580a4f7051c93cc4ef08d549de017913ea4eb16dc113521582fe)) (q (ReplayFast.packedGroup 6 0x2ab2854c65905ed42567478637017a1c6c5b28733212a105c4fa842b150e3a9e34d8f1d11de1e9c7535095817a2d942d681d7017a18dc7478b650e66473c47787a70e363e945b284170ece2bd45a08433164237a428c874b14ae42542069399055e1a345ad90a916bd473e20b8f1d1e7e413e34d8ed79dae2d02747c637209e3a3c1af896712d6473c4fa4e938cfa1782747d04f1d1e15dc99c87330c6e02f47498b410a2215949dd53c98e2218c425f858ea7771d6c38d8af50f2e27d469e819b0b26385459083d71ed23e92749ce8f017a3a4a87ed0fd0ed93a4e2bb87971d262d02827ce8f267216b45a04e938aca3a4a747c63727823a3a260c1a30982163a465c60911953c2e853904f23753a3e31b8f0b26721ccc05e871b15ea1e5c74789f49e173c2c80c819b02aa4eea747c74b0a321d9c20e863f155a164c84a8b2116b619dc2278f431d1e2d748ce90a6a67302f45b2509d852245aa7f4c68305ed18de05e86371fd210945a68b651ff716ac4fa4fe9817a3fa45a68fa316c93fa631b80bd169a2d942d5835f12ce27d47fd81551e2e4a9c0cc821521ca47f41158ee294270fdc15586791fd11dc62d38a128c7f10741fa83510c6a18fc8c14637817a1c6c57a8b4d16ca144c2d585a713ea2d0431b8aad0e6625ac4b3871b0612105c2158a870d363c7447787a71f4a416c6f48b2116b6477c52b46378e661d6c1fa83510ee218dc471841b213a3b5e5438f4b16b90c263a5815512d6259c1ab8ef1077e3ae413386fb0612086410b81971dae08cc800430981920374543841b0d360ab41848f1c817b02f4213878ea11f109c92e4eb98ab2480c2af49c186a20ab41ee40bd8e3602f43c78417085a2bd45b18a871382231455649c196c61d143b2871b1d722d042b2859316423e94471886f11224184767844f0c0a2d6c4e090949d7310bc4b584170e8a1d9428c909516b619c499c8a57081a416c471889109763abc2c981a316423ae484787b516b94ce66f488dd1d860f6c0c28eae9d4f3e942c98b209bd30fdc86140bd8e8a1d9438d8ea70f1e105c217842d15ea259c4b58b63169a27d45438187118a2ab46f480bd0b522d02462c3f5118902f65b18b5b20b62374441932f16423e7c05e879c8f1f1d143c750919d8642428ffc4192585446e2df91fe9d4f1aac57a8a5716c62d341fb90c311ba3b0c99f8a871d4e4e544fa4ea788323a9a846c1a5204940663a5851902aa1562318c3612235115e20683572676406483288f90d124ce439793370e920f2c1e684570c620094043834121194f1e8ce8463093a1b5a9e2c673211d4f0e7b783daa62f4cdc98b49c18a1e1bec38d89c10c9219f43ce878aa76f07042c7478f8f1e4edc3c853c1834a3aba9dfc041007e0e5a9dec72d22754eee10a849905f54ee63a18790a76f1a7c3ce53b58d3e3a7a847c3c1089e1c6c428886f211e3ce411e8751071e04b4299530182de4c0296cc69d25b14bbe3458f2b0d9a178a3c2c1b5042d0f563ae82ad0d364bbc3c283d5234d4ece30f90a69d8310ac76052d98c3e4b642f04bbf8b5a2efa84bc42b067a1a8c06e9096a7634674231849d0da54ebe35085030dad190e3ae8642a75b102c7a853ab8d363c72983c42b260d4bee3a48fcaa5bf0a4c13d51af8d2619ac8254edf8ece1a8c76f45f581ba085a1a7c69702aa1ccc3ae874b1e2e0ed41a7871104ce17d4232855e8c87190c37988c31ee223c48d751139e7e4bec47746438c86444a81ac6090f6a40d446548c5a5be23127aac6a31ea94ea67458e810a523732953c199254d477635191dca74f127c2c053a5852a0d0a9d1c1a521114e863a1878ea28b01fc8a2539f8e8a1e327e6c745085e3f329cecda703f237ba060c0c106854e662069398817b140c05e539b8a0612c426c5399867a4e5e1578f4ca72b10bc74f5393830e4cba978c40925e14e4635591caa19f04340ad90cea71f102c80f538d88160acc971538b86ae04f41e68392a7131a942ff50fb8e6e43ec76750938d16004c8495387893e118a9c2c74308614e0e39586850bd14df62b4871b26a2184c9be8fc70dce235c3a95337808601042f442538b86094a98bd317266d4e0610d81d484a7417c1ac851b21064cdc0d0825320014dfe3a18554a6fb1c6c2278fbb26a14dee07c80a288631ab42188790938327042f0537985e2073c1c7502ba3fa40aa9a2c51126894dde0a9851d02554dd630f9142a13b16fc84e5373a3f614aa801c86f0e421d6c2de8f39089e230c3a6852a817b12c4350868109ce3fbc2ef80bd09b1030e3a59002817b02f406180dea6e305cc7b2536f91f21b34846536d8cb61c4a7b6c42b1ed93cc61ad8f30a6d71a9c2ff53698a221cf23dcc79f0f71408e1ac9022a6cf069c8c251fb8c0a11242f04d19a3f634629b2c1650a5d14963a9852523254d8e02980550c054d8611983baa6bf08cc13d45f38d22183c39a85f2a37b1d0c8de44f78d121792265c4f701d61aec31e84caa3df023407591eea19f433c0a1535d821e04ca9adc037007614c29acc6870bc921962d7888f10c942be1af8427215e472a39ec5bf0e793ec67d885d6a65b1c94336932d1e714d5e21590b4a343468485c53558a5621cc42453538a321c4a846c40d0e5e419447c825b211a406477384a105e202fc7774ecf8e363b3a992c71b2649) (ReplayFast.packedGroup 6 0x46ce25d9398a2f7066c887478f885e1e3a1a7c49d22f5085e0cd8eae814b05543a586af01ba10ac7608217069e4fd413a827127ee438c8d98559014a11bc388832711660ee29fbc17f010e126425184e8a7eb10ac78988b525ca11d415d8630869f03743578107020a0d3a9f9c46f09d14fc636b86db0cfe1e5a7c2c27f1f0945663ef880522b14fbe04580caa58f03ec96392aca7db08849f5cf9110994fa624f8043009e03ec7bd53e79ce637142948e6aa7cb153427453e38d021e5c36a53e19e72113c8d053df8c0a17923d1c7a30fda06327feceb707f2090c7fe88e2a7bb429c5a54f5b8a061a847ad50638572418a9edd2ff1f72416a9eccfa924614f5e25688ae9e373c6c1b28600a7ab0fd455c48a58b8622927aac7691ea94ef63b193bca1831c94860539b8d024e6a849c76321253ce63928f38a5fb0d8497e50a58cea42928bac04b22e91e1e3b48786a0631c64818436b8e3a0daa863c039218d3f6e03e850c8e8f19d485282431fb508963a38224a7a71bd44ca53898e824e229e8c50309cd4f3e20b88a2a79b0c3c9d25045969e164c59144cb81e2132a266d04509994c5e2b4871b11824c5a9b5d36b20b54f2e3429336a787187c2f253bb8c1237848c8d1911eed4dae304936aa733037476251ad8d22183c8d653738d221ada9b5d02d1eed4d5606282f0a68b1a1439585690e3621bc44892bca68711243028fd0a35b46b47bb53178f6e234443692bda6e63dda8fdcb6f0c262df288ec10d223947e615683d8a2231d1c88851e996be16745a951cf96621674597499d8f4e416a351c6830d4626728dcc6a109d543f634986b6919f234446787a71d4a43f28d5d2bd043d42163509084a34f05848fc51138e3246e282ec76320b9427e345909e8ddb1bb42c3511188f6157a192c2af06490b8e16a82e30cc911ce31087470d3a11cc2ff50fb8b7a113c9aa50e985660d0a85ac72f262d18d631a904aa0bb1abc849504f8d061b52768ced107b13aae34e8eaaa0370ac49624ffd903e0dda7ecc71b26893e8e335876c9ed316f47b4905a9ee311d422343d587aa23f2773c17524f9089633f872b25b1088e111805d044905360a6927c9daf41744684eab8cfa43a26f0c71b20352d7630785f0861305543a586fb0dfa0c224b2c71b0a2243ea452c5c50c52350a44ecfd91ff91dee3a4936a8de72244437871b0a6647ec3a946ef883623f2375c243214a22741bd46e5883e3c7234bc3510556090c1ee91e906f5190e3c988c88beb106c34d82ad2221149628c90d486133ae478b40bd8a4a0c2437280bd15ea4eb47fd4525a73202f222bc0fd23ed0c26184859501790f5630985bd0e661d7438d88f311e23f1c448852511850d3e7a98663064d0c2637287330efe1d7405e871b169a144c1848417069e1e6c5af88fd11e63f1c1ea8aad06a2190c1f8869687ab165c2088b211d9a4d445ad434f882e144c37287330eba1c6c1a78aad06a20f545ad85bd118223bc39991131e3a169c82743d586a202f4395867f0dca165c88985f4869f02f420b86e50e661d742cb8b21095a16ac4fa85a708562d04543874b0d360ab478e88ef069e2d6c2de86731d510d3e05e8597164212b433f872d0a261b9439987630e36378422b4309969a144c37287330efe1d7405e871b069e1ac48d5879b06122ab41a8869707e2104c3218a5708360aac2cb8b21095a0f542d38ed68d2f1c6c7668b5b0b7a211c7e39351239d0c262d585a713ea0c245a0434f969a144c4b489650dca1ccc05e871b16be19fc2cb8b21095a0d3c1f8841308221dec52b8aad055619ec379835116b60f542facb5d0e924b621eac75d0d2d0d3e5a686e507aa3e8c5568351017a165c59084ad0a261b94399875d0e360d3c5ad85bd0ce6113c4238fc710c2430479c84cd099208f41218609015613cc52b8b5d268641521a7c71b017a1b945af867f0b2e16ac4fa81550e962ab41a8851312d6259c39592d916ba0d3c88990e523fa3b9c20d8087150e08ac2fa43d5969a1b947d180bd16be19fc39683570e361b943998b4d0b2e2c842d589f5095a144c3ae87630e963c5c45a83c104ce0f5422b8b5b0b7a230445288d111961d545ae8605214d115e590875d08ae4b6452b8b5d055619ec34bc5bf0d2e469a1eac74b017a2d7c33f872d0e361b943998b4d0b2e2c842d589f5095a144c3b186ef1bc22d6c33986eb150e106c1ea46eb964219cc1ab88b504ce05545a684ad212e42d452b8b5d05561a5c30486ea9bc31bbc59084ad0eba115c96c8a5716ba0aac33d86971d560f5c6f046f386a20aac399875d0b7a19d412188470de63f1c40688231ee242947fe82d306ee0f6430d861901da0f0c20d901ca6733b0c44b46e596ca24d437251ab8cda473a372c0bd13ea1b945a085a927313a9e39684110ef91b968d5842d150e3a9c05e9399082e27d438d818726721b945af53398f263e7a8d5c745017a4cfc99c8af5081646aa99cca8711462d7c4fa871b26724e662ca8b4ca67310640c386e58dca473e2cb8b20a1d3187c36a509587ee4f0c8614ea7884e2bd205ec0bd16c53a3e7c881488c7f45ac2974637836a3aba05ec0bd0e3618dc74784170c7e108c5b28a870e663a9a31fce8f017a425438d8b650e6618fc20b8af513ea2ab421583f506a22a1c31a90e88c7f1ccc38d8af50c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dd245ecb271e7d229e45386fb22f622f26fac6a70e5e1bec37a8477088e46742ff4bc3889e14cc74b8165076644746fa48a79616035437d88a717862fc685391bb1dce4442453c0d51616229c5e1cedf13e1229e18d8715114e2f0c3388f4313f12f0e45380d506361cb451786091785229e39689ff082e0c6c82d88e3114e27e245ecb0b01aa2fc445e4bc38e661c5437d86f5178522f645e8b0b01aa27cc603c5a501792fd62b28f08917b2fd460380d506362c2c38a86fb0dea29740aa855f08ca22f437d815522222d42784c44f207a41248304c0781aa2c2c6038edf8b4202f2603c0d516162fc459f48bd8e6622f2601c7150df6429c8dd86050ac236ca5fac0d516162fc62ce80bc97db2e1c1e24be5a6a22f567dc903c97a31cb45ab4b0ba39e2cc42d28b0b13dd22f6304903711791b9634d86e497873c9c79f846511e21554448904c97631a842734ba985a603b41684b878c360a2497f4b279fd63782589ca5d0ead2c2e37d917a94bb15a405e48cb88ea139a453c891114e035418d86fd0dea232c9a487b4946f1cb459d40d5946e2d8406a85a513f928de5b080d50b3a1bec8bd8b54946719c48be4a258ac6434a06ac0d51701280e888847b20aa43440a98f4489c7198c271832a81ab28945aa8a3301aa1a7c18d8a030ce21cbc38a86fb0df21bdc37a8b6112fa25e459c91e70976105c8bd858f22fa061447188dd212a21bc7618a5d0d0647743328a8f140e0ac47868b2712f61bc422783090a562d1c2b0847526fd28ce51286fb15fa2d5425d81a50b1d289649a8a24945b416c471886f11ca2184289844f256a16c42954a2593fa280c06a872f144a4cfc0c381d7140e28b4531859f164128b62cf8ba8944b289492e84270b3e2c4a512c59f0b522f0a50ac475088e4e1c8de4a078a0612c43508fef09ce4cf42ef939a86131444184463f8a26113c29843098ac614aa0a6c44f2342430206acb39029a2d542c9863f061216942d080d517a2085c51940d581aa0c6c338830922fa23947e3863f0b42169418d86fb0976163c0cd8a17140e1ce479c860714590c2606a863f06361bec5f88b87207a12ec472858f1f8e3ce40cd8607144a2fb42d68739178503563968bf506361cb46038669029a2f9431f86fb0b4a168451b8bd5221e1ce450a84bb180603544798f3f082e0c2206ac6930df61bd4454889b117a1adc23284f309ce157c27480d525a12bde82d831a8e731a9c25d872f0df61bd423d90552376128c820414d8c7e05342ce8bf0829b18fc501831b0ce21c5437e86fb0b5616742d38a251786053482d8bed11ca1ce47a188a9082e3ca413388b4942b181430390a71805280e3968b7e91eb3ce47dc876e8c7f18fc5c048cf8ac639ca31fc72d0dea18463ce8f0487bf043c0b1924886371cbc5b5831b0e5e2cca18dcbb107be0c6c39980bd0c2219ac8be88e311223ddc3029143119d1846308872f15122ec418d80bd0c7e1c5483d903d0e5e167437c8ede8c7f18fc467c611280518fe18d8733017a238c4488f770c0a450c1ef461197620c6c05e869b0e66184478e88ef0f4e45f433586670c721c5483d88f50f5223cc4098569119e1d5c7bb82910c0a0f7c39783690dea2da47f08fcb09e6099c2dc830702d203c431f46118636105c20f841b06362ec405e859d07be1cbc2d0861111a21e9c81e917d0cd6280c5a78b0b15ed184605e831b0b421ccc2ce856907be1cbc38a86fd0eae18441e08a15169e2c2e4b7896d23a5285678b8b0a8c23285438a86fb1e150e16211901f070a18425a1c49b053e18ca18dc31b017928ae335917c863750141ef8f0916861cbc5158b4f20a21cb48af879d267e105c37a86a526c62ec439786fb0df21bdc25d858f030a425482293890c0211dc13b909d0d8e1b44332831b03824d044bd509d897613b490d807312f5411625d86cb0d861b3427684e7243611dc03980f70382067c8c48a5894571cbc57b414da14e46ec0a691109407285450191c714553c261ef940522be1a9439786fb0dea167c2cd8f09142a11ec88883af0c053c26a0283df0d4a4e525a1c3df280a1a948e543558de21ba41aa852f1eee42743ab4a63a65e3c2481e46118dfa1bd49a743df817a0f7c3978b6f28021cbc5d88b670e2a16743088af708363cec82246118e5e2ec4a008b670e6a167434c871514c623bc3d3903d20f62d3c37e861094c73c745a78417274518fe8368ee08c2342342c98a62885311d42af43df817a50045d8872f08520ab4a038b6716d21a7c1ef903d16464e542c989f70b3e2d3a1efc7350e5e15a41b487150dea238c46e886f11223b0c7bb87570c221e449ca841713ee167c2d18b4f16863abc0c283df0de20d5431f54078ad22ec43978715281110a62b48bb10e5e1c54a04872f0dea2bdc5b4869f085227dc2cf9407169d50269ff8b66a80f1bf437d8403034a0fb4331858ea05b40b481e5401a80202f2a01c72f151150063978a892802500ca02c72f16dd500e39785a50b4225bc4b689f7014a2d0a76fca5916d22d3c76f8b22a8031cbc99f8a88a7ff1cd4335860f237d21a633585f310d21db25dbcf0f1e452ec6397872d16d92ebe5aa8613169d2eb65d68bb70c122ec241dc83b175d4ff659b8b330c262ce29fdc6ab09cd4fe624c847ca667029c99953f5820a0d3292bc4a524ad) (ReplayFast.packedGroup 6 0x1e6a1edca5d17ee158c5eb431b8182010401f8394846f066481141118b6a3a4206ac4ad1d51030606080d507b615ac2cd80bc8183030406a83db0ad61594288861102220c6c39687150df61bd42c986ab0976163c11b93631d2e37d47848db30c0a180405e85a3121a09dc4bd423781aa0f6c2b585650a220c6c3968715046e301c6d9860916e908de2b287370ce23c243b688e311221d4c3048b248183229c2f5831b01aa0f6c2b5856517a23c24433867102221cdc39787151dae12c435287150df21bd43a991130c0a2d4c9c4860122861a0428185df04e608dc26c86d71e420302453c72d16a22d5c18d86710e2a03542b5873707b6159430491be80b71f4c3d0805b0265219e0888e9717091e5625893d08e73184c3048b708d1f164c579463d80963e122b5c0d507b602f42b581110dea479a2b5c31b01aa0f6c34788f5022210b421787390e5a1bec37a8f050f3a18f459f896312be2d442b590a68c7b0c6c06a83db11ea0444397872d0e2a1bec37a863d09764edc3ca8ee716491e5651988e3112221bc22793c525551d667cf8b3e8d1f0444216842f07b6044406a831b0e5e1cb438a86fb0d1e2c9c30488768e73044437a91e702224cfc2cf83db0a2603542b4831b0e5e1cb438a86f5085e1ce450c863d141236cc6018609145d1ce61ed80d502220c6c397872d0e2a1bd447a8a2d0e7218f631e8f048e733b9c502468f96922ca47cf863d940e1e72308c93502210f6e088893516620f6c4f7456b8d96280a1edc59f07b51406206935487b72cc428081110e5a1bd42b58611165e28dc088831b0df61be437b86f523ce12ec20b858f23ba06141ed8a508ad7044439686f50c2214045978a370636044439786fb0dea479c25d84170b1e45ec0c28a0707b6294437d84bb0222163c0cf84c1146e0c6c06a905b11c622448bd86ab0e5e1c5437c86831dd20ac44aa895912f637d42b58b35165a18241c246198f3a3e7a280c50115dd0f6e1fb83db0ba73dbc7f3456b897628522a3c3e52399140651b85010222035418d872f0e5a1c54338879d16624ff48e08f9f1659140608884f98d3e472a1c2c7371e650446453811116790c1e1fb8a60822f1a0c84c4111914e151c18d905b0c32045c08888a701aa238c4488ecf133a0c1c51a8bd318022fcc2cf873917c50c1e06a83070dce26744ea831b0ce2044438a88e51f8e174c22692ff0072238c4488ecf11ba220c4378619022e229c397872d0dea219c31e868f0d2a15ac3ca80bd14ba1d6457b8b870b26140427c8bc1070a161a280cbe10b3e28c227cc47b214e180c14c86330a02129c74d8e9909f24a1a1c2c8a714362f3c54f8187070a2c32433c0d5060e1b9c4ce811111c62244767886f11ca226c7e3861906360da438a856b10ce297457b48678ce21ae435b80f525fe0a1c2e9844d0072186c3d8886709f615a453187588ad715ac9b2875895ef229c397872d0dea01344ec89ad08f6429c35390410f2a40ca531c6710d721adc07a92ff050e298c2e9430782221c5418380d494c74a2c4158bec933b0c6c4ce80d493ab0c6c33881110e2a23947e385d3089a4bfc4718891113622a430d8619114e03541b48b971dce2e4c39a86911e521ed43a986b90d6e09fc2b580f5218d267605e88f58e6a4daa43bcf391f8e235c2b48f770dce36ca409c235058120460e984d8822f045c30cc0d514ba21dc18d867122fa04444728fc70e2a238c43788910eb24bfc2e984490ea61b9c297823d078204b41c783f10c32074c9cd461b97aa3ce230cc31b0ce2044445380d50e2a23d47738b9322aa1cd4183c8e3112229743a94117822e229c5a588a716fa055406a8a5d0222229c38a86f50c32238c448875907823bc4183842b15250c1e30c88e302aa229c37a8ef1084a2c04156811102aa1bd477884170dfa0eec13388110d2a0c6c06a887717ca297433888a70e2a214444885d50ea608f43748b2b14c2186447288dd10263b0c18383d9065a0fc49aa461995ee21da08bc8a70e5a2e0c18d80d502223b3c4ce88d08223035418d8613114e045c43b8111172e18246008bb90c0a2fd48538bd2822f2f0c088871506360354453887713aa3b9c1b48b3d0c3618643028513207a2fd4471886f26b6045c85389ac93ab186c304861906d22e4c4ec89d5176a045e22785130ce240f453188e511c63f1c430886f20064ad485c863f0a56045c077816720112f0e088831b10ee19c406a8609114e1c5437d8bc317262f845da844f17de45f4471886f11224aac9e284bb276d2f0e5e188a716792f0e39786f50d3a18142ff85df02223b9c18d88770ce203541b48715089e02f452e917d1e12238c437889125564f147938bc30382072c70681df1c653c9e3968796846f1a0437c86f70a064adc9cd86d7046e026c16c82c0822321dc30288a71e4e2cf408893dc9ed339ac2e78e449e4f0c6c06a8609114e2dda785c0fb06224e9243bc8a70a8f1cb45c14111914e03543ad85110e6e159418d872f0e5a0da438a86f90dee1bd482d8f6911ca238c7e3886f10ee22447ec8ecf264a0594088860523f62fb434e882527c617fc3ed84650a8e050c0eb92ae9dcf229c5958e97926a27b406a8e971dbf02f458d4e978b461bec5f88b1c980f1cb45944b0b8d4e11ec888820909e1229e06a8b0b180e229a593cb4917e2)) (q (ReplayFast.packedGroup 6 0x3ec1a586d104de0fbc104902e84df347c4f489450406280c655920902c603cc110426d9a261714137826d05fe106c1188ce915f2330c91690591dad43b63298d270cb6170c2e288ad21d94a263ee8c7902b604349118146a50f056c08681470a6a1c0438787070b8a1be40418181200e348c8a08d1ca44714d42e285c70a76150c69193f91a3946f60eb91bd188603ec18a921b1922076476a8caaa37b075c0f0910919554566150839f1e6e0e941888d1318f2310c0fb884c9d2f012c14287ac9d23012c0248cd9074a31e2400c267100204141e087010e1e3a42400c3c102e24452032c80100ca05640b4815f195631e402881191d2e080c79140658782099c0329114a043012c810406580ca200401f82830096014408c8f25011245648de90219986488c1189020a37b170c2e490db184a00d47d491a0a2b3099c387870107820edc400816f01c24a245ed8caa80cb0a0c2e185c508fe349c8de928718f201940308d25127e121c68e84df188607e406891590f9120061e0882510014a2607280eb188630941078315012e038406f52878b86171423f9041237a3492820c47f2082121c924cf331a39209638786f917ae0e4c916480198c605941418cc304620dcc1348801104a0f128fdc1650789479e0e28caaa3cb071c68251cd839230928e0c3c104ce050488a51bd85461b3431651bb82c604ca8d0ced7058602ba8cec1971e493d065a7824314a9182e52c86070c163d028aac0e501e230f239ec65d0c961cf274bc03f1d2d451e4b690a51229444614c8aeaa1f718243038b78a1cf439c0ec81db1869439e63781ed186d434e01f85c90b8e027c08d80329da30aac76850d1841e04aa5f1c70f0b86172437c831b07220e4c86d8be2a18f3e5484ec7ef043d42665f98b7ca09b41346945045a08a32b2830d061092612446975061a1ce34ea6cac5c30b8e3652826cd330bde3372822cca10bde32ca820c48d0926348a81bcd1d0b9e3312819cc25185614a4608502985424c72804c5cf1995400e6a18d270b9e333a7f5cead1965301e6038cee9dcf19743878ee69fcf170c2e284a520513f861038ed49eff429499c91969efb129c78448778e4a21da7a4c2a515d53c2615186e29dd3192c37c81d30ef93b5e2e185c917a93ad665182c9194d07362e285c316de3ba45c085c316de1c640e68b650b2e2cac43b8b3c839b2e0c2e18b6f0e3e19c42e28b77039a0f045c08ed70f6936b65c18beda7aa2c02573c10105ca06f420a90bb1bbd27766108d05098a341a4ebcdad18d5250e60b8ca30596327a1f0c25f07020bda0e6cf7f039a0f8438786f9128607441ca494d853209ea4a1cf7f039a0f8432e864b1efa2ae45c185c316de3c245308927a14a23ae42888e31d6d0f8638785c30df20e445b78f49170507367bf8ae70cba1c3c2e1864b0df23aec0e6839116de2e0c4c28ab91282046479283e1197e090c530873d81720be21f0cab9130a194c32d870f0c964f541fc8b01256629820e6c1cd080e1c3c3808bed039a3dfc1728e33076e105c19e8ebb0cb61c342e288eb08660c6c4ee894313ae249c4a681550eb61c8c8518351276e26ac419873d1371073675d8f7f15ce1c0438786f907c2105418d8395037204ec0e68fff17ca3c2c75a83b687c3421c7e78ebb1efe2b9c784865d0e1e170c2e2840307c20fbc7f3834321ae01fc0808fff023218bc7f04fe7854607447f043e195ce1c0438783e125620edc03993a49fc32c2455c4a4d949a2e0a7ecccbf19ce0b2c6104fd585120a3465d4f8590a6119a7bfc23d1e12170c5b793db17053dbe14680f106753a4674883b69e93197432582f315723c9c5304f338b8a171c2a7847c997332e42e78cd89e534ac41f748eb95ce1c04387833d067e0b9479b88eb076d3c9e1fc8fd49e13170c5b785c51dd32ddc3048b809dcf4ac41f64ebb8e021c3c2e285c9077222ec88a4eb5841e10ca756d1e5193d3a5e0e181af1ffd3a465ed83ba91d71c0432e870f0c960bd4719833d067e0eec21988eb02a2083c7ff4e338cba192c17a833d067e3cda5ffd32117fd38361b98cca9beb0d443db4c0798b614a46744c03999e33cc1658c2e9803333c681837318d52fde380870d0e1e1c1c37c8205040240125f6cb7d0f362fb25f9ca93065e29825f7c59b16b12fb62e185c516de2ddc30388a491d71c0438785c50b9209ec1db88eb08652f96380870f062a0c441db4be382323ffa5edc205045d2f5e2e185c905be2f5614d825e873332cc1cc8ca297a732ac6128c9101d6058c9ec4bd182422f6a575c4a50dc52b965758adf0c122b925e1c0eb176b058c10f4b97817a2cc25c9c1051bbd2e1e2518f7e970b02f45b04b71950a0cbc52a4b35833210941af815507d2072c10a4b2789424a7a57bc6311d75298e38b93fe914f12ec4534a378d5612c42784a358d4a1d049b14a339ea63d22517c4990946139a516cf5310ce4e6250cc041228d285639a93ba94131d2c1b08712940b066c756495592aa25640434a0380aa4a224eac72521f51cf628b873c933b0fdc155841b121b1a6c36f48eb876e082c1dd48a78d5613c2433c49708f91db63b3936d0b1d1cbe25e80d909e11b8e2e285c30c5d1b7e47586df0dc63ad236fcf1d0dbe23aa396c29f04bd18466f781e11b4d180604c80328ad71d9c9a945658d62) (ReplayFast.packedGroup 6 0x98c77e82eb19d234941618cd9184a03b4025922f0f7a1ec401090411a3a137c802400d801a06d4655400d819633e40b2812d001a03c407580e519d230946218825007a06f40278bd1128231e491181e5223900360658cf900ca170c2e4800d06d20dcc1b88cc31a0a01047f682631dfa0bac1618cd9184a09bc05780891e4a04848e08c7884df1ef43e0881b066d01962e185c504fa0a441468d2519d21b3c252862c801b032c67c816505ca087c0f58d1303ae17142e4826f0f7a205c199800d1176336403282fd258207a4621400d819604b438786f9072a330c67c816519d2182c00681bf1849003601b82cb015e44d4489800d226e1eb2305c65d0c960bd40de82f28667032c09685c30b922094674860b04c63bf416188e119b20ccc17e8301205e310a305c0cb025a33e40b280370e1e170c2e486f907260f148b5882b000a002c0868f5f037a31e48208c251a4a02bc161872c84df032c1378cf885cb032c67c87f30fea20640b98cc3066e0da41724337819633e4096882519d20a340b280370b86172477f82631dfa34941618cd900420ccc68e830109be310a172c0cb19f204b40b98cc3104a33a414687f304df20a48fd426991a21d4a0b9c7f31052059477c40cb9a4e09a41378cab02c605cc06580370b8a22b46928ce9051e03c4748865d0b86192c2e281bf0382309417b82e50c16296a17fc1c11a0909be0da817284d305cc13487d10b8617241378c25007a026486d81bd198634141ba81b11956058c099810b021a3c940288c7884df032c1348f8f10060bfc621808b04de02ba17fc80305fe032c7f38d2502e609a43e8804f2566027c661828b066e32ac0b1913502660b0c085810d1e4a31e47e790411e160bf48108cd8900705cc07580e31956310c19bc17d03fe3c8a181c31524350bfe1b489d319860dd468281c102e509be161826e82e70c0c17f8cab04d23e3c6488173184a0cdc674817d021e032c3e886530cb604cc02e816702b648bc6918c790586128c79984f117260374791433781da0b94917430385fe32ac1b489d319860dd40e58d0485ff32440b98c25019609a47c7923105860b94674826f854204241a686d11a4d05ce648810f1d22032c13487d104de32ac0b1813306d2274c66182ff02e60a1c1458ce91fce349217fc0cb00c23d246929041090e31e48768d1d0fc21f2c26f921d188509be1378ce905fe479408782690fa204cc1b4837513a6330a17fc17d0196040c01e82690ff2059c0ad8d2318f2128c7718f8919b20a7466181c71a0a0b24905426f819600f408782690fa20a84137813302ce056c6918c7909463e22137c5c90b86436c661837523c905ce0658c91021e09a43e88cab02c604cc1b489d319860dd4682817319d222643688ee915cd05ce6558163192200dc07887b10f9205cc6218bfd06020c0c66c839f1a2505ce01b8cab02c603c43d887f3192200f4065812d0e1a1c3c2e485c7009e025c019812b02e6077c11085b30a4e348a065c12d006e1c3438785c90b8e347c401833719b2012c8ac80cb19d20a045c88cab02c60bfc689901d05fa0c04621804f04de2f4c01e80f7012e00cc86880de97a709bc5c8833719b2032c67482810096200c01b8c2505ca2f4a137c0cb19d20cdc66c8037009645641408b911956058c68f880305fe344c80e830118860bf4137921b00fe01ec7c085811a45407668f826f1006407217fc28100960bfc137901c9723032c674826922b23e3c8e682e5245e4a22172c5c30b920b0c165910b1985032e13487f9066e33648ac8f8f250e310c0658c2501160b9465580af05863b5c94f8cc285cb4a1c62180cb184a022c134833719b2456402588031f1e00dc0b191a1198609fc3d887c9019a079c68991bd1721032e9438c4305420cdc66c91590096200c01b85c30b92436c0808cc304fe4ac417281bd0686324417e8091038e32ac0b181db0f621f2406552b18b92170c86d8cc304d21f446828375037e07246488cab2377043c8dd528784d245643e8804f2566330c9588cab02c64a1c01e80971e4a042c0e98d05256f0dd40995287806e0cdc66c82690ff245649598cc304fe200c02592b11956058c61292871a0a4adc16181c117a54ade661827f01f60a841a182fd20414ace02782a104d23e3c2e185c90082274c12f90db06d20b0c6129135245e056c6488bd118f14ac613487f9066e336466181c9184a4a7e0e58d05250f0b3c90551599a3e03bc0798c25039232aa19bc8031a3e0a5c79b833701ea03a467483111885200e23f8802866f0cdc1d28c7902b60a5c79b839f1a263a4401b86530cba3d7c3f09159109a4a1c19381d703c649546554337852e3cdc17e839f1a260e9463c929f0fc61f8440d87cb066e33a41888c4303ee034219bc2971e6e0bf42e185c50b920a1c1478cc31a4a097c31482c30d620cda134c7dd04d24a7e1d2839f18f2344c42681e303de32ac944c1b5192143b663c85c50b8e11fc4018f491a4a121c68e847d09be14d462181f9117d200e2e185c5071624fa137c5c30b8a1ac435a86291a4909b6101822e84d3336440187f10e02194c2e185c925120e843c881cd1a4e43b4692828504da17bc68e826f04d208c4661829d04be004c3cb426f9a261c043298791039a349c0b9865d0e1e0bf418282ff083e106c6218ce90542))) (q (q (ReplayFast.packedGroup 6 0xe0e04f800d1b2a03ac5d58bd3011a00d42e185c700421ef41c14adb813e03ac01a8b93001a36542e185c708c2177c26181bb1756023405887bd15b6008469585b71a512b6e655829115b5336e0589295011a312419b8c98998b483c7e98cc50a7a0e946384cd99832483c60f4cab85220a2c67e920f198d091602882448dd71c9c3754571891e13ec7c1857098c7076c9744bfb81e203ac60e4bdb809a012c66d4ba5970a2cc25c9c16b15c705a467f48d581e62352570cba50c122e8a55fcb61017a2afa56ecc9b1a66320c48e934c863f1c0438785c50b9209ec18f83b8923b34ec5fd8d2c86671b443ce40b5851a45aa04fc09f001a02d40da81c9038a368404183328733171456e8ae321f6184c570433381f2013c021865d0b92171c5ed822f1fe600ca05ac00d0ca6196c6ca88ad09d502ce08a91a6813f00345c98c370b86171c9378d9519660ccc64f828b0072013c0218caf0922027c9738cb1016a328c63180f501661fec9678c6f02323c9404b8943074a328486e83691e0502ce19b8c870f7a170c2e3921708c2305c261808d016502d665785c30b8e02d40779217182d02d61998c9f052a328411880fb013e4b9c6588337196632bc248828b0072013c02185c90b8e02d460b80970066042c08c8c6f02c245d205acca10096321c6598caf0922327c14580390b86171c04680b50f5a3e3c1c1d28508c102d6643808d19424b9c658816d02c23294637839909863c0c1b48383016a0b3c65343998b86171c230409f996632bc2488c5518f2305c0778399013e05940b38ca527d232c204fc333193e0a546508231009632cc14580390086170c2e387ad1f1e027c6438cc324bd027e14a8ca101f6013c2e485c7013e2f440198c6f021645d21ccccaf18f2305c0778c55196612441998c9f051600e402780430ca6197432583990dae250c17a891d19562f44637815b0b86171c7598cc389861182655c91d182e3154643922f0f7a1ec40b392e71961324664f8295194208c4085809701ee3154386870f18de04ac0de9167194e1f3c95b4c798b8e170c90b4c63994a32cc3a88c62866732cc1998ca50522365465784910b8617242e392e7196205b43a88c6321b63b5c60b82c308c2177c07784c3195a01347594c638ca6192c1cc86d716f10cce6598d95195e170c2e485c7053a274c907825f06d20e0462a92e71962059c90b80370586124432e864b182e0bdc07791351d2e0ccc6504c43854a3bba612c70d0e1e080c0ff812a97b7013c386870f045e2f6c101812a95c717145718adc97d7194c2e1864b0b8a18a478486d897cb056c88e4bdb832a08ba5c9c00d1b2a2e4a0cac19523392e4e00688ad0cb62e4a5e9c5c30bbe34a25c9c653019213aa5c8c5c30b8e118426184d7252a30a2573c17117b5296e2e185c50d9e3e2a496c5c30b8e49ba470c3f70edd22b62e185de905705c4927460180a204843004829a23e02ba40cc4991e65205e075925890071c04386880180a201542ad42ff85fe2d82316c04f20f9182e3ed909c85ff170c2e28bea848b046479240658d9618a2006c065001a318c1378245001a318c69185b323cd09160068c6305fe348c0dd81d1038a073c6488d05195630940ef816b04890cde02790d2866b17142e3886685ff01940068c6304df05ec293406580ca347c0068c630b6a479a032c00d18c6479c68f800d18c603cc0328c9103be09bc0b48cf9241e330c0e881cf0446341461287f1059e0bae7c7922e84df019464881df001a318c0e881cf1a0a3094122d1f105860b3c1668cc31dae33a2065c57114ba15d2032c00d0376318a006c00d019633e4096828d051233a44128cc2801b00340658cf902ca019463c810d04de3094175813322b20912175c0cb19f2170c2e4836906e60dc46618d0505d6098a137c06518f204340068d1f019633e40b285c301de0914099836906e6330c77e9114848b04340248d1f019633e40b280370b8a171c3e787d50fb63d7c23f84831a3a11f429a814680cb003468f80cb19f2059401b805104de01943ea83370c16310c02387ad0ff20cd46618373229a04cc648810b002209143008c25059e0bfa300c5c90b8e00f43004335801a347c19b826f019633e40b2860b188601943ea812d0e1e1be419a8369072604cc08781c119210cd6065812d104a33a40238cf902ca00dc2e185c91dfa3bfc1318cd91a4a0b0c19a460b801a347c19b80650faa09bc02880cb19f2059401b85c30b92182c674862d198601045e88c91021e04cc1b483711dfa3bfc1318d0519b2349416182eb1d2e30947c782e48c5b01943ea860b19d2003468f833704de01440658cf902ca00dc1b9914d02663244002801117a21eb401e87f9184a0b2c122460b819633e4096882519864534648820917ca4b0219bc0cb19f2038407a80e901de03cc6748c43184a32ac40080970406336418880de80cb00348ac8064852b0a54199c3111e6d019601b800d1a3e09bc0658cf902ca3d7c0258cd9000a032c67c85c300ca3bf46618373125909be23f848f09064924691406586d245aa006c00d1922043c0658cf904de0da4032426f81960034648810f19f209bc032c06522d50b9604680ed015d09be0068c91019633e40328165025a00dc380870d0e1e1c1c2e185c90df20dcc1b88cc31a0a01044128eff1fda) (ReplayFast.packedGroup 6 0x3c9210acd07007a09aa049c0f30b920c7c2e190db0002331c46a829519ba08c4027803d012e3c9408581d31a0e017432e870f01260f9c10a87f70ffa1f541238c7d04d7091495b8c64848f017402f80e122cd0856118805f01c2170c124824705860fe41f980c70b2e2c5a049c31f01260a8407985c90b86436c0008cc711aa0a5466e8231009e00f404b8f250216017402f80e10e1a1c3c18a84ff21ae486c06f921318fa04ac16181d71dde091c24c87f71a5e1f6c29d814481270004079831f11aa0a5466e81d31a0e17242e190db198e017402f8cfd06de09243fc88270789000600080930ca6196c278419180a605067bd8eba812b0174030838281270c7c0728001092e2c1c3688c4c800306fc0a0804f007a025c792810b063e0a5423085c90b86436c02c805d00c2017c070800d00761c0432985bb09be08546968c8319c2326c6668c0d086e091427f81df046231a43c88d1b039a1e043c18d430da209ac09987cf0faa214c3f3879f0ffa119c04a80930002092429f85a7115e17440c883d7108d09ae63485c90b86436c66683751612226468642158b920c7c2e190db012e050426f80e104d6077c10a426b852a003438086530cba1c3c2e28c8b191231b46498469046213fc2f7885b0f220fbc6478af9100e073420d826a842b172418f85c321b6025c027803d1e4a137c38786f90e021c343b6829500be038400684490ca60e0427f8791042a073406f82fd0c0232e481b84690bde4a62300c5c3143e167451144ff841e0c5406f43818e1a1c3c1c04215812e013c01e8f250436054410a4461894a296a0a0c097009e00f4792870d0e1e05041c04383870605121f0c43708cd0e0e3f0885708cd0c7e07880f30e1a1c3c8aa8bfb19da013c04b803d1e4a0c7c0a081bf0703073c095431f98ea180438786f90e021c343b684d52206004c2cc406584fa0a3c148828b07c23392010c5c30b8a0192006c00d25ce008209cc10f03b63b2a04fc4871ebd018e09c87d124890086006892d001a365404f821b0b8617142e4831f004209f40318d3b08c20a3c14289d304be33bc66f83810026436c13d86b5022e1e746cb4063801a170c2e3921700420e0c14284ff063e00346ca809f0e7a33742db80628e7b027c27f802107060a2c18f827d051e0f8402f800d1b2a086c2e185c50b9209ec1d2873d1b2e16dc663825f17ae004c08b879c87c319742e1864b0b9232ec1f089d28e7b17142e4827b05fa0e7c04f82950d6a315c60c8cc118e230e40f193ef1d7a213235ac5c30b92097c5eb811705fd018e35a806300be09f42e185c918b2334460d8fd318e6274c12f8369058644d48f987f1191608840f081e318760c0c66b46b580c6017c13e85c30b920e9462c8c1b1fa6274c12f8369058649c21c1c4ff0042018c02f827d063e00346ca809f0b8617249068c690d6a274c12f836905860e0c9388c2c860703ec18146b580c6017c04f8fd3073e0e9468d8c8303c64fb227fc021063e00346ca809f0b86483c2ef8fd303760e9423084ff241a2b7227fd20f1fa60e9402f828b195633146388c890b6e4962230cd3b0516332a010c31f001a3654830809f0086170c2e38adb1a5e34ec0798b910042485c9078da108c230ac0dd807f010a130c64c923f24be32043e1824510d6074439e84ff0d621ad41a68cee80432b6c5d58d2b1722027c0068d951a5e03cc69d8c5118ce00dc0108bcc9723027c0068d95240d2b6e0068d95013e170c2e38adb242e487a56dc09f17260c7c0068d9520c22eac275816b0b86171c56d80370f5a01a47c787d110ba11840068d951756027c2db8d290986135c61480b10016003c8b8856308cd2b6e04f8b930b6e0c7c0068d9520c22eac275816b0782170c2e3921708c22b6c5c88c2909862f4e94e87ac972700342e185c7198600346ca9061063e2eac5c94bcd8fe608a404f4b9389d6027c0b583c1001a365402185c30b8e3684230807109ae487c5c887ad00d23e3c43584fb1a5230a492f8c9501624a547698c470a7a2f4463e4b91806e00e401a8cd9182113ae5ed83a518f50e0e63c800c863f00342e185c707060c7c2759217185922b608787b289d700341c1831f013e36542e185c708c2135c6158c29183e1d442db8b6087071c0432e870f0b86192c2e285c904fa13ac147829105160a146728cbd19a6098412f8bd7104a014c14a838317d113ae13e85c30b9234041468283051233c46708ccd00a60a541308bd7104a3aec1c1c1bb17c50c7e18f809f172600346ca90610706027c0758035001a170c2ef84eb1a590e0e0068d9507060c7c04f80eb006a2e4c83088ad19f613ae0268fa687070c7c04f80eb006a2e4c00685c30b8e0e0c2758c6708c2177c2618d2b00421ef466d4adb98ca06ec64a4383863e027c5c9800d1b2a4184456838309d71d445b04383870634aa18fc09f172600346ca90610b86483456d9205063e33fc1c185df1a550e0e148809f01d600d4006804d00421ef401a87ad0fa2170c2e485c71b42118404284c301623acc00582c30266097c706431f813e00346ca920d15b6481407580350e022e4c83080430e1a17142db8cfd0ea20a441c18bab1a52013401087ad0f7a1f442758563172236846238071010a2f4418f855b209a2f32275c6530cb644f463e805117a213aa5d5c8ad0019)) (q (ReplayFast.packedGroup 6 0x1dc03a807300f2007219ac07900ea01dc0398954864f19c433c891a863f19e4768426b81ba1abc21583270642198c13c8a2c80b71c946d9401d803a016c123c0dd1d8210ac0aa878480b342941f9889c803b016c02c8087267e091c135801d063e16842d389ae863f26642ce899a803b0164043805b048e007423e91b284d7007423e89ab04d646cc4dc426b8b36272a123c42b22861aa4750827909c603749728f5306420abc367834c80b70164043805b120109168168ece842b29749ff41bd8e9603041ab856a80b7016404381bd00b616945c241bd80b2021c99f899700b2021c2d2898c83631cac9e54191882201a20a0c41d06a20fd431a406981820d5c9df405ba67e261202cd33f009e015402c8ec50976016c4dd842b121e167c4e7405b80a6013c33186570655016602a8053009e1abc76284bb257e0cac2158059120a167448340598b5616944d84057886e01a442e913308cd001e02b8009000e0014001805906ea016c89540d3810a11c413d40ad9526024e20e8a7c80c307640ae91ec802b19cc8d140118002004400a81c918dd0176006844913ad005600881cf002206fc0498011007a000402e80e1001a1124386870f0b861724095801500c2315461b810d01d2039c6578ca30946436c2308191193e3fac65081d3194e0dd409991230491024e0088093015a034c0e4800100ba00346588c55186e321c294810d01d2439c09a8caf0f9e44bc19a87db225a32b2069c5c90b86436c00684490df2000438781b1037a32c462a8c9f186e329c1cb852906ea03a45608caf08c23faa056c5c90022170c86d800100ba017c386870f002a04ac0d88c9081271c3400880010e1e018465180e7186e49cc00a40618392004200ac03d0b92171c31640118002017400684490cba192c00a80ed0126034c8978335002233ac6518c7519de14f40e281cb18b6301c17b810d0fb202b453240119d76024c00a80e3000203840068011052a30dc61a8c491daa075c03081c518650186294883c80233aec0698461012644bc19a801501c6000402e806100be03840068141042a32c46509045195a10dc29e846b24f6216c0089072842b3b5410a860d1899085676a82a10e021b44814834b002610c43cc41419d760054071800101c21c043878c6f028230d2049c09301a7005407780ed19da038c6238295000232bc07087010e1e034c0a0cfe1077d034e00a80ef01da3aec6764093802a03b407184a30126034c61e84df02fe1c04386824481a7005407180e10126034c26f84611896128c02a83351d7605fc070800d0ca6170c1508f7b045e010431b8c390b9e26f44da859d272a0732069c17f0946050475d82a1045e075c0698053052a06447778c35008230cc61c90cf06ea072c61f40d388c2034c6258c450bde30ea0a0c4610946050410a8eba848b157c2bc4141801a170c2e282950322312c0208140842b05fc11782a1048a1b4410a42458cb64e641a5421581a631320a0c9d10b9e30e2069c17f0c1a08ba049c01501da038c0008c371946137c0008461052a41146598cad009e31bc25180e1001a1124380870d0b8617142af8543178e268c7568f7b053620940bd8b86802b024c0eb8141184e01546098001182e038400686530cb617142e482450a6a005460888bf0fc61f843ff87cb042a303c27680e7183a1184616824717ee080445d80770082305460d8c1901224b3406982c305fa0d0a123c1b50431085602a8001182e17242e38c2501b2037401980770429091638086530cb61c3c38385c50df20cd480384ed1ea6021410acf370c19024e0008c17038a05046138c130002305c03080e10e021c340498147a4a61562049cc11021a003422487010e1e1c1c2e285c70df249b48038c2d093240cc615853b012505066098015182204342a1800d086e0174030846710ba1f940a34093973615ca00ac001038a305a000c061001a03ac072831f0002487c6078461052a30b460d84df184e10dc2f780151826091460a811503b2024c0a0846b09de456a0a0c4df184e14d429e8c2b094645fa049c00101d600546098061243e0394607831f052a306c2308c2d09be309c2f78245182a0764049800d086e013c0708c11042a14f461584a30281091600684df184e10dc19b8c1103ca150c10ad279117d00560758001063e487c2308c2d01ca303c14a8c1b09be309c2f78093009e2f4400a4093801a170c2e28041042a274200ac00101d60c7c0728c0f052a306c90f8461185a137c61385ef009e0034380870d0cba1c3c2e185c5182a005401f816f012630841f68af907a6308c10783a30aaa2e1c0ef829b145208562e78c1881270004075831f01ca303c14a8c1b243e118461684df184e17bc00685c30b8a2f5c60c85cf16cd00560758001182a0c7c0728c0f052a306c90f8461185a137c61385ef009e038400685c30b8a4e045eb8c190b9e00544e884ff1e4a308c0ee81511451005600080eb063e0394607829518363064118800d243e11846168c11021e137c613843700b200ec044801510ba11a2000c31f01e60174070800d0892170c2e285c90df200f486d800111aa074c663804f012e0a546838f2519ba042c04985cf1a6606fc64a8247048a13fc10a8c651a2a1f5c1ba81dd105a3bec8938cfd22c6481a123c00111aa013c01e80970702) (q (ReplayFast.packedGroup 6 0x3cc0b487ac8a5307a411044b5806a038c3d2440f82f6498a200c17b274d0f6626d91d6875b0ed484d83b886bb006c6d586cf0c550c9e38b872117410c6e075925e836305b407a83ac83230f1c928814881b719bc154832f05a102a6060835d072d01e60b0814480ef0aec06d80a880eb101475f40738a661b8429640698d160bc417b823504c1010e0b3853b03f2032c7d788be8083006c0288fb2803b1c8480b931e8037006c2948191130a25e402086e90e6a00744b8841722bd010600d806907e21004020871f0ce21dbc4718891078225e420080410e3e01d4039807700f21d5c52e8954803b006c03483f10362251400e891f055a100402085d307b101060d889450036010c020906512d9010600d804100860c6c8b0896c86372454193840107ee1e04200801b018225b44bc867d0e2e25d43b78695065e0c6c47243278802006c02080430cce458419341b18d6a006a01fc66309b100f619792da803706444c2801b12ea100401e892b003a247c33584172586109c4a2403d8d561d143c6801b007e1e7200dc92b0322261403b8075079e0074039801b0082010c03c84010e46247c4bc84b50c0a00f44b6867d0f0617a44aa827b12e21bd437e8735081e0edc4a2841721462974417403d896a181403b80790b9618bc2b5894511921b3436181b1007a01047f2456b8e8215aa25ac4f9128a1d1425a896d0ad719c400e891f25861a7c20b8790896b01040218572881f1d142138fc8880300fc4bf41b1922a23ac8a3403f881e01a449581b1081e01d4020807706d200fc2008e4f06e60f3c73c440186d206c403a8077080100fe1b481b1081e01d401f80771b9a10061e7862d0c010d1e7328d61059e39120d8c40f080206c400e8073007a010403b879300d20d2c178807700f218cc00e891f12da24ac48a897912ea184c1a3440f8ef210043a28f04868f0074039804100ee0b0c1978243068e390a200c19113090cd633f869f0da906464bc8733080223cc44d801d00e601dc0c8834b081e06c43c0869b008225d44b686690c261ae41978915066a4d04795892b128a0fc429f44018f021b949d589010836251459a895b0b42259a18dc89b0082010c99b85e70cce4c120c8c31b12fe12d42008075007e00f4020807703220fc416482cd00d2352449583cf06e235520c8c1b112da10043c0807500e601dc03c89790e66064449583cf048614fc4a2840b0ad6255225ac401096a0fc420781b100d21744161801d00ea00fc02080771f9e25b41e782431c7a0dc46df462d807e01041b783711b85180601f80411c960dd46e445d1896a0fc4034892a896b0c6c25a897e8a7f0d442fa44b5896a10040d882c3003a01047e7892b12da090c71f87791c8912d60c8840e88030c6c200897f0cfe12d43ec8914896b1e0420d8401063625fc03481b100ea01cc03b8079125625b44bc83510b7a1c6439993ab11de255498985d088030c6c200897e881f0c6c4bf44018826245219ac01d00e601dc207834b26810c6e3c0862d0d6a18b418d860108021a4c19a832f1e22181438a92eb096a1cf43c289b31212169c29f47858082010c9ac473d896a16942d589ae896b0cd4200871525d619ac349832f063618043168fa311ca226c35d84f300ea01cc01e804300ee01e425a84d90ca21a1c9b389bd0b4a242238ac4010cd61a4c19a832f063618043168fa311ca226c35d84f3007a010c38a8939096a136449d86510b4a4d9c47f47158c5a169c49b8b350b5623fa19ac4010d620c6c3168335122918d61fa87ce8c031c54390871f0c02264219ac01d00e600f402080770d1a0acc1a582f486371f9c3c2835f0c6a0cd420b80690636416439e47e788021e143c08635083e0cd41af8721082e1a4c0208043216224ac480891503320cbc97591851e2225b432893de8c6b10043f387ff132618d447e47ff8ffe2e123f3c7170e42264a3c2c01d123e100433588270f0a106c3f34785900e252c81e88dd1d861e14413c4010cd601a41f889450f9f106c3e74807880219ac4a4841b0f9e4b0c1f8806912611ffe3ff862d8c5a1004335801d1246252c20d87cf25860fc403489328fff16844ad85a5166a24023f3d2c312551f6691c82b312891f3e156890c8dbf0fdc36f440188020cd23c1c67d0f0510064ba84010c591e164a28785125518b6390801d12f2247c4a287331426106c48a93ab11de20c4851892b081a01a2200c35f0c5a01a418d84010e7b0fc41e08721003a25e448f89150e661a6c33c90c32096238c20f889112024c9459a895a8c5b25e4495862d207a3adc48a873d056648e41f890a08c5b1ccc00e891f0082010c47188dd11223a943728901166a256c3168ecf0cfa4f7a316c03d008625b44ad939b0b4e253c4af844f0c5a003444989148f0b106c85147838082010c9e14781803a247a39ec6810d06246235ac0c11fb918d678a8fa28c5b113c2dd46018082010c34385e88bdf1a4c35c45d18b2a257a2ddceb71f723ac22b9c67d0bc915ae03a803f008201e42c08a5d1b8239341b88e488a7f2cd44cf452986ae0c6a27fc049201d11f615c90bb06be3d2c13c874925ca2362235c67d0bd110c62de8f9887df159c39b875687cf07c46ba43d79bfe36346f143a383823aba1c1c1691b8d0e0606e92bf25c90d363a19100866f1cd43078f76803b) (ReplayFast.packedGroup 6 0x2c2c0f981dd03de35d2585c3d703b607646bd46678a96199a584c1df07cf2c240fa83e69613360c0fc8dd295ef120c007491985120a347224347868e402c48c48cb8d56232a505c2ad14152b7e24e850c95bb19b444d886109924d0c35b45d182fa041c2e84adb8b861a2433246df85561b7a4cec6791339268e02789a295a70b6c567c23504b902ce08a848f016629744de452382ce05ac0b68db6887f1664291931b039e10fc26c431985ae0b9c18c47c3804e054406f44b3806e4862250c0fd009e06042e8431390ba1f0a171c2330626014c25085dd1dda0b8c259923c94e704849844a71821a48da537c5130d7b1c6c35e4a2d897646cc8878443145929b63bf8a6b14da29c2535ca6f0b3a16845354a6f94e6166c5374acd8b6e384a564cb0d0b362c42513c0fb010d1dc65088771144e2f142d48bd8958f17748cf4aa180a2014c1da429980a60a640434a6d8b4e29b254fca9f0b3a16845634a9f959e169c5644a6595ae2b4c2cd8acc943b1c943948ade8ee31dc45df8a1c8ee316ac3b84a21859e173c52c4a1b85963592508ca110b4a168c2cf8bc094232844510859b143528462d0859d1421296e2da85b31d3528c6042915c94530c7426e866494471a8447d4a1f86b6097a50bc497200d284e30390a4941f11dc2234a0d8e362c4a505c6951e69221628984ad089e4304376889f0b62218c26446ed889e3eec86046bb8cde1d7c1548695065e1aec45b88850dda3aa2504c08320d5280e14f82a50729279633684f526e510c61a884308d4f09e4353436f85920dbc51d49db85420a7417849d38cfe1a7c3c986d293a300d40768f5e939f012496984851fed272e1138f91121d26f60b085751f5e01e243bc51917e1164654386130b222a1c3588a910f3a21dc7cf905115062a2c2b38a6290ef2a4c2ce85a50b422a144f18a8309763abc28c8b0b1516298c2b090188b232a0443b89bd14fe164454249bd950e1674549859f126a278a4ddc35707211a9e35390ef08ee0374215832b05760adc318803302a24d5a2ebc29b07210db62de837506da4cac2eb482982da1eba397cb8514190296052872f0d4a4e542e2933f0b3e166c05089f08e5f02942cf893513f102962ce80a516ed1af62b492bc8c470a4c9af426b972a022c41440a5814a16742cd826a89c7141c7ae447b8136031a139c2730c464bea0cbc2b50172065c7f9435d894a1432135c1cd05fa2d2c050c7490d4e4d8c79e847b214e09dc14c826b17e21c2449c84bd20aa13c425280fd0142028c35e868724fd09ae0aa835c814b167c2ce859b014a1d24353936304d62a7c4f28f3d08f6055413b835d8e5e24e42af426b8e921a9c9b191431d4209e47a58477143610ac13580dd25ca138c27682af06b902965508bcf13b6029451849b9865e4ca24d9c75f27ad133601a803b095a19b426689b2936b00e401d87270bad26ce289935a90430dec41082d2936307bc0af890f24a23b824d7caed07ea2a924d5c11503de0632172c0ed05023ea41724195a4160dd43fe87d50dc9006e00d81949347006c5c3499f80362fda4cdc01b1dcd266600d92dc932f006c501499380362bda2a3c01b0a8d264600d93f6931b006c84249858036474a4bfc01b266118c600d863092f7006c9e440c38036030a129c01b04a525e600d932292eb006c7984971803647424b6c01b1ee9259e00d91de92bf006c95d495b80363dea4aac01b12f5253e00d8daa8f7f006c3df494b8036462225bc01b096d252600d90ca928b006c841493b8036438a49cc01b20011e1e00d87868353006c0d4493780364012499c01b1ffd24c600d8f2c9167006c459492d80363d12259c01b096524ae00d8f2491a7006c469492380363b8a48fc01b1db500ce00d8032810f006c043491b80361a0c8c449199ace0b2c72740a58036029248ac6ad0d4a09ea487c15f0285132e33684ca8087123c021463382fa18ca030c11500c118f601c863c921b1c8c7fe46eb8cea1baa3f3c6610fcd107e3b490628127107c049405985560162470c67911c1242607c8fe0920f1724504463f8e4a18fa271c6af09c5241633993e0829b19cc0a648698e2e21a234bc3f30d2d1e063958780920319cc8d246e582b61b9223ec10f12790f8624083e080ef12f403b4075818201d2211c42308f9001e167800691ff09fc94643358f260cd2475c0e517f9236628d8f7091ab0d8c9bb48c981824e2a462c0c120d12276060905e913303048c54893818246621c8c0c107210e5e0608396872703041c9473181821cc242dc1ff23b120be0609138905b1bdc37c86fb0dea0dfa413c0c12061201e39a91ac8fff19f49b747e78ca240e23ecc6a1255d1f3e38d92aa8f1b030475147478e4e1d1a34bc7270d2d1e1639188c48f0719f496c4781a5de42da39ec03b20751c5600d84a705463e32294d2270b6a3e5c29446e5821a04ca2edc0c10bb5003e0fc815b021a150c0079200808716c402146e1877e0edc09293088d73006c32e8f28880b101480f46b582d605a43ab466787561c4a1cac0c1072918ce872822e8c5b3e4c065462b8c5629745b08563142d18ae5068a0b0ace283a300c0c11e05179e07c8ed48ba70b3417245d18036495a2b9c03517a515ae0ec81448273039409c400f8f96215c066800f08cd14ce14e8387238a4592296c4890076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33607280cc8bb305b42ec4a95952a15a42b18a9c952b2a642b38a948e3f1c8438f8723158131c624e8497088d2fbe38c875497772d6c598844f164129462d08bee949f294452c844f149d10c63b08430973f31c45968569168d0f6e1ed8b9f0ace158c5dd4c718ace158c59c450b94a20fdc57745098a1614240434c678d7e319a637c2b1006531b63b38f56925703944954c678d8e3196081847a87f32aac1fc8a5498b72d8c57a83f515592dce35f8b7298b31a0c7a34c558c9e195c36c4c4d85fe2292124c00d0892333c6718c012006092247bc6d511ee0a62624c373059628f2603d3e5180d2fae329864b17d61b4a623c42b076930fe0c08f6496e71b1c3324a9f96e62e6c0908a9e987b05a48d58f6e9877129c25186d698731a842784c37801a12342408d2c986b4e6c2cc4c338b3a2d3a615c04f00aa13a2613c2770065309649684ec98470cfc1a08086983f465c52a4c1d8d024eba60dca8508363cfa609c00d089224fc6598d33185a326c91f8c82981f14649db4c0d8dfa0eda589c8110b3107de7308ded162637120f6c1ed03ee07bc0f98d8083ef361c0fb8dda83db36a46f881ed1c152c2e76f8b60922b120c7b0460b81d6182a41cc9e913ce28044fc883913c50f9e48a83e703ca2c2a5fbceed081a3bf2305c15d022a182a25ac11509692c2625893fa92f713044bd41f997ee07e24dcc631077114a607985288dc31c44370499f840e267a4b6cd791b110e0e0b18382922b061458444e38d42138a337c1bf1d5d15ae33789b8896b05742b54223808e12d20eec1dd044504de0ad8136919712e4465427f84fe4b2a3cac6a10f291ae638786b891b30a4c48a478789722362129c40304a50f8e1f187868ae703ac2b942158e3608520a0c723028102b6331896c812702b404984191601301e27485490cb6194c2764bfd8d62193484c859d16e12fee2438f6094db364c88b8d5294d7198c11d892c912b22542ea48db94da29ac53a45918b22236a5f1c0371e0108e602a923308ee08e21c7c38f04c9270e4e18e0303e237aa5c6c0fd205d270e0ef8be291b7270c5c640c7a206236c0634bf783d207946c045e984a217a207ac0e901ea36724e8c48713a1287e50f8d9083f337ac0fc8d9297e328a40514be981da03bc7384bd386e22f4a5f1c1e51bb52f665888ddc8c231844717483d907a37125e9d0cf1bd92f464f189e913fe1e144f3470b8df21c3c386893683c31a3417b418f8fd2063a0ecc70b03b2361c0f08dda979f3da473a41d983b607646c04a1f83d207946bf40998132031a01fc651007d0e3e1c98a1f071d04ae387870d02552f3615888d2978f257c1c94bc5801a2f064a091f4977f01c40368578922b08cc48a4b1183ca2c42173c2e71fc526c615189b09757192c32e82f897130b6417486649513192c32e82f691834e540ab41ab8c9e06aa324c649215109a638e88c104d11646309860f171100662c88a88802f006400b81ac85db0bb4948457f82ea47f40aa857e9743058c7b04b93965213d45b148ad82c622b25c7c29d079d2dce0148b9296d72dcc5c78b6a94f3184c53c4315862a3aec9564b9b80564cd24a1cfeb128629621ebc00d05e230746738cf1144232ea0f3c1e707ad2e4e01681ac92570244066412b825624aa5b9c61316e52e462a181150129092e17682db049624b43324b0b83d235ca11cc23900650f5e1eb8b0b1b0607dc6e94b1183be3752305c60b22b52c360ae8e8f043d2b2605f8086953f029c0194a9b9562181c5574a65834200ca067c4b51f2a033a513cfb71729176614885d88707148c1c14a1199ea33cc38949eb86ae0e5a4d8c04f144d213e029808683cf2c2c58681e703c635ca385ce031b2607b46f54709809e03dc04346ff8d524d8a37bc3570729097e014825e8cbf014c4af803304660e5a066d0c7019919562e782cb14b1027e026809e8c9b295c1978a8680c7058c03145e181fa2b7a2ecc4932469000e7c78003015d14b63e8852c88a304544d8426d82e203e4136400982c6027445687d50012213c22840d381a643e45c84495953e2992237c7db0af214d445f4147917e433489e40d3a1f2051c06987670eca197c32a85b10ee235041158a2f0af1051e32f8655028d034e32f865501a616842ce846f028f051c0b8815524aa13b2237c7670eca197c32a87690ee217647a984ed1536081c7e141478e121bfc32f86550abe1564276849902fe1c2c07c822f040e03e478b89231169034e3b387650e161bfc32f86550ed2034c5648b110b3e27ac0aa84e709da051c23783b9077e03e45cd40d381a6345c0a3c7670eca197c32a84ed040e03e45088ae70e121bfc0a340d38eca1c2c37f865f0caa193437b841709ce13b407c8b931ea6080c1dc83bf02fa0a5c4918997123e034c24a846f1a6234d41198d210bc231fc66485cf17952e4e32f865509da03e427384170ece1d9438586ff142211bc5c983b9077e2e6e0be892297271d9c3b28a110a9e34c40da81cb192e0f4c6844b919a7216d465b4b878c96196c26c4b67a5d245dc1f046679e0603043334b1785c237f2142cb17050a0a3c1408e56850b2c5c72882851cbd2c5e1418291051a394a41fce59050239823ebc20523850fee9ae83d30fae20fc1fd4b1382b6213492883c481870d7c0614b0d9bae37fc0f08d849617) (ReplayFast.packedGroup 6 0xbcc00684490b86327a49bc70f0b8617245d68262914b1c3c20c8633197a0e5a20cc013126d04e620c8138852b266c2e285c30c522b34329864b0db22bac14f89410e1e0e4c37c877d001a0a5426a91f48e731c3c1ca8cd6859b192c32986d70cba0bdc2e185c507ae16445278739059a30b240cc00d0892275c40c88a4926f1c3c2e185c90e5a0e5c8f5483b85421c04386870f0e0e1be41d090d7126d20662e185c5107620625d6ccbd072504e600684491a3232a46308c8f027231025c5c00d007600047d348299bbe0d1403f8bea8a5332cc6998529189516461c7800d0892170c2e289dd051634342c88b8a83b7024c0ed48198b8617145d6431f87ee0c7a1e4c70f07260f241c7800d0892339c62f8cbf184227746248cf68a5b0a34414428b801a32fc2e78d0c83b732a462081db191d011e00684490cb6192c26c88250e1e0e5432e899b116202ec0df9105103232346538c5f19ee32fc6868d070516011c29640bb817606fc0954caf93364412510cbab001a170c6878d43185e28846674b5b9a1e31ac1ba8cce949f00342e18a4e955b170c5568b6316b63c9c52b4ca585920b3460c4c5d8b92171c2cc895503a92f6e0b1816918b92c0e0068cb51a6e333c6358c9d1a060a24296c52d229928ee32e864b05ea003422485c3160522b665a8c6b115a327214ac65d0c960bcc6528fd91475011e023829517b5327e64f8feb1d6a2962172c2a10da24c72165c00d0076342c6468cb1184232fc6738cd509160b2c02582e4982b2eac00685c319e5195600685c3184232fc32a8d0c982316cc68544eb8002003401d844909d632bc3d68eb30fa240cc608809d1829328e0008ca301da305a663c00d0892196c3258cc6997b0034224864b0b920a748404bbb8b862eec0064caf99c20032643c00d00761eb47d38f8f195e321c9408c169963329c0b58d0a8c7b333c31e8ce2994b1c3c1cb865d0c960bcc8824c51928e24bc1fa8980988b33947ea828719792b8e6528ae31961011e026804718891c2e380870700a60a541d2870a808b31440224cc78ef22c4a614cc291a66331c5108d0699e7327c6538c17144232ca652c16d02d63292672cfd519c931ce025804918e533be038806b0a1933b617091b495c32d8405e8ae099d719fc8db4ce992de25f4304897299033bc44dd83b50e924b7a581d00318062962566c6530c962b3436a46e380e201bc3714acd9e921b62565c59d15e52a5e52e8b808bf346e42fc926d19010f164fe8a5d13dd04de866813686730a3419c8fa1078920fe565883e8e5f2b3470a401f8052007c01382b5131910663978b61017a2a5c20c8b0299c312042458d2a8bf332042fc91b899bf0bc480d82f699bb1ccc86f875699b73b3403449b98e9626e266cc0f32515335e4528c01073133466688e70993332646b74cd19cda36747358b671c0d332e3288fd685170a441458e468bf717ec4a643ad8e960eb2662c493091639fa49dccc51d090bbe77f82ec8323057c0c842dd85ba0bbc3324429806624e4214454d8aae015449d45498a9a1522291ccd1199513fe08684fe87070e0c2918cd699a71d2c6694cd79c4e05940b48dba89f7123c27d8f83199102862e280a0949711648b74a43949629142ce8a4299a705548708f1699a336e41ba8e16999736e46f28e31117e38d43ee87d1204d0dce1b98e768c93004c3244a9796c202f454b4cc9891e15d2662c5b30b6238aa1b9cdcb06e63932324c2b30d1619240d58664984f090c33a82d2951b01bc03683cf154119063c28a848c77190431d8adc93672dc45a949b1884a26124b8c9b109d9225633488948dff013c02a8c388d4f0efc1dc91fd124518862df8699136511de3a4877b246611dc61344b78e2e3e8a0d3c1a7096e25c22f9c01915190cbe1978a828033006454745f189d2126c32744718c4211c2232c7490d4d0e0639a86910c1e17cc2f8826708ca0e02353c6ff0d4d330e3b083510e523b22660c251253532ee39993aa84d30d4413447238e421c8c5534cb98c26429265bc417130b069c8ea8984995b3a2c29d8dee88e311c43bd4cab857243a2067c047019d195e57a8b6508362a1a327c64f0cae1b4a5c3caa113712de6071928296d300dc833847c95970a0c1468e54958708d4417438f801a11245c3437d94124632132c38f06fa099239ccb6b16d21ce45bc425d853a097255ec70f1dae0e5a2b3c5670ad2158c5654567957a159c5614ca196922bc41fa8aa88a17142c59d4c9793b60bc41c383ce94b7296c64b4acd959a380a64ccd530b6e35b252dca5b18fd325e52d8e3a992b03b414685d29927189c312808697ab08d45ea4c91893a414a21ec49d08791b2604680911a8d0c3626e86c90d820c323ddc5b31c05174e16687bb0ba502d608780b49917041c76a4c898a061a849268d7099070d5c1c940b586e202d21aec1090d9e0d72640c6510cb21b5a63fc5b11c7104ce0b38132962f2c5c170802925ad31f608792a1237524ae0ed892a979b1d9c25d8bcd18b12e260808b8908f531ee07980f11cdd31e607580f31ad531d64f389ff07ea27a24bac9750725209e29b84850ae91a2630988268bd31a242f44a1b9b76379c70c8375219d0b3e1678e4d1436398a560c37107bd2a7628285071ddd2a66060913a859f2a646af82cf1c812a6616682c91aad)) (q (ReplayFast.packedGroup 6 0xc02280210035011638786f90e1a1c0400081bb0eda0e3c2cc401b80061974325800103a20bdc2e485c30e5a1714314899b0376194c3878acd0db20e44888826f059500460068be70b664022003c0010ca6192c36a8bab196a09bc6a18d3f0b660bfa001c1cf00031c04329870f0002000c00380131dae07242ca81cb036a2af402289410022267c3c88f17092900460228f2302e23aea003c0030002004400d81cb036a266c0228825000e011a022d1090e16267c30687be8037004400180010e021c3438786f908c20e3c0da81388007000438785c30b8a000c00d80130392011449b83d7072e19546528a590b2e165402e89411492291c5228a3d142a28fa02ec0130e02194c387817d114a43944cf86a702aa4e5446d40458002000c00d81c90c961be43be8013001a1c3c2e185c90e5a1064010839712820e3c8fa401b8006197438785c30c96004417b801b126e0f5c1cb8caf0ca9006e001865d0c96004417b80010e1e170c2e4872d072e006c01091c9195e0f2200dc003052900460e480008007072c000c003008a004400080131dae2af45918013157a3b5c2e185c505ca30fc9048ae117662afa003c333071e0a2a000c003000e00442e485c703aa255400d800106660e3c62e4001808a011c32987010f160114006803b196a31ac6a18c2f0ee200040b1848d0a6a28849168ed706d20b0c89a87dd1d2e29c467183a51909011e4128a208023000c022800d08921c04329865b0e1a1c3c2e18bd7008e0e549db80110ef21e2c0e6900318022b542ce8ad08023000c5eb870f008e0e5400880450ca617142e484150d7222ec02e91cb0f2d0176006803b196a350c671824900022f6c24687f91d2d011e008800317ae001c02287010e1e070441d870b1fa6011c2089371077d011e38086530f2200343cb8829196a350c6718bad00021234025805d11590116329865b08c243ac784401180062f5c003800d058600440e08045008e2da439c8e33196a350c600800117b6123431e40478026196c38693b7001a11243258b12808b1184581401180260b0c0018bd7000e1c0432d870d0e1e1c1c2e286f9008e4edc0e0840d0e1630fc9b891fd1fa601140088eb918e6166480384c3186e3acc2758c1680cb32d42d98d3e808f10348f5400780061c04386870f0c961be40e981bf0eda019406380070da213543be8598800f000c2e185c921b6074c04489410e1e0e5c00680070b2e47d2003c0030b86172486d81d3000e06fc04489410e1e1be438687010eda0e5c2cc8abf008e4822044c70f0df21c3438081bf0eda074c001808909aa0b942cc40898006074c0df80650b86172486d80070e1e0e5c2e293711eca02ec09581590302440c044920915c214a2063c5c30b92436c003870f072e031c4a08399196631a464d800103be0f7a063c5c30b92436c38783971ecd019638786f90e1a1c040df876d0006170c2e490db03a6197400988b10b31001e38783970b8617147be8bc908c248245ad8abe8007003401d865d0b86192c1b78819018e0bdc651893713ae0f5c32a8ca514b2001c246806514ee173c3588c1918ae0cec0b1881500062e72003cca5001a33346348c2d21b20a1c00381630966113485f40c790320dbc380870d0cba1c3c37c80c7126e004c0df8f4d02731db42cc40c786de031c38788190726194c3258941037e04e436b84d5001a170c8fa41399282197432582f30e1e0e4c0068449098e0e646788d0d199a27741648912818f20641b787010e1a197438786f9037e1db40638a3b126d031e32e864b10320bcc329836f05ea1b5c26a910302061c3c1cb81bf133617148fe80c70e1e1be438687010eda194c32e85c50b3240ac75c8995074a0e840aa81cd0646076c09c8acb13ce27841f9883885eb1974325881905e6194c32d82f5160e135424b910309e10bd617a88190e1e0e5c3ce8597205648245dd48198cb61c349db836f05ea1de43ce8c1d0b310dbe17a800d0cba1c3c2e1864b0b9200841b7899b14060bdc1c7872d072e284438785c90b86197432582f70e5a0e5c40c4a0386de1c04386865d0e1e170c2e486f9037e1db4501872d1477004c7a6859894070dbc2e1800d0e1e0e5c5018597142310645e04a0386de1c3c1cb865d0c960bcc4cd82f5004220668828aad194e16d4683436f85ea008432d870d276e331a17ac6530c962f1417a836f0daa2b6449b8a89020613548fb881886df192c37c87010e1a19743878f4915d60e4c14f82f3199e2844687836f1a050bd617a81d30382328c006803b0b8632d46a18c6b14763274246806517ee077c671804b17410bd65e2865b0e1a1c3c7a48aeb14060a7c9db81d30cba192c17a86530e021e2c6008c0314852f16329864b0db22eae6268d370b6a32d25b4c6d10666004c2cb8f6a85cb192c37c82e49647170c2cb8bc493bb34346598d01199a31a464d800117b60a245b4428b801a112438785c307222eac882828b13ba2c8a56ccd43001a112438785c30b8a400c1cb8b5b15b12c0e2e185c51efa2f246cb8b85131e2c0a414c2a10ca6197432586d3262220a2172c01305ca1df25d6c1090946256a2c8c64b0ca61b5c38785c307ae16441c88c45194a3c0c53b8c12859b483c1664a79994a29de2e185c514b243ec53c8a76949f129c91542cba20a0b2a4ebc65d0c96) (ReplayFast.packedGroup 6 0x399c1e981ea8aa327a457a815512222bc42d08b0089a7001411044bf8522027a237c47d08bb0e8473043a981d603946b091031b390b760dd8e06845307246b041eb839639920b9c1af1b89048623787ee80c703cc0728e7113463672002c00503ca37b2002c1d70242077c0f58e071cce06ec1d08e611ce616cc0ac82dd03823994002800b837e3582002cdc5006e39cc075822900c61fc40b993e71f1e1f44722893d000a002c2ec80b11cea130c88342dd9b8a39841b881c11cc904860f58e6705ba05d40eb8cf503be381c090903f216645cc1d784bf037e35840758dc5107e39846b080371cda01340eb8159073a08a47d387f102e6121c2408e451cea44fc735439d8b6a149c73842dd83d60e84733415999ea05ac0b4815d02c639cc7308ded1b8a046498083a9073a20b42a58294820733d408184d3093a11748278159097248a40e983bc82b3134c24e815908c509fe0e78dc482b333d408184d3093a11742a882b105da391416e8e650736413c16185cb1d56189c4a68e5504fe1fdc3fe8f950faa05647b1870900a236746f681951b8a070c0db8e231c0e039490e415999ea040c269849d08ba056467a82ed1c8a0b7473281cf1b8a0dd49ae847b837e381a22ec47b0cfa117222fd23b09ba0e6c88144598d06000220cc2a5123d0d2e28285f0862f07e44fa40ad815a106215ec5b50b6639ea056c407015a3d3c15e82b31162094401880c5062e45bc964845e862f3d3c18b8407056622c414d81090d820d2a1b3cd530b6635ba0cec371219d04fe1b3819d204902b638380c5080e0acc88680ad1e3222c47a7829b0d1a1da41e4819d034204fc01986c1149504fe05690bd069604fc08291db03aa11645324713a7a633aa387c67f0f263a9a386c6770e3e1dba080c10119d91c2e1e989aa8bc73a7425284972711178608e91650bc504de09b88be85a319e480a88e905a113c60288ff889cf130c2249265099212ac204c4f10bc2139a172c4090d160acc060835921164bdc84f82e5049e23b2383c35f2049197e44682332296197a382c68b24d514fe1f9853e8e0307441ca46f98c3e3f2c1b2929a8ddb2c2c2ca8b1d0b362c7a371c79b1d9911de3bd805508ed1b8638b8733235d1a26399868911f91b7e34e861f1e35094e39a82528c7b16f430988aa86b70d6c31e42f798461a0c159840725ea0bdc14f8ac88db30ad463746d58e2e46fa35ccaf307ee2952183c3071601193e253864f145d1a9e5dc8b19003a2ba2333c6a109d91996817896c8cbb0acc20390250cb706fc7f44655965624045b7465387ea2aaa165c6830595192e33e8c930da5191e1cd84dd1ef118f612783908c5b106c542401d830e1c841a883f50ede007446e8645212118361b588e28ba71cac2e945f78b7e1a6432345d38e921e0a1e3c28d20da0f1a14ccb8d03f1007e1dd818305310006000801e8b9300049bd45498002152216ec00105b9171e0008b888b8b00045e6426580020992186c0010619170e0008c648b2300045b94555800231b22a8c00118b114a60008a988a4b000463344eb80022a7a267c0012495131e0008bf085cf000417342ed80020bb2125c001049512fe000866689670004514431980020c62171c00105c511ee000847a87b300041ec441f8002107a230c001226106f600081bc889b00044c9444b80024b1a21fc001266510f6000898c8833000479043ff80023d521f1c0010a490f5e00093bc814f000405343c98002454a1cdc00123b90e6600087d8871f000444e409b8002026a093c001024d0dfe000921086df00041cd436d80020dfa197c0010aa1048e0008122864700048f14315800242aa17fc00111250bd600090d485cb00041f140a38002028a08ec00102390b3600085f68597000477242c98002199214ac0010e250a2e43284fc850f194432c86d284d71aac612402b805600c425f88d284d3298c29b87350d222d72131cd8f03d207946be42538b7e183c1344249875e0c942194239865e294a0edc001248d073655089b882c3322436d413b8e2225ea00dc15d003504e6071826a82571c0c37040c7899e10f205dc2d517a9015e01d805681133f1418a40658182094a02ec11f087d011e393836c808b05ac316402182c2273a00dc1e31395004e392888480231c1411c400d8cf21b7a003c7250dd9000e07685d28003000403883ff0002200c371805500a2170c2e2895d19d22472000c5c30c96171437c80010006073c0e881c5000e004c3be8ed7179230545b48013001a170c5d285b51851001e00081c500060044137833308c2006c00382a11539006e0328c4c802300040e78044800f41e40328b60800700040e2800300260004380870d0cba170c2e485c7000e165c2ca81cf03a206ec010826f003626540088263027600cc4998ff309be15543b8401b801a112432585c9008e006c84080851fb5011e00685c316c202f417f8ba71616299c4c78ba319e232cc69d8331089605ac5c540219946003422486530b86192c2e486d7127e0b342c890811dda09f4797920915c626fc643401b801a11242e1894307ae304453c8be6800f000c000864b0df2293c0e8877d004248245d240038002071400d80070002000c38786f90e1a1c040dd876d001a112461a879c8023197432582f70b86275c1eb8655194a29640088a568037))) (q (q (ReplayFast.packedGroup 6 0x7cc6f6853b03ae07fc6ce800b00be019c01d817702fa3714730883f117e003c14889190fc239b473a82330f9617ec17e80d0801707cc6f6853b001639840be803b835e080473381ff1b3a07cc6f6853b0ac200246e2810d008639c40838551010e213c2788e5506420c14492400b83e637b40eb819114ba06bc41e4009801207cc04540098012381c0058e23009602546e280371ce605b401d827d00fa075c2d98969019a08246ce80e5044e1fcc3fa87b1255231dc2478e751cd639c421d84d12336189c56f40cd801639cc71185b3019a012c1e08ded0a76334c5a040cd812a3714025800b1ce605b40048e0703ae0804105820d1c4637b46ce853b0b66039404fcfab14e1025600482dc809b0da409b400b8012381c005803b1462153c026808b9bda0024703804b03ae06bc0d98dc5033a3992026c03b1462153c29a8e2301d60252004cf2f009a130c025827d1ce605b40458ded03e6388c04f80091ac1027e0f98e2303ae064c18d40998fe23bda004c4c309aa135c0e78e711cd64f9c6e280f31cd20022045c04b1ce605b402684c304fa012404c8e23013e3e3c18d8d61019a022c3f040cd809604540a4409f809604540eb809e813304540eb8099013f1f7448740999f1e1fa40e48d61252a367410380568117135426b8e7119b239aa026c03b0096075c0268e2302d2022c6b0809909be39c42da91ef098a499473540999c4602340668d9c81170134711804b078209f40eb81cf0132074c6e28e6506e207da026c04b03ae07cc2ec8ded009a3674103890f0fba1f443f480571ac2071c0e18e6508fa371202bce6703e637b4046809e809b012c0f98ded02be07245bc8d608077022c711822900ae381c0468035009639b40458e2303e637b408a81610fc21f743f4815f007601340718d9d040e399c04fc70b03d50136026827d00fa021404f8f5f1cea121424084831ce639ac73893870c4e14320b0c1f31bda05260eb890e811739b4026804b04fa075c0b4808b1ac200d40758149122a39c20a4c1d7010a01bc03e808104fa012c736803b011635840758035009a14340a48e751926058424284811ce64e1c735416181d600d40b48f608293012c0b4804d04fa075c5fd408b811637b402580571c0e00ec04cc16903ae074c0e78e651b8a0dc41ef80e507523674161820f07f6399a045ce6d0096075c0e981cf1cca37141b8809917c9015e02b8e6d010206fc6b081491c46022c24284811ce64e9c73541499ac237b40758095013314d429e8a311ce502566f681d71619015e02581d703e608247118d9d02d206fc5138d60807739b4026804b04fa075c01d8d61006a015c71181f31bda057c04a8e7117d2120c7af808b0fc2381c08a890e812b012c02b8e2303e637b40af803b1ac200d473681d709a239ac24084370116381c08a80990a86025204cc481009a09f47af87e1225a051473985351461022e02581f31bda057c13e81d703fe367407183290445015e01d8d61006a130c736804d009609f40eb816901d6015c73884d11cd612042b98e0703762e846e2405781d600d4736804d090616d4993403b898639b402584d509ae39c4735803b00ae388a01dce6d086e012c0eb81f31bda057c01d80f503fe2e44703405782d203cc01dc04d091200ec13e87a510a61cf40408085251e4c9c02b88ce8097020403e80851cc2248c14e82a51caa39d40ca8e230116052404c81611cda012c26184d71cd62f3c21b84531096214c234404b9ce20a940a4829d1c8a01f404280811246395413e81bf1c0e012c0b1827e809703cc01c804b0f5a1e943fc8f9518c6367488181cf03a60b0c6e2920b1cc9058673082a50116052414e8e45007201f404280811246395402581951c46026473880f304fa05840eb85b5138d05860ae816b02c10266730808b020602140eb81951c46026458341b7836e381a04cc29d054a39ac0a48e45007201f40428081124639540258e7504fa3e6c3508b0f01320ea48818e071b3a43cc3e488450f6211a40ae816b1cda05866f683b31ce5040e4e286a10205052673a8491091a121c7388e6b1cda271421d8160811739841528e750116124424684871ce239ac95c8e6c8117075c13e8e6100fa021404089231caa012c14e8e45007206547118d6101d6022c7b08e2302ba0e846f6408b832a388c6b080eb053a391401c807d010a02044918e550462012c1528e7504fa075c733808b1b3a05246f682091c0e06e4739872d0e3e058c6e284011cd61b043de87fb0be24b32396c491090e39c426f8e6c8e3f03ac72a804b1ec106e60b584930b66271a0a4c1d7054a0a7472281951c4635840758e7502ba06e47398fad0fc214ec0a441b982ba358407582a51cea01f404280811246395414e827d03723714090821e8373391401c804b080239ac2468f5f0f5a1f843fc90f5259a381c0dc83468d83358491885f183a20d1a045c0eb1caa022c91287c9100a45e20cac1cb03e637b414e8e4500fa021404089231caa39940e28dc5032a07241a345d983e637b408a810d02e6381a2a8cdc508fe128c24e84971ce639ac9f38e6d02ce10dc29b846708df449442a41f383e606d470341f384da36740fa826d03e62b9c0e28dc501c2367487987c90fa611bc0f541f384da36740da8e671c0e07cc2ec855106be072c1f445d99c0e) (ReplayFast.packedGroup 6 0x2adc2c985c50e462a9c4d78ab5030a297474f8789082e238c46e886f11223b0c1aa8f0c80ef018c5558ab7154601dc9ea808b22f6316c28c85a11551022e5518ab700ee4f5463a85a518b501de55b8ab30cd6316c553917d11ca218403b806315561d9c497910509761aac2c989af09ea139c0458adb056a234c0cd895518ea1e1c2d18aa8811719ac8be88e310de2abc30d90110c0a2a6c8538aa880ef2acc0318aab0ece2adc88282b100ee2aa42c989af0e463e944728fc709761aac43b8adb15622abc8fa918680ef44141588c5b1566018c5558ab70cd61d9c3918aa722fa238c43784bb0d560c241648adb0d1a47d2031cab718b62a8c031859d27a9018e62d89350b3e31d202fc513095a411a02bc74b10021132025c09b00ed01163b1867f087900ee7a580a0801f0cbc2ae40098c020752002c0051c4607cc6f68009001e07c4703400f800a06d47114009808a37140078e73000a388c0f98ded001214ec45f87dd0fa206d40e58e071cca11f401d8e61191639c2022c005038a388a007c0051c4607146e281cb1cca003c73081f317a5003e0028e2302fe00242c0807f1da9002e07f9252800b00140258dec800b002c70381bb1b8a003c6b080eb000a006e9f58bb4801f11ec005c00b1ce600240ac8005001e06040258ded022a15dc2c093a7240614d42518e6b1cda051473884370fc2215c92d400f8036073c6e281d31cc2003c0028ac11cc9006e67a8009001639cc02b80451bda04546b08159000a006c0a14057800a37140048159001e012c6f69221021e43c2025c00b1ce605d41ce8ba4801f002c739800919ea03cc07580e51ce235846ce84a3001d01160bd930102323c0c779854b0a51006e3ed8fb4801f135422f8b068017002c002800913f9002e52e8009000a27ba004c04b1b3a006c73884df001239cc02b8ded0a76002c71185b3001e358407581d700be39b200dc0091ce6123c0058e230b6e003c6b080eb00ae37b40eb853b0089003e00780091ce6015c29d8dec801f0024739800b1c46015c6f6815d03ae018c3ed87ef0036012c6ce80630fc2215c08184df001d018e02b8ded0016388c0eb88bf096a06dc6e2401b9ce203cc93a40098016388c00d91490016388c02b8ded0096367400481d7134605ec0c08dc51cc2043442687dd0fb61f443f7893d1786022c732401b80ae37b40258d9d0012075c0318e71134605ec0c08dc5109a015c6f68dc5021a39840058e230fba1f6c3e887ef127a399400d80eb0117074c6b0401b80ae37b4086804b1b3a002c711801b0bfa399c1068e0680c7002c71180571bda05740eb80f300c6371404f80571bda018c6e2810d0016388c079804b1b3a022c1068e67003639840c0815d03ae150c73684d309320482045c0571bda002c71180f31f0e381a031c2dd02f6002c71180571bda05740eb80631ac2205c8f78535098a103c735406380ae37b40258d9d0016388c00480f70e12265c24f8e6d1cd6150c92184ef0969015e0258d9d0016388c0048209041e015c6e2816f00c6268c73885b51cce381c0e88e651e060f4c83a8af480c7012c6ce82091c0e002c71181d71ce605ac2d98063011639c424780911ac247bc02284c3098a14dc73592651cd9024602b827e8117018c0258d9d0016388c2d980571b8a05bc027800903ae03f4043847f092e39b4033c5370089018e0058e2300ae371407581cf1ac1015e0258d9d041e399c1048e070016388c02b806700c639cc2d981dc80c7002c711800902ea018a033c0570016019c71140578016388c0b1812d009636741048e0703ae1fc43f987d110fa027402b8e7327ce16cc52e88271cda499426184d723de358202bc04b1b3a0824703800b1c461f4404e800902ea268c73885b51709012e0258e070376012c70381d71b8a022c3f78f95037e2e546b0404b8016388c0258ded02ba0394941404b8096002c711805702d2117202bc095039e35840058e2303ae289a025c1d70016388c0728091030a0324108804b1cce0c1472a80570f8a1fba02bc00b00ae388a04acdc50016388c0b1892a8117002c71180e500cf075c5da404b83ae002c71188eb009637b40ae8f950fde039410f404b8096002c71188eb1f2a1fbc072805783ae0e9402b405f890a011202bce6102d2087a025ce550016388c4758f950fde03940eb821f03ae002c71188eb0f921f7c0258ded100a23fc722816302d2371473083871e05012e0ae90f480871f1c2c1818e801f39ac1f08e6c801707cc6f6800903ae002c739817f001e367402780f91346265c0438e711cda127c2a18e6b248621743f2804a801f002c73981f31bda002400785431cda015424c8998801f0324007800b1ce6075c02184a3093e126466840438012266400781f31bda381c0eb80551cda010c3f0804b917e453a021c7cb10ae2e5497483e11ac239c40818e6a801f05cc0ff8d9d001e39c407a800b1ce607cc6f6800903ae056c0868af71cda015424c92151ac244645ca400f8402399c0ff8d9d001639cc0bf81f31bda002408384a3132e213c0438e6d1caa0c842a183051e262492005c00f03ae07cc6f6800b1c0e14ec08a80790fc21f2c3ee87e90392358402b8909172a3672007c1c5001d00ee29d85b10165003e73081f31bda14ec00581d71c0e045403c87dd0fa2371423e81ea8017)) (q (ReplayFast.packedGroup 6 0x23b4383865d041a3bf40da92d5077605d452d40098d161d8c19b82c9082642b437d85951d9a165c84f837d038600240e781bf02850df698582f309b63bf414f90ef0c5d050e19f81c3162e18bc97e814302964a4a1aac9ed13ee27cc48289ee80131bf437a82f91f7a05c40e38008866f0ad415780df082642b415986630dfa1bd4766871308660edc2a98c3884a304fc159878104a2011212ac3cb04aa26ea190c4130d161d8c173851d0cbe0442173c74b0a51065e16e82e7032e0c84194c59516b10c86190859516a90c862ca85a10e664eb43458b2f15e62cfc52e871b212e165c190803b0c5a2c7c34d8b512756337450a88f311e22d3c454872b268a1bcc80986f10a2a45ac1b885f48643425c2ca8a848637165c595419785ba0c6c289875f275a0b9c3b181970b2e16745c08b2b1602297438d8321065214ac2cd80a510da2d2c2df8735142a1edc3a58b6f06a24cec55c43298892113c5b7825127050c8638d8a5d0a260c844458873265e166c2978185169604b43a5815511aa07ca190c71b0a261d7c2cd80a5169616fc39a874b022221241eb835115710c6e17382f78b3a2cf2173c7931f990b7616e89350b2a0b968f48b7c80c3018463c82d918f50b76864859f13f50b460b8918c855303f4263427f8f26231a135c4ad09ea2b72125c3f705560b42118c15526ad08a64468110844f10941f542238cb2194407e80a2813f21c446b86bc802f005c04f40c9802e0322056c0170159087e00b82e4808b005c0224211802e1b62107c0170c95083600b82f68057005c0154209802e25d20ffc01704d507de00b85d083e7005c21441a7802e069a0f5c0171925077600b8508838f005c27541c3802e308a09dc017027506e600b8a6a836f005c5e341b3802e092a0d7c017123506a600b92148347005c38a419f802e310a0cec0170899065600b85468327005c4c84191802e25fa0c7c0170c6105ce00b90b48187005c0614169802e1ffa032c01700c9058600b896682bf005c4ad415d802e25520acc017129d052600b894a8287005c4a44137802e2512088c0171271026e00b81a8810f005c4984071802e22ca037c017125901b600b88d28067005c019406b802e021a02ac5b51cdd014e2d9811080a32e7c131404f85ce1052011c69f0591005e027896b002e1654011404f930230ac03580170efe1e5c0278055120624bc037806d079e014c0288a8d188e105c21289210f0a251a02ac01700d61dfc61580550f2e026c038804f026e251c481897d08561ccc38b89212756267447789170f4e1e247d1905b12a225dc4b7814311f2096c7838500826f005c4e48137037a16744db4137939204dc4d4404f80da013c02881d7231a076209bc5a1002d01c61ab807081370d5c20b80719f3a1d2c00b896b0b42257202ac06b002e01540298359204a408c8448659082e260448b89590cf21c847a190ef12e501ae0358c2b0b26163437f8cee80d7005c5d280238b3a258a00bc9890046052404d87930f1e01b4035822f00aa013c0378071120604dc453801680bf19cc02f4023931228d4615806f00e23e7c04d8503126a008c317815902ba2e944d289a113162c7450a89a682bb168c5d24159977e0154029890b0c563972011cc2b0136140c02a804f114e19f4011859882931d142138148804b0aa431040239d4e008c0128ecd0e56104c2cb930c82930d7c7ce414380aa014c34e90ee826f013c02883e6824306d48874103868a426400240ff8c3e4d1a07aced9081103462df8735198502ce30487b507821e32050c86f112229ba04fc0c112be0a5204ece630b66387204dc04f00aa30ac51b8cee812b1c041c840918e524da203bcc5b0b2601dc6d6809500ee027c6d64077813a024450484bb00ee026c5948ab706a226043b091050ece1aac59d86190aee32842888563014200ac2c785211922230436c8adb16da113c4ea85451be5028603b8b3b013a024430c8ca10ac615dc504819b216631d41be8263267e2e32048c4bb00ee02745bd8b9313022adc88283f10ece02443558b3b11f61ca40508eaf24ba4154465866f033e0c0c5ba86d905e21a4456d823d16da181c44a40a180ee024425d93fb24ca2cec355809d16f62e4c5948981220a1d9c2bb8ca10ac6168c74a8c75089e066c8bd8b6d0056148436c8ada813b44143b380b301a202840d184bb0b26141c1cd80df013a03369328c38814301dc066409d80ee44140688c751302067c2aa86d9013a1e1c6d685ad1941027603b819f01a231d44c09105013a0282068c077033603364c0910501931a0c3b380010b8902ce048910500ee164c4c086830ece12ec2aa800127f617141589265033625543c380a118e902460598dad22f60242059cdad0a32027e2d08ca0813b12ec3b385550736027c36c409b95fe01de882876718a201dc1fa809b17da027457d868309761554000839b0b8a2bbc1588afd0336255405e8c75013e02862d18ca0813f232c23a8b8d114d027604e807707ea026c5f68aef207a238c4488c5b0d621e7457e9051066e2be204ec593135d026e62d85a11942025604a8eae81171a0c19e832504660bca03bc92f156e2a8c0318aab00ee022c9ea910518b61d9c34180010b8a02560cd80918b4a31d2045c92f00c62aac882807718b61d9c25d839b14f61a0c00086a11546) (ReplayFast.packedGroup 6 0x444c5f78517091609040d84041801e1dfc59980010d62104c371400f8efe000435884130012003c579835100821b8c5a740418eba16f41ea861312ca10743168b3f048e27ca00fc32d272d003e55580098b3a2e92000cba505ba1a8416e81970002003c00f804102a6104c345876300a6002482b80b505cd00268278775029e0cd42cb82d102a61d2c209868b0ec63c0c00480b908be06fc3838249011604442308323008a0b6c153808681170ac41b08cc105e63bf40d983cf076d0026209868b1fd20ac4004408785e20bcc1de80bf01720ac4108806b022231c2029c197001e0b74000801f0082053c28281c28083053c34586d7067a0cfc0e187630d16112c9f9402981263efc500401f88260b743898197003d003e000819705ba104c3458763001e42b4369904f0b2a1bd437e830d0052228c1dc803303f2021a014c4130e26413c3b1868b0da6104c85686fd0df61bd42ca86a31d9a427c21982b311da3bf41dd902b07b2156c3b8400f8002065c16e84130d161d8c3c9800f067e4fc401482a900a610cc020864880a709c41924041867e04fc0d992f480531e4c19f93f108264a5c03e868b0ec6191c0518011005206fc0f340298f26022a008c9db05e20a4c1da400f85ba065c00087930ec600440298775037e1c1c020800f067a191c9f8400f837e073c0e480b92476079c3c980290b2e16543b884130d161d8c29a874b0ab2155c46a84750a9a1c4493282110642330400782c91dfa136c49d85230b62286a029c05300af06fc383405380521e4c345804100a6015c36b833d0126022e2ca8087940216744f9405780821e4c3688057056202e42ca80698ee21d2c2a640578ec6104c34582c905e6031c7e8805706c208cc1df874b003d015e209868b05e602fc13088c90a0a01aa020c5970f26104c345876308660abc849833d05e64fc422f80c701160c947e88261073e0102029c0b900521e4c34587630b2a1dc4029874b0a9a155c15884db0591004616e81970f26165402b82dd032e00043c980110066104c3ba85950b2e00a4345876300d207540c2843f25e20d7c476841721ee08f41288087165e2d545ac8b4f16a222f458f40878b3a195459e40698bc205e42998c97023a0db40e182f90da213941088443095100ce8848c8b27e100463c98413022e1dd42cb868b0ec600cc21983b500aa1d242e992a304ee0ee416680410d16104c02a8efd05f20ad400840559dd6188c17c40338f26104c3ba85950d160d7c38382cb11da015c1af8315077608cc04340298ec61a2c014858118760cf4797844b2482265c29384e8805315dc3a5879308261a2c0c08033006200a41b08055039a0eec19e823311da10ca019c17b030241c42bb879308261a2c3b18009017204440198069027e01bc16540698e96157c26d8475073610cc0e640338aee02e4062874b1e5e1a2c3b186d7067a171c0198433075a073423c92a2806704fc03740098e961d8c0ea85950eea029c21f811105e900060cb82dd08261a2c3b180090f261b2c36680010aee41c493e817502f61d2c464818100aa00cc324806903a90156158836126c20bca019c0b9018a15dc3a592411e5e1d8c0888033005e015437e812924ca25e42208fc105de11aa094c045055e1f9a02ac4130d161d8c14a83bb0e5620bc2a993c7077a111a019c1110e961d8c0c7819d039a00cc1dd872b027e154c7e08ea10865000616e80090d9a065c209868b0ec60004464905700aa01fc1738153016b146c08880b9035d01fe1ab80c12602499c26740558d9a1a2c1ab865d0826415c12a88c90b2a03043c987630082015405a807f00ae10fa03fc11708661b347f4835702d209540ea8ed50bce01fc3178749077e154c95f40b5817e247c2ab877080af1d2c3b84055839e325a020cc83039e045c2198c8080030b740cb80090f261b3402a805700020104034c6cd0f26104c34587630b2a1dd40df843f022e3fa4178874908660a7c77583b48003000400fc5950ee1000638384130e9600040428625093601a42ad80b90e2204441dd83b904ea10ca000c5970e0e104c34587630002007c3a5811719be10cc3c38b86803f073c05c80bf016a118c3a581c9003e1e1c0c740b5817e07ac0e4818280af1b343658793082618cc8fe90e5033e165402b81d50b2e1dd43b88557016a154c79e838a816b235410640578826196c3458763014e43942ca866305660abc5cd81ad014604a405a872b087e015c2fc40b5854a104c0df806880ab0e242ca82dd00121b343658197082601541368171045e02fc0d584ec80ab065c3b1868b00123c0c02081c705ba1b3436587930c0a104c1c181d50b2e1dd405580bf1276050c05a805503d6052c106c68b164e47842f4846b15a6011202ac05506aa0bf4049843300a502d605a820d06e22ad410e8a5d22d108762d88e1e841b16c46dc40b59c02388405a8dba80ab0d5410e85b300aa0ce41b881df1b69050e15e8e270b623892020c2dd0d9a0d7c32e4009832e0b7410680090106129c252822f14b5002610684131d9a427c004863320560a940cf838b0082050c96a8a5a8287104c85686fb0d16165c76693b1213e1d8c66d81bf2526050c1de82f3141e08420a1cac306fa0bb2004c20d02860022106d09f082601f41a080bf19b5050e20990ad0dfa1bd4766909f0d16)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea41bd86150c2e2f8a00acb3d008e006409f84070566000459584ad0a26005430280890b960d7c812818503424cbc4448039201a1a0c23b8bff1811006600c8b008073113c39385cb1112221c4458fc710de239c860853106ea1c3200cc047002a022439380190b9a010446e8039000246045cc403980822374436885f002a00642e780890482173401c8351008e0b0c39385cb095a02e459e8513217218fc04f852b099203bc1ba849300a61eb47c7922f015e023c7b940538002277a020cb3d011200540238019165612b444185cf047e173401c835105861c9c2e585bd0ebe144c99787b70312062c02080530a8214e42e0805f0a5621c4437886111c642e405c80ef245e277c3dc40538082022400a804700322cac441932f031606241a887270b7a1d7c28987b7095a173c11f85cd00720b0c2e5805300be14ac248887110de218447190b9017203bc91789df0f7a21143d085c10bda11b2029c089002a0d4400c85cd0b9e2cac44187270b7a1d7c28987b700824e4c25685cb0e9a014c264886111ca02e45c14053802a124c044835107a21c9c0298131013e05b443a88231b5a0de2029c5b10aea21e444785ae808300040234019965602d402986450c7202241a88047058600543938b3d0b7a1d7c289844f00262404860814d0f6e010444f85390e9a218c43984c9013e03bc00c8cc880a7014c04483510e4e16f43af80b501621eda05ac0470112225c05a90c1167902e61fa870c816b02d40008b98816b0fd43b940b19656220c00a85bd0ebe12b43398f35167a113c00990c1029a4e4c003889f092614e443184c901de1acc14540ab85560fcc1a882430cea144c39387b10f7a02ac04382d31016207c21883770e9e2f8a043c087016102ae15583f306a2090c33a87270d2e20840c580b0810f0fcc04684af010d011e5958b3d0ce60224530824300262d9200acb2b0156022439385bd0ebe12b459e8513099a113c4828f39002a016c44b889f09ea220c439932f0c7e023409780470b5214dc29c84390f6e0d441a989cd0f45011e59e80890156144c02d8a5d0ebe144c482805b0e4e12b400a80ef09ea123c79c889711064cbc44f88730c7e027c227812f011a228440784cd0b7a15d4440887910f6214c7c780af0486011c06d80b90f6e0d4c05a846d08721e7c4d689d91e9624a205acf39112e19a405a40b99e7215d444088970cd21cfc05ac691254a0b1499640478cd20b1c02392a50e7d02ae59e8b2b0a26022439385bd0ebe12b44828f3900b6005444b889f091e16c44418873265e18fc04f808d025e02ac43f87ed019616a429c8df5031902ae077885909f9027e289844f0c7e059c2954089958a022455d85130b96160c02d84950c0a429c5724089958a297455a40878a260aac1a883dd106e222c2c34057a7222cbc59e859d16610156258841e802f16747fd400f89ea201a000c0010d621a2c00780170f363a9a020c7251f6214aa00bc74500ae003c209868b002e0d5c12a80410d5a236402a806f839e0e5a020c41300ae1d8c007868b002e095477585290b2a0b24222808906424c6c016933f04f5005e007888d010e015c209868b0b2e000435887630d56022400b804120ba1aac16480c106ae14a449a809f02560aa450b92be80831aac06081ab00de2264020879102fa10bc791409f8d5603041ab893527f613b498c9006802f1aac0888017119612e43c38475069d022615a84bd0591021e007888d174a165c00080b9010e13d4376811105fd021e007808704b60b6c0e781bf039202ac446841300ae00043588629001e1a2c2ca836905861dac3b18b6b013e022435582c8813f373c71b8e871c22058c1fe40898b2e03043b1837f00de048c50f821306a9021e00781cf082627aa02bd15f0d4a1d04209800f0b2e0004358805700c24d1c301849b24ca4194979884326f101861cf89ba80af1a2c00780c100021ac420986a50e82165410f85970ec6096c1278529272a10fc02b83af073e320c44c80610112178c0ff4061801e104c44c868b038a073c3528741174a165c00086b10e0a052428d84430aee1bb482185ff09ea12945cf8df91c1e018471a40578d4a4d1c5a190ee801f003c9c6808700ae003a043c00f00021ac404384130ec6192485e914505661a2c17c829b00d604140848ba50f36024e9208a5a810f4e3c00740538a262cf2007c00f00a60ca4029800f167a014c0078b81016a014c007831a80a7014c59c8001174a014c2ca8b2f0b2e2c6c57784f50cda12b43af86b10b362a9c59680931666027c04385f2812700045d28b2f0b362cb45778093013f4e142cf89ee81272c6c1a88a810d2a09ac41a88cd126a27ba043c695055a18f2029c595174a00040298093010e2bcc2cd8af0810f1a2c00080530126021c5d284f526fa16543b080b515562d3c59f83510e561cdc28893170c76027a05ac0010cda2e9427a88070149024e043866d174a13d44038595014a022e01d8b50810f16542cb86ed15da2c7c52e85130ec22a94129803b1649014e2ca8b55174a24d42cf89fc8083047409381d480330bac43d400f801e16545d2859d16a9003e2ca8001001e2cbc020859d0b962bbc4ab8953154e014c47e85a70b56106c59689ef048e0062029c7190c2619a439988f311e23f1c44d88910862464c2ea90fd0bde) (ReplayFast.packedGroup 6 0x3a2c0058def010e37340448e8300be1f7c8a0405f80363a2c0448e83090a021c6e68067001637bc0ad80370fe6021471792590442382430881e31cfa0c0c002805f09fd021600d8e8b01123a0c24280871b9a019c042800b1bde043452e81b5137a027e0588e088113019c0058def010e373400d8e8b011202149d4926509a23a2424784d71ace130c0ad80cb036a21ec94e8e088113021c00d808527523a2c93284d11d12130c0448e2e810b002c6f780871b9a04340ad912080cf002c00d8cac80bf0a041468e5b073e39e200dc01b013e006c0058def036a07c4704401b80ce002c6f780871b9a006c04180850932129c741884d1d1a3a240058def010e37340ad80370fba1f843e8805f097e39e43728369079d017e07980ef00be38ba00dc2fb00ce3a2471780f30035019e0058def010e37340ad80ab1c1202d410d81d509aa019c4958da6816b128c17d8e2e8163002c0f88dee815706d405540af801637bc688885b09c212cc0fd8e7c815715dc29a800b1bde021c6e6810d02b6027c0a287db0fde38bc0df8bc31acd027e717800b03ca37ba00dc00b1bde021c00d8dcc812f13440104087838a38bc04385b50b663a241378e8a810f38bc0058def037638240e78d6701d63e1a02ac0871c5d002e0058e2f00aa3a2c2d98b85001638bc02a8e8b0b662cc2044c16b01e615c405e84fa810f03ac0448d6680ab05d40058e2f174a16d42938e8880170714005404d8602033a017d0bb0205002e0058055005e01347458dcd0a6a3a2424785b1021e2e1476e405580163a2c08380871c120b4410181c51b9a01c40b3810f026a1f4c02a805e811f137c741405583ae080c02a8da6810f07f4168402f805e20ac704800b1d16021c74485b113ea07d41368da6810f0b44017c82b1c12002c7458203071a369c0e28dcd006e059c0178e89020e01c46e6810f1d16059c0eb81350fa6072402a8d6680e34ea406384d1019a2b7a02ac7c9172900be0eb85b1091e03a487981c90f921f346b387b110d604e413e84fd05860cc435893f51cc9002e0178155001600bc0aa8055036a38246b3808d005e153c741853500e23a041f0831324c101c60b893a680ab463c744402f82e200bc0ab8203045a28c40c9402f905638240b88d11024a04646e681c902a201fc01780f90f86231c0908770805f359c6d381f5172a359c6d380e3071a00b43e487c7005e3e3c73c922f22120b0c12e8346805f00dc1e08165005e01543d8402f9cf20a0c14682910512014c72d8e651d1a393c0178e80806b00d4980405f8392359a029ce790512021c727403585ce3c0a010c1070a1a1ac40338d67006a137c741854309c20124688811503e205143f187e11036215c1f08e8100e239e4029830d000a00840768e7d097e0aa43628e8c80a7137c7418543022a07c40a287e110ae0f8474087e310361ac403382071cfa00841ae8e8d090e119c21a805e8043359c01a800501da0a3422884bf067600841b48e8d068e014c745407183ee01c47468005051e2742033c1c9011e001488180f7012e027c26f8e8301be075c71780f10156115c0338e8a8157001471780f109c20b0c358904f00ce3a2c2508c3d1cf1019e2d9848500cd027e04f81c91c5d027e04f91030d0602ac0ef81bf1c1102ae06e89f508ae16cc745409fa2060abc688837e811f440c688808e8113344407980f101ca3a247328da70112440c047c2d905d20dfa044c0f309aa3a22043ce791a220a0c14682911cb63994746927705c5017e24e845a809b06d4704402f8bb6112414d8d11020a068c745805f1b9a4ea40178e7902fa0e7c20c8e7d1d060e9c09381231c1237bc29e81ef009a0f3a02fc1a31d1604142ed829b1a2205dc08c811b023e28640ac8def1c1246547418e8906220c3c29e8da703da2d9a017c1a31d1605b41e0848b0216009c017823308920a6c6e681b727520d9413082e10b96017c744808709860d72043d15708a9017e6b3823304c2172c1b282c3016d015623f857880a7127c0d192c5158e0a7c018823503520784914404f968216b45b240478d5209e47508231065611e406b818e808332dc78e401d8d0e015200cc5110c19003620e800c802b00542cb85cb002a00640208047167a28042cf8ad717f22c54338801c808f12c434083ff140d010600a8041015a165c023844915722e0c2dd8a60808f005400c80410d0212c428188111ea101062e58015167a00642cb8dad0a061a8425886810f2e3e6c36982a3008e2a5c02040478aee471c7e040419d16350402740398002298200cc039003200540568b00807300e40238040807b32e442888b90ad500e600c90871601006655c8b7d00720f4459e85cb143a00542618047149a00f45fc8a75139a006201eca610b3e00f4405880d10a2239465c90c3181500f60298ec3232e0aac1218669184e00f45d480870f82210421040538556090c3348351112e202440e8773136a42945d4837b13be185430b81310155011e2cb801480831e64081403980022e0c55c8b7d167a19c41fa85cb143a1dbc46e80391d860fd433885bd0ebe2a4c4e08585141500e600a80391402031400082c30f320f2406e8c310272313a01cc00107a22cf401c8669157200745c14039981219c435340198cd21dbc471881f11ca20347e3835104860aac493890d1972)) (q (ReplayFast.packedGroup 6 0xb0c5a78b550c861d1499f8b53010a00f4542405981060b0c5a68b4f1e8201fc3a2933f010a01647bf93cf136502165a78b550c0a2ebc3048b5316a20cd445189d31f9604249e6407f8cea16f45aa871d12c20fcc15583510ec22d6403f8733005a429402c87470dd6225c4508fc7051a0f0c3db880f11ae044c5d48f770ea615b43d9402d8c0a182401640838002295200ac01516dd01fe39983f306a217d4542406d868a26cc002402da2862d42013c02d004e049c036407986a21c744614069814a2f82030c4f50cda16fc3078691100e27945828a69165e22dc3b082ab01a9017e47d8867114d017606c81f280971abc0254051a5f202b2022ca93007f3cfc5458a870b4200ec54140338026011401983590026332c1f686db18aa03043b481bb072649a42a48bb08067004c01983590dba03043b4803f03760fa41f6916d06de194433182bf018601b402e403f806600fc0dd92f6807f00cc1ac907700261b741ac839100be014415c83e5050e02ec0808f0f0bba00fc2cc81bd084a01e40ec801680bf00cc0dd907480a30d6404280fb21ae32ac77a403386b20e5c01983ed057204040ea40338026030401990591dea4c0c7878287018615f4022ca5b174900ce009804506b200cc1c94045808a1da4060835900260c0c60340458aee0d641c980130067066452d83a106060c5a009d2a70066005c009804506b21da480f88c900fe0a6402f4033820e463476a809e802700cc36386cb09f201140448013118a3d449808051002e35dc1318a1f0ea22e042d68b4680a31da426e80fd07fe0152009c4f9008a02241ac801300a24c040dd83ed22da064415f806880a315ec0dd801389f201143cb803306b21b44044865d0ed2165c29281d5033229cc5d28405171a014400940338d961afc27c8359038a0e4c9538032808b13e428380450dba0d6405083ed010603043b482e707c60184051824d010d028e0ee859880c31da4173835907da3bd4030823b010f068408840458ed202841ac83ed010616443cb850500d6021c05181b9049a0112051c11b01520a741c940a18182030a041c07b0106011c04fc13d1189025e5288b3f011f16745a5408986b209bc3d58392810f0a5c1498390810b0a842eb405f87da076415c8048808f0f2c1e6806a80530f3c7b2934a8043011c1188ea1056e0aec1b18978802f008400b89ed13de017c22789f713fa004c04289f11f3e00a43ce8735276627e2042c021002e27b44fa801313fe27f43c488e51152166c4f98089010d00a64fe89f50026005c4f689ff0f12238c44889ef1eee1814010805f089e27dc22483c50eb63e7c853879d13f2022474985bf13e60304289836b13cd008602f8449002e27b44fa801313fe27f43c488e311220f144f787211402021439989f10b3a1d5c3c389f307821d9c43b85191d5e27e479d81a502ba105c014890704ea008202fc01713da27d400989ff13fa1e24471889110de0f144f78721061214ac03987cf13e2143c37385130a2a3ddc4f98291097621dc75789f9042a06949db89fb13d202243cb805f22d5004e4fa808f13fa025c5008013002e27bc289809f25c21a7c3c983f10822102c4f389e904fe174c9cf89e313f2105c068409f93fa005c4f6800113c219ec4f789fb09ea166c40389f1007627e204bc59d011d004e2ca89f3013e004c4f38411018227d44fb801713da27bc67589fb26fa27f2009c9f513ee00044f0801713da27bc1218013011f16544f940178b26023c4f98017211e027a047c9f513e6166c4f8401793ea023c2cb8593002e4cfc4fa809713f6005c4fe89f313de1d0c34080a313d227fc390869f1d3e1e2c20b8bd101820d5c0b489e111c20c7c47186e90141028e04b8a0713f5025e04b80179402164c00b89f2813f005c50040978d62025c2cb8618812f27d4047c9f10b26166c4f9408981121d144ca408989761d9c4fe89ff0e2e27bc04489f10c561cdc047858f01921bec4f089f50cf241ec36a88e30c0a21bc18484491d2627dc5fa89ed07323072047c69f1d3e27bc0d28417030a27fc3b389e9085a1d1484a89e117a2155415885290a3e0572044c9ef13fe12ec34f87671d5e14649dc8185082e06944f4909513c20e6c17f8bd0810f27fc4fa85a1140227f44fd879d04d241444fc4085940216844fa40238eca008a03cd30121660752038c415220a002a033c0c106de320a02fc3f50015015635080a280a7014c0738d5c80a736640768d44808f10ac023404b814e012a009c673002501263308222806f1a8447b40218dea303200dc4e10551002e01080550036002c65681b5013e008400d800b1bde021c6e6815b028e4ea40da81c91c12359c07780e31d12369c24e80968043006c74580211d1216c402f40218042017c00d8e8b001637bc0438dcd195a4e742d98e2f020e01c40a3402180be006c74585b11d120084242808e8043006c745805f0b623a2407e85b31c5e002c6568def010e37340ad8037009200849d484d118a6014c93284350f4a3e14741402180363a2c02f85b11d12137407e85b31c5e002c6568def010e3734086815b006e012426f84e11d06155c033846d08ce0f842f584351d021274268805301ea35c401087a50cfa38243ed80af00f1019e0058def010e3734086815b08dd014e24e827d00a605f4035405f8036) (ReplayFast.packedGroup 6 0x1b2c06140d78d8a030a06ac6c30185034635080c2819f1a7c06140cb8d06030a05cc67d018502c63588344811f141c06140898a0a030a028c5030185011636b80c280871b4c0614013926a032c0518013008a06640eb8227261e3d4459a80b10112074c0e881cb21ca3b1c1c18ba501721cbc64c8a270085011697c8237006608b40584013819e105c04780cb151e011438b88ef0f4e1e2453f80511472405475b83f1002629ea067ca93150e26142ce8a848197032c06789851509033e05a8a930b4e2cd454140cb816a030c20b804511de1e9c047866b22fa2a02063c1cb0321018e03b806280b70d2c02d40ad834a02b2017c35f211a069401740c38186005c49a82e5042e2d14063893516f9031e2d08b5e8187030c5a28b5f0b4a029c5be40c38b462d7a02fc6ab00bd02fe0ac8970809743fc02540b98172364a045c751078d022605880fb1995021600b819b009d01a635085050c9e296a008c0110946041c0bf8f2f00d500460bf906f019615dc05f93a102fe01a461f83cf0afe2cd401080c307e207240084069845a032c2bb80bf2742031c1e085610182021436d815f093e11cc0de8357116a3a4c5d282670112020c025859d011640d40344089974a022438b80cd0e661d5c46887a720b630ca066cb77167a23d45b74085817e0f042b081bd06ae22d41338ba505ca0214044871710d23e8c47188910eae1ccc0528b5881132d542ce8b80810b2e9402580850b3a013a042c0890e364c548538084819702fc05093b50145031e0bf927c8187072c05740bf817e40ac48483cb032502fe116907080c301849db800a817b1bec9db40bb81820dbc1cf822880c7018c55540438d9236f46a98d93021e29b4261807100862e5205ccdb10b6e36ba013c6830eca009c01140b7834a1c1a05ac0a120fd02c66658349050d00ce2018032815f028c00540ad88060642000c0011b5901de000807680c7000403140ab80024412054c0010665029e0008618814700043cb40a180021e72048c00114bd023e0008a90811700045ef408980022ef2042c0011809020e0008b8280ff000420a407580022ada038c0010b3101a60008bdc80cb0004398406180021e6202dc5050ccd015e0008b62809f00045ab404b80022dfa01fc42f002d00e6000850a805b00041838b82804300040384007969200060008007001f021c5d24007926a2e94000859d000d0006000803e800f00e4000c021000e00042ca8b31154e2cbc02b8aef167a165c58d870f095a2cdc27a8935002e061c35d933f1501001e000877f000e165417b8b2e800f2cc4000c597170a013c03f800700d2104400085950ec62cfc58f8b5515e619ec52e871b0e960b9c287800f169e018402d852b010a00b44368b59150a18b47528cba801f1d8c173851d0a36143c2ca8b55163e1a14766817300961c3c5a9800f0115012e342859516aa1d8c5ac879b0e6608949a28b5111e2012c60d400780fe013c0348595167e2d5452e874b0b2a2c7c1ac841101820e3c03281370a1e2d3c0dd8007047a01d2034c59500422aaa027c04f174a4eb4043404f974a1674027808300d1013e5d28083009e1674580404f974a020c03f808f174a020c044804f0b3e091c00b404f855619ec04380c1095a1d7c2ce80a5152616fc34c85f70c423cd4027809110e6235c44b8de10e6a19fc5378b6e812300043cd859d0205020e0418ba480cb1a140324089961616745858b2b010724d4043407f974a166c2ca85a116b2168c02e406980422ae2013c0270421018658f844f165d017649a8016807f000403f402180422d8401f859516aa013e2ce8935170100fe2ca8021002e2d54010859f16c100f62cf85a516b1009602785a30b4a2d2a010c021126a00f2010cb970b2a025c01e8247004a00040108733007e295c57a853f150d00fe02e802500421ccc2ca803f00c22b2a01fd3ab007d018601085950b3a18b202ec025000200842ca88ef106201842ce8af3150a106c02e406194ae2bd432b919680bb307c5794025a75a00f2010c59701062d2c01e93ad16ca00042ca8b2b00ba00943cd8b7d02060184010806880bb16545ac8369002900961b4800101062d2c3a5808914c200f49d68b010e561be45bb87350cf616545ac84ad0e9600f40aa83f306a21d7c38e8763048e2a4c012911b106a211c0c291970a1e105c14a890704320d8c02e40898b7a16fc5b786df16ed020e2ca8b590b362d9201ecba50b2a024404180890002005c01e8369267e02842cf8b7081431ac4000933f068a00143a186ab24ba4e44000821b0ec6165c3bb87790eea10fc5888f030756075419791030b8613a201ec08301221d0c04486b1002e1d8c043933f01424a5c00093f520e2165401e8b71165e1a1439586ab272229742e4843f1b3607d470240a18b2a020c0488087002e022499f87430d621d8c01e80010d0a1cac355925d27222dc41a28b2f087e29745ec8e210a96076a048c0170122165404fc59f167d02462d180168113021c86480830f261a7c2ca8b2f007a3b342cb83f108162bcc3b0835104fe4e7c2e98a85082e2d448fc883301221d62043c59f002d020e02c8a0100b2167c194407f8b2a295202cc5a5002d00f60418b4f16aa01645798b4d007a2d6404b8733169a015c03f86050c12429c5a8407fa322429201ec05915e6))) (q (q (ReplayFast.packedGroup 6 0x168c59f401f809e2d445a788f5165d00761fc804e8027004c53e400f8f763852006c00d016a15940118593005e007c006800f0046013452a8aab00da3adc4728fc708462d44509801d169d00be007800d016a008c2c98403003e407c2b2806c803f00f4006c0230b2600c42b28031001e2d64349802f009a19ac5aa8733001a0da41fa86352306050401086e1150a239400b8417055e22a444d8f6d008100360078b55009a003447284b6801b003c597803115560d5c5ac8b550e66013438b8693005e22a444d801f14aa01b40068de9002e00fc4718891260e01061c08b50803f003c5aa8023009a19ac0b0840d169e2ebc34485ef003e18b2018c0310142231a018c00f00620104050806c80830174017800f00622a14156804d0cd647fc555800f004605845a785bd0d1a03145428695009a2cbc335875b1456239445784ab008213cc26c85df161101060268a2b11ca226c011800f02c22a1434a866b175e1ada018c593004500be011868f001f2e940078935009a00bc2ce8b81042a0292017c93505ed009600b859f16c9008e0388025005e00940118b3d009a2d9451588e70f52238c44888e511362184390805309ea2c044c389830aca19ac3ad8b81100e29745bb85b910ee132c5a5857700621444089873707de34f4148861d00f2058c3d7402f816a15940174025804a2cc402085a1165900960128041837a14643bf84bb278201dc0304025809a014c81e88dd1d4a1a4c3bf8025002e015c2d0873b00823c7c02a865680af1dfc0298025002e013481e88dd1d4a26c402a80b115061bbc5a3404d80be015c026800680af015c041859d0b4a013c0428eae809b0134041405f8046029c02b804f0b36001a02ac19b08ca28b2029c05300aa0172029c053165501560298b2b1642167c0118b1e80a72e940268b1d0b3a169400b8217163d01362d08ba480933d440554043808601161d185768087008c2bb8045034a026c05740398146010a011c745004500d608a8df70a763a62018c08316962cac1228b80805700e400540278182030a011cf050146028400dc0231d5e033c011802700623a7c00b801b07ce0ebc071802b00be041406c93468037008c09d8745215e4cfc067802700623a7c00b8ba500361d9491d8eaf221e032437d803507424c0426781d5010201ec03f805501be025405c825e806b2e7c01a81df022d00d66ec81e51c0100c60679394804f008c06381cb023e008c01881c5004e012403b40278e0614840e28519023e1f5c011802b0b121bec0138711006a0126104817d121210bc8c68104806b2e9400d81c9126a005c319933f07762edc1b285a3006a2e7c1b940358ace0b3c5204031a21e008e0678e9f036a006c5d28023034a162c3b2819b002e06ec0e0933f00ce046c03b8b8d1275008e1058023216601ec99f902f075e038c06791cb07624c041d0801b10560e0c00b8ba50eca162c2c6852903b602f403b8065127613040df80ff015203640818053013a017c01882c10586022c7168e1b1b160c0454a4023974a006c067876511be4ee428c834d26fe082c01a83a1002e02dc03e80e105fe0ebc99f91cb03b601dc0328593017249942c681b5037e07040118383127602a406c8049013a0a142f28acf0586022c7168e1b1b163544662804c811707a404540b7819e4ee400d834d11be14649bf8ba50eca2b9c05b80d50b1a06940de81db00ee053c03280bd127613042c980b90206125c932806b0bca095c40940d5819e10b49dc40b7819e4ee400d834d0a32237c5738ba501b206942c693b71276026e0de8076803704842bb9241003649f40ba817f042e146488781c1002e035406793b90976008c04d8123063a486a00dc0450b1a1d942bb8743019e4ee400d8935008a02dc83880170a323cbc9208023034a06ec05c80cb00ca09944f58077267e076c33240b78aee163460740459d5e15da00dc0cf0aee4ee428c86630b1e0114607801a808b0804838401b8ca2033c2bb85190cc6163c9dc81951e5e490405b80fb008a01ac0ba819b019e4ee43b280170036048e0de811a816f15dc28c86630b1e06ec06793b9032a3cbc920830b06860b5418182b113d64bb40ae80171fe202dc08d4121819e237c2bb411f819e3a7a071c74501c5047600b80a3138502de0a7806a8117367c6cc8da30116369201ec2b3080e4b8c01e80b7044e005c2d585a5169900f61598b6506be4c3c846803d002d01ce8be88e310de01ca08dc07712d900fe01f8020823337ac2d98dfa822f07c46f340b195ea1684578403f802e00fc0588117085619342d08239037a2ff208bc42b17e502c601f80170aca001421580b0822b14dc8a841138e4228ac8248a2482230d6c08840c381721af205ac6b1016900be358802e80d301a406140618d620182013c027018500ce01980c2821b3f7c061406d8d6201b2011c0230185015602a80c28193032406140ff81fe030a02dc05b0185042e10780c282131164061410788e2030a082ca23018500de01b80c28207164406141018aaa030a07ed04f018503ee61d80c281f3138c06140f78f2a030a07ac2730185029e35880a681e73d6c06140f19d56030a077d375018503b69cd80c281d746a406140e99fea030a073cfef018503967cd80c281c73d6406140dd8c4a030a050c6b10141036e36780c281b3) (ReplayFast.packedGroup 5 0x1cc2878449089e45ec5a7801d20ca1ae2008c00d0006001402c800f07e2473c011802a801f00341f88033002500160038003174a00341f885a50b42005c00286370046069c52983f715e1000e03b81cb001a001c38b8ba5000603cc0298fa511c622442d2859d00ee1ccc0e081d103a6004402086b50086003c1b38dd1005e0262021c00d00ee000c079804500e1010671d804300e100465d285610b6629742b787bb06ce016c6de4003801a2e942d280170b42167403b8733000e18140048053003e15842d98a5d0ade010402780030382074c0088dbd1c06016e0469129021e4a82027c1cb00ed01060e58c7e8013003407280510962039c07b82a301a60c645194007800e013c0048040806f00340e99103039e00dc464805b04120a74035400780822e940378075037a001a037c041174a0da403782c300424f04003c5a1000d01be00680910046010402cc059174900de0e9806e806b003405c80d10112037401c4025801a03d407780f1236203aa002c071001a01440e4800d045a08ac03080d101ee03b408585de80072e9404780db094a07440dd81cf033e00940eb8003042601dc26f800f06ce04640028035192a182c7144003974a074404784a5033e036c0e781bb01ae05bc01b8077107e003c1b38003000900960dd805100f64c0475780708037006c0124039803600e203dc01b023901e600d80cc80ef006c057406d80362d62016c01b0059005600d801480cf006c04b400180360002032c01b07b5018600d80a280bf006c5bb405d8036261a02bc01b1305015600d8b80809b006c580404980362d2a020c01b010500fe00d8ab8807b006c530403b80362f2a018c01b16dd00a600d8b3c804f320c1ab86f717ee0eea009c03d0091004600d81d70146354c11581cb036a07140578d4f1a9600446a68be506d20dc41ba80268023043c11581d7040a080c6b48d470d920f4c0c687eb0fa624f46b18011074a35bc6ad8133060a0da40148012805f02340878f8f0fa21fa491891bb031a0b0c1b483d10041009e6ac8b8f1ac5008e0cd80c8803f19dc36a401d809e0074329803d15e5006e49a8017174a007c006801b0b3e013a00fcba5126a005c011925d082e00343b2801f021200f421680270b3e00ba013c765081a02ec08882fe8047003406780231d3d007e006801b126a005c00f85a3013d007e49a8017001a006c00f93910b3e1ae200fd08f126a005c2cf800d00362cbc85088e310de2244006801b064e2cbc92e841716aa2bcc52a803b267e0c7c00f802f0de21ba4013402f801a006c017800d00362bca017c04f0c822aaa011c00d003610bc5d28017010e)) (q (ReplayFast.packedGroup 4 0x3440038ba5000a008400080770012039407e860500221c5c0298fa511c622441c2804900360e8c0364011801a001c38b80d1174a0014010800901fa181407280531f4a238c4488003004601b40078f770051003e39a80a4801300340018005000201dc5d2802105ae04040368087001a000c0028001000e008403b82d7020201b486288e510c20b7c00484f300a2036c02992b5089213dc00a4009801a000c0028001004201dc16b81010196034401c8ba5001201c2002c00d174a00140e5800f011e024a007c00d0022001c5d2800507e24314471889111ca20340e8840d06ae0da40018717008e0e5411e801300d6007402b805d009a00f402f800f0556092c33c873501722ea419680e5021a014c302801f0eaa15b4296401d86ae0e5420687170e9200940138bf7029e48cc30283850f1a00ea009c00d000a07441ab8395000e0fc486288e31122000c07a8259001d00460068007000a0fc486288e3112207441ab8003006a041c007c0310166017a002c00d0006001c5d28077119200b4074825500d600d40838078800700340028ba500d2167400183f101a2003c02980e501e612c42c980bf11920072007cba5002215a42ce8003000a0164007800707e21ccc38b8fa511c621bc4488a0d0782004c09683711906018a009c6770a5e) (q (ReplayFast.packedGroup 2 0x2e940108369006e15dc0258b9f1c2a002c6b781d1039602346e88c7d1c75000e0008ba516aa167402a4001800a000400180070e2e2e943ad80090b264f040568053009200fc032857700523e9469e801880132e94033800300022e940368b35010d00160008003174a1cdc02493c1001e01b2000c00d0006) (ReplayFast.packedGroup 1 0x610006005c5d280010b4a0152001c00d000612ec07c859322f61c44502819b1362008c0eb85830002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29907 : (runProg 6 (evenMask 217) (s29907,get4 s29907 0) p29907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h91 h96 h103 h106 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z734,(R (R Z4990 u32 32) u96 96),Z734,Z734⟩,⟨Z1531,Z5865,Z1531,Z1531⟩,⟨Z2661,Z7302,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z171 68),Z3730,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z6214,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),(R Z7747 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4070 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1135,(R (R Z5520 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u103 Z2057 103),Z6526,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z4464 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1325,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1325,Z1325⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6916 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R u47 Z3230 47)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z780 u14 14),Z5035,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5990,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2698,Z7429,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z213 65),Z3783,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),Z5306,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z6298,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z4204 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1176,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1176,Z1176⟩,⟨(R u121 Z2128 121),Z6608,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z633 78),Z4600,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1373 91),(R (R Z5765 u106 106) u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 Z2407 47),(R Z6991 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3611,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,Z5079,Z879,Z879⟩,⟨(R u65 Z1698 65),Z6066,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2731 53),Z7507,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3835,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1070,(R Z5376 u106 106),Z1070,Z1070⟩,⟨(R u117 Z1917 117),Z6366,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2895⟩,⟨⟨Z493,(R Z4303 u124 124),Z493,Z493⟩,⟨Z1224,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1224,Z1224⟩,⟨(R u47 Z2206 47),(R Z6688 u64 64),(R u47 Z2206 47),(R u47 Z2206 47)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4652 u112 112),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1394,Z5795,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7090,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z914,(R (R Z5126 u32 32) u96 96),Z914,Z914⟩,⟨(R Z1763 u106 106),Z6134,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2750 117),(R Z7642 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1114,Z5408,Z1114,Z1114⟩,⟨(R u103 Z2013 103),Z6442,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z4439 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,(R Z6828 u64 64),Z2242,Z2242⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z710,(R (R Z4908 u32 32) u96 96),Z710,Z710⟩,⟨Z1476,Z5831,Z1476,Z1476⟩,⟨Z2607,Z7192,Z2607,Z2607⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z742,Z5000,Z742,Z742⟩,⟨Z1535,Z5871,Z1535,Z1535⟩,⟨Z2668,(R Z7361 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z175,Z3738,Z175,Z175⟩,⟨(R u4 Z984 4),(R (R Z5241 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z6238,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),(R Z7758 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4098,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1155,(R Z5552 u112 112),Z1155,Z1155⟩,⟨Z2068,Z6548,Z2068,Z2068⟩,(R u121 Z2940 121)⟩,⟨⟨Z618,(R (R Z4468 u32 32) u96 96),Z618,Z618⟩,⟨Z1329,Z5693,Z1329,Z1329⟩,⟨(R u110 Z2326 110),Z6935,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z784 u14 14) u32 32),Z5042,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1595,Z6006,Z1595,Z1595⟩,⟨(R Z2713 u124 124),(R Z7443 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z225,Z3789,Z225,Z225⟩,⟨(R u53 Z1027 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,Z6314,Z1865,Z1865⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z431 65),Z4251,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1180,(R (R Z5596 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2151,Z6630,Z2151,Z2151⟩,(R u57 Z2956 57)⟩,⟨⟨Z644,Z4616,Z644,Z644⟩,⟨(R u91 Z1377 91),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2414 47),(R Z7008 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3629,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,(R Z5085 u124 124),Z888,Z888⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u117 Z2737 117),Z7517,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3841,Z281,Z281⟩,⟨Z1087,(R Z5383 u112 112),Z1087,Z1087⟩,⟨(R Z1945 u46 46),Z6380,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2901⟩,⟨⟨(R Z518 u27 27),Z4374,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1232 u96 96),(R (R Z5623 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2217,Z6734,Z2217,Z2217⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4668 u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1420 u32 32),(R Z5804 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z938 u27 27),(R Z5156 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1788 u39 39),Z6162,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2754 53),Z7662,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1118,Z5414,Z1118,Z1118⟩,⟨(R (R u103 Z2025 103) u111 111),Z6462,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1288,(R (R Z5639 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2254,(R Z6855 u64 64),Z2254,Z2254⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u47 Z714 47),(R (R Z4966 u32 32) u96 96),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1496,(R Z5839 u112 112),Z1496,Z1496⟩,⟨Z2611,Z7200,Z2611,Z2611⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z752,Z5021,Z752,Z752⟩,⟨(R u78 Z1545 78),Z5958,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2675,Z7386,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z186 1),Z3756,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z990 4),(R (R Z5245 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z6262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),Z7782,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4120,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1161,Z5565,Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R Z6568 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z622 u14 14),(R Z4566 u106 106),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1336,(R Z5699 u124 124),Z1336,Z1336⟩,⟨(R u110 Z2382 110),Z6944,(R u110 Z2382 110),(R u110 Z2382 110)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5050,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,(R Z6028 u64 64),Z1599,Z1599⟩,⟨(R Z2717 u124 124),Z7462,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3808,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1056 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6330,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,Z2859⟩,⟨⟨Z456,Z4266,Z456,Z456⟩,⟨Z1195,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1195,Z1195⟩,⟨(R Z2161 u46 46),Z6656,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u78 Z680 78),(R Z4624 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1386 91),(R Z5779 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 Z2459 47),(R Z7030 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z897,(R (R (R Z5117 u32 32) u96 96) u106 106),Z897,Z897⟩,⟨Z1734,Z6102,Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z7567,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z306 u39 39),Z3859,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1098,Z5391,Z1098,Z1098⟩,⟨(R u110 Z1961 110),Z6402,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2905⟩,⟨⟨(R u91 Z531 91),(R (R Z4424 u32 32) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u57 Z1242 57),(R (R Z5627 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6783,Z2230,Z2230⟩,Z3072⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4674,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1447,(R Z5811 u124 124),Z1447,Z1447⟩,⟨Z2580,(R Z7166 u64 64),Z2580,Z2580⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3712,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z948 91),(R Z5165 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u103 Z1797 103),Z6178,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2758 53),(R Z7677 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3883,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1123,(R (R Z5512 u32 32) u96 96),Z1123,Z1123⟩,⟨(R (R u103 Z2029 103) u111 111),Z6486,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4450 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1300,(R (R Z5643 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2264,(R Z6900 u64 64),Z2264,Z2264⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u47 Z718 47),(R (R Z4982 u32 32) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1500,(R (R Z5847 u112 112) u124 124),Z1500,Z1500⟩,⟨Z2634,(R Z7264 u64 64),Z2634,Z2634⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z757 u111 111),Z5027,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1567,Z5974,Z1567,Z1567⟩,⟨Z2680,Z7406,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),Z3776,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),(R (R Z5274 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z6274,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7826 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4142,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1165,Z5583,Z1165,Z1165⟩,⟨(R u121 Z2121 121),Z6582,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z628 78),Z4590,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1340,Z5707,Z1340,Z1340⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6972,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),(R (R Z5060 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,Z6046,Z1680,Z1680⟩,⟨(R u53 Z2725 53),(R Z7478 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3828,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 Z1064 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6350,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z466 u14 14),Z4282,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1207 u32 32),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2195 47),(R Z6672 u64 64),(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z684 78),Z4646,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1390 91),(R Z5785 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7076,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3647,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z905,(R (R Z5121 u32 32) u96 96),Z905,Z905⟩,⟨Z1744,Z6118,Z1744,Z1744⟩,⟨(R u117 Z2745 117),(R Z7587 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u103 Z322 103),Z3866,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨Z1973,Z6418,Z1973,Z1973⟩,Z2909⟩,⟨⟨Z546,(R (R (R Z4432 u32 32) u96 96) u106 106),Z546,Z546⟩,⟨(R u121 Z1268 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),(R Z6805 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3078 u64 64)⟩,⟨⟨Z706,Z4707,Z706,Z706⟩,⟨Z1469,(R Z5822 u112 112),Z1469,Z1469⟩,⟨Z2600,Z7183,Z2600,Z2600⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3725,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u91 Z961 91),(R Z5184 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,Z6202,Z1805,Z1805⟩,⟨(R u53 Z2762 53),(R Z7696 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3935 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1127,(R (R Z5516 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2050,Z6502,Z2050,Z2050⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1311,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1311,Z1311⟩,⟨(R (R Z2290 u106 106) u112 112),Z6907,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u110 Z3200 110)⟩,⟨⟨(R u47 Z723 47),(R (R Z4986 u32 32) u96 96),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1518,(R Z5852 u112 112),Z1518,Z1518⟩,⟨Z2647,Z7278,Z2647,Z2647⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z736,Z4996,Z736,Z736⟩,⟨(R u78 Z1532 78),(R Z5866 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2665,(R Z7306 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z172 68),Z3733,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z978 4),(R (R Z5238 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z6226,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),(R Z7753 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4072 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1137,(R (R Z5544 u106 106) u112 112),Z1137,Z1137⟩,⟨(R u103 Z2059 103),(R Z6530 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2937 121)⟩,⟨⟨Z595,(R (R Z4465 u32 32) u96 96),Z595,Z595⟩,⟨Z1326,(R (R Z5652 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2295,Z6917,Z2295,Z2295⟩,(R u47 Z3231 47)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z781 u14 14) u32 32),(R Z5036 u112 112),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u91 Z1590 91),Z5994,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2699,(R Z7433 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z214 65),Z3784,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1015 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z6302,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z427 65),(R Z4214 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R (R Z5592 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z2131 u106 106),Z6610,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z634 78),Z4602,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1374 91),(R (R Z5768 u106 106) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u47 Z2408 47),Z6996,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,Z5080,Z882,Z882⟩,⟨(R u65 Z1700 65),Z6070,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),Z7510,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z270,Z3837,Z270,Z270⟩,⟨Z1076,(R (R Z5379 u106 106) u124 124),Z1076,Z1076⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,Z2896⟩,⟨⟨(R Z514 u27 27),Z4310,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1229 u96 96),(R (R Z5619 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u47 Z2207 47),(R Z6710 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z689 78),(R Z4655 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1410,(R (R Z5799 u112 112) u124 124),Z1410,Z1410⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3677,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z915,Z5132,Z915,Z915⟩,⟨(R Z1764 u106 106),Z6138,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),Z7647,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1115,(R Z5409 u124 124),Z1115,Z1115⟩,⟨(R u103 Z2016 103),(R Z6446 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z4440 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2243,(R Z6838 u64 64),Z2243,Z2243⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z711,(R (R Z4924 u32 32) u96 96),Z711,Z711⟩,⟨Z1485,Z5834,Z1485,Z1485⟩,⟨Z2608,Z7193,Z2608,Z2608⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z743,(R Z5012 u106 106),Z743,Z743⟩,⟨(R u78 Z1536 78),(R Z5872 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2669,(R Z7369 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z176 1),Z3739,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z986 4),(R (R Z5242 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z6242,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R Z7762 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,Z4104,Z387,Z387⟩,⟨Z1157,Z5553,Z1157,Z1157⟩,⟨Z2072,Z6550,Z2072,Z2072⟩,(R u121 Z2941 121)⟩,⟨⟨Z619,(R Z4556 u106 106),Z619,Z619⟩,⟨Z1330,Z5694,Z1330,Z1330⟩,⟨(R u110 Z2328 110),Z6936,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z785 78),Z5043,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u91 Z1596 91),Z6010,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2714 u124 124),Z7447,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z228,Z3801,Z228,Z228⟩,⟨(R u53 Z1032 53),(R (R Z5344 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨Z436,(R (R Z4262 u32 32) u96 96),Z436,Z436⟩,⟨Z1181,(R (R Z5597 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z2157 u46 46),Z6634,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2977 121)⟩,⟨⟨Z645,Z4618,Z645,Z645⟩,⟨(R u91 Z1379 91),(R Z5774 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2417 47),(R Z7015 u64 64),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3632,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z891,Z5087,Z891,Z891⟩,⟨Z1724,Z6094,Z1724,Z1724⟩,⟨(R u117 Z2738 117),(R Z7521 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z302,Z3854,Z302,Z302⟩,⟨Z1088,(R Z5387 u124 124),Z1088,Z1088⟩,⟨(R Z1948 u46 46),Z6382,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2902⟩,⟨⟨(R u91 Z522 91),(R Z4382 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1233 u96 96),(R (R Z5624 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2219,(R Z6747 u64 64),Z2219,Z2219⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4670 u112 112),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u91 Z1422 91),Z5806,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2560,Z7132,Z2560,Z2560⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z940,Z5157,Z940,Z940⟩,⟨Z1789,(R Z6166 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2755 53),(R Z7666 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1119,(R Z5416 u124 124),Z1119,Z1119⟩,⟨(R u103 Z2026 103),Z6466,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1291,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1291,Z1291⟩,⟨Z2258,Z6869,Z2258,Z2258⟩,Z3158⟩,⟨⟨(R u47 Z715 47),Z4978,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1497,(R Z5843 u112 112),Z1497,Z1497⟩,⟨Z2613,(R Z7201 u64 64),Z2613,Z2613⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z753 u111 111),(R Z5022 u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u78 Z1546 78),Z5962,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2677,(R Z7387 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z192 1),Z3762,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z999 68),(R (R Z5246 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z6266,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),(R Z7790 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4127,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1162,(R (R Z5569 u112 112) u124 124),Z1162,Z1162⟩,⟨(R u57 Z2089 57),Z6570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z623 u14 14),(R (R Z4578 u106 106) u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1337,Z5701,Z1337,Z1337⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6945 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z5051 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),Z6030,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2718 u124 124),(R Z7467 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z251,Z3823,Z251,Z251⟩,⟨(R u117 Z1058 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z6342,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2865⟩,⟨⟨(R Z461 u14 14),(R Z4274 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1203 u32 32),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2162 u46 46),Z6666,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z681 78),Z4626,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1387 91),(R (R Z5780 u106 106) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2461 47),(R Z7036 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z899,(R (R Z5118 u32 32) u96 96),Z899,Z899⟩,⟨Z1735,Z6106,Z1735,Z1735⟩,⟨(R u117 Z2742 117),Z7576,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z307 u39 39),Z3860,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1101,Z5396,Z1101,Z1101⟩,⟨Z1963,Z6406,Z1963,Z1963⟩,Z2906⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u57 Z1244 57),(R (R Z5628 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2235,(R Z6792 u64 64),Z2235,Z2235⟩,(R Z3073 u64 64)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4683 u124 124),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1450,Z5813,Z1450,Z1450⟩,⟨Z2581,Z7173,Z2581,Z2581⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3713,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u91 Z952 91),Z5171,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨(R u53 Z2759 53),(R Z7681 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3884,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1124,(R (R Z5513 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2030,(R Z6490 u64 64),Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4452 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1302,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1302,Z1302⟩,⟨Z2266,Z6901,Z2266,Z2266⟩,(R Z3183 u46 46)⟩,⟨⟨Z719,(R (R Z4983 u32 32) u96 96),Z719,Z719⟩,⟨Z1505,(R Z5849 u112 112),Z1505,Z1505⟩,⟨Z2635,Z7267,Z2635,Z2635⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,Z5028,Z758,Z758⟩,⟨Z1568,Z5978,Z1568,Z1568⟩,⟨Z2681,Z7413,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),Z3778,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1008 68),Z5277,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z6286,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),(R Z7836 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4166,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1166,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1166,Z1166⟩,⟨(R u121 Z2123 121),Z6594,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z629 78),(R Z4594 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1368 91),(R Z5755 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u47 Z2402 47),Z6977,(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3601,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,(R (R Z5075 u32 32) u96 96),Z859,Z859⟩,⟨(R u65 Z1689 65),Z6050,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),(R Z7482 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3829,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1065 117),Z5362,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6354,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z472 78),(R Z4286 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1208 u32 32),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2196 47),Z6682,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4648,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 Z1391 91),(R (R Z5787 u106 106) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2507,Z7077,Z2507,Z2507⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3649,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z908,(R (R Z5122 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1760 u106 106),Z6122,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2747 117),(R Z7596 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3868,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1108,Z5404,Z1108,Z1108⟩,⟨(R u103 Z2004 103),Z6422,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2910⟩,⟨⟨(R u4 Z548 4),(R (R Z4434 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R Z6817 u64 64),Z2239,Z2239⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z707,Z4708,Z707,Z707⟩,⟨Z1471,(R Z5825 u124 124),Z1471,Z1471⟩,⟨Z2601,(R Z7187 u64 64),Z2601,Z2601⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z966,(R (R Z5195 u32 32) u96 96),Z966,Z966⟩,⟨(R u103 Z1808 103),Z6206,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2763 53),Z7718,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3939,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1128,(R (R Z5517 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z2052 u39 39),Z6506,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1313,(R (R Z5648 u32 32) u96 96),Z1313,Z1313⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6908,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u47 Z724 47),(R (R Z4987 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5854 u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2649,(R Z7286 u64 64),Z2649,Z2649⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z737,Z4997,Z737,Z737⟩,⟨Z1533,Z5868,Z1533,Z1533⟩,⟨Z2666,Z7338,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3735,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z980 4),(R (R Z5239 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R Z6230 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z7754,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4092,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1146,(R Z5550 u106 106),Z1146,Z1146⟩,⟨(R u103 Z2062 103),Z6538,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2938 121)⟩,⟨⟨Z599,(R (R Z4466 u32 32) u96 96),Z599,Z599⟩,⟨Z1327,Z5682,Z1327,Z1327⟩,⟨(R u47 Z2310 47),Z6923,(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z782 u14 14) u32 32),(R (R Z5039 u112 112) u124 124),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u91 Z1591 91),Z5998,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2704,Z7438,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z218 65),Z3786,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),Z6306,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z428 65),Z4220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1178,(R (R Z5593 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2138,Z6622,Z2138,Z2138⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z635 78),Z4604,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1375 91),(R (R Z5769 u106 106) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2411 47),Z6999,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3327⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨Z885,(R Z5081 u112 112),Z885,Z885⟩,⟨(R u65 Z1703 65),Z6074,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2735 53),(R Z7511 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3839,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1079,(R Z5381 u106 106),Z1079,Z1079⟩,⟨Z1937,Z6374,Z1937,Z1937⟩,Z2897⟩,⟨⟨Z515,(R (R Z4370 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1230 u96 96),(R (R Z5621 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u47 Z2208 47),Z6721,(R u47 Z2208 47),(R u47 Z2208 47)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4659 u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5801 u112 112),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3689,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z916,(R Z5148 u106 106),Z916,Z916⟩,⟨Z1765,Z6146,Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R Z7651 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1116,Z5411,Z1116,Z1116⟩,⟨(R u103 Z2022 103),Z6450,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z6843,Z2245,Z2245⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u47 Z712 47),Z4936,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1487,(R Z5835 u124 124),Z1487,Z1487⟩,⟨Z2609,Z7196,Z2609,Z2609⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z745,(R (R Z5014 u106 106) u112 112),Z745,Z745⟩,⟨(R u78 Z1543 78),Z5947,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2670,(R Z7376 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z180 1),Z3741,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z987 4),(R (R Z5243 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z6254,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),(R Z7768 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4114,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1158,Z5558,Z1158,Z1158⟩,⟨(R Z2082 u112 112),Z6562,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z620 u14 14),(R (R Z4562 u106 106) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1334,(R Z5695 u124 124),Z1334,Z1334⟩,⟨(R u110 Z2330 110),Z6937,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z786 78),(R Z5048 u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u91 Z1597 91),Z6022,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2715,Z7448,Z2715,Z2715⟩⟩,⟨⟨Z244,Z3803,Z244,Z244⟩,⟨(R u53 Z1038 53),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z6322,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2847 117)⟩,⟨⟨Z440,(R (R Z4263 u32 32) u96 96),Z440,Z440⟩,⟨Z1182,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨(R Z2158 u46 46),Z6646,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 Z2979 121)⟩,⟨⟨Z651,Z4619,Z651,Z651⟩,⟨(R u91 Z1381 91),(R Z5775 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2420 47),(R Z7021 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3635,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z892,(R (R Z5102 u32 32) u96 96),Z892,Z892⟩,⟨Z1726,(R Z6098 u64 64),Z1726,Z1726⟩,⟨(R u117 Z2739 117),Z7526,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z303 u39 39),Z3856,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1090,Z5389,Z1090,Z1090⟩,⟨(R Z1949 u46 46),Z6394,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2903⟩,⟨⟨Z526,Z4418,Z526,Z526⟩,⟨(R Z1234 u96 96),(R (R (R Z5625 u32 32) u96 96) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2223,(R Z6763 u64 64),Z2223,Z2223⟩,Z3060⟩,⟨⟨(R u78 Z695 78),(R Z4671 u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1423 91),(R Z5808 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2573,(R Z7136 u64 64),Z2573,Z2573⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z941 u27 27),(R Z5158 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1790 u39 39),Z6170,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2756 53),(R Z7672 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1121,(R (R Z5509 u32 32) u96 96),Z1121,Z1121⟩,⟨(R (R u103 Z2027 103) u111 111),Z6470,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4446 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1294,(R (R Z5641 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2259,(R Z6873 u64 64),Z2259,Z2259⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z716,(R (R Z4979 u32 32) u96 96),Z716,Z716⟩,⟨Z1498,(R (R Z5844 u112 112) u124 124),Z1498,Z1498⟩,⟨Z2621,(R Z7237 u64 64),Z2621,Z2621⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z754 u111 111),Z5023,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1548 u96 96),Z5966,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2678,(R Z7391 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z193 1),Z3763,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u68 Z1002 68),(R Z5268 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z6270,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),Z7803,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4138 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1163,(R Z5571 u112 112),Z1163,Z1163⟩,⟨(R u57 Z2093 57),Z6578,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2946⟩,⟨⟨(R u78 Z626 78),(R (R Z4579 u106 106) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1338,(R Z5702 u124 124),Z1338,Z1338⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6958 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z843 65),Z5053,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨(R u53 Z2721 53),Z7474,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3826,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1059 117),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z6346 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878⟩,⟨⟨(R Z462 u14 14),(R Z4275 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1205,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1205,Z1205⟩,⟨Z2189,Z6668,Z2189,Z2189⟩,(R u57 Z3001 57)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4628,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1388 91),(R Z5782 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2463 47),Z7063,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z901,(R (R Z5119 u32 32) u96 96),Z901,Z901⟩,⟨Z1738,Z6110,Z1738,Z1738⟩,⟨(R u117 Z2743 117),(R Z7577 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u103 Z316 103),Z3861,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1103,(R Z5397 u112 112),Z1103,Z1103⟩,⟨(R u110 Z1965 110),Z6410,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2907⟩,⟨⟨(R u91 Z538 91),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u57 Z1254 57),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2236 u111 111),Z6795,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z699 78),Z4705,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1453,(R Z5814 u124 124),Z1453,Z1453⟩,⟨Z2582,Z7176,Z2582,Z2582⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3715,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u91 Z954 91),(R Z5177 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u103 Z1802 103),Z6186,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2760 53),(R Z7687 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1125,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1125,Z1125⟩,⟨Z2044,(R Z6492 u64 64),Z2044,Z2044⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4454 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1305,(R (R Z5645 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2267,Z6902,Z2267,Z2267⟩,(R u110 Z3196 110)⟩,⟨⟨(R u47 Z720 47),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1507,(R (R Z5850 u112 112) u124 124),Z1507,Z1507⟩,⟨Z2639,(R Z7271 u64 64),Z2639,Z2639⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z767,(R Z5029 u112 112),Z767,Z767⟩,⟨Z1569,Z5982,Z1569,Z1569⟩,⟨Z2683,Z7424,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z208 65),Z3780,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),(R Z5282 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z6290 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2833 117),(R Z7848 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4175,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1169,(R (R Z5589 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z631 78),(R Z4595 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1370 91),(R Z5756 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u47 Z2404 47),(R Z6981 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3602,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,Z5076,Z864,Z864⟩,⟨(R u65 Z1692 65),Z6054,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2728 53),Z7501,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z264,Z3830,Z264,Z264⟩,⟨(R u117 Z1067 117),(R Z5373 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6358,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2891⟩,⟨⟨(R u78 Z478 78),Z4291,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1212,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1212,Z1212⟩,⟨Z2198,(R Z6685 u64 64),Z2198,Z2198⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z686 78),(R Z4650 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1392 91),(R Z5788 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7081 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z911,(R (R (R Z5124 u32 32) u96 96) u124 124),Z911,Z911⟩,⟨Z1761,Z6126,Z1761,Z1761⟩,⟨(R u117 Z2748 117),(R Z7626 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u103 Z327 103),Z3873,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1110,(R Z5405 u124 124),Z1110,Z1110⟩,⟨(R u103 Z2007 103),Z6426,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2911⟩,⟨⟨(R u4 Z551 4),(R (R Z4436 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),Z6819,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z708,Z4730,Z708,Z708⟩,⟨Z1472,Z5826,Z1472,Z1472⟩,⟨Z2602,Z7190,Z2602,Z2602⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3727,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z970,(R (R Z5222 u32 32) u96 96),Z970,Z970⟩,⟨Z1815,Z6210,Z1815,Z1815⟩,⟨(R u117 Z2780 117),(R Z7740 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3963 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1129,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨(R Z2055 u39 39),Z6510,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1316,(R (R Z5649 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2292 u106 106) u124 124),Z6912,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3206⟩,⟨⟨Z732,(R (R (R Z4988 u32 32) u96 96) u124 124),Z732,Z732⟩,⟨(R Z1525 u14 14),(R Z5857 u124 124),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2658,Z7295,Z2658,Z2658⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z739,(R Z4999 u124 124),Z739,Z739⟩,⟨(R u78 Z1534 78),(R Z5869 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2667,(R Z7342 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z174 68),Z3737,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z6234,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z7757,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4096 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1151,Z5551,Z1151,Z1151⟩,⟨(R u103 Z2066 103),Z6546,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2939 121)⟩,⟨⟨Z615,(R (R Z4467 u32 32) u96 96),Z615,Z615⟩,⟨Z1328,(R (R Z5690 u112 112) u124 124),Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z6931 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z783 u32 32),(R Z5041 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u91 Z1592 91),Z6002,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2705,Z7439,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1018,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1018,Z1018⟩,⟨(R u68 Z1864 68),Z6310,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u65 Z430 65),Z4250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1179,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1179,Z1179⟩,⟨Z2145,(R Z6626 u64 64),Z2145,Z2145⟩,(R u57 Z2955 57)⟩,⟨⟨Z641,(R Z4612 u124 124),Z641,Z641⟩,⟨(R u91 Z1376 91),(R (R Z5770 u106 106) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u47 Z2413 47),(R Z7000 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3621,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,Z5083,Z887,Z887⟩,⟨Z1706,Z6078,Z1706,Z1706⟩,⟨(R u53 Z2736 53),Z7512,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z277,Z3840,Z277,Z277⟩,⟨Z1084,Z5382,Z1084,Z1084⟩,⟨Z1943,Z6378,Z1943,Z1943⟩,Z2899⟩,⟨⟨(R Z517 u27 27),(R (R Z4372 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1231,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1231,Z1231⟩,⟨Z2213,(R Z6730 u64 64),Z2213,Z2213⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z692 78),(R (R Z4663 u112 112) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5802,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7123,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z917,(R (R Z5150 u106 106) u112 112),Z917,Z917⟩,⟨(R Z1787 u39 39),Z6150,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2753,(R Z7659 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1117,(R Z5412 u124 124),Z1117,Z1117⟩,⟨(R (R u103 Z2024 103) u111 111),Z6454,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1280 121),(R (R Z5638 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z6847 u64 64),Z2248,Z2248⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z713,(R (R Z4939 u32 32) u96 96),Z713,Z713⟩,⟨Z1495,(R Z5838 u112 112),Z1495,Z1495⟩,⟨Z2610,Z7197,Z2610,Z2610⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z748,(R (R Z5018 u106 106) u124 124),Z748,Z748⟩,⟨Z1544,Z5954,Z1544,Z1544⟩,⟨Z2671,Z7383,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z181 1),Z3750,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z6258,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R Z7775 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1160,(R Z5559 u112 112),Z1160,Z1160⟩,⟨Z2083,(R Z6566 u64 64),Z2083,Z2083⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z621 u14 14),(R (R Z4563 u106 106) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1335,Z5698,Z1335,Z1335⟩,⟨(R Z2347 u111 111),Z6941,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5049,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u91 Z1598 91),(R Z6026 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2716 u124 124),(R Z7452 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3806,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1053 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1891 53),Z6326,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z450,(R (R Z4264 u32 32) u96 96),Z450,Z450⟩,⟨Z1186,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1186,Z1186⟩,⟨(R Z2159 u46 46),Z6654,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z679 78),(R Z4622 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1384 91),(R (R Z5776 u106 106) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 (R Z2426 u39 39) 47),(R Z7026 u64 64),(R u47 (R Z2426 u39 39) 47),(R u47 (R Z2426 u39 39) 47)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z895,(R (R Z5115 u32 32) u96 96),Z895,Z895⟩,⟨Z1729,(R Z6100 u64 64),Z1729,Z1729⟩,⟨(R u117 Z2740 117),(R Z7530 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3858,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1093,(R Z5390 u112 112),Z1093,Z1093⟩,⟨Z1951,(R Z6398 u64 64),Z1951,Z1951⟩,Z2904⟩,⟨⟨(R u91 Z529 91),(R (R Z4422 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1235,(R (R Z5626 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2224,(R Z6778 u64 64),Z2224,Z2224⟩,Z3061⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4672 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5810,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2576,Z7161,Z2576,Z2576⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3710,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z942 u27 27),Z5164,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z1796 103),Z6174,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2757 53),Z7673,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1122,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1122,Z1122⟩,⟨(R (R u103 Z2028 103) u111 111),Z6474,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4448 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1299,(R (R Z5642 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2261,(R Z6877 u64 64),Z2261,Z2261⟩,(R Z3180 u64 64)⟩,⟨⟨Z717,(R (R (R Z4981 u32 32) u96 96) u106 106),Z717,Z717⟩,⟨Z1499,(R Z5846 u112 112),Z1499,Z1499⟩,⟨Z2623,(R Z7256 u64 64),Z2623,Z2623⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z756 u111 111),(R Z5026 u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨Z2679,Z7405,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),Z3775,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),(R (R Z5270 u106 106) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z6272,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R Z7811 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4140 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1164,Z5575,Z1164,Z1164⟩,⟨(R u57 Z2095 57),Z6580,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z627 78),(R Z4586 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1339,Z5704,Z1339,Z1339⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6970 u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),(R Z5054 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),Z7477,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3827,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1062 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R Z6348 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2880 u64 64)⟩,⟨⟨Z464,Z4278,Z464,Z464⟩,⟨(R Z1206 u32 32),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u47 Z2194 47),(R Z6670 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z683 78),Z4644,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1389 91),(R (R Z5783 u106 106) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2472,Z7071,Z2472,Z2472⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3645,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z903,(R (R (R Z5120 u32 32) u96 96) u112 112),Z903,Z903⟩,⟨Z1741,Z6114,Z1741,Z1741⟩,⟨(R u117 Z2744 117),Z7586,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z321,Z3862,Z321,Z321⟩,⟨Z1104,(R Z5402 u112 112),Z1104,Z1104⟩,⟨(R u110 Z1968 110),Z6414,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2908⟩,⟨⟨Z541,(R (R (R Z4431 u32 32) u96 96) u106 106),Z541,Z541⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5630 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2237 u111 111),Z6801,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3075 u64 64)⟩,⟨⟨Z705,Z4706,Z705,Z705⟩,⟨Z1459,(R Z5815 u124 124),Z1459,Z1459⟩,⟨Z2585,Z7179,Z2585,Z2585⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u91 Z958 91),Z5183,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1803 103),Z6194,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2761 53),Z7692,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1126,(R (R Z5515 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2046,Z6494,Z2046,Z2046⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z4456 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1310,(R (R Z5646 u32 32) u96 96),Z1310,Z1310⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6906,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R u110 Z3198 110)⟩,⟨⟨Z722,(R (R Z4985 u32 32) u96 96),Z722,Z722⟩,⟨Z1509,(R (R Z5851 u112 112) u124 124),Z1509,Z1509⟩,⟨Z2646,(R Z7277 u64 64),Z2646,Z2646⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z5030,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1573,Z5986,Z1573,Z1573⟩,⟨Z2693,Z7428,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z212 65),Z3782,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),Z5284,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),Z6294,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z4202 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1172,(R (R Z5590 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z632 78),Z4598,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1372 91),(R Z5760 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2405 47),Z6982,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3603,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z873,(R Z5078 u106 106),Z873,Z873⟩,⟨(R u65 Z1694 65),Z6062,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2729 53),Z7502,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3833,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u117 Z1069 117),(R (R Z5375 u106 106) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z6362,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2893⟩,⟨⟨(R Z490 u106 106),Z4295,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1221,(R (R Z5617 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u47 Z2200 47),(R Z6686 u64 64),(R u47 Z2200 47),(R u47 Z2200 47)⟩,(R Z3024 u27 27)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4651 u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1393 91),(R Z5789 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7083,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z913,(R (R Z5125 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1762 u106 106),Z6130,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2749 117),Z7641,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨Z1113,Z5407,Z1113,Z1113⟩,⟨(R u103 Z2010 103),Z6430,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z4438 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2241 u111 111),Z6824,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u47 Z709 47),Z4731,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1473,Z5830,Z1473,Z1473⟩,⟨Z2606,Z7191,Z2606,Z2606⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z973 4),(R (R Z5235 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R u117 Z2781 117),Z7746,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4058,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1134,(R (R Z5519 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2056,Z6514,Z2056,Z2056⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z4462 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1317,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1317,Z1317⟩,⟨(R (R Z2293 u112 112) u124 124),Z6915,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3211⟩,⟨⟨Z733,(R (R Z4989 u32 32) u96 96),Z733,Z733⟩,⟨(R (R Z1526 u14 14) u32 32),Z5862,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2660,Z7298,Z2660,Z2660⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29907 ok29907)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s18921 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135039056419192944) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 107761535320076) (lf 103915460010125) (lf 103915460010125)) (lf 103367511405016791359471638) (lf 17114800369)) (node (node (lf 7453250302387237781643) (lf 12080037940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447603) (lf 104463537258516) (lf 103916265447603) (lf 103916265447603)) (lf 66528037642341) (lf 3473723)) (node (node (lf 5972893719) (lf 125358016593996) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 855780690384781344) (lf 8389107757) (lf 8389107757)) (lf 8523751535) (lf 3375485)) (node (node (lf 125906229502117) (lf 124804099473422) (lf 125906229502117) (lf 125906229502117)) (lf 6107537483) (lf 16712114405) (lf 12483338298))) (node (node (node (lf 1597587) (lf 14630469662) (lf 1597587) (lf 1597587)) (node (lf 97318524510351) (lf 675618014800035854) (lf 97318524510351) (lf 97318524510351)) (lf 1558312547387064346) (lf 3211529)) (node (node (lf 1187857) (lf 8043708256622689763380) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 846759197344530454) (lf 34638441930791) (lf 34638441930791)) (lf 9150666052579047833768) (lf 3424597)) (node (node (lf 50029859659787) (lf 16107044948) (lf 50029859659787) (lf 50029859659787)) (node (lf 69823216672815) (lf 5906235424) (lf 69823216672815) (lf 69823216672815)) (lf 17114718383) (lf 245765)) (node (node (lf 3288670245) (lf 2056224) (lf 3288670245) (lf 3288670245)) (lf 12249124497688531386380) (lf 7986667575) (lf 1089620))) (node (node (node (lf 1171591) (lf 1026915279751790636) (lf 1171591) (lf 1171591)) (node (lf 62125695688749) (lf 7010555459613533536270) (lf 62125695688749) (lf 62125695688749)) (lf 139652608213198) (lf 3178785)) (node (node (lf 3422724115) (lf 16107044918) (lf 3422724115) (lf 3422724115)) (node (lf 1116994424494424216) (lf 103364159832086) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1941707) (lf 3539291)) (node (node (lf 4093911053) (lf 126459138850916) (lf 4093911053) (lf 4093911053)) (node (lf 1613893) (lf 8560081975002093977638) (lf 1613893) (lf 1613893)) (lf 958515) (lf 95666437783598)) (node (node (lf 3154485291) (lf 15235317828) (lf 3154485291) (lf 3154485291)) (lf 13893165199) (lf 16712114409) (lf 16107233392))) (node (node (node (lf 1384601) (lf 9372080991117006307372) (lf 1384601) (lf 1384601)) (node (lf 3557187619) (lf 6789077440436839301140) (lf 3557187619) (lf 3557187619)) (lf 8707908163813707907236) (lf 3227955)) (node (node (lf 98966046916740) (lf 136351925076026) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276699) (lf 792718202181648410) (lf 105015911276699) (lf 105015911276699)) (lf 7315693613) (lf 3457393)) (node (node (lf 10551816850382935736334) (lf 8486484170782192386124) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8486430125394151096454) (lf 127555966140476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056403) (lf 102263507337270)) (node (node (lf 24741897609229) (lf 7010438364923710062604) (lf 24741897609229) (lf 24741897609229)) (lf 14698569923) (lf 14020088513050675347516) (lf 1117004866700378188)))) (node (node (node (node (lf 548899) (lf 11543085086) (lf 548899) (lf 548899)) (node (lf 8707709976289488486564) (lf 127552744914956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430036119) (lf 2072825)) (node (node (lf 918813498284261508) (lf 9371783757939645825076) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447573) (lf 9932832788) (lf 103916265447573) (lf 103916265447573)) (lf 108807751488355205487591464) (lf 3547567)) (node (node (lf 3825475609) (lf 139651667968076) (lf 3825475609) (lf 3825475609)) (node (lf 139100905971885) (lf 101160438923296) (lf 139100905971885) (lf 139100905971885)) (lf 7449927759) (lf 3473789)) (node (node (lf 1368103) (lf 1044959917650018318) (lf 1368103) (lf 1368103)) (lf 14698520779) (lf 16443547829) (lf 963872583764852794))) (node (node (node (lf 106501) (lf 16643981342) (lf 106501) (lf 106501)) (node (lf 131404458762415) (lf 6789095451536813932558) (lf 131404458762415) (lf 131404458762415)) (lf 14698569883) (lf 3326217)) (node (node (lf 5435957263) (lf 1144013269855010868) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 82469277925398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 893003) (lf 3359063)) (node (node (lf 102264984453258) (lf 119861129461846) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044462) (lf 127550328864800) (lf 139650796044462) (lf 139650796044462)) (lf 62129454063665) (lf 94566925910060)) (node (node (lf 7046832169) (lf 1044959919126413348) (lf 7046832169) (lf 7046832169)) (lf 130305886822541) (lf 17114783975) (lf 14362386518))) (node (node (node (lf 79791760605869320014184452) (lf 113261241024556) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 7010591488410552565774) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1892579) (lf 3309861)) (node (node (lf 10403094675) (lf 1144027563506122806) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 108861718052886) (lf 34638576115755) (lf 34638576115755)) (lf 1958059) (lf 3391845)) (node (node (lf 1279055281669701644) (lf 139653278580836) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 55531042086981) (lf 101166881374256) (lf 55531042086981) (lf 55531042086981)) (lf 811059) (lf 918833288956182580)) (node (node (lf 3959808043) (lf 127558583386192) (lf 3959808043) (lf 3959808043)) (lf 62127843434513) (lf 1024123) (lf 16644104312))) (node (node (node (lf 1138699) (lf 112161863598126) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 84672327663636) (lf 12148170915) (lf 12148170915)) (lf 108203214782563847118798918) (lf 3424565)) (node (node (lf 84022336846697872777953286) (lf 8412643141396086767674) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150619963546) (lf 7010609509406131847194) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16175177957) (lf 3424627)) (node (node (lf 3422855203) (lf 9298140911126400680014) (lf 3422855203) (lf 3422855203)) (node (lf 4899528773) (lf 13288276038) (lf 4899528773) (lf 4899528773)) (lf 9224480056518695862450) (lf 113258623778870)) (node (node (lf 90673421238059478307651620) (lf 9395503116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933972369429) (lf 1720444884832141422) (lf 131950321729620)))) (node (node (node (node (lf 1335429) (lf 12080021534) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488437388) (lf 81373390077966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48934106603545) (lf 3162371)) (node (node (lf 81604190059559036492267526) (lf 117659824472116) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 6789095455934860443670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 136904835915977) (lf 3440973)) (node (node (lf 12416393367) (lf 126457662455886) (lf 12416393367) (lf 12416393367)) (node (lf 138551150149804) (lf 103359462211616) (lf 138551150149804) (lf 138551150149804)) (lf 7449731119) (lf 3383707)) (node (node (lf 127005338427555) (lf 15234940950) (lf 127005338427555) (lf 127005338427555)) (lf 13893197963) (lf 8121147495) (lf 1116994971095728186))) (node (node (node (lf 1155205) (lf 981902372551442462) (lf 1155205) (lf 1155205)) (node (lf 131404458745999) (lf 792711602964267022) (lf 131404458745999) (lf 131404458745999)) (lf 1794255) (lf 3326223)) (node (node (lf 3288604689) (lf 1144016568389681206) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136281) (lf 96767089967126) (lf 66524279136281) (lf 66524279136281)) (lf 909387) (lf 3227993)) (node (node (lf 2214813717) (lf 138552827412566) (lf 2214813717) (lf 2214813717)) (node (lf 4765294659) (lf 7010555471708161441828) (lf 4765294659) (lf 4765294659)) (lf 16175194345) (lf 1026915281966759980)) (node (node (lf 12416524455) (lf 16845766704) (lf 12416524455) (lf 12416524455)) (lf 129756131049612) (lf 66528440164409) (lf 14630838362))) (node (node (node (lf 1646727) (lf 125355869110316) (lf 1646727) (lf 1646727)) (node (lf 1080961229026328744) (lf 103363622961166) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 57731139018789) (lf 3440941)) (node (node (lf 12013723795) (lf 112162668904506) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 828746997589868570) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9224444023323630321834) (lf 3359079)) (node (node (lf 18144022421519) (lf 139653412798566) (lf 18144022421519) (lf 18144022421519)) (node (lf 1026932878448541828) (lf 127555160834096) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056437) (lf 981883683739484212)) (node (node (lf 12550774955) (lf 15571116136) (lf 12550774955) (lf 12550774955)) (lf 12396716465226405969936) (lf 2072827) (lf 17046683653))) (node (node (node (lf 10403029131) (lf 119858445107246) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 9932374036) (lf 1482805) (lf 1482805)) (lf 9076870068535266394278) (lf 3473719)) (node (node (lf 963853893275631750) (lf 9371927876426256826426) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124085) (lf 108861986488346) (lf 4094124085) (lf 4094124085)) (lf 16980484325) (lf 3252619)) (node (node (lf 29140078338083) (lf 9372081014206750490710) (lf 29140078338083) (lf 29140078338083)) (lf 5973286981) (lf 8121131093) (lf 125351036895237)) (node (node (lf 103915460059301) (lf 7010510422517748121612) (lf 103915460059301) (lf 103915460059301)) (lf 12544308436063486623764) (lf 14093884496544902529086) (lf 1117012563281772634)))) (node (node (node (node (lf 1204363) (lf 13690830878) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 6493929531958414721038) (lf 26941189316623) (lf 26941189316623)) (lf 12691900403601495359512) (lf 3449251)) (node (node (lf 927820697673220230) (lf 136351522422836) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 84672461881366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9150666052579048063176) (lf 3293521)) (node (node (lf 2080595987) (lf 139651802185806) (lf 2080595987) (lf 2080595987)) (node (lf 69823216705591) (lf 12751192096) (lf 69823216705591) (lf 69823216705591)) (lf 16175194287) (lf 3506559)) (node (node (lf 2751782949) (lf 16845586458) (lf 2751782949) (lf 2751782949)) (lf 42336231399437) (lf 8523800663) (lf 13825064965))) (node (node (node (lf 122887) (lf 1144052852273938462) (lf 122887) (lf 122887)) (node (lf 8781505959783715651726) (lf 78070694543374) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 2089167) (lf 3326231)) (node (node (lf 11879456911) (lf 14362001462) (lf 11879456911) (lf 11879456911)) (node (lf 136901614280857) (lf 828744800714293270) (lf 136901614280857) (lf 136901614280857)) (lf 614443) (lf 3391835)) (node (node (lf 4093861909) (lf 131956025983066) (lf 4093861909) (lf 4093861909)) (node (lf 14161584323) (lf 7231952429390097743908) (lf 14161584323) (lf 14161584323)) (lf 16175145137) (lf 11677319173)) (node (node (lf 15637749925) (lf 15235219512) (lf 15637749925) (lf 15637749925)) (lf 44535523106831) (lf 13872496543863466033208) (lf 15436128358))) (node (node (node (lf 1646725) (lf 139649520484396) (lf 1646725) (lf 1646725)) (node (lf 1080961228892078224) (lf 108861181181966) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 130307766132901) (lf 3244337)) (node (node (lf 5704687637) (lf 119859250413626) (lf 5704687637) (lf 5704687637)) (node (lf 105016045559963) (lf 10335027226) (lf 105016045559963) (lf 105016045559963)) (lf 7584194637) (lf 3457387)) (node (node (lf 34636696870935) (lf 138555109113976) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217785703672605851654) (lf 12348751928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023651) (lf 1116991672560844852)) (node (node (lf 12550758563) (lf 78074720927756) (lf 12550758563) (lf 12550758563)) (lf 6107619411) (lf 2072701) (lf 112159112200268))) (node (node (node (lf 11476787339) (lf 139649654702126) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 7231952420594004721684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1908841) (lf 3309881)) (node (node (lf 1253401) (lf 113263388508236) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 11006148640) (lf 8389107771) (lf 8389107771)) (lf 16980484269) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 9372081028500401651824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13490512069) (lf 8389566517) (lf 136348368306230)) (node (node (lf 130304007577765) (lf 7231952416195958210572) (lf 130304007577765) (lf 130304007577765)) (lf 48934106587159) (lf 2089151) (lf 1144039658604183652))))) (node (node (node (node (node (lf 548869) (lf 1135043454465704056) (lf 548869) (lf 548869)) (node (lf 130304812884133) (lf 108861046964236) (lf 130304812884133) (lf 130304812884133)) (lf 14430134471) (lf 2089209)) (node (node (lf 1155085) (lf 927840484519755828) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 107762072190996) (lf 101716973740181) (lf 101716973740181)) (lf 62129454227529) (lf 3506491)) (node (node (lf 2214797333) (lf 131955086458956) (lf 2214797333) (lf 2214797333)) (node (lf 103916399665325) (lf 96762392346656) (lf 103916399665325) (lf 103916399665325)) (lf 7584211023) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 78071970005006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6107553867) (lf 16712114357) (lf 918836587491065914))) (node (node (node (lf 1597603) (lf 15301640222) (lf 1597603) (lf 1597603)) (node (lf 105015240155303) (lf 82472901722126) (lf 105015240155303) (lf 105015240155303)) (lf 1558312547386998810) (lf 3227913)) (node (node (lf 1140973581) (lf 8855364995867386429492) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 855766396733489174) (lf 34638441930775) (lf 34638441930775)) (lf 9150666052578913616040) (lf 3473749)) (node (node (lf 50031738740763) (lf 16643981396) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 655392) (lf 69823216672799) (lf 69823216672799)) (lf 16040714415) (lf 1089566)) (node (node (lf 3825541157) (lf 1022408385884373028) (lf 3825541157) (lf 3825541157)) (lf 12249124496039062568972) (lf 17114800375) (lf 688135))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (node (lf 62125695672361) (lf 792711605111881742) (lf 62125695672361) (lf 62125695672361)) (lf 827491) (lf 3244321)) (node (node (lf 1812127763) (lf 16643981366) (lf 1812127763) (lf 1812127763)) (node (lf 136351858360472) (lf 855766397941694486) (lf 136351858360472) (lf 136351858360472)) (lf 1941675) (lf 3318163)) (node (node (lf 4093812749) (lf 131956697071716) (lf 4093812749) (lf 4093812749)) (node (lf 55531042021443) (lf 7231952430489609371686) (lf 55531042021443) (lf 55531042021443)) (lf 974947) (lf 98964972421172)) (node (node (lf 3020251171) (lf 15235334214) (lf 3020251171) (lf 3020251171)) (lf 16040714383) (lf 16712114361) (lf 16643981317))) (node (node (node (lf 1646745) (lf 7600869301964008489006) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 675621313334919188) (lf 3959873587) (lf 3959873587)) (lf 9003056068993060733092) (lf 3309875)) (node (node (lf 98966248267908) (lf 138550948364346) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911211163) (lf 96767358402586) (lf 105015911211163) (lf 105015911211163)) (lf 8389501005) (lf 3482023)) (node (node (lf 1297054836638023696) (lf 8855464088253328293964) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8486466154191170060422) (lf 127556100358206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859795) (lf 442373)) (node (node (lf 26941055082509) (lf 82472767504396) (lf 26941055082509) (lf 26941055082509)) (lf 14698569875) (lf 16980484285) (lf 1135019265209892940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 6493920524759159963662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16577650839) (lf 2072817)) (node (node (lf 918828891447050372) (lf 112162266251316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 127553281785876) (lf 101716973625493) (lf 101716973625493)) (lf 132506789404901) (lf 3227975)) (node (node (lf 5972959257) (lf 117661569302606) (lf 5972959257) (lf 5972959257)) (node (lf 103916332548268) (lf 101160975794208) (lf 103916332548268) (lf 103916332548268)) (lf 7449927727) (lf 3506557)) (node (node (lf 56628540203047) (lf 15234924564) (lf 56628540203047) (lf 56628540203047)) (lf 13758980235) (lf 1135043461982748852) (lf 981886982274367546))) (node (node (node (lf 172037) (lf 16912449566) (lf 172037) (lf 172037)) (node (lf 131403519221903) (lf 7010456380421731205134) (lf 131403519221903) (lf 131403519221903)) (lf 14698504347) (lf 3162383)) (node (node (lf 2214731789) (lf 9371972909123995729972) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 10066591766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 892971) (lf 3408215)) (node (node (lf 119857170497674) (lf 125358687682646) (lf 119857170497674) (lf 119857170497674)) (node (lf 17047216314) (lf 15570108448) (lf 17047216314) (lf 17047216314)) (lf 13577312605488510992464) (lf 837764097616855084)) (node (node (lf 7046897705) (lf 91266109538342) (lf 7046897705) (lf 7046897705)) (lf 129756131049668) (lf 16577781975) (lf 14362402902))) (node (node (node (lf 1187975) (lf 11543412780) (lf 1187975) (lf 1187975)) (node (lf 11216124826914660876304) (lf 828740402130911246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1859779) (lf 3309863)) (node (node (lf 12013707411) (lf 1144039658134208566) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 82469278318614) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1859787) (lf 3424613)) (node (node (lf 18144022454295) (lf 131956831289446) (lf 18144022454295) (lf 18144022454295)) (node (lf 125907840311491) (lf 8560118009296671146032) (lf 125907840311491) (lf 125907840311491)) (lf 679987) (lf 927840488210939956)) (node (node (lf 90067113590792198824411146) (lf 811096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 62127843418129) (lf 1040507) (lf 16912449541))) (node (node (node (lf 1006739467) (lf 113261375242286) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 828743699054985236) (lf 12148170899) (lf 12148170899)) (lf 108203214782563847118798886) (lf 3473717)) (node (node (lf 84023517438318590189256710) (lf 9371873833230728282170) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224218816401005428890) (lf 103364428267546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16980517101) (lf 3473779)) (node (node (lf 11208532131) (lf 9371927887421373104206) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1044943972181147718) (lf 5436416071) (lf 5436416071)) (lf 2007157) (lf 8926167094)) (node (node (lf 90673421238059478307651596) (lf 6493992581253686394892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 46734814781461) (lf 14093884496544902529086) (lf 136348368306260)))) (node (node (node (node (lf 1138823) (lf 442398) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 5682272792713718054926) (lf 1433647) (lf 1433647)) (lf 66526426865737) (lf 3227907)) (node (node (lf 81605370723237347941498886) (lf 119858847760436) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 6936669408524805292054) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136904835915945) (lf 3457357)) (node (node (lf 12416393365) (lf 131955220676686) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 12616957984) (lf 1564735) (lf 1564735)) (lf 16175194343) (lf 3408255)) (node (node (lf 783718705347707014) (lf 16845553686) (lf 783718705347707014) (lf 783718705347707014)) (lf 14698504387) (lf 8121147479) (lf 1135009369605242938))) (node (node (node (lf 1220741) (lf 1144031961552699422) (lf 1220741) (lf 1220741)) (node (lf 7010555477762724118670) (lf 828740400520101902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 2089179) (lf 3162391)) (node (node (lf 5436088337) (lf 13690830902) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119897) (lf 6936804516513626652694) (lf 66524279119897) (lf 66524279119897)) (lf 909355) (lf 3277145)) (node (node (lf 2214813709) (lf 139652339056726) (lf 2214813709) (lf 2214813709)) (node (lf 5033746499) (lf 7231916400593078714404) (lf 5033746499) (lf 5033746499)) (lf 16175194289) (lf 1080958477495304236)) (node (node (lf 15637749927) (lf 882806688678707256) (lf 15637749927) (lf 15637749927)) (lf 1062962225558880396) (lf 66527500640313) (lf 15301640197))) (node (node (node (lf 1187973) (lf 131952938975276) (lf 1187973) (lf 1187973)) (node (lf 8855234388183685070992) (lf 855761999895183374) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 107598678076773038304280644) (lf 3457325)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 846761396367786010) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1941613) (lf 3457383)) (node (node (lf 34636831121431) (lf 136355548954736) (lf 34636831121431) (lf 34636831121431)) (node (lf 1630279) (lf 103366441533496) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 1026919680013271092)) (node (node (lf 11745452195) (lf 639588115048153100) (lf 11745452195) (lf 11745452195)) (lf 1728595) (lf 2089211) (lf 17046741118))) (node (node (node (lf 11476770955) (lf 125356003328046) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 6789149498030877360148) (lf 31339638579237) (lf 31339638579237)) (lf 8781695141208057757862) (lf 3178809)) (node (node (lf 963853893275631750) (lf 8855464078357723643962) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 10335420442) (lf 68723570860085) (lf 68723570860085)) (lf 15906676941) (lf 3375481)) (node (node (lf 55528357437477) (lf 8855473103149164445786) (lf 55528357437477) (lf 55528357437477)) (lf 5973352521) (lf 8121131061) (lf 125353251864630)) (node (node (lf 103915460059277) (lf 91268860657676) (lf 103915460059277) (lf 103915460059277)) (lf 102762974708232082422267924) (lf 2089207) (lf 1035953267547095140)))) (node (node (node (node (lf 1335435) (lf 13825064990) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 6789077437138304417806) (lf 34637904994319) (lf 34637904994319)) (lf 1794139) (lf 3514795)) (node (node (lf 7600842263877932630150) (lf 138550545711156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638441930803) (lf 747680004065984534) (lf 34638441930803) (lf 34638441930803)) (lf 9150666052579048063144) (lf 3342673)) (node (node (lf 3959676955) (lf 14362001492) (lf 3959676955) (lf 3959676955)) (node (lf 34638576082975) (lf 1044939574134423584) (lf 34638576082975) (lf 34638576082975)) (lf 17114718439) (lf 3539327)) (node (node (lf 3288670247) (lf 1044959918455324698) (lf 3288670247) (lf 3288670247)) (lf 44535388872717) (lf 8523800631) (lf 13825515598))) (node (node (node (lf 188423) (lf 98967589650476) (lf 188423) (lf 188423)) (node (lf 8781505959783715618958) (lf 9529720846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14698602703) (lf 3490077)) (node (node (lf 11879456909) (lf 14630469686) (lf 11879456909) (lf 11879456909)) (node (lf 101716906541208) (lf 101165136543766) (lf 101716906541208) (lf 101716906541208)) (lf 109412288176133264657432618) (lf 3440987)) (node (node (lf 4093861901) (lf 136354072559706) (lf 4093861901) (lf 4093861901)) (node (lf 13624729795) (lf 101166076067876) (lf 13624729795) (lf 13624729795)) (lf 1085498367919587504) (lf 11678031918)) (node (node (lf 12416589993) (lf 12349038648) (lf 12416589993) (lf 12416589993)) (lf 100949364581849158054887438) (lf 113643491687329514818043960) (lf 15436144742))) (node (node (node (lf 1253521) (lf 9371873825534146887724) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 78071231807502) (lf 1466419) (lf 1466419)) (lf 128108474179749) (lf 3260721)) (node (node (lf 810731505810817156) (lf 125356808634426) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648939) (lf 90170288537626) (lf 103916399648939) (lf 103916399648939)) (lf 7584194605) (lf 3285391)) (node (node (lf 34636696870927) (lf 139654620758136) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217821735768226848774) (lf 127555697705016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023635) (lf 1135006071070359604)) (node (node (lf 12550758539) (lf 666609712812425228) (lf 12550758539) (lf 12550758539)) (lf 14698602707) (lf 1711436586065756268) (lf 963882479503720524))) (node (node (node (lf 13624270987) (lf 8043708253324154880046) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 828743701202665492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 62129454243941) (lf 3359035)) (node (node (lf 1677910037) (lf 13690896460) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 855775192826560544) (lf 4094074925) (lf 4094074925)) (lf 15906480301) (lf 3473785)) (node (node (lf 99517413499043) (lf 15234859020) (lf 99517413499043) (lf 99517413499043)) (lf 15638012101) (lf 7852564565) (lf 138547391594550)) (node (node (lf 103915728511117) (lf 101164465455116) (lf 103915728511117) (lf 103915728511117)) (lf 48934106488855) (lf 17114833145) (lf 1144039658738401380))))) (node (node (node (node (node (lf 286739) (lf 1144050653720461432) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 9395896332) (lf 130304812884109) (lf 130304812884109)) (lf 14430134423) (lf 2089201)) (node (node (lf 5167751181) (lf 1135006070465806388) (lf 5167751181) (lf 5167751181)) (node (lf 103915996995733) (lf 108861583835156) (lf 103915996995733) (lf 103915996995733)) (lf 62129454227497) (lf 3522875)) (node (node (lf 3825410069) (lf 136353133035596) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021045) (lf 11811553312) (lf 139100906021045) (lf 139100906021045)) (lf 7584210991) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 15234875406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13893214411) (lf 16980549861) (lf 927843786745823290))) (node (node (node (lf 7158066364012550996100) (lf 15435874334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 8559964868217642598414) (lf 97318524477583) (lf 97318524477583)) (lf 12765696388194831515674) (lf 3260681)) (node (node (lf 2214731791) (lf 9371873829932193398836) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 891795194289324054) (lf 31339772698647) (lf 31339772698647)) (lf 909421) (lf 3490133)) (node (node (lf 120409073868947) (lf 16912449620) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216607263) (lf 127550328799264) (lf 69823216607263) (lf 69823216607263)) (lf 1974385) (lf 245767)) (node (node (lf 7046766629) (lf 15235055652) (lf 7046766629) (lf 7046766629)) (lf 12249124497688531337228) (lf 16712130791) (lf 1106004))) (node (node (node (lf 1368199) (lf 9371783753541599313964) (lf 1368199) (lf 1368199)) (node (lf 62125695672337) (lf 96766553096206) (lf 62125695672337) (lf 62125695672337)) (lf 843875) (lf 3277089)) (node (node (lf 3422740499) (lf 16912449590) (lf 3422740499) (lf 3422740499)) (node (lf 1116994424494424216) (lf 104463671476246) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1958115) (lf 3514795)) (node (node (lf 1279055281669750796) (lf 136354743648356) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 55530505183301) (lf 8560118003799113007142) (lf 55530505183301) (lf 55530505183301)) (lf 974931) (lf 12080021509)) (node (node (lf 3959791659) (lf 15234433104) (lf 3959791659) (lf 3959791659)) (lf 1071970524325265550) (lf 16712016057) (lf 16644087928))) (node (node (node (lf 1646761) (lf 11677384750) (lf 1646761) (lf 1646761)) (node (lf 92484965266054652776169490) (lf 675621313871790100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 1237015) (lf 139650460008506) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 7010591495007622332442) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8389500973) (lf 3359091)) (node (node (lf 2617548835) (lf 9298194953222417596492) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 13288210502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1859763) (lf 1089590)) (node (node (lf 33538124849165) (lf 84671790792716) (lf 33538124849165) (lf 33538124849165)) (lf 981902380672499858) (lf 1139548161054703804) (lf 117656804573268)))) (node (node (node (node (lf 1138821) (lf 1144008871808172062) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486540) (lf 6789068429939049660430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1108003719927611542) (lf 2040049)) (node (node (lf 918828891648401540) (lf 113261777895476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996881045) (lf 693636808134836246) (lf 103915996881045) (lf 103915996881045)) (lf 136904835916005) (lf 3260743)) (node (node (lf 5973155865) (lf 119860592590926) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 12348489760) (lf 138551150198964) (lf 138551150198964)) (lf 8523735119) (lf 3539325)) (node (node (lf 88858040197222780681601030) (lf 16845537300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13893198019) (lf 2023543) (lf 1026922978548154426))) (node (node (node (lf 303109) (lf 17046683678) (lf 303109) (lf 303109)) (node (lf 105015105904783) (lf 7305604285601620901902) (lf 105015105904783) (lf 105015105904783)) (lf 1126020317460381850) (lf 3211535)) (node (node (lf 3288473613) (lf 9372080995515052818484) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 1044917583901622294) (lf 1515577) (lf 1515577)) (lf 909411) (lf 3424599)) (node (node (lf 119859250946194) (lf 131955757547606) (lf 119859250946194) (lf 119859250946194)) (node (lf 17047216302) (lf 6789149506826970382372) (lf 17047216302) (lf 17047216302)) (lf 13577312605488510992432) (lf 11543085061)) (node (node (lf 11342766245) (lf 1044959919260631078) (lf 11342766245) (lf 11342766245)) (lf 112713499443340) (lf 1144050661371723990) (lf 14630469637))) (node (node (node (lf 1253511) (lf 117659287601196) (lf 1253511) (lf 1253511)) (node (lf 132503030849709) (lf 101164599672846) (lf 132503030849709) (lf 132503030849709)) (lf 1859747) (lf 3195179)) (node (node (lf 14161191059) (lf 1144046255204073526) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 10066984982) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2056363) (lf 3457381)) (node (node (lf 18144022454287) (lf 136354877866086) (lf 18144022454287) (lf 18144022454287)) (node (lf 918844288368394372) (lf 846773492338098224) (lf 918844288368394372) (lf 918844288368394372)) (lf 111830139851395718072385586) (lf 98964972666932)) (node (node (lf 11745468587) (lf 1859672) (lf 11745468587) (lf 11745468587)) (lf 12396576851988690042896) (lf 1007707) (lf 16912523388))) (node (node (node (lf 1812062219) (lf 11677630510) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 81369229426708) (lf 12550824099) (lf 12550824099)) (lf 135805324288167) (lf 3506485)) (node (node (lf 84023517546404981246148614) (lf 8412679170193105797178) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227823600260169882) (lf 104463939911706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175177933) (lf 3506547)) (node (node (lf 8338730055520019054755) (lf 8855464093750886432854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 720976) (lf 5973286983) (lf 5973286983)) (lf 8389599349) (lf 117656670355510)) (node (node (lf 90673421238057828838834188) (lf 90169349013516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 48933972254741) (lf 1720444884832141374) (lf 138547391594580)))) (node (node (node (node (lf 1204359) (lf 12482723870) (lf 1204359) (lf 1204359)) (node (lf 26941189349415) (lf 675618011578810382) (lf 26941189349415) (lf 26941189349415)) (lf 66526426865689) (lf 3293443)) (node (node (lf 113811198697611) (lf 125356405981236) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002839869819446395028) (lf 7010456384819777716246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136905372803301) (lf 3457359)) (node (node (lf 101165338640532) (lf 136353267253326) (lf 101165338640532) (lf 101165338640532)) (node (lf 34638576148527) (lf 1044938474622779424) (lf 34638576148527) (lf 34638576148527)) (lf 17114734831) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 10335576090) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14698504331) (lf 8121147447) (lf 13690830853))) (node (node (node (lf 1351813) (lf 1144034160575987742) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 855761998686978062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1761487) (lf 3277079)) (node (node (lf 5436219409) (lf 13825065014) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 7010591492808599076886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 811083) (lf 3293529)) (node (node (lf 4093911067) (lf 125358956118106) (lf 4093911067) (lf 4093911067)) (node (lf 5570617411) (lf 96768029491236) (lf 5570617411) (lf 5570617411)) (lf 16175177961) (lf 95666437537838)) (node (node (lf 11879653541) (lf 124806918504504) (lf 11879653541) (lf 11879653541)) (lf 129756131000460) (lf 13872496543863466164312) (lf 15301910628))) (node (node (node (lf 1253509) (lf 136350985551916) (lf 1253509) (lf 1253509)) (node (lf 1080961229026328720) (lf 104463134605326) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 107598678076773038304280612) (lf 3522861)) (node (node (lf 12013756563) (lf 12482936890) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 855768595756744730) (lf 105016045559987) (lf 105016045559987)) (lf 7584194661) (lf 3309929)) (node (node (lf 34636831121423) (lf 138554572243056) (lf 34636831121423) (lf 34636831121423)) (node (lf 56630687948871) (lf 104465953177656) (lf 56630687948871) (lf 56630687948871)) (lf 2007251) (lf 1035926879268028468)) (node (node (lf 12550791339) (lf 6493893502061884063756) (lf 12550791339) (lf 12550791339)) (lf 5839167571) (lf 2056411) (lf 17046683655))) (node (node (node (lf 13624254603) (lf 136351119769646) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 96766955749396) (lf 29140480991253) (lf 29140480991253)) (lf 9076843046387410583718) (lf 3211577)) (node (node (lf 117657945956486) (lf 9372026955618059157562) (lf 117657945956486) (lf 117657945956486)) (node (lf 4094124077) (lf 10335485978) (lf 4094124077) (lf 4094124077)) (lf 15906676909) (lf 3408249)) (node (node (lf 55528894341157) (lf 9372081016405773746266) (lf 55528894341157) (lf 55528894341157)) (lf 7047094345) (lf 8389566565) (lf 126452763508790)) (node (node (lf 103915728511141) (lf 7010555458514021908492) (lf 103915728511141) (lf 103915728511141)) (lf 12544308434414017740820) (lf 17114783935) (lf 1117018060839911524)))) (node (node (node (node (lf 1597579) (lf 688158) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 7010438366023221690382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 50033349713947) (lf 3383707)) (node (node (lf 927837190414786694) (lf 139650057355316) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772796967) (lf 792716001010778134) (lf 31339772796967) (lf 31339772796967)) (lf 8855486620552901755048) (lf 3375445)) (node (node (lf 6107160603) (lf 14630469716) (lf 6107160603) (lf 6107160603)) (node (lf 69823216705583) (lf 13153894432) (lf 69823216705583) (lf 69823216705583)) (lf 16040911055) (lf 8925921287)) (node (node (lf 3825541159) (lf 811040) (lf 3825541159) (lf 3825541159)) (lf 59928820162573) (lf 7986798679) (lf 13825531982))) (node (node (node (lf 319495) (lf 9371756731943835041836) (lf 319495) (lf 319495)) (node (lf 8781505959233624260750) (lf 1044913185855111182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 17114554575) (lf 3522845)) (node (node (lf 1204243) (lf 15301640246) (lf 1204243) (lf 1204243)) (node (lf 136351858458792) (lf 7010609507207108591638) (lf 136351858458792) (lf 136351858458792)) (lf 1958125) (lf 3473755)) (node (node (lf 2214764557) (lf 138553095848026) (lf 2214764557) (lf 2214764557)) (node (lf 14161600707) (lf 127554355527716) (lf 14161600707) (lf 14161600707)) (lf 974965) (lf 11677319175)) (node (node (lf 15637815465) (lf 12617277500) (lf 15637815465) (lf 15637815465)) (lf 13893198023) (lf 16712130793) (lf 16107044869))) (node (node (node (lf 1384593) (lf 8412679162496524402732) (lf 1384593) (lf 1384593)) (node (lf 3691421747) (lf 9530179598) (lf 3691421747) (lf 3691421747)) (lf 9003074085041039229124) (lf 3309873)) (node (node (lf 83572884127876) (lf 126456320278586) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 7010510430214329516058) (lf 103916399648923) (lf 103916399648923)) (lf 8389501029) (lf 3408241)) (node (node (lf 34636696838159) (lf 139654889193596) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023109831) (lf 104466221613116) (lf 127008023109831) (lf 127008023109831)) (lf 2023603) (lf 1144013269854748677)) (node (node (lf 1417261) (lf 81373255860236) (lf 1417261) (lf 1417261)) (lf 14430134467) (lf 14020088513050675347516) (lf 1026932874152804428))) (node (node (node (lf 11476885643) (lf 9298086850338686091310) (lf 11476885643) (lf 11476885643)) (node (lf 93091568007182266614972436) (lf 101165002326036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 66527500755045) (lf 3391803)) (node (node (lf 2214797335) (lf 117661435084876) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810925) (lf 11140382752) (lf 68723570810925) (lf 68723570810925)) (lf 1957999) (lf 3187075)) (node (node (lf 125906229436579) (lf 16845471756) (lf 125906229436579) (lf 125906229436579)) (lf 1663051) (lf 7852564533) (lf 139646903238710)) (node (node (lf 130304812916909) (lf 103363488743436) (lf 130304812916909) (lf 130304812916909)) (lf 12618104419557713788998) (lf 17114833137) (lf 1080990363332509798))))) (node (node (node (node (node (lf 548883) (lf 810742494416699422) (lf 548883) (lf 548883)) (node (lf 6936768500368374268044) (lf 9395961868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16577650887) (lf 16980582641)) (node (node (lf 774698310208405636) (lf 102266661453876) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447589) (lf 9932767252) (lf 103916265447589) (lf 103916265447589)) (lf 66527500738633) (lf 3350935)) (node (node (lf 5972893717) (lf 138552156323916) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 855785088431357984) (lf 139100906021037) (lf 139100906021037)) (lf 8523735143) (lf 3441021)) (node (node (lf 8412526037914533249156) (lf 16845488142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13758980291) (lf 16980549813) (lf 102263507550266))) (node (node (node (lf 1089541) (lf 16107044894) (lf 1089541) (lf 1089541)) (node (lf 105015240155279) (lf 693632410088325134) (lf 105015240155279) (lf 105015240155279)) (lf 12765696388194831515674) (lf 3293449)) (node (node (lf 3288473615) (lf 1026919677798547508) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 82468741054486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 893027) (lf 3539285)) (node (node (lf 120409073868939) (lf 17046683732) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551866543) (lf 720928) (lf 140200551866543) (lf 140200551866543)) (lf 62129856913489) (lf 1105950)) (node (node (lf 3825606697) (lf 16845668388) (lf 3825606697) (lf 3825606697)) (lf 112713566560397) (lf 16712130775) (lf 14362001413))) (node (node (node (lf 1630343) (lf 112161729380396) (lf 1630343) (lf 1630343)) (node (lf 11215841098488869093392) (lf 6936804512115580141582) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1876195) (lf 3195173)) (node (node (lf 10134659219) (lf 17046683702) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8560145016600784257046) (lf 1531963) (lf 1531963)) (lf 1958091) (lf 3375461)) (node (node (lf 1279055281267048460) (lf 138553766936676) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 55531042054213) (lf 7231952435987167510576) (lf 55531042054213) (lf 55531042054213)) (lf 974899) (lf 12080685108)) (node (node (lf 3020251147) (lf 1859664) (lf 3020251147) (lf 3020251147)) (lf 62127843434573) (lf 1121531563521933496) (lf 16643981319))) (node (node (node (lf 7379454317793767374980) (lf 102266258800686) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 82473304375316) (lf 12550840499) (lf 12550840499)) (lf 1892455) (lf 3391797)) (node (node (lf 47832447049751) (lf 8043708259921224646714) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029082) (lf 101165404979226) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315497005) (lf 3391859)) (node (node (lf 2885984291) (lf 963883575726997582) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 1044943972181082182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1728691) (lf 112159112134710)) (node (node (lf 90671650296583557193433100) (lf 76971182915596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 48933972369477) (lf 2089087) (lf 125353251864660)))) (node (node (node (node (lf 1204357) (lf 11677319198) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 666610815545278478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 66526426882133) (lf 139654890193136)) (node (node (lf 43433863667727) (lf 12080283700) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 6125012669280108625942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 136905372803303) (lf 3342663)) (node (node (lf 10268893333) (lf 125358150811726) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 855787287454646304) (lf 138551150198956) (lf 138551150198956)) (lf 8523735087) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 124804636344342) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14698537163) (lf 8523817079) (lf 1080966174076698682))) (node (node (node (lf 565253) (lf 1144027563506122782) (lf 565253) (lf 565253)) (node (lf 105015105872015) (lf 84671925010446) (lf 105015105872015) (lf 105015105872015)) (lf 1794263) (lf 3244303)) (node (node (lf 5435957261) (lf 12482723894) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 7010555464011580047382) (lf 66524279136309) (lf 66524279136309)) (lf 1007727) (lf 3178841)) (node (node (lf 119859250946186) (lf 136353804124246) (lf 119859250946186) (lf 119859250946186)) (node (lf 139650796044462) (lf 6936768495413189017636) (lf 139650796044462) (lf 139650796044462)) (lf 13577312605488510795824) (lf 11543814188)) (node (node (lf 11879653543) (lf 15235153968) (lf 11879653543) (lf 11879653543)) (lf 1062962225558880396) (lf 2039929) (lf 14630821978))) (node (node (node (lf 1384583) (lf 119858310889516) (lf 1384583) (lf 1384583)) (node (lf 797232803100295312) (lf 846754800640425998) (lf 797232803100295312) (lf 797232803100295312)) (lf 1876069) (lf 3375405)) (node (node (lf 10403111059) (lf 1144052852273938486) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 10067050518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1663147) (lf 3506533)) (node (node (lf 34636831121435) (lf 138553901154406) (lf 34636831121435) (lf 34636831121435)) (node (lf 1026930679425286276) (lf 103365904662576) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023669) (lf 963869285229969460)) (node (node (lf 11611234467) (lf 127558583386200) (lf 11611234467) (lf 11611234467)) (lf 12396716465226540187664) (lf 1007675) (lf 16912539772))) (node (node (node (lf 9597722763) (lf 117659421818926) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 81369766297620) (lf 12550824083) (lf 12550824083)) (lf 9076870068535266394310) (lf 3424567)) (node (node (lf 83573018345606) (lf 9371909862027747311674) (lf 83573018345606) (lf 83573018345606)) (node (lf 1548349) (lf 107762474844186) (lf 1548349) (lf 1548349)) (lf 16175177901) (lf 3539315)) (node (node (lf 1351717) (lf 9298194958719975735382) (lf 1351717) (lf 1351717)) (lf 5436416069) (lf 8121131109) (lf 119855693643830)) (node (node (lf 90673421238059478307602444) (lf 6494001588452941152268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12544308436063486623812) (lf 1720444884832075838) (lf 1026938371845161046)))) (node (node (node (node (lf 1597575) (lf 1144016568389681182) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 6124994650483552600078) (lf 26941189349391) (lf 26941189349391)) (lf 12691760790363645214744) (lf 3416479)) (node (node (lf 783705509597364358) (lf 131953475846196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 7305604289999667413014) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136904835899561) (lf 3244369)) (node (node (lf 1269787) (lf 138552290541646) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 104458973855776) (lf 34638576148511) (lf 34638576148511)) (lf 16175194319) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 15234973722) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1679437) (lf 8523800679) (lf 13691297868))) (node (node (node (lf 1613957) (lf 1080989262411497502) (lf 1613957) (lf 1613957)) (node (lf 8781442908838841073806) (lf 891790796242812942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 2089175) (lf 3293463)) (node (node (lf 9731956877) (lf 688182) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 828744800177422358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 811051) (lf 3359067)) (node (node (lf 1812111373) (lf 126458467762266) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 8560081973902582349860) (lf 13356277955) (lf 13356277955)) (lf 16175177905) (lf 837765197128482862)) (node (node (lf 12416524453) (lf 12348842040) (lf 12416524453) (lf 12416524453)) (lf 1695823) (lf 13872496543863466164280) (lf 15435874309))) (node (node (node (lf 1384581) (lf 138550008840236) (lf 1384581) (lf 1384581)) (node (lf 1080961229026295952) (lf 8560145012202737745934) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 107598678076771388835266596) (lf 3457327)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 891797393312579610) (lf 105016045559979) (lf 105016045559979)) (lf 8389533805) (lf 3359083)) (node (node (lf 17044242358287) (lf 139654083887216) (lf 17044242358287) (lf 17044242358287)) (node (lf 98530627489893313900199942) (lf 107764488110136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007219) (lf 1080962875541815348)) (node (node (lf 11745452171) (lf 639588118269378572) (lf 11745452171) (lf 11745452171)) (lf 6107603027) (lf 2056379) (lf 17046757502))) (node (node (node (lf 10403045515) (lf 138550143057966) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 7010591491709087449108) (lf 31339638464533) (lf 31339638464533)) (lf 9076870067985174806694) (lf 3277113)) (node (node (lf 117657878806662) (lf 9372080998813587701818) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860077) (lf 127553684439066) (lf 68723570860077) (lf 68723570860077)) (lf 16980484301) (lf 3424633)) (node (node (lf 88253503491431971867082756) (lf 9372081023002843512934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7047159881) (lf 8389566549) (lf 131950321729590)) (node (node (lf 97318390243469) (lf 96766418878476) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 17114718399) (lf 1135032459349426276)))) (node (node (node (node (lf 1335443) (lf 14362001438) (lf 1335443) (lf 1335443)) (node (lf 105015240155307) (lf 7305586271203111387150) (lf 105015240155307) (lf 105015240155307)) (lf 1558312547387064394) (lf 3178761)) (node (node (lf 927837190347636870) (lf 9371864822732938641460) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772796951) (lf 828744798566613014) (lf 31339772796951) (lf 31339772796951)) (lf 9150634525732254580904) (lf 3391829)) (node (node (lf 6107389979) (lf 15301640276) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705567) (lf 13288128544) (lf 69823216705567) (lf 69823216705567)) (lf 16040911023) (lf 1105925)) (node (node (lf 7046766631) (lf 1859616) (lf 7046766631) (lf 7046766631)) (lf 12249124497688531386436) (lf 7986798647) (lf 688133))) (node (node (node (lf 581639) (lf 11543167020) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 747675608838094862) (lf 1450033) (lf 1450033)) (lf 17114521807) (lf 3490079)) (node (node (lf 1543675923) (lf 15435874358) (lf 1543675923) (lf 1543675923)) (node (lf 136351858458776) (lf 846759198686937110) (lf 136351858458776) (lf 136351858458776)) (lf 1941731) (lf 3490139)) (node (node (lf 4093911061) (lf 139652607492186) (lf 4093911061) (lf 4093911061)) (node (lf 14161633475) (lf 6789194543922755797030) (lf 14161633475) (lf 14161633475)) (lf 958547) (lf 918829990421299246)) (node (node (lf 1400875) (lf 15235252284) (lf 1400875) (lf 1400875)) (lf 13893197967) (lf 16712130745) (lf 16107217008))) (node (node (node (lf 1646737) (lf 8412697176895033917484) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 675621310113693716) (lf 3959857203) (lf 3959857203)) (lf 9003074085041039229092) (lf 3195187)) (node (node (lf 810731505810817156) (lf 131953878499386) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399583387) (lf 91269800181786) (lf 103916399583387) (lf 103916399583387)) (lf 7315693645) (lf 3441009)) (node (node (lf 10551816850933027127310) (lf 7896134317226884448332) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 7896134315035445444742) (lf 12617121852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056419) (lf 1144013269854748679)) (node (node (lf 26941055131685) (lf 6124994649384040972300) (lf 26941055131685) (lf 26941055131685)) (lf 14430134419) (lf 1711436586065756220) (lf 1026932874287022156))) (node (node (node (lf 13624369291) (lf 9371873826633658515502) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 103364025614356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 66528037642343) (lf 3440955)) (node (node (lf 3825410071) (lf 119860458373196) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 846773490995822624) (lf 8389107765) (lf 8389107765)) (lf 7584211047) (lf 3219847)) (node (node (lf 125905692598437) (lf 1022399588314824718) (lf 125905692598437) (lf 125905692598437)) (lf 5302231115) (lf 7852433461) (lf 12482723845)) (node (node (lf 130304007577741) (lf 104463000387596) (lf 130304007577741) (lf 130304007577741)) (lf 12618104419557713788950) (lf 2089213) (lf 1135033558861054054))))))
set_option maxRecDepth 524288 in
private def p18921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61601a818485db175c176442d8baa10b2045c03101150226018808882db11340b640e18066038206ec03301b9026e020809a813f010404f4477889211da328c0330ca103ce02180f281ef010c07b40f5808603d204ec0410139025e02080968133010404c408d8062023206fc03301bd03be02180ee81c700cc071445f888e117a231c44708c511d6224847488e711242394471889211c2237c44908dd060e01a8182830f00d40c3434d806e0d321a8c03706a10d3e01b834e85cb175c17242e78bae0b9a174c5d705d10bae2eb82ea96ff17245bf4461888e1182232c44708c917962e885e48cf7172433d445d89d211724d6c4ef13592ffe2ea8bfe8c2318440054c4986d61fea623c09700f221de03d84d086c7255443b824110ad0cf61b1844b067a15a21eec3dd07be0092622c50708d5310e03d809892eb13840ba81e88cf717342e58974891f169c28b8449091e19ea620cb1d08a22be261fc9ff150204f458c4c3d826204f44f24c3b95b22aac0ab8a3a9873004c00a812a986f2dcc36346838d0608d261ac4450a16167c0c5846a8cef172433b4c338aea13742eec5c90bb930c60e8820a8ca71b8c3294c2f806200dc1da4c2d87062dd2615c033006a160c5c645df8b92177a5bcc1c916f119de2ee85eb8cee17aa34ac6e30d2930a61d98796984f173c0e4831505951b3613c866b8d9a1b8c33549ad806200d412681cd0415195e32b86808d231a442a64199833226b2596c035006e2cb45a2845116853096289847088bb111c2c0849508b9308e37186cc9843205460fc323115d188e378862300911fee1e787fb0091307636586f90e0d18ce37e86328dcf1c14373854c9837306c42182f31075306e17b82fd110d306602486230de219641244c17817e03aa60ac5970b3e233a337c6f90cdd2e862e98ba0982715f4374c6f90dd21532333c7050ccd1ac637886b08c571bf43154c118da61a02607c34107dd189602486250d651fee3fd8622981b1ac43fdc6f10d2d1fe63fc87fb00cd04be2ea85d7025b04bc00c812c9817251c272885098132dd42bb84a90bb5109e16784270d0a1a243604c078b9e0c645f442ab8b420aaa356c6f90d592ed634486848ce319c4369c6e30da51c3e2e78319176919ee1ae846e8bd71c3c33d85cb0bd6151c1654c0597221c024facbcd09a107960f289f49807165c28385e8980302e404c4bff8996158c21642ab81ce0aaa5fec35508d12f3e29f8bce97f72a0409f8b1897f30e141d54bf786f6019a5ebc5d716de0bac5b8826d04de2f5a5fac62500912dbe2eb84cf03b2076c5b746798d8619e25f9c3d907fd1876280861c8db314042f444bb8db212ea381c3e10049185e30b870297e313bc1d84be583aa134230ec5cd0a7e18745e746b797ca1ab230ec6b70bd2187429e87010bb52fbe38886b6979f1734211842109622f3a2f7c5cb0bdd2fb62eb81db024e0baa5f5c50d0bdd2fa62cd85ec8a7f172438787130c3a185c38086b908461084254853f0bb5095606780f684a3095402e825097cf143c2e5859b064217aa5f2c6f90e290e361c8838d00492f8e2e585db17722f862e585970a0e17aa5efc38517811b5e0d981ad08bd1afe30e86d70975186e30d86be97bb138c5c2c5cb17ba176c380861d0d6e1c3c5c24bdd870614342e5853d0a7e17a45c7841e97b71c1435c4bd7872a2f5a5ecc07f024a2f5e1c98024870f0e2c1c38024971f2e3c35c4bd5804204aa5e9c569067f01fc19f80d700492f4618384f904112f3e2a285e8979b112c2268024979716642f44bc98e121a4e3718692978f136c1e3837f010a0e825e2c52d17871c0c38286dc978313ec5d74bbf8a022ef62e585ea9777111c27a8bae977319dc3874bb7841e02ec12b4bb584c60b2a2f4c5cb0bd12ece35b86778e221c0232bc6e30cad03c604f809d0032016c07842b7856e012433b86258db618925d8c33706c10a6601a81ad02d6061a147c28f0aae0a62043c03103f6021a594c0cd019615a2592c26705c92c86019858301c50ef61de8b2906ea2c821dec37706e62c921afc16b03090cee1de833b06bd2ebe2eb81d109a12eb628e8bab870a134206dc0c901b52ea60d382b4974f04a409582e3085613425d2c0c90226036a5d1c1cd09f6101e1c484d08807101c20185689743175c1954b9f84022e6a5cecb9b011213ec1044b9b8062021a323c6ff0c8d1a0e0228682973306b4022816b032d1a0e0cb801100cd17862e4867b0d06187430d87010d7e1084211853f095217825cbc17505f618622f8c5cb0b360c8c2f84b95972a1784380861d0cf61b9416584b70a992e5625384ab0a9a0b2c348c6e90df219fa328c0c701c118661a4857b010a110c22b86cb0c3219443488b9396f612e41d14b918e2219ea5c7c6170e252dee2738b7a96ef110c2be84e116ed2e3613382969717111c22e4b8982de08fc0f44b878baa0e242164b858b9614341c185e90a8a107a5c1c5d109ee0e242f2855508592e062e5831f02360bd40e282ce86970d2c0124b7f8af2139417e85dc96fb1c4c33ec7050cf92dee04281ec96f3097c1654b7782ea115a15fc5cb0d6e1ae430e86170e021c4c2ed84a50bd10af615f806105792dd62e683d7083d2dce388870e96e310b42b382ea96df10b41f083e30049126e02d806104b1126624c80650935) (ReplayFast.packedGroup 6 0x37269fc071011134f603e812a80d701ac0494d3b80de02dc04c45438a86152469ccbbd1a6f2df41654bc5978a176a69ac1b703092fde01b8bf69a672fd402486350d1e03b400383568d3f0fbc34f86f49a631b0c2db4d2f894a2ef2696c64d0de534ae13186ee9a53029c0528b029a4f02cc0548a308d330dcc4e446638cc61a62692c113052d348e03180650585348602e8d20990715e46414d2180b60b0a68fc6c30e2934760fb81849a3716141a783aa993f0bac64f82e69a33335419188c09a2f03840e88d129a2b074417442618aae0baa0b8c26102e209fa689c26f05d53446038812a9a1f01dc0954d0d8a1e2ef251ac1571469342e06c827a998b09746624d0985da09bc07b4d078ada177a682c3011891340e1ea8ccc989315dc6244cdb89be336a680c05b04ad33fe0ea82ec8c4f189c30f4cfd87020e8a67dc0d907e90f9606b83e5003a04aa37ec4430df933e612e82a899ef163c66a45478d82186c5da87190a8d33d602d80dc99e705bc22a451d8a3a16ac1ae846e99e305d42be845499df0c8c3644547863e17bc2f684b30a8e0b4a675c32519d533b622186e88dab0bcc36a4ceb8a1e17ba674c5770bbd339e08e842099cb16443744ce3839a1342670c341075d337e08e8cdd87ae108266dc34908ad33660c0829699af0b742b4438d871a1342628c58918a133562ed8bb90bd9178617c811f0bc1334e2d5856888eb160423a4cd1896a107a667c4e50bb531ce2bc8c72999b039c20783fe9997103c1f74cc98af20afc5e74cc78302117a338c671054d3316222859f0dd1330e29f85ec8dfb144437e4cc185fe15e42ef4cbf8c9a1c0265ec6230c5d32ee0738bf297a7133c10645e18bc20b324fac47908bd17de093812505c627d22fac5f70bea2f4c5d74cb982360b3265bc267052532d616c812c8407080c2684cb3830232c627a8464995f13cc1a74cad97661bda655c4a90bb532a629184d0994f0f541f74ca585b20caa651c1d105c932861338568993f07541964c9d8b1e15b46474c9b8e26326630b85da992f13742ba85da80f301e404f4c9583a22c92649c073173532460bd820898fb0f5c63e44758b4a11d2647c2bf083e12a425885db191b2ee42f44c8b8afe1ba263ec5770dd60afc20f871318f91ade35b83fe99131a2434b4c878bb612942f44c7d896217a236bc47906a611ba23ac48d08de11d425e851f0dae31f40c94c8597721772641c0d905fe0fd4640c5dd18ff1a943854c7d82d6117a636c5dd180a0b32351c6930d450b3e08d82ce96eb15b42c98c5f081e2dd41a986bb18da11ba63dc4dd170931e6077840c98ef06cc0c94c7597b6107a639c2ff0bb931c62bb8bfc98df1aa43794c6d8d8611e42da4c6b855a0a425b8c34916e131a603b809698cf185c37a4c65819e318e08880ee98c315bc23e85b698bf0f642078b7507fa1ab435d4c5d8cba188262dc11301bd31660ea82e498af01dc04f4c559652037a629c47d0e0b137c3824b7196e21bda628c1810521313e5d985dc989313942ee46eb97b6185c3754c4789e22e2a622c0ed182f18cc30a4c0180ee3002604c07701311b3e1f786a50d9d2ff627185da97d32ecc2ef42cf83920b3a5cac56d09c62e545cecbb30bb50b3e17c85dd180a0b3a5cac3d90702107a5bcc383083d2dc61f786a10d751c4606780ee8497188432e824a8e0b0d2422946ff8172027237ec1c10975184630886148df3103c2da46f787022dd2378c03f1891109e2e784268ddf17245ca46ed8082311a375c5c918111b960188b9c8dc716745fe46e18bae2dc230cc4e70c311b6e2228c448dab173c5bc46d18076305a078c04301e11b262e58be8859f173c16744538886114a234c44508d105e6016817882ef00b40bb40ed807603b2075c03b01d503a601d80e8812300e404840938072024a0c7c03d031d063601e818c86b300fc1ac4357807e0d5a1adc03f06b517b62e585ec88d71114235469f8e0a1a7a362c7050d911936388864c8d531c44368468d8e221aa232dc6db0cb51a2e36d868c8c531bc431446138de2184a344c6f10d15195634486548c7b1a2431e46a58d8a1a9231fc6c50c7d18ee362863a89771b8c25d46cb8dc61b82361c6f90ded19a637c86688d431be4350469b8df21b2a343c6870d351a3e343868e84cb1b0c13246638d861b5232ec6c30cb9192e361864a8c931b0c32446278dfe189a0e5c6ff0395184637e86108a9b1bbc2a646618dda153232fc6eb0a991936372854c84cb198c13246298cc20992313c65f04c9072e32681ca809318a402446218c4e012230fc6210091185630f80488017185400546138c26002a626c34909be15ec1d18083041e05bc22b46858d0a1a2438d8bbc8d730c7c09182cd0a96172c16784b90a8e12cc5de87130e0a1ae42124beb8b962faa165c5cf05950b4e2e782d2859b173c16642d18b9e0b422edc5c90bb5108e2e68422883f173420f44218b9a1082212c5cd08491156221845488af110c22b4b9789ce2e5a621c041188530060208c00984b11246124c2f89da30ba043c0bb010d1b5e22386d69763011c5d84bd183a22f4212ac04304a9312e2868bca964b175c592433b808e0cea1afc1ad06bd2e960198ba481b700cc06d4193808a064a0cac0450329065e022819686cf011c1b34361808e0d821b2c04706c9)) (q (ReplayFast.packedGroup 6 0x81a707c01d004204a266cc38507612ac62c48cd8880f13b42034a45960a29140a88ab09c1b162422f44e7810a139c0f54e0b86fe0e8a704ca7f13fa04f45894e0789ce12ea0a1c143162538160e8826706060baa64ac3031929380e0a58ab487530f5c1c18424869716241a543a7874e0ea42684cff864e33fa22bc57b0692115c6ffc3d71bfd38065738b0d026627ea6adc4d51ab537fe1c084249bfb351c0444dfb885e04aa107cdb700e2083a6fcc4d5090234a4362852c9bef193436344579ac6115a6e4c0bb011936b62bd84d509020f5c1a4838108a6358c2124bd59b920baa528c5a508e111d65288b1302a22b021a5c4f317160d2c22f4379803a2f5219bc581091a11d422f846306f20cdc279834c96b3164c20785b8937711e40b7845e846b2c1453a813115c508ce11a82330a4630224dbc9bb136e19325abcb5914fa0fb45ab4d5387ae1092381c5d705da15a410881270e0534d61618294869705f41a54c7598ea1c4a679c07101153246240856f09aa354c6c6823f0e2e33cc10441b784ce06dc0648b8d1a6a0a4a0dbc2671abe061403081b71b59073e0e78c909beb11e42964df383aa2c926f8c4dd0aea11526f7c389178134966928290979f04745e74ded89de37ae0e882089a9f37846a74de9890234c46c64d538a0213546c684811aa5379e23e8c349bcb073427784d0884f048c2f785ed096612c42a284269bc717745dc8cee8afb15f42408dde82bf143c047815f1779378600d801f0255355e270857d0902377c6ab8cf0990b347c6c6465585fa07041208b7f12ea195438646d5990a2ef2338c59f031619c46f042f385e6301436a4de188f630d265cc25f05e232e26efc2af0b2a16da2fbc5d70bed09ae26b826a9a67135c699400186da000268dc4f71a35317e2c98c5e999b1684666433d808e0cf2342c59b0d09377602d8d40994f15dc653464381fa190a2a1c4ad0a85340e2d08d0296e315ec5b84dd984c637726bfc5011afd31862c88c609b9706e46ec4d59860a372a694c4d51ab11b8e28486e280d7028c0354d1d836a3472693c0a91a511b6e05a8d268b2f165c36d46d181f61b42115c06f0455362e1bc8d8a996716246594bb186f22ec21afc03506bd1a1618c86850e1d37760e28319059509ae64d8d7e84d309ac1344d33990a35fa076c4a5095634e2001c4f70bc9000601f83fb1a66000c000863501d9376e2c0845e80cb019402f85230a2e095a6ecc45b030d375e277853a9bab02ec6e2406d829a01b26e9c4bd0992082232dc65b0c89374603f807d09a109a613480249b9f145c1c284ed09a132862eb8ca09b9b07bc05c86ec84770dfc1cf4233847613241194d8f89e2363a6e5cb250b0e372626185e49a87350c1d54caf995e0ec26e3c7091846115a0afc15f0c7e1c626e2c0711735350e27d8b9b07591ace5fa86b30831084606b8d42840f081c26182109b870dec1a74dc186d60d5a33cc6790c6d36fe03780b701111b9603886e49b7b0034009806696432c8406e4dbb96520372590cb211651351e039807509a105ae0d6816a845702dc5cd42218612351a0f7c221045613420f3c1e7095607ba6dcc03d0c4219e415a464383460a8c15a40038d162fd40018356812302c4321406d80da02426dbc209041e02ec044428b81c20a2c2e349a9935223944638c21862e20b24d4cc2106320c7c40949a388fe25020ccc9a3033226a2002c00502ed36d629c84989b6702dc03780969b6300d4018820e9b5f006406e4dad81ba0a4a087c10f018e0372692c2bd1a4a0b0a4d1c1a5033e268a6d5c1131a8136a6009804b0111369e02e805b0589369629489ae9b470324070494d88f62532125c0b1049536864e685b31371367e224844d032d367625c84249b37111c22681b9030d3666223844b069d365e216893a9b2b044c07142cd8e2619f41664d9392f604f44c546438c46190a62ecc5d048d3646223844900c6018424e4d8f8b0a17926c6c5010b1e2ef2663c589198d18963128416991332241e64ba98c4219e45d44d8b866e0d3a321c64302c5362606980f6830706c40cb40f3818e043c079416b82d6060a6c3c0bb17350b9613681d905c9361627d820e9ab315bc6ac4d838b7e170c2b44d8187b210926bfc59b177932362868c8c9afb16641ec8c8e8dc711143714d7b8ace10a45b782ec96f3176c5d98b789af3176c63385b49aef1aa43804d7582f6357a6b9c42917ad35c624085b4975b11245d64d6f8682114a6b6cd5708a935ae6ab85b498df16d463784688ccf199c37a4d69977a12cc1654d678cd21b0c374827b07d216e22d5c5ab08dd35962d983ee8cbf12ec32f4d6398461af26b0c48d0b8d31ae38b871518461b0c22a85b702de31aa6a9cd530e2d357e1338b8d0522044c06e4d5d830213d410446c58d8a1b72698cd310e29356e24084551aae16da6acc48108a5355e36286f499e7308c6794d5596e62ef26a9c6cb0a590bce2bc82f30bb9331e27a8cc69aa303cc069c0d301a215a2671c06f016e2e6c0448d3b012e0ed61c2852319c50eb61da84c10759353e13681d905d52eae1a7834d09e62eaa6a6c029015e18526a5c4c3099e0ec2347c58908c918e634786389a0301846804d49897a131c1d84ce389f6338a5e2c4d71789351e27c85870bc93516369865e9a8703542b44d418192) (ReplayFast.packedGroup 6 0x12ea35cc5731bbd1ad62e781c509b612ea07bc11f01ed1abe2b78d7081ef173c2b883d701ed05e60b28178884f1ae45be84268a87146411b42cd859a150c17789250c9316542b680ec859b1ad42a188490a860b342b9888e859b0b3435741798c9619240c78c6102f11abe17786af0a861c6c424c30910951c6e2a1888e8d6b0bbc357c71b1bb10b3617785950632098c2a68d690d8619bc3348d390a860abc6ef827b04f216e415482a7033e02fc07d837707f2059420b86b50d5e192c319818f01d6141c166471b976a1c6c60345438a860bbc2b88e870b2a098c18c854d07ae24f433fc3d50bdb10bc49845438bda182c2b882ef06321654131854d0a860f5c44989390612140473a884e8bdb10c42f6860b0ae20bbc18c859504c619fc280854d0a861a141eb8893038a0c24427467f922624e41eb8e368bdb0bbc33f83090b0e17442b883190b2a098c2a683d307aa17b233fc2ef0cfd17b673188490f361e7448581c50d0a17b428384cb072a0e4c66989109cc7098c2868e630d0a0714404467f885e15c418c859504c6173c33f870f0a9212cc5de87150cd21ba41ea8e548cff15c418c859504c6173c33f8bb50cd21c6c73b8e55878a2242676c893112a0f5c6764e379caa143471b4e878b2a03b273bc3d50dd212b45de4d558a1a2ef21e2c57104c63552076c263063203b42ee83c51ced3a166df823688e7144c2394d45888a351461a4e2588860d247124cd384d2334a364c3230d9139062b88e4089cf070412084e69d0704fc7094cf9855e33e223bc6c30ae2110c23b4e7781da1b52655c3d719550f1638084b317221c3a0e9c385078903de0e980f69c3315c473b447788ee1ba2636c11b18d936762248cd28b57147c2d54d55855e0364178827a85a7098c16940f79c323672068c0d101ed32ae65584a7095a35542ed46c99a061ab43644e818a0234ca73fc66904f139f628986d6971f04745c785e8955f341408e8aae9c2715c47094cd199a239ee26b85da9cf312d45f78d52852f099c14b80c91abd32fe2218cbf192d39de157825d05fe342a71fc26f024a0b9a717c40f0ae238fa669c3db19a5150e157831904c6163c2e78d690a8638ba736c2f51bb117b618c8263085a045c73685ec9acf359c6c64e75838a1a12580c3831601334638387010dd22fbc66843ff8b2a103c5ac82a307fd39ce5fe8bb918951bbe17c86ee9ce314041354e6f839a35726cecd9d05a511de2b8848108ed35ae2408d6b1a51381e1bf8e0698a715c46294e6d96fa0b4a735c18b1c5932ae2e486e70dd21c4c3838caa8db3163c36c4e698a022f2a733c3131b1939262b883d51c9139061ea8e409c7f193434e86f31c7d0f1628b83c51ccb362c1d54e638a1a0b3271bc71317790fce20783d50ae21a843618e3707e534e618e850f039234e271bce370df1398628785e89c63374409442cd82360c7c1668bbc84e7120426a858f0ae21c5c38a8d6718461b0c22a82730b6d107e37486bb083d359e24084430b1e172c2b887170e2a308c36184770dd112de288837f0d7d10961c18e3085a30f5c06c857104be047c17884b7084a12e425a869105a134be264820c99bb13a45c54cab9a5e176a159c571082a0acc2dc4c5f8a1a17a25d4c4ef04191b0623e8cf08cc32f6c30b8cab1aa516c60d38ba8896f097c2b886bb0d82186c3508669176a0fc413d82d10b6212dc3304c4985f2177a36bc593081e0f5435686c307fa1b5c37c4bb385ee3122580c35518bd2abe5d98cdc8d931c543644a4196022abc0a88a40989b1a4c611844309be359c6264c379b1a30dc7104e5f97b633422a6c5cb0a9939562e7867d1ca939463808b731b190f161e28e509aab35543804e5d8c2e177a5d1c5d50a322e8a6b4c67f1ad115362a1854d0dd22ed46b4c7151ad1150e25b8542971f2e3c66e4be58a322f926f2c5191bc9396e2e9852117c9396609381251799395e0c88706973b2e746164e399c720bb272ac5490dcd394e245853a9ca313b466c4e4f94aa2b140a88b189c9b0e141d74e4b860e328a237c51b08dd39262c98d2d0df1391e01b803508c91b3e2b883490d9e3882722c4790a392dc61eb8b70936f09744db4e1387aa384a721c4ed07120ec25c4c5891711359638283491ac933962228ce4971313a429d8b8908bd39062078e3f8df238dc1f74e3d8a320cb21e2c22b078938ee6a3808a8ddf098c2bb86ee95c30b645704e3983a20c422cec3d50b39152625b854905951bbe1ea86ee85d30bb41748267062104de09b89e89c6f11e41a08b8a9c6b155c2ae85c69c670dfc25d4e318a2212ea377c5a10ddd11de2da83e71a510116022804708ed34ae2ca8d2a9c5f165412e81909c1b05bc7064e2d89fe11fc2c8846a9c5700ac01783f49c5313cc230459d888a167211dc3c70475149e1a4857b08860e0426c8c230d2612ec3828527073d389e27084529c4b0fbc35286609c470f6c2b446f98ae21be25acc57116b1332e1ea8cca9c3b140c70e4e21869234a26ffc11f1bfd1be62c986f89c3f018c03084a29c3b0f1c29546c58d8a14aa70dc13115cd386633f8425096a1ba270bcae71c2b368c53e4835823e20d22cec59d0dd111c628d85a908e1384e20783f09acf06fc25d41d38b9e1aec36086e9176a12dc16941918ae2359a0b6c1d3032205b2708c0350062))) (q (q (ReplayFast.packedGroup 6 0xc042ee8709184607ac4a484e9031107ae6298926831301244848301010a086c0c489268333047441641898ada138c2ee87090d260dfc1d183410e022fbc3698349185a252449f8589171611e43718119885e24ca024c0491a9213b4024820910b213942b6830118d623942ee870117de1c243698c230e0e046443c818912a2249c0cc8cd91231066663588e503aa14240cc8949088e101c616893e83331b0c2b685c90b2a11f463085b51c4e11ac1f3829d19c906260ea84ed0bae11245d684071232293449f411989da0124104885909ca15b41808c6b11ca086c2ee87090da6194c2e485d703822fc44a88449023214e46a58bad080e246449f842508862e244a44119984613b431b853b129211e437e8453099e3382024c20910b213942b6830118d6239410d85dd0e0e1b0c38486d30ca6308c27683970a4a17242eb87d50fa21654041822b16fa04644a884491a8e2e6c6c380a10c6e14ec4a484791be2114c0b985b50b6e0dc41588bf50092188c32286870cb20f440c486fd099e0fe20c4c879049207545218b03169a08e40b1814d15c1046610d84ed04122164272830118d623942b685dd0e12194c369808316fa08ac38386c3184617642eb87d50fa216545f8887903aa062411f85391baa361c0f581e705d201a46a384b3038605bc4168223088e06644a4847d08a631844c489c90b6a266c234837106620ac405481190c21062623384ed0a7608dc23c81890366065c235844d0a12373c48c4bf18382379c61a894908f22e225bec5190a2614c443c89510382379c0f68e0d1291293661689268dfb11e427686d3186a25442248bad0916134448c894906fa1bf2104c21b18d6239418181d104121464289853310f225446ae8b7d1291082664a81d1060613b4196824d041239bc6eb816f129211e4253cdf1183a325a10dcc6b11ca17646958311113a0bfc12e83c50b5e0af42b68595043633c4484421b8bae129c49f838913722fc46f28ce3065a07ec43c8a4d16aa086c5a444a784ba249c17f85c91a160f5c33286690c9a1c1c2538c729a57227417f83c50b5e0af45a94cf189c6177438386691a16249a66dc24d041533361bf893f08622462635c17901ee249a624c519039a0934742820c988f0e0425d4427863e109a360c4e10d812f962eb8be4982315dc6244143827a050a203c5d5080d18de2748636980f16646aa49cb8baa36724dec57b19b51c162768e4c8d9b15ec38246ab89c233c22fac5d70be91a8e2b78c6a8d3f00b46dc464980ba128a25ac4e119e205d4366446f85e20bd441e43ff8cfe304473543c5855e2272166c5a908dd03de07b84b5059a0f541eb8648859b0b342ca8263078a15c416684a70bb61c1c36186ad0d3e0be41ff8d2a8d3f0b3425a80f70ae216541318c070c910f162b885cf0dd21c1c62442cd859a12d407b86a3081e17fc1e2889a859b0b3425a80f70d46103c22185710bfe251c3558cc7196611e41a0869f0df11aae1638857061e0bd44de42cd896a15c42ca82630b9e1b9c37a89cb0b7216d415784791a5a0b346b385cf0b2a098c2b886e70d563334326869d07de0d046238d689acf226c6b38894988f161c6238822859b173c2ca82630ae21b9c25a89cb059a34b43558ccd1ad217f44134d698b9e165413185710dce1aac666882a9a5b098c2b885cf0b2a193434e84b50cca272c1f783410dce1bd42da847901ee24c472a8587188e24ac16685fd1259272e07b840f0d4717fc4984649886624a225ac0f702f212d41ea8932896b34b44e580f70ae205e42ca82630b9e24cc484840f078a192444e84e90b1238bc22284a7096a25442458cc7171621641a0808507de1a8c1d14d2d9ade35a44e584ed0ae205e42ca82630b9e0f1444e8d7112ba32fc6248d2d129135c630589ca9adf03dc0bc89329ad303dc0bc840f1265359e2c284f11c5d100601f803b080134b6383858919db1a843618e4099a716142788e40939705e4131859501ee24cc20785af078a227430785cf0ae2255c499840f07aa0b344a4858909e2272c7174c2789e2391a610c057006a00cc02a82c3051d199e245846081ef10bc21b80f6878b15c42ca82af078a199c2dc40f782f224fc0bc859504c6308407b4c07823e0f5c2e78c490e0e1c0473c86e896fb325c6bb8de68cff098c61346499292389448442cd888634b435742cb929212044ab42a783920b2a0bccc070c9205e415387130cfa0b3418c82631b1e182c73688531ace2142324c1790e2619f4736884a82f30a9c16684f902f215ac2f24179854e08840bc82a70632098c33f860b16fa0abc3244b7d8e2a05e433f8b7d0d8619a45ac842f1ca92df6334859504c6173c1e28cec8cff0a9c1668d8e82f30a9c0ee81790442223a0bcc7150d8619bc18c859504c60abc0bc4649912a359c44b42a7854e0be432442a7854e1c4c33e87150d860c642ca82630b9e39b442b89250ae203dc49e8b7d128e110c33f86e896fb2494663847912271be42f642a78e2619f473687150d8619bc18c859504c6226c157857302f3377c15482a7033e05e2488c5010a551b462868e068c6f144c72943f98a760eac23c8d6e871b145c1c6418f8c96063a0bcc7150d8616e4389867d0cd20bc465c8d3904f2153413d817907f218dc368484989c638ca263c4c707651c6e2e7850f0392) (ReplayFast.packedGroup 6 0x145c1da8bdf10ea238418e82cf105107862c1892302be0ac40f08709192d08360968d3f03a208320f0c583120a1094158824902be160c0f08457184626f40b783490d2613742e48443122a2154286837f09de21241d183f9037e020c66d887488af308c0af86cd08f209242c1851710aa375c126887519d620a21fcc50f0886115c62641e18562308c0af89bd0d9a06941a4869309ba172412485250886160c0f0845107f211ac34984bb073e0e8c2838375015e122433183ce88d70e04234c43112750fe60af82b109ba0d2461189bd088617240f083f888af0c0c38d88e083c31a4c1bf81e10da1114625c81e0884b1c4c30b815f192e0ac220ac58312750fe62c18914879715ac2c1815f056210cc21c893b122a13745ce8922878b313c61643a587ae0d241fa43a18b96098c348870e871b0f2c1d280ad0a5d08ee26a8349047631c21b7c7130c2e325a175c59b11850b2e2cc8c7c8493160c461858304920b2c191882885970924158856b0b0639c44a942498b060b2c48a843904910b2e12482b102be13742c1856b124610cc5ce893a8563160c2c3895884772f2411d42498b06256a0afc5830b12057c4a242098a32101a0afc15f0b12247a0afc15f0e022dcc158858f1cc20b2c175415f849215ac104815f05de177a104c58904920ac42c78c7d041210bc682880b10ba1b2442042099a0a217a0afc2b10b1e09242c4815f071a09242c4856b192a381418981170bb612945de87130cc224d20afc24918e2057c2c4856b06de325470283a10fbe1f742ed84d309ae082428989628743162412482b106de057c2b585531bde10bc28985db09ae25b441b86c911810dbe2c4824902be0ac42178431182215ac2a788e911da0e84289836e85970ac42c782490b120f14638856b0aa60fe40ee85db09ae31f416543f99a0a21421e2c5890492057c1588707078a147c2a783d10dae24aa1e8c42f12690f162c78c7c8743312c36b871485630ac42198589126a0ac421b815f0a3609242c4892b072f15ac2a78b750dae12a41a2c7070bb50ac62c482b084130b8c2fb820f02f62f620afc209068a143c2c782490b12161c2b585530aa20e5c46d83a118e2177c2ed890109ae302c4a18e05192a074408b83131b9e2ef4487871518fa1a8449a842f104624ac741815e87431c045b98be711790e5e28781c9063a0be42f58c10868b0d142c4894886df176c26b88f2868b16244a08433126a10e421b890f160224aa14ecc6718e108262c48873053a0d142c482b10492162430289410412250a14ec589068a0a741938948868b0bac1b78344871b304446d436f862609242c4858f0ad6154c1b789410a0e2f8c26b84e310462e3c165436f89ca2f8c4a0434585d609242ab834506de3164177858f0ad632342ef436f8b120a7614e88da868b0d142c4890e868b16241a2843112690d162c78c7d04910bae2c48872859721444a1893517462402158c02311950a7607b88bc84fb164426b847f1af109262c48587128d086e2c78d310db1082626b856b0bb635dc2c884ff08fe11a4716858908ce160c292849909ae15ac2ed8bc50e121c1c61186cb0d8614ac2db85b5016a0dac20a820905422d8a104c19b007a1624138869f1be21dc42d841e183c20e8a0f5c2730db1079e37b8d631379071e60c81a7035216da0e1c58f0bd1066612e857f0dcd06262f786eb0e2505ce37c8d1f179505ae0fd8dd4823307d40b5404989da14ea011cc6b0b5e2394024895d124e04640b98023057a0f1444e825d01b206244848e15170506262b8818901b20e5c2f285570b0a2fb44a48b9710b207446db816f04fa19ac4de418989d613e427882cb10b205f44a4402382e601244ae8c6b11ca04644938587000624243eb87d31b1e2f5c110894919e606dc42c8349004602141a88a0082e70464493804912ba31ac472893f1b1e25240b982670b0e179430584c309ee255c1758909022e36b20b9c927023231ac47285af057a0f1444e8b5301b20bec70b8a7d10b2045c68b4119924e15c4024895d18d623941778305078a227412e8d0b0cca046449f83d702e50466177892718d62394024895d060a22742b883c504ba342c33686a501b2384c08c417d85f612d20b9c5950b5e0af41e289b71139052673f8706828b254428e8932809317642d780490c1d02f60ea8ca8809315b463588e50436012448484e3017a25440a28859060217743848c230d26194c0a4817312921b344934173810a13a42c4848b02e50526042847902922524274858902e72e2c22f834102de2e4a0a4c0850292114467e8ccd0745052630c8926828b144c224890909c61f5c3e983031c0a13bc0e88baf022e083c0b7818102f625245ec893f08ae249a05ec049043631ac4728467017a21641818e0509de0744107816f03022e644a48c4908fa37c443c86c70d52379a05ec0491212138c63588e5043614942b687d70fa61f543e88595060202142ee87090e0e1c2c61186930ca61b4c361863b0312246428b8bf110f202f44a4847d1be205cc7138345086224fc1c083a102921fec0598199028905262ca82b10b76042c0838148817b075404285250bae111c274858917ca0df41d183a106820dbc3478b8b02de05f423c81e716f60e3405a84b3038e070c05e83cf08d21a5c1988612831315b4024890909c6)) (q (ReplayFast.packedGroup 6 0x32f403646fd810e006437e47df81c619b633689c08cb7196c12347718ee2270a3eec4391a751f56085810913691e962ac85530b8e368432289528e1f1c3c4e047a1851a366a3b8c9cd07f6264238dc2f70bb90fd61ea83f484cb010c06782648e1f111c2258dc28dfb366403180dc8df715642b18043008e103237acdaf17351a9602086a484cb1134225803104c91bce1138c688ddb080411546eb833a0a940c646e78632219a372c7b50d561cba354c6a9029605344bf46e38a5a2f0c1d146a9931e055c4c046978d2e12ca352c033089a112c03b80c900491a6608d88348d2f18344ab41b38366065a348c2ff05e223da346c89d05fe257231cc63912ad19de33b837706ea271233bc699139d19b60318d988cd713742ba8dc7192d0aee08982ba8ccb0a246ca466398362572259c4b312b519864728315118d19666de8b9a8caf1a6c3838b7e849f015c029824e882b017c02e84148c8b36944e8449d888e112402f805d093918e643c824110b1188e223844d03ea06d40c2435187620d4230cc4d71709184e57c8b0503c627a2308c083028d17de4388241109d0b9e71c82e68bdf13d42468dda85770a2415d451b87b232720e1c50d0385011628d85a9008917b60a88b1f07722c8a2f5c25d055e06422efc4fb17f1164e5e685d5001615a41f08d75004916260f786ec8b0f1e843d280668b0713e42f2424b834e092a285c38108450876285821c87fb143c1fe426189f20c1c0e882610bc9153630b8cc0893f0f542cc854c884b0f5c64544158892111c24f41ed83da1c02200cc71183a26f21fec67707fa150469b43fd977a14f433b43f1863235fa1d1c4d70bb9087618a867f0316195c10e41b9837206121cbca4702a22aca1acc5e313ea14b21a2c57f01b209fa1a1c0e11b46344a167c4e318e50a7e1818e0504ce2ac46d58c5084cb01c401241e18baa388a0afc00b006a00cc14a41218016015c01a803300aa34d2062c0f71025002e2b5815f03c21054167859307aa103c1a285cd0016137464b8cbf0e121c1c3808c230d421ab43618bef068e0fbc1f885b90b6a30b41a180c1020a11f466f83fd17e60d6414f863901d1002e0f0815f0b0e0e5c005848112a9002e1cb834503c20b3c20a826502be161c2b5827107aa103c2c985b50de61a3420086fb18461bd45ed84430b9a39243e5882b12aa32ec26a8d6b17e611541a180c502d2002c1d48439122d002e090812300150e5e3028264868b160c2ef846702be07841678415081e0e8c2348397068a243426e82650b2616242b58425070a15ac2da86af08f224e416684ed1cc9177e2c38937127a057c26e856b03c210542c982cf081e11f46bc442599321bd21a2c1e1059e105420783d50b2609940af856b084a0d1435686c307fa16d4357835308f20b34219860512e50d160af85df09ba15ac1a245df84ca161c219893c89fb03dc4694397872e258220ac265086e1052243c48108fa252a20ac265086624a420a815f04ca0b3c2b584fd090d16ee46080f711bd122e47180f71189121e21c843712150d1e1a3848708a50b3e45b848b11aa0b3c0af84dd0ad6098c40e83170aa114266028c32884b164c1aa85090849122e245858388660992245c48b04ca1814490448b8b0e24942dd81e10a0a057c24085830ad6325c2458bc50e1208fc611884b1be20744702830302de081c3728d211bba0a3a2ddc2cf02be247464b870117de21b4132855719fe045c21b8439084610841c183d912cd154617c8c6c8a9f0d0427544fd89ba2e72275c4ed09730e241d543cb87961b3225ac4cf0755099613281e10967008c46344a981ee22ca1cbc587072e241a245c4810a0a09045e2439784ca242424588fb02be13742b58397087e2e7447c4397891623ec28d81e1072e23f2245c43311fd115e2c7845686df0c741b74489864622ea235c40f08d30d246388c7f194d115e64286ae884b11f463744158b0e24c21fcce210797307463843a38b0e24f21b7c321115d0ac61908e7083db2dcc5f341e983da02b40f4426586de161c41583a305620fe43898bdb19bd002e132800a87470dbc0f082b102be161c1d183f912aa24f424083ca87470dbc2c383f9074624f21fcc36f0b0e20ac67788c487470dbc0f082b102be161c2b587170e2a308c35083a307f21054212847d079510964b2896f09da0e2420783d5181e0eaa20ac34918a6332c4b743f986de0fdc2c385ec8747153c0f082b10e2a119c1b7858707450f2e38a86c312250e8e2f68e7d129d0dbe0af83a306de300a1d1c1e102be13742c7856b19aa057c1d18707192d0e8e0af836f056207842c78c7d0a9e17a427e850d07461b5c1e58cef1042207c21d881a879722ec45c843b11690e8e4128323117d0c9606481288563161c49282b110390b3e2c38924856307842c7815f0ad6137466a8323116d09262c786d91a3e1aba0f0c5830796256c21281e1059e0922076c2f701d9092612482b10b06248c42a891510522abc23442498b0609241758d54849309241d184148493092427685830aa60e24414831f064a23845f288748747057c63d82b0859f0784212815f0562137412485830aa60b3c48a83f906263254470831d10ea2e8c1d143f98b060b3c48a815f05621374603892f085e0e8e5c2893a859f160c0af82b109ba09242b585530aa2) (q (ReplayFast.packedGroup 6 0x118c232848d0f9a1efc12c84bd09861ee437983130d05057e0af81490f99057e3978175088608f401182fd18661c243838701184619a45bb87650afe172c2cd825d0c9a0fac13f41498c12003a013c747001e008c4d687bf02921ed4013879709f6057c30487cc82bf13540188037075e0e141c4879b170a1eba0a4c035006e1d6a013c23d006600dc1a480d91505003e011827d0f8a15b411f800f004e1dac0bc8787094e1d345bf82fd02ea0abc12e8148804f003c13e823f09ca008c3e2856d0b1e084c013815f0e3a06443b082f7038a2ecc38487070e02308c32986c316e60d1c0e3825b0ece07a43bb850109021abc2db8bc5021a0fe212dcc230886172c23583cb18a61b443b684790eea14743b441e9806200dc38281c30ed1071e1a386c3038a163c2e5825f02ea25d4159847703d2071a0c8c15f001e08fc011827d0f8a163c0ea84a70e862dfc0ba87090802308c3b386c10d561dd424084490a3e1ddc2038c7d0edd057e0af827d060208fa0afc0230b9609f43e2858f001e110c0bc856d18661c1c3808b7304f6057c37483d507ae064425387890f1610ec0e18784832309f43e280230b1e003c22185cb047e06443a3415f8f8a0ab4007827d004630cc38386a10e12308c2e5858f047e110c0c884e50ada00c401b854b04b60a6c0af8e810daa1d5c286874b0e0a35943a4427b8f8a003c13e802318661c1c36185cb0b1e08fc2218191089e15b42ec8c610b722d6413d86e904b60b040af858b0eaa1d3c4e58c7d0ea10b0602a8057058509ee02a8033006e015c1f483e7058629e20c8cb7f05fa0abc12e8e56801f08fc011827d0f8a15b42c785cb00aa00dc02b83a10e0e1b0c00782c104f61f9c3b98753055e0bf40c885b884f7003c1d0870116e6008c3e28035006e0ecc23084e909e6104c3a383a10e0e1b0c011827d0f8a15b42c7827b0dfa16e213dc27d047e0bf402b8055001e0b041d087090d261c1c19380230f8a15b42c785cb006e103c0c887750eda1ddc3b3851d178e1da20c8c669055e09740c8827b07da26ca209c6d90fd10ece1d087070d8609f43e2856d0046163c23c85b70dfa1d1c007c3a10e0e1b0c38486cb04fa08fc27280230f8a15b42c78035006e015c02c82710016129c1d9868f08c613a42798479094216dc2da82ad02be15742b384130f0e1e3c3c1840f0a0214ac3c483c7001e1e12209c10d004e05e43b5871d0eee104c280852d07f309142d843b38fce1dcc07b878c864f09f411f84e50f8a15b464d8327074309f43e2856d199e08fa193c02304fa1f1411f858f0b961c1c1d083270f690e8638386c30e121b4c011827d0f8a2f842b6858f0b6e165c1508764864f111401a803708f211fc230846309d2002c3bb87e90eae0bf42f542d189d2118211fc72f135a1efc0e6802304fa1f142b68031006a00dc28084d705a2082c6d8823f05de0e8c38486cb0a5a11e424084610f690b4611e827d0f8a13ec27a87b507f21e5a13ec7c50046163c3e683a104fa172c02a805300ae01641d987470b0e1e5c39783270cda1ebc168878087671f341d0802318420c1418487290e550e863e6827d0f2e09f41d987c5074230bc3b28d570f7d0e8622180230e661fac3f087590af6308418282ef0f22071419387f107ae1de42cd83a0864f13dc0188037064d1cce3998c210e8d1cce3998747060a1e02399c02302f21d921d9c6770f690c9e1c483b284fb09f433b87b50f8a08f41a4805700aa0b0c02983270eca03dc39981dd04b21f7c1578747094e1e023efc031006a00dc59c89f903c62d1a399c023069200c401a80f70e6614046fc872f047e073427c820a8e671e3c3368732864f26b4397823d0fbe129c19347df8692015c02a82c30e8e00d401b817516721bf6157876484fb1fb4401827d094e1bf402b8055058200cc01b8b5684f30abc12e82788fab00ec62244a784ce04821aec175094d003e02a800f06ba31e2394c1790e511e9623f87f28f27110c609477d95aa28d455140238046180c3e9477b8aee135c5ce413794e204dc56c475b8b0232c2398cc4116551be61828c2a8a43042453d40238f8a008c11e83278f0203dc3b2427d8ef603dc3c9423d80aa014c02b80590b0d008e02a805300ae01642c380230e621d6c13e81d5064e1484007800d00ae1be411e82391b3e14dc72d86d7885604aa13ec5770a4210dc3d487c50f7e103c26b827d0bb61ee438385a90dad1d6e02b805505860c9c0ea8033006e0bb413387650e8e1f141578b568e63008c2ff87cc8cdb0c1c336470f89ba139439846fd8ef61d6c15788028df3014c007800d1a1e10f404c40238efa008c40246bf860630aa327c4430d7e193c4ba429d853a1be2379c4d717c519de2c28c268cdb073427c8db08cb7196c0b146458016170c15e459f8b3e3512198c33106ad0d4605c86f280db2704223844b097e01b4265835080db267c03682658166271a036c9c100da111c6c5870f133e0994226c9970262262a132c5630ab209942068771138e131425f898b027e26fc0b5853b0c8a24b2036c66d1a8219b4071806d133e0a24037c997026a26fa036c7df0e1e27042628565088e12fc226855300da14ec68e86fd052101b63ef899f0faa1c3c33b8997026a271c4e889b9137e1e940d5828d010e07ec4d2806f04a200b44c282130072) (ReplayFast.packedGroup 6 0x13a43c782410a0a002c231847904be15b45e24055813600dc02a8cb30f69015604d8035006e015434787b480ab1cbc0ca825f05ee070412f82f7038e003c00880570326072436e805500b20c5433f8bb50e1a17742b681210fe901663b984e90eed015604d800b02920154029805700b2149428282410a5a0b0c23c87f90fea11c40df41c984be19f430b867f0bba15b43bc41c1813600340058035006e1ed423184e9091a07243df419584be026c01a803709a61a3c3874121806a00dc04d800b08c611e434784e904be15042b682a712a61a0424686d30eee30d43fe400d82921f4c006809b001600cc01a8b8d001e099c09083030e761cbc120817d843a1efa006c09b001e002c0198035171a0c0c1278053001a025c21c873b0e461e6c0478a31006600c44ea813d1415026e0be800f0022015c0f281c1013607a423c819510021f8c11e87f708f6082c3ff419581361e5c0ca872f001e1cec3a381e908f208f413e86550f6907a60f287bf038e026c3a3817d0a0a1f343cb857909ae065439782fd04821b8a0cac00f00a6015c0f2825702fa09ac0f4409b84f61e6c0e3827d04be13643a385c90af2176c1e384d90a220dfc029827b03820034007809b0022015c38487010d2a1b2c297852b08f2085c1dd898306a612dc1668215032a28fa10bc3c709b2003c0088057042e086425b819313550a6e2bc8e7a84f7052413d87d284fb07943df427b887e1d1c12f85790b92079421e87bf0f521ebc3b283d904ba1684668425b82aa057454e41e9861a38420f2c74702921f4c02b8055043a0b1400780530022016412f85c90af21cec3e281e508f2096c3da81e90b0e06543dc87650b2200cc01b825d055e35140c58b4307d629ca12dc7c503ca11e4227827d0f0214e429a825b0e5e195c372425b806200d461841e584f61ed414d800f0022015c0f2825b0f710796007873b0022015c233819503c90a6e007873b0022015c2d481950f7207963b282af03c909f626e800f0e760bcc007873b06361c8a13dc035006e0b4212fc17d0f99096e0c98c24843b052430087d283cb062c596417d82fa070433b800f00a600c401a80570bf617f46108257040e015c02c84a3001e1cec3da87470e5e1f143df848103c905f60e08677001e015c02c817d0612093c2fd85fd09461cec3da872f0f8a1efc240824116a10726007873b0e5e09040e4420b832611c20bec20b038219dc007801100ae01640c9817d08e217f4251417d838217f40be41c9801e1cec3dc87810eca072410e417d82fa082c177800f04b61f1439d87b90f020ffc3b2425b8f1e254c3bb80f70fd106fe0df87a482fb015c10581c10cee003c0088059060e17f4251819308e21f143da87b90e8e1d94397857308fa0974157817c841717ec0e041e5801e014c01a805703ba09040ba8253166d07060a487d2837f120423e87fc8293071c12d81c702920a6c12f87bf001e014c02b82570a1e179c2e58031006a06fc39781c10482082c37c87810eca0ca473a81e51661082e33b87b5001e014c02b8257006a1d1c0ba820b05f62cba105c2ef0bc60ac20dfc1c702920a6c007805300ae095c2878031006a13e47088bd104160bbc3c081bf0d0a1d9212fc7c50b1e09ec38b86cb001e014c02b814904ae0a6c33b81c70a1e00d43df87b509aa120429682410e5e09f47088bd10e8e1e04177825e84f709ec0e342c3806a00dc723846309a637d2159c00b171905260a4860b0f99097e12f8d38856319dc0ee800f006200d401b824f0e8e1ed427081750c9e27ac599837d073230a214dc1490f9909f6007805300ae0c2412b8e10847b00d401b8e28829308f40a4856b0aee15d40c887e68293071c3b282b1029109ae0078053006200d402b84fb03a2095c105423d838e096c11e814904d609f43b387791ca231c213ec23d04fa39c40a4426b847a09f40a4850104d61daa13ec56d0aee1faa11ec23d00aa014c02b805904fa30ac177829b0aee161a14dc1490a0234cc3b2427d84fa0acc2bc814909ae00d473d8be31ce21c043ba876b16e60cdc5df87730a8a0d24641427d82921f6414d8766847b0524007823d0e7e1d0439b8c710e022dcc13e423d829208f43c387610aee0ac211ec14909ae0be411e42b382921d0c3a6829b8aee39c211ec31d047909f61f8873484f72f9c3b2425b86421d9211ec1c907f905260a4823c847f15dc1e241e989d207a20a4c7650f7e003c0a4873a83d300d401b8666838f003c39d414982922f9c389861718e21e5c01b8031071213b41d741498292166c2bb800f0e761ebc3a3832104ba32aa0a4c1490016166c2bb800f006600d439d8781064234345c6871305de39720a4c2630632166c2bb8cab0f5d009e12e879280472ee473d400f8292003c01381c70d7e26b40e6823d00461d943df87810f9a0fc45dc81e9006200d41d18c7105de36143cb41c7801e009c11e80230e5e1d940f481c70f9a1394076878118560bbc6f1872281db166c07641c78e5e009c00786f90f020bd400780270eca1be43c0826300460c6411e81e90e5e39d424f85010a1a1ea40e387bf091e1e6a0f4c57b0aee1ed433b87cc838f008c2838501001e181c3fe4191806a00dc279846482bf14042964027847a003c011805500a600d401b805700b21d1c2bf802702be1ed433b845d0b02))))) (q (q (q (ReplayFast.packedGroup 6 0x127e0728a9887770eec5914495987a29a409989dc891f05044f2413b93d204ec56c448d93c604f4533447f95562c640ac8ad888ef209423d882285e30bc417f88e288e304f4501446d965628240a08b608113350c044446796562d8409f8a8a88cb2bfc2948b1088c713045e94461897a34ba0a1c461028629c2230ce09028204fc4ee4143828627a2101cb2b15ee04c454541f183e2080a22ec13d13b11146228885488a713542b78d6d0d5d0c7e18f8c1e88a320fc635884287fb0ff442a43e782a60544529403f807e0f9a21fc43f1346251221ec80f048220220d5ca3d155a057458d40a7887a068c0d58b3c814b02940534445898612d221fc4811299104e0ac8ad287772c142948b2a807b00ec01e41919442064456140b58162104a053c77d0776289c0ae8a8c80d7104c05a80a680ab0154315806a807b00f401c8a16887b2cec0d28b5a887729240a98a1a884b0e4429043c782ca1baa052c3bb078e05540a98a128147029421080a2883f107c51c4421815e02a44e940a393ce028c51c40a5815602cc05289d6883f064458b40b7808202dc03344139a4e1b6c5214407902a0c6441641bb836a06ec04043ff905212044114315862a211a1fec24110e90fe65368a6302a2283a1f5ca6114d6054450640fb820603ea0ebc1d710ee08da053c0a714710fa61b58b6a87cf00e450f40fb820e03ec55443dd81fa042c53243db82a628921e4c15102aa2b1a168c35310f106be0d78b4903422cea0d7c1a3034e2cd20cdc1af05a206a40cd8b4485a306bc59f819f169506be0ce81ab034e2d020c9c40505a103a611281af032500160d182a30c8619cc33a86330c8e0014074435182a605444ff835113b10ad633c82b486ff16641bf43c7952a2b540a88a2a87770eec0ad814f02b228521ddc77d029a052c50e43b3845a01e2141c28317490ebe60b80e8874b15fc67d430986122f020e6c1cd088e13d426843a399d21c045f78bce8743032468841f5836a07d412c439986ee06ac2d986b28723041c085810d14d508e603b807d04710e2658c8a8102622bb2072c0e51876052c0a88a2e870f1a6440b409182120242169c1c505a50dc62bd857f115502fe01d80bf054631121b7c83d0646201a1b4c00b04ce0c145ea42ad813e027400d805d0325086e23d86aa83bf15bc34d86c308aa16dc0b782ad04f9008e0118e6882e7120426a856f08861cf439c81730a0617fc43c85cb0b1e0da4438838318be1c5c124821b18461b2c25d810d08a61154488815f06e206840ef83c918b90da643685ff10f210bc1b4417390d605cc21c887882e721ac240886d02e610d4437436990de103c1244367896212b420f435386de1b9c43243159206090443442f3888e16042b442cd8a7a1514179428b89ea376a0ccc1990e2508762368b9882f71734623400d870e1f0c00683690f6605ec10e879f0aee32041b3421d89ae18343de417b85fe0be418087450efe0a7c396401180e204a2006c7c3070e1edc00882ef005e01b417f82f906021c7c3cf87ad0e8a1dfc39685770baa099c64a8e0517da0c4c092821d001a05ec2d183150fa20cb43798de50f7900463e183870f3e1eb42bb80110f2a0d4c218879880231e7c2bb87b7005200bc015842f0f4e0fd435386a10c7a1c1c0a38c330bba045c3d984d708622e1c2c087bd0f32156c1f182cd002212541aa828b15090d4e2718353179217721c3c7cb0c121f0a1bfc0e70d6e17c21b4c02d005e19aa1b3c3d71c550d4e014802f1c1500360068592869700341a54347801a1c0a134c00d04d10cfe0068d7a866300346b94329801a0f72193c00d0be90c86006833e863700345b74315801a2f62184c00d070d0096006802480cf003403342f78a2a38f2179cbe908410b462b1855b0ac215546c442cd87c20f6c1b342c581fe03a2161c5cd08490b06255845082e714040b942b18aee2e72129c57504a502f62eb80bc854f139438d42978ae2332a14ac57b0749082e2b7820a85270da41984031872200c2148c00b196d0a3e0058ca084fb002c148427b80160a4a135c00b0d4506de00581b684bf068434f42579ba22e9a129c5c9197d074e27681d2849f36645d5423d8b92212210ec00b052d08662bf8d0a842f173429342158ade356a105c58f1bd10006080800083db002c6af4119851a0462048c1a7012107a60fb8dd483cb20ac40a82f71011072618082ff1075071e0f68bfc83830c1c6c741bf801a39645ff4195829a288a0c8c15502ba2a9a0c5c9e916460e6c58e417d8a9a1c4a0a4c3051b1d048637b8d630d9903be635882881370f0c1df84d0812b0c3c18882dd0103002c14a4059822203bc07a840b01a5015e01480af0c41015601480a30c29014e2df85c3042100de015802913b500d61ec8b78806701c46fd403183ae0254040401189d212546ed400f8aee313c6a9400d801a026c007873b0f0200cc16080310292003c0088057032600dc0be87d30e761d941318315006a0ab433887b90b8a11c201ac037001e1cec04d80338eca097c0188033006a0a3c17785090cfd00de00687808063003404d800b001e014c0188011006a00dc02b80550e6e1e34347819108c632cc27481930ec21e0c39582530f1e090402c8791091a2374042818b13dd0166006800f00aa1cdc01b809b0f1a32cc39580350d1e) (ReplayFast.packedGroup 6 0x26144bd83b90736257a20ac43f098a12fc20a853b00da0d04255844d017616c220ac06d068212ac20a844d889a34fc2d8443f812210fa037c9bf133e01bc0a083a112f510560488414884b01b422387db0fca0d243f7408980da0d042658daf011101be037899e87470e8c4864091884a16e4036802f068212ac6df899f089a265c4e389cd130a01bc08786a906e600e42498665135e02444dc44258b7201b41a084cb088e01c430684ab011202ec24e89af13a2109429745b98a3e16c43068d411b5636442dc43918722179233bc0cf002112662fc832a887f111c2248499087e274228fc99f0a3e265a33ac9a9187d19ce21483e48ce3047408d88d88acf0a8440945418816101414744fd89fa2452231c4c9099a130c2b34461826627ca21ec43d104d0a8623082a30542277c5478133153511862a082a513e22bec0998adc840f118410384631776061a336c81110520abc40941598cda05640a98ad08cdb2a7c0a78a908a832a8c4f081331529055e2a0866d1466055c54f466d829a052c50d45b380fe1b5a2d8cd93133d104e2d885b308262a8208fc11f10410f2652b83c9163516ce0a9814f152516c65878abd02962ba21f4c37506e60fa22bcc5b30b6215e4585466b81920042116c22d0135199e17584b28cc30744649465b92b2226c15788c48c272fec5ae43dd94fa2c3409f8b52840b184c3988850816302c432d40fb87ba03ea0f9c1f3040a13421fec3fd12a50bae2c782ea8caf2c6409989fe890f281c0998b26872313e427b8cf282630dcc1b58b68820b2a140988af081f703ec243810114bd040e0818391020916ce08585b28cab234c48a8c6b1169042605d82291bf904165858105021229ba248c373079a303420c40678922019a327c8e1055e22ba326c3730c4914e629c891488330dcc20c45eb8bd630b2324cb6507f62b322fac9230bea235209eca89164e04f450343e39b4603841f18b868bef17dc49c42f9859a3322178c2f1110e0be444d42fb85f60c0417f883c8c8704c4508451189aa14421ecc3d907ae246a31ec88f12460abc45b462b960a2b8c09989f68c3b38043038b9b0c2b016c071460780320382300cb0d1c3629f22feca7d161a04f44fd45fb826e0b6461f45a1912622ec157893a804f1684013436580c60d921d8c4ed07610bee45682fb10c103de45d80f7123917d663588b685eb0bd473a45ef848221ba2f5c61b0e32070a07bc0f71275114e2408452895312a448245db8c16255a254c4a911f5122e24589588b03070c5dc8d06830306042f742c38e2a1c4c72f82c2875700ac62e408d8b4a16046b04075811a2e6c1d384ed00ea0eaa238c471163d17665918af302662812226c44d133d16ee183858280ab00e402a448787ba03ec5374277961a29c413b8af8887f10fc4a1848712a516e62a985590b8d16de2db8a3282b705540ad8ad88b6f2b440ad8b06822304446a842c585460b12135c48104d516d60a089e2896b151425a8e4e8b6704040868a9e8b63042407e8ab8864b01dc19281428b531a4444482f91159073629181cc8b4717042de85688b2f017c324457981fe2aa22bac5770aea15e44534593964e2b3c0a88a5c8b1715b467b4589810a039c4f1458795562c7c1fd8b268af7054452d41c98392215c17d889a8acf0324718454b8a96254a2b0c9a1026625f2246c48d1555156e4a988c1055e225a22ec45d147503be40980ef1029155625988d9117605e449d454b8b7624822a0ca9114520544568447f8a8211fa2a2c54502a6054452a4545958a055451145418a82054c0a58aec8a832a640a78ac4815b150458280ad13d1150605880ab13ed14f646f8c6b118114e645a82af111914be49089430692240a296c4dd047d086612e821883df310c0f7435389ae187210fc21f04521342168c3530cc20b42295c52b146e2a940ab8ad68a5714ac5168151152d14ae0a6814b143d149e1c28c4285af0b5c195432f85ae0cba290c0cf1a21109629489c68207040c212449f80ee0c9224bc0d5093d0f7608183dc884302cc210417f892e05fa193c2e1064d0d662c28358871b13641c64139931a04e44d0425b9482096c50c81531461147e099897a87b7145409641ab83560f241ed448f9a8e123a28ac5d719ad123e2478b9a8a231b1422a447188e22a12287c201173e01740c245098a122bca09cc131133104d6287813914e204d453441398a1e04fc09c450f94fe2c4c0988aea8947129c251852908d91426571852915ed141e170832a89e700440a144e19baa050a145c28b164512c625684b10a520eec145ca87027a28120bfc17f0515131e26a84db10a112ee187830d04020202258c4b1165512de5278151157d127e03882dd0251123e27d81f309a102d625e84c680d702d40354227844e1bfa09dc48f02762c4a24ac3bf0b11124e0fd8dc8826f125409b419595e62a1c0988b2281cb127c07281951875019e249806685d30ba418744b59556057451d44a3969e128c582438b910e223c44080f7113100761d6801d071632ba247c48f13fa04cc575448f826a123a258ca8b027a2822256c4ad1609117622e8a10895b27dc09e8a74895712fc26583aa88cb119458a44a796462d7c0a08a04894705044fb44a185b20c3a245c48b124904e609c8ad884f709a413d40c5818a20a201fc03b007d)) (q (ReplayFast.packedGroup 6 0x233205ec0bd09a6175c1da8c730e0220345f78cde824720b40b382c7083604b4091846f06162baa0b3c2c7083604b40918089015e04862d4830d15d502be17589568113249c48483490112048435d86a1015d048637b8908815f0f5c1d24057831a192c02b4089913e137c454834907021d743af86f702422dc40f386bd0d76186c0d283770d261a84385839f19fa0a5405781070c3e191c0b382170112325c456416782ce0b040bb415f8c1624840af81b5060e160c2ab85f91c9506d610a844f02be182413481df09f20c1c130818783a2083c6a781b5030d08560af83071b1e247a0efc22102bd05ce114832c82bf17fc49381730c120af431e815f0c3a18020afc15f02e6182448f8d8f0c7a0af465a88b70b462d520b9c149123e057e0af85ff124d02f61c280bc82bf135430489230b1e15bc240817302be1b7c34d845503be223c0ba884a83bf0c1413381de82e7248c2c784d50f3e1e8c4258243048209140b98215111e0c141338df304d6399a10ac4810ade163c28081750d56085422985110d8e04341b98b731cd21892184c11d0a150bae3048269896609a4110832b057a14042fa838b01b20bac077831f171e2efc2aa871307c619f453b8cb90c9d09a62808309124609a400588990ba2155c725832d076a16142e582eb118620a448a894518be09745c787150f2624ec1ea842f125d0c262e882690aae392c19683b50626161418381d109f2363464887150e26247c3568bdb117a243c4118d03185a0f44495427b84220042134c3070005095e1b9837716cd05862558c5a8027004c2b240678026019a094c01304f50246009830880a3004c1a5404f80260d1a026c01304d1012e009833e808f004c198404580262fda021c013065101060098326804b004c190401780260c6a00ac02500271c9c00a80130082010c0228091008e01340258015002614ac023804d002a16cc2f7804d0096005c02780511b52196468d85ba812304a40484047808a1f5c12b850d0a0216642f4871317b6011c3e78bcf0f61011e286859904ae14042f487190c7e011c0208043086203942c984b50b0e0d5408b83130b8e05843ce83b9159117be06e8015002604dc2f7812884af095c3e0450d8082010c28680e48bdf0104021859d826e050c16c84b48a5709841b48b9b01be04da286cc39085e1eaa1aac047008619245b64257802a004c1aa812b0baa10c4217860d0e4e1f24286801506aa010402184b5062614ac2c584d304ae144c2ce452b8c0a1f5a1aac041008603943934045808a10cc21b843900260054095852b0f761eac1aa879c8a1b182c3e741898a1a06222e3c04700820fec0a88a588b3b011c02080430f761eac3ce858706aa29640a88ac88b270104021859288eb03fc23a452b808e0104021852a89970e1427d844c883f224445c82af125d0f9e2bf859c8323107c1f3819083af251444a82af117900c6265803080f701ec0eb809880df15fc1eb859b04ba01ba2bdc3731a9911d60ce82a50fa9101e1b9810d0c410e6e2bd8aca873304341cc41b381ca0b6423a41838366060c2e342c3880e0c8c18b88e485270dac1cd8c89052507862d381e080df01bc161409f84d6363203dc07900f6027a2f2c56d1af1176e34c836111e1112622488208ad319bc2b445b987ca0f6a2d8c00b1a49124e27784928b470c8c40e459587e2204a2b4c59519f115962d38329051d01ee03d844c895312a4468420d8c361c6467788c10db2230a0dac05d036a0832116c3d5004d00be017822c8a8300bc2a04463805e118a0f9c02f03e5044601781108ac700bc62a4075805e01d2104c02f0411157e01785a28ab300bc6c1421f805e087a247c02f091d0f6e01783da8a2b00bc28a4553805e37f224ac02f092914ee0178e3a83e300bc0f84309805e0c220ebc02f03ad0166017805880a700bc02943a7805e0e9a04dc02f013502f601780bc8a5f00bc6e641e1805e078228fc02f1ba10d1e0178346876b00bc1da44fd805e3792270c02f1bdd13460178dce851f00bc14744cb805e351a108c02f042113160178dba897f00bc59040d3805e034a257c02f19c50c9e0178326895700bc594449d805e2f02201c02f0805124e0178bae84af00bc12b444d805e1342225c02f0ad1112640c8bdd103503de07b88d8888f13f445a42bf823a0afc29f8cef118510fe3088e4c836f099c64f8d4f036d0b361668cc286a704741a942c3858617c2212c3170ddd105607080e30042018c1a6440d82aa2ad21c3c671023f047c40a4367886a206a15fc58f0ada0afc5e7410b8216207214ec47905390d8608e838683df1bfc01780b903dd0cf649180d911310426017810884cb17bc42641bf97863872084cdc903fe0422085c829081e207a053c82b05fe2042048c32b0149001607e8004811317fc2ed400582a60012037c4af06cd01b62708134805f00bc03683410956011c02186fb0ee21092017c02f00de017c031806d068212ac2268d410112147a037c5590aca157c224844b0aa60cf421a8360805f10544e189c700da0d04255899f139a042c21f86050a4a15642628563097e043c3b8840d037e024429d899f04ca01b4017806f0882199431183b7014e1bc2048c091088e11246da899f04ca01b4017806f088219943d083b7035e1bc20dfc06d17fe10c40df86a50cd6) (ReplayFast.packedGroup 6 0x3ae0a486091b1e204c408866d05de086206fc81d0d76037c0118819103a207c1ea86091052042c0758433105a182c41386cf104613c42c28ced0e2a312c07e40eb903a1824414810b103e008c40c88210dee2dc435d88230d421b0c6694023804620b40758605104d03ae089881b01d620ac40e8023105a10cc3bd88208227008c21c882c80472074075882b0aee008c4108d7d103e0d9c30c85eb104e183441440eb903a182441485ff105a008c07588210bd60d9a07fc60b104d008e21780eb004503f6218881a804710bc40f85e7103a20ac2bb80230c1a03a2011c82b0bce20742bb842f0046207a075c81f103a13dc30488290216182c41382490db2208c38a858519d903a6414882d1056146c410859901c620a4207882309ba11ac64b85e510321c1c1ff86a1104e153c14b40e3804620b42cc83f710561834414851b1042038c40e8297068213ac40c810b053a0f541f78e130682337400580d91021038e34e86a116e61c1c6434023905a20ac011882681c320742bb8433087210dc410881b07b230b435d86a107de180c08540df885e10d44108c2d103501be49c882712ae01bc44b40cb8aea0bfc44188a31ce22292061c2991732169414740b582822aaa059c2c3102502c62e5859b033217c2025c04b051d015e1de805707d20e6a056c93b03862432055c537043d0266132892c812f17ec0a1402d878600b203dc557016901d62b982788063147c0184017802e1b8202bc36d04ad00be2478552805b02e424a4029992601d2010c4e90a5e18da002c0011332261c4d0814d005100060168001045600840fd84af13621bb44d381a11b66084c00281dd027226840a380f3132603f4058402d800210d469d40298baa175c08f4021800208ac0028d15095e17541c38998800b00045d084ae800300b409b810f1532279456c813b004209c4146828915b62b9c0178001005218ac0f1800515da08bc1564029844a1bfa000c02d026e04ec010828915ce0a3456d81a3021e00a40008af4805300b40178137027600841448ae7051a2b6c56c810f153203f401d82a315da08bc014801b003e33d404b4029805a2bcc56c89e5005203a463b862b15ee14240f18375049500be0168137027600841448ae7051a2b6c138810f15ea2a6456f82a50346279456c80ab01fa00ec0008af302ca068c1b9805704be084c37f8ae28003279456c80ab15320edc000802e804304dc303813700420382017c3c115e10086016802f15de04dc010899900f60f0c071841500c6352c127407b80f604da017c02d15e62b6457a813713ca02ac0878a99005e01ee30a8098805f0edc1e08af107f60a4a016c13702761994700813b016604dc01780c3044e18ac2ec85610bf2069c11380ad021e052c01d84870bc6032c0a7802d080e192c03d832c8197130425e828d03e20c42061c4350782380409b810f0296176421c8431076e032c06183fb090d030e09b810f029603fc06180b30626037c08e892881bf0dac419883101d618d43458dc106b60ccc19a8c7517c1032e58f8133140501ee109822f078e059a017c0b30bf2380401780b3044e18ac09b810f0bb2121c1b981a70296030c11380ad07661584196822f0462059c03d844d054a017c3b1847501960fdc19d40cb81fe030c23a81230b0d00be2b0813b016610e4017832f013502ce09b810f0276032c09b847f0296030c32b84870202044c70080df058a27a4319864102c602cc2ec411383620aea06fc137019604ec70080df0296030c23f8657058a18cc07f803b0af6176206fc1a3034e053c08c862a819704dc065813b05123804146814f034609c4087847f0296051432b40cb826e194406581131c020a84328847f1025032e09b80cb01bd03362ac8da6819704dc06580cd0ac219440ba8559057905d623f85671c01059e2308afc829f2be409989ec8297278c0998aaa828f043c23f414581860a8c07f82b50589048e061803b029602cc1d7412183f211640dc4045837a011205ec1bb04b102d62ae82850ac502be2db814f02aa28a2044c28f0655020e26c81bf18e1009e1118a50801f106c013812d06c20484305800e804f003c305844f0112003c04181d3004e249a041c00f0bae02240e884d1124e182c013c68d12ba14b448c400f8112249c44e800f004e255c26a83d712ba0bfc6418341047e177c48c4027801e02bc044400f8966182400782fb04a218e41888b4e801f12cc304889d0246249c1eb8089010623d447b84d5016a009c27d869101b231cc641800f0e160d041c1863b087e23aa013c8f709aa0f5c2e688450cc62dfc1ae800f0e0e11e423d838311ba23ac28e88b1004e23ba05ac41b0bb5020e44e892707ae113c1b88089017a257426e814501062de408e882e81070f5c06c8c7305fe320c385800f068218ec1be8147093a020c05a4145924e257426e80bd113a113c1b881450bba1c1c334816702ea05dc464825d068905de44e892712ba113c1b884dd028a0f120b3c4dd028a08fc42d414585fa216205ec5d7113a249c1eb844f06e2022422185cd076a02f44bc8861119e09740a28977043630546fb41458bae0ed443083d70b9a051435d8cdf1071051634d80270d5639144b840bd8b9a113c493837107ae227404480bd16fe1c1c3848c2302ce0d7423c88c7004e05120b3c21b198a))) (q (q (ReplayFast.packedGroup 6 0x862058c609006a182c0588d8f05de037c29e80e30e262f6c075865501c210bc2aa8c2d0be9038601a86090966008c07080b10c16363c17780df02f203a2075c03501c2008c30480b10c16363c17780df096605e421a80e991ae1b242fa40e38db212ca070c609006a182c0588d8f05de037c29e80e108a212cc36c88af09661c4c33e8b81004503866c782ef09660884011831f1b1a1c5438986690cfa03844408cb9115d03862598179110e0abc10c85f481bf12cc47088c312a60c641f885010e2639d433e80e2816300d430484b30c16037c47088c3128a254c18c83f10886140438b87130cfa02c407080e390aa088444c8cb9004503861e986b505a60df420e81171b2d02c601a86090966037c470860b12a6230c1f887150a02251413185cb0cce1e4c44c82210162114206fc0350c1217d401a80df0c1614f430484b300460c7c6c68717184634a41a084570656120461b827307da12a41c58b6315020eb411085971c3e1bd206fc8db18d622f2058c8e105ea230a007c0b1006a24fc0078948816318243058023016224e44498935127609cc2448d8c8163008c1eb820d19cd02be01a860e8107315c000407d92b6248c4a2850107aa110c058404f8a4a106c01a80830c12013c03e408386a61404442859b171e223a03ec11d006a221c213854705e20c2430482691115013e3078269009d00d603e80350bfe180c24588d5116e008c18b80830ada098c302854b09ae1542041c0350bfe180c461895911c210cc011893b04c60c5c2f0407d806a180c03e8439088d01f630180350bfe122c302854b09ae0ac421980f6806b17e4041803508fe008a01ac07d0c0a17fc30184390be610dc21980350ce60a3a01ac1170ab6196c29c85a10706107c6c0861b0e1600d414d8898806b168420f865b09ae15b401a4083810610dc12a40838bf217fc2f984370326034414782e680fb01f406f85f90106008c219843701c228cc583815d015e2a7a070c433086e0264057c0f30a4217f2041c07d01be17e401185b7015e2b940a68a4880fb037c2fc807d087210dc0788c5701c2008a03ec0df010610e4604805b0fba01f406d85fc810710dc06f807d0bf2180c67f87dd01a2020c070c15915ca380c58340df80fa180c15e407d81c2037c2fc800b0be610dc219807d0b722c9204cc43b02a2103203ec5f3051e002c2e98211086610dc21c85f9192a18142ff860303aa01f416f81d900f2094400a82b3067203cc222802304b60d8c1fe83150bee2e5404c40e18bf2037c00585d30be610cc10880e1164a04ac143828d00e217f2070c00b0ba6084469e40df8bf2099c1768cff192a002c30285d301be038421c807881c3029408780590c01037e1338cff04a2002c2e9843d0c5608d4330805b0be61312048c4e11bc20242019c255021e033c0198096818b002c140844a8063148c01840ab8a6214d4226407f8bae01dc03f82f7065a02ac11b40c194ce054450840b3830a16c2053c1b1035a09f2041c66d1c01013e27c8261060e07040c340238046037c415881d0aee020c411804f105202cc23c847d104a029c41680e9103e147421784488167037c41580831046207401183cb1031013e306804e814f008c40c881d0106208c1a480df01c220aa027c02310322074041882301be20ac413804f0476206a027c04f101e209c28280231032207404188230692037c41585770e4a1c8421c882d18e2071c1e584010e121c1c38084790906121423b86930d961a845b9851d071a207c1ea859908d20fd41298bbf082205a40608275063a189a027c02310322074041882301be20ac2e4804f1022183441380a7103631c41e5870708f211dc28e8813045a207a027c04f10361834053c02310322074041882301be20ac11d8826809f002c0418823103a037c41585770046206421c882d014e099c0ea860d104e0f2c200847908ee05bc2d2851d02da204c40f8e7105960c4c0278820814f10e440a860d105a037c4158023103220744138c710e022dcc2ca4083903a037c415857701d620842ea80a701c620540778083103610e41c7882d039a2024076881281072054062860d104e037c4158023103220740598cc708f2020a059c60d104e140c0118819102a03ac41080df105620742bb880903ca071415387090e0208f45c88549086602ca077c0a701c62054062880f01fa183407740fd818a03ac410881d01be20ac2bb85c90302331c4128479085e204c40f826307aa167a077c827101e038c40a881d01be20ac2bb8023103220240f282a70e12194c27340c5818a2072071c0a7001603ac410826701c603f440e80df105615dc21980e881c703ac41081e101d62084219881f103a037c415857701c5029e06f881101de029c409825d0046206406f882b059e1c1c334881d01b203ac41085770b9209fc0b78337104a0f9c07ec42f103d03be011881d01be20ac40c857717fa1c1c33488291022386440940eb8046206440e80df105631c40118819195a207206fc0231032207406f869b01d6208c366860907fe03fa075c81d01be19a4075881d01de20841eb812d070e20542e780fd0c361c6435e80df00462064304860b132a17fc4148827105a15c42c784d90a02363437482c902f503f60118819103a03f440a8dff104203be219860901dd03f606f8669103a) (ReplayFast.packedGroup 6 0x252027c003015d010e001830e8073000c4624037800624c200cc00312a9004e00985bf0b86006401b84290a2900de21885c30b7e17540b08059004604dc69d80e48033000c1868012802f000c1864015826a09ec0a140138b7e17542e180150422004c0b084f2802b170c2df85d502c204d2009c0130baa008c00b82e51c7e00541f085591c7e0b9400a839307c2318c2ea842d0506050c25784b4802f175400b80470ab1005e137826d002600541c982e1002d004e1ca8127002d001e001808703f601cc174400580062562000c023086e10d421780070002004c0028037000634ec00c83f701ca038c2058409021e034c01c814d15e2065409a864507720bbc0438919122e0e8c0584037885e10d400380131a7603940718b2315b2102408e8b1f07722432009c001000e04dc06380e08003004c00380008027000c0038083042610dc21a842f00260394071840508161024087815b032a04d41c481310152318c0818089062207740fd8201046a06bc01b8ad9163e09dc08e83b9114100de01c814d075629a2009c007026e043c072400980060c42003c003011e10bc09682c70106084c21b867b086a0fdc00980370816102429080cf021e0a2c09e84710256343c04b8143084204c403480e302aa01bc049899d14e227a42b5862f0c5a18c408386890d621a1c1ab835b082e10641e683cf000e0024199833509fe164406c8085073a072c32f88a51142013c1b78628806f004c21780370032368c03d4037885e04b421a8013006e12d41708cb5062602ac0478de1025e10dc09580430192018c30685a705e6000c065891680c714e415e83dc8027023c2178de1025a020c21b84350a822464031807b0032004c4868003057e245a03dc12d0256343c038859c80c7000c096854106f20fdc1d080c901ba04ac687807b00c603e400e80e3096a02ac05180af069a32d407485af0316129c2488b26811f000c217812f022e020c21b843501320e0c211861b0e32023c005809d015e01ec108858d18be12ca047c003022e0e0c211861b0e32023c0968037096a02ac1898beb0d1900de096812f07ee34ec6048d0f1802028406a83df019212b407d80970516123409e80cd02a60dcc2fe8a71006e069c05f4099885e023c0968437086a026404e809f015634ec68780c9012e122449f40ab836612d204fc00311260bfc49e409d811e3784096812f0016099c009840300ee01c407184b50bda02d204cc42f011e04b408b8437086a027448e893f0132027a03dc12d04ce04bc00584030a3207546f0812b0b66343c03d8239015608dc65a85ab014e065a04ec2bd0b4202745868abb0192054468780e2813b0af42d083dd161a17f465a8d3b0a89023e2048521019e043c238828b1a1e0ee406f4083811e10dc21a842f0106038c04e80e502b610240878195026a0bbc07583b9020a2c7a075c00310f621f443f811d05990276001842f086a020c071808f086e045c096809d0812043c290854108e20a2c0a183b905de21ec43e887f05f2218a04ec43501060272074c1510b69023e21a842f0106023c071ca3b01c604b406f84b5036604fc0a08a110742276206fc10f01bd038e51d80e5145e043c321408f800610d40418437085e023c071811702360474072896b12d2239c67585410e26153445040e3886a10dc2178003011e246448689170a7e33aa04ec09d096902d60d980b513c5027621b832c80f714cc29b851e80f3175c69d809d18ae01e409d813700b601ec17640e18002039206fc52108b902c657a8a2f14d22bcc5738ae3021a02a401581a70c9902b60018924813f000c49e4099815a24ec48687130b022f6c30b8301192e213c14f80de80fb000c32d85a1031214e203ac32b071101060058c9500823812037c12d05b20f6c20284b4801f026454f8a3302ba2c1a001c60b006a182425980b1001e01bc03a8953125a01f40058221060a0da4001885304aa240c1c8809e80fb225c011832319de039c2b4871480eb00d430484b30a02199c2f4807d1b1e0bbc05881c10b0a13c407080350c1212cc280806f001e172c33387170e2a1b2c334866f00ea1f0c3e38899125e215412e84db00460c8c07382ab0552067419e863d07aa15fc1f3834506fe05c40b7845f06b211e412282411222063c20340758e2a01d444880230d92223a03ac6c30cd21ae44dd807480fb1824070800f01c61c5403e86c3128a075c4958b59123d038e01a86090966140433385e880fb0384037800f006a182425980230646038c44c807d125d038e38a86c30416115c2be841f081e223a070c06f001e02c430480350cce12cc0058221060a0da46ac82670292000c263825506262efc071826b10aa2414070892e81c72144495890101c333cc04fc589004501be0588609006a199c259860b1182230c03780350c1212cc30588c11186027c45e888103d622da04fc881006a1824259860b1182003c45c88c309e2161436c8715116e03641f9400f8162182401a86670966182c217800f118222ec280815f171e008a037c221060a35641338149098e0c4c04f88bc801f00d4058800f060a01bc2178221036d037e49a83a9121d003e037842f0162003c0af406f885e02c401a86090966182c0a48d8f05de057c0378323004501be33384b3004601bc2808bbf171e1c542d088930cd2)) (q (ReplayFast.packedGroup 6 0xcc2e280650852006c0188121012900fe000802304aa12d201dc039006a0004011825506560c9425a4039807600fc01a8001194a00b4027812f0046095416e8039086210a42af80831bba302201cc001005a0324177802304aa00e201fc03b006a32940168da3192a02a46a0403b806a0004652802d0046095424f84b4805b013c01d800104aa04bc011802d0026014c03d402d8076000412a812f00a200d408a803f00ba00b46e28d3f0cc205ac0ff8041074e01140b98e35194500b602e803b00020954097802300a2050c2ce80eb005a07f402c405d807600d4195805e807f00ec0008255022a00d402e803f00bf26a40268c3e807f00ec0008255025e008c01a805f05be00fc2ce8673010d00fe01d805d025e01446048c69007e10c411985c10b7a019c6f0818280bf00ec0008255025e008c0a184af00d9017601a8ca5003900ee01180e1032a014409a81370002017402f866100760b5403582350a52175c02781930abe080a01dc03b0045017e01a805680bb04dc01a84af0bae015a028c05d00b604dc388812f0046050c01a804f194a12d461f80b913520b74000867300a1017602d805d0046000407a80e080bb017c02e805b016e02ec01a8023025e1c44036804f010e0004339406d809e007425a404d80e2005c707804d00de04a2035c0bb03f602f40044057935201d2028c55f007d011e12a8d08807f12bc258403b85da0344052400581da0012015c2e308c5007600e802b019d00ce01a812f01410076067801d006a00046d18ddd0ce6022469f85bd094500ae000867300c201ac2d7812f004600d419582e10abe156423381030066291429481a900562db2019c03506560c4c019402b86ee0fe45668099005600ec15b80e707310076027801d025e19ac170804f0742011c2af8431006a01c406485b3021e018403585af004615642bc8da31bba023c046805103da0a3c6e2803f00ae030c2d2832d03ba066c00682130c4219741238a44803b03241d684a306f60074032c0bf0255018609784af0286128c06480bf1a1d00c60308031002e02b417082d90046175c069822b074201c4290812b01ae03042af804e80c300c400b82d900d900c600b80ad05c20b646f085d7001e01940428031002e0b64189820700c2036c04b40858002008c1d08d3f095e148405d83e50abe0302032c017001e02b401a807d05c60b641bc8de10bae132c1da85df078635241d0852101aa01940fb8085069d03560118dd31b960302018c03103fe034e00b82e305b20c4c1a180968063005c056803500fa0b8c16c83130bae083c0f480970192036c095803101a502b600b803500fa02b40498072815b005c2eb82e301b2024c67983130046025c32880c90073343c055403781e2001606a842f019e008c21880df015a00dc00286c90071037e06f88fb120a23f436488b281bf138c06f856d0b160c8c45c8e731169037e4978915124615dc73940d5806a1a5a05fc42908661754050c5070abd027e29380f2813b125c097844a8127033c0074025874e0102007c025057a000c2eb8001012602740078b0c813b008c0ab84af1c01003e6d180230bae17f430084af001e0fac16c813f072d024e32882550c0101065fc84b9088100960e885d71c0a0c0c592804f017e027407780df039e0104257809f01ee035401280930112087400c409f83a20c0c0748b24813b013c050809383a20c0c59280f90659021e0388023010e125c652855f0107064412d85290139005e04980170932020c07d8023028619dc04f40fb9b46024a060c46701f60eec09f80c081f72d3c2328529096d024e00b8083004612642098651026901f60008440804f0cb41148026800700d403e80030a7101f621884350125000e33680fb0c7a00d425983b7000601f42d083230bd6230a001c0350966000c217841f02fa312a07dc63d006a12cc00188990b1e31f42d0842f083e1b2444040198a860062042c525010901fe03f80188043008400c40bd8a4a02f207cc605003103de249801881e70ec400c40f19c860062077cba9003100a6014801881db082400c40eb8a4a07d2074c2f700310126024801881cb11cc00c40e389fa006206fcded00310366268801881ab375c00c40d38a4a3402027c525009d033e3068018819b14dc00c40cb8a6a0062063c517003103162898018817f13bc00c40b189da0062057c4e9003102a6292849a8143093400c409f96ba2b040a98b12813b06ac1e4400782d6001a00cc921013a24b401a8023013e255c00c85770b32346401a89570032129427284dd0bd2214c4a18713053e185c6608896813f230446f809d00460064212892c813b006421788c1086e15dc49c895707ae166c647409994962adc0a88b08812b099c13e408d9b1602345d8406d9b4601b2049c4b30006168431e82cb083d00b601681ee811f34fc0388d42810b074427a817f176e37aa00ac10f0969004e009808f0b8616fc2ea80350572021464a89a9097e175400a838908520312047c0130b8616fc2ea82b9097e023c0218014811f004c04785c30b7e17542178111051e10a42188d3b01ca008a047c5bf00260ae42ea84bf011e0a3c2148136811f00d41958674810b0cac0448303008d000e001865a8107000c178407380060722037c003097501a600182e880c7000c25040598006) (q (ReplayFast.packedGroup 4 0xaf4001800900e62d4a008c0170016001c006812f065626a409680010c2630fc214842b0086013404e81f30b7e03142d640078026001c70280350022015a009c00d000e024c00b40078036004409b803504560074004804304ce175c00380690022003400080e9065a00a400981090032348429d8081015e0d7a003c007003700340674007802204d400d802509920044006804300120b6c0ec81db004e0204016808b000e143c024845b088900b60088136804f133c26484cd09860044690802f026d006e012801b099e1334006800f01c600d41684025806a0b5c00ec0110269006e0088388802700d40588024801b00340168011821e0384011400d809e00d4097802d019200e4006801100260cb400e8109045202446ea4013805a00341d0804f002603240088039003607a404a8da2803700b4000812f001a12bc01182550742013c0648011010616f40258da2801b00e4027802d019200ec0068077025610c46008061181201e402d8df301b5003601d80010046095401f80b5007200d4000802300760954253803f003611b41ba804f003a009c19682230426028c2d780ab001a0d444f4400d801a000412a803d005a03240a08a3b164e2bf4080819f0d6601542c383b706ca037200dc035025e0cb401680c90b66013c01c801d043e) (ReplayFast.packedGroup 3 0x1a80230006001c00080c9002a001c097800d00ee12bc00b400386560004003802b025e032400682d905c2006c007832d01d200146f0812b00fe147c05680a7015e02ca000c00d019e00442eb8007001a003c00180011a42348c6e28143012e018c16f8287004631940098c09013e10c404d8379015e0d3406680cb091a054c102400180220024003800f00060a4416f806300b2002c2eb800d0026000400c801f024a084403e85ad018e0efc1e0802103720d7c0724019800e01dc0068017806e04aa009c0230b3a150402340098022003c0018291000e018c1158dc500b6008c38884b48007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18921 : (runProg 6 (evenMask 217) (s18921,get4 s18921 0) p18921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u128 (R u112 (R u111 Z2483 111) 112) 128)
  have u108 := (R u128 (R u112 (R u111 Z2486 111) 112) 128)
  have u104 := (R u128 (R u112 (R u111 Z2488 111) 112) 128)
  have u80 := (R u128 (R u112 (R u111 Z2490 111) 112) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18921 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4714,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,(R (R Z6859 u46 46) u110 110),Z1119,Z1119⟩,Z2213,(R u128 Z3295 128)⟩,⟨⟨Z225,(R (R (R Z5314 u32 32) u91 91) u96 96),Z225,Z225⟩,⟨Z1315,(R (R Z7141 u46 46) u110 110),Z1315,Z1315⟩,Z2677,Z3594⟩,⟨⟨(R u4 Z555 4),(R (R Z5592 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1520 14),(R Z7425 u80 80),(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u53 Z2808 53),Z3873⟩,⟨⟨Z908,(R Z6042 u80 80),Z908,Z908⟩,(R u53 Z1879 53),(R u121 Z2974 121),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,(R Z6911 u104 104),Z1158,Z1158⟩,(R (R Z2318 u46 46) u47 47),Z3352⟩,⟨⟨Z334,Z5365,Z334,Z334⟩,⟨Z1346,(R Z7192 u80 80),Z1346,Z1346⟩,Z2717,Z3710⟩,⟨⟨Z614,(R (R (R Z5613 u32 32) u96 96) u106 106),Z614,Z614⟩,⟨Z1571,(R (R (R Z7474 u80 80) u104 104) u108 108),Z1571,Z1571⟩,(R u117 Z2847 117),(R (R (R Z4069 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z6336 u46 46) u80 80) u110 110),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z1948 u46 46),(R u57 Z3015 57),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5096 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,Z6973,Z1186,Z1186⟩,(R u111 (R Z2453 u79 79) 111),Z3469⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1444 u91 91),(R (R Z7253 u46 46) u110 110),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u117 Z2740 117),Z3741⟩,⟨⟨(R u14 Z666 14),(R (R Z5638 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1712,Z7576,Z1712,Z1712⟩,(R u57 Z2918 57),(R Z4214 u106 106)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6614 u46 46) u110 110),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u111 Z2021 111),(R u128 Z3089 128),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5192,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1244 57),Z7042,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2609,Z3557⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5518 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1485,(R Z7337 u104 104),Z1485,Z1485⟩,(R u53 Z2760 53),Z3829⟩,⟨⟨(R Z731 u47 47),Z5682,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1814,(R (R Z7764 u46 46) u110 110),Z1814,Z1814⟩,(R u121 Z2940 121),(R Z4314 u91 91)⟩,⟨⟨Z1082,Z6755,Z1082,Z1082⟩,(R u121 Z2126 121),(R Z3183 u46 46),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1124,(R (R Z6879 u46 46) u110 110),Z1124,Z1124⟩,(R u111 Z2233 111),(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R Z276 u78 78),Z5339,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1326,(R (R (R Z7163 u46 46) u108 108) u110 110),Z1326,Z1326⟩,Z2691,Z3620⟩,⟨⟨(R u4 Z563 4),(R (R Z5597 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1544,(R (R Z7438 u80 80) u104 104),Z1544,Z1544⟩,(R u53 Z2818 53),Z3877⟩,⟨⟨Z917,Z6094,Z917,Z917⟩,(R u117 Z1905 117),(R u121 Z2981 121),Z4386⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1164,Z6921,Z1164,Z1164⟩,(R u111 Z2334 111),Z3359⟩,⟨⟨(R u4 Z341 4),(R Z5381 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1364,(R (R Z7197 u80 80) u108 108),Z1364,Z1364⟩,(R u53 Z2724 53),Z3716⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5617 u32 32) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7481 u80 80) u108 108),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2878,(R Z4130 u91 91)⟩,⟨⟨(R u4 Z989 4),Z6394,(R u4 Z989 4),(R u4 Z989 4)⟩,Z1969,(R u121 Z3036 121),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5116 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),Z6983,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3495⟩,⟨⟨(R u65 Z418 65),(R Z5463 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,(R (R Z7274 u46 46) u110 110),Z1458,Z1458⟩,(R u117 Z2745 117),Z3776⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z5642 u32 32) u96 96),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1729,(R (R Z7639 u46 46) u110 110),Z1729,Z1729⟩,(R u57 Z2927 57),Z4266⟩,⟨⟨(R u53 Z1038 53),(R Z6666 u104 104),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2040,(R u57 (R u53 Z3110 53) 57),(R (R Z4460 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R Z5235 u32 32) u96 96),Z175,Z175⟩,⟨(R u121 Z1270 121),(R (R Z7064 u46 46) u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2634,Z3566⟩,⟨⟨Z514,Z5536,Z514,Z514⟩,⟨Z1497,Z7353,Z1497,Z1497⟩,(R u117 Z2780 117),Z3837⟩,⟨⟨(R u1 Z819 1),Z5730,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1822 4),(R (R (R Z7823 u46 46) u108 108) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2945 121),(R Z4326 u91 91)⟩,⟨⟨Z1098,(R (R (R Z6789 u46 46) u80 80) u110 110),Z1098,Z1098⟩,Z2140,(R (R Z3232 u47 47) u64 64),(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R Z6897 u46 46) u110 110),Z1128,Z1128⟩,Z2246,Z3317⟩,⟨⟨Z302,(R (R Z5343 u32 32) u96 96),Z302,Z302⟩,⟨Z1336,Z7177,Z1336,Z1336⟩,Z2700,Z3674⟩,⟨⟨(R u68 Z580 68),(R (R Z5603 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7447 u80 80) u104 104),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2822 53),Z3881⟩,⟨⟨Z956,(R (R Z6218 u46 46) u110 110),Z956,Z956⟩,(R u117 Z1913 117),(R u57 Z3001 57),Z4410⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5021 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1175,(R Z6934 u80 80),Z1175,Z1175⟩,(R u112 (R u111 Z2429 111) 112),Z3390⟩,⟨⟨(R u4 Z351 4),(R Z5430 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1404,(R (R Z7234 u46 46) u110 110),Z1404,Z1404⟩,(R u53 Z2728 53),Z3727⟩,⟨⟨(R u14 Z653 14),(R (R Z5623 u32 32) u96 96),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1663 1),Z7503,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u128 Z2890 128),Z4166⟩,⟨⟨(R u68 Z1004 68),(R (R Z6480 u46 46) u110 110),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z1974 u104 104) u110 110),Z3062,(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5121 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1230 u96 96),(R (R Z6997 u46 46) u110 110),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2576,Z3530⟩,⟨⟨(R u65 Z427 65),(R (R Z5509 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,(R Z7296 u80 80),Z1472,Z1472⟩,(R u117 Z2752 117),Z3784⟩,⟨⟨Z710,(R (R Z5646 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1763 u106 106),(R (R Z7683 u46 46) u110 110),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2931 121),Z4282⟩,⟨⟨(R u117 Z1058 117),(R (R Z6694 u46 46) u110 110),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2056 u48 48),(R u121 (R u117 Z3136 117) 121),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5239 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R (R (R Z7078 u46 46) u80 80) u110 110),Z1288,Z1288⟩,Z2661,Z3577⟩,⟨⟨(R Z541 u79 79),Z5565,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1506 14),(R (R Z7379 u46 46) u110 110),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u117 Z2784 117),Z3854⟩,⟨⟨Z869,Z5816,Z869,Z869⟩,(R u4 Z1833 4),(R u57 Z2949 57),(R Z4345 u91 91)⟩,⟨⟨Z1107,Z6809,Z1107,Z1107⟩,(R Z2159 u46 46),(R Z3237 u47 47),Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,Z6905,Z1135,Z1135⟩,(R Z2267 u48 48),Z3333⟩,⟨⟨(R Z329 u79 79),(R (R Z5349 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1340,(R (R Z7184 u46 46) u110 110),Z1340,Z1340⟩,Z2713,Z3694⟩,⟨⟨(R u14 Z600 14),(R (R Z5607 u32 32) u96 96),(R u14 Z600 14),(R u14 Z600 14)⟩,⟨Z1566,(R (R (R Z7457 u46 46) u80 80) u110 110),Z1566,Z1566⟩,(R u117 Z2836 117),Z3885⟩,⟨⟨(R u4 Z973 4),(R (R Z6280 u46 46) u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1931,(R u57 Z3011 57),(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5056 u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,(R (R Z6940 u80 80) u104 104),Z1179,Z1179⟩,(R u112 (R u111 Z2435 111) 112),Z3430⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1436,(R Z7243 u108 108),Z1436,Z1436⟩,(R u53 Z2735 53),Z3735⟩,⟨⟨(R u14 Z658 14),(R (R Z5628 u32 32) u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u65 Z1694 65),Z7514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u128 Z2903 128),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),(R (R Z6518 u46 46) u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1984,(R Z3075 u64 64),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5126 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1234 u96 96),(R (R Z7018 u46 46) u110 110),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2599,Z3547⟩,⟨⟨(R u14 Z459 14),(R (R Z5513 u32 32) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1476,(R (R (R Z7303 u46 46) u80 80) u110 110),Z1476,Z1476⟩,(R u53 Z2756 53),Z3806⟩,⟨⟨Z717,(R (R Z5650 u32 32) u96 96),Z717,Z717⟩,⟨Z1788,(R (R (R Z7723 u46 46) u108 108) u110 110),Z1788,Z1788⟩,(R u121 Z2936 121),Z4302⟩,⟨⟨(R u117 Z1067 117),(R (R Z6727 u46 46) u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2095 57),Z3158,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5246 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1310,Z7120,Z1310,Z1310⟩,Z2666,Z3586⟩,⟨⟨Z546,(R (R Z5587 u32 32) u96 96),Z546,Z546⟩,⟨(R u14 Z1510 14),(R (R (R Z7407 u46 46) u80 80) u110 110),(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u117 Z2788 117),Z3861⟩,⟨⟨Z887,Z5871,Z887,Z887⟩,(R u68 Z1848 68),(R u57 Z2953 57),(R Z4358 u91 91)⟩,⟨⟨Z1115,Z6831,Z1115,Z1115⟩,Z2193,(R u128 (R u111 Z3247 111) 128),Z4690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1120,(R (R Z6865 u46 46) u110 110),Z1120,Z1120⟩,(R u111 Z2226 111),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z228,(R Z5316 u91 91),Z228,Z228⟩,⟨Z1317,(R (R Z7148 u46 46) u110 110),Z1317,Z1317⟩,Z2678,Z3595⟩,⟨⟨(R u4 Z557 4),(R (R Z5594 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1531,(R (R Z7428 u80 80) u104 104),Z1531,Z1531⟩,(R u53 Z2809 53),Z3874⟩,⟨⟨Z911,(R Z6077 u104 104),Z911,Z911⟩,(R u53 Z1885 53),(R u121 Z2976 121),Z4374⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1160,(R (R Z6913 u46 46) u110 110),Z1160,Z1160⟩,(R (R Z2319 u46 46) u47 47),Z3353⟩,⟨⟨(R u4 Z335 4),Z5369,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,(R Z7193 u80 80),Z1347,Z1347⟩,Z2718,Z3712⟩,⟨⟨Z615,(R (R (R Z5614 u32 32) u96 96) u106 106),Z615,Z615⟩,⟨Z1572,(R (R (R (R Z7475 u46 46) u80 80) u104 104) u110 110),Z1572,Z1572⟩,(R u117 Z2848 117),(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z984 4),Z6350,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z1949 u46 46),(R u121 Z3026 121),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5102 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1195,(R Z6976 u104 104),Z1195,Z1195⟩,(R u57 (R u53 Z2512 53) 57),Z3471⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7259 u104 104),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u117 Z2741 117),Z3756⟩,⟨⟨(R u14 Z669 14),(R (R Z5639 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1720,Z7580,Z1720,Z1720⟩,(R u57 Z2920 57),(R Z4254 u91 91)⟩,⟨⟨(R u53 Z1030 53),(R (R Z6638 u46 46) u110 110),(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R u111 Z2023 111),(R u128 Z3091 128),(R (R Z4457 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5197,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R Z7047 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2610,Z3560⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5519 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1487,(R (R Z7339 u46 46) u110 110),Z1487,Z1487⟩,(R u53 Z2761 53),Z3830⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5694,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1815,(R (R Z7792 u46 46) u110 110),Z1815,Z1815⟩,(R u121 Z2942 121),(R (R (R Z4317 u32 32) u91 91) u96 96)⟩,⟨⟨Z1088,(R (R Z6760 u46 46) u110 110),Z1088,Z1088⟩,(R u121 Z2128 121),(R u128 Z3199 128),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4915 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,Z6889,Z1125,Z1125⟩,(R u111 Z2234 111),(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R Z279 u78 78),(R (R Z5340 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1328,(R (R Z7168 u46 46) u110 110),Z1328,Z1328⟩,Z2693,Z3645⟩,⟨⟨(R u4 Z564 4),(R (R Z5599 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z7439 u80 80) u108 108),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2819 53),Z3878⟩,⟨⟨Z935,(R (R Z6154 u46 46) u110 110),Z935,Z935⟩,(R u117 Z1907 117),(R Z2998 u106 106),Z4390⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1165,Z6923,Z1165,Z1165⟩,(R u111 Z2336 111),Z3382⟩,⟨⟨(R u4 Z345 4),Z5407,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1367,(R (R (R Z7198 u46 46) u80 80) u110 110),Z1367,Z1367⟩,(R u53 Z2725 53),Z3718⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5619 u32 32) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z7484 u46 46) u80 80) u110 110),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R Z2880 u64 64),Z4134⟩,⟨⟨(R u4 Z990 4),(R Z6425 u104 104),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z1971 u104 104) u110 110),(R u121 Z3039 121),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1208 u32 32),(R Z6986 u104 104),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3505⟩,⟨⟨(R u65 Z421 65),(R Z5498 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,(R (R Z7278 u104 104) u108 108),Z1469,Z1469⟩,(R u117 Z2747 117),Z3778⟩,⟨⟨Z706,(R (R Z5643 u32 32) u96 96),Z706,Z706⟩,⟨Z1744,Z7641,Z1744,Z1744⟩,(R u57 Z2928 57),Z4270⟩,⟨⟨Z1044,(R (R (R Z6673 u46 46) u108 108) u110 110),Z1044,Z1044⟩,Z2046,(R u57 (R u53 Z3116 53) 57),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5236 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),(R Z7071 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2635,Z3568⟩,⟨⟨Z515,Z5541,Z515,Z515⟩,⟨Z1498,(R (R Z7358 u46 46) u110 110),Z1498,Z1498⟩,(R u117 Z2781 117),Z3839⟩,⟨⟨(R u65 Z840 65),Z5731,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R Z7825 u108 108),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2946,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨Z1100,Z6794,Z1100,Z1100⟩,Z2145,(R Z3233 u64 64),(R Z4578 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z6901,Z1129,Z1129⟩,Z2256,Z3321⟩,⟨⟨Z304,(R (R Z5344 u32 32) u96 96),Z304,Z304⟩,⟨Z1337,Z7178,Z1337,Z1337⟩,Z2701,Z3675⟩,⟨⟨(R u68 Z586 68),(R (R Z5604 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R (R (R Z7449 u46 46) u80 80) u110 110),Z1553,Z1553⟩,(R u117 Z2833 117),Z3882⟩,⟨⟨(R Z964 u91 91),(R (R Z6220 u46 46) u110 110),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u117 Z1914 117),(R u57 Z3002 57),Z4414⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5028 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1176,(R Z6935 u80 80),Z1176,Z1176⟩,(R u112 (R u111 Z2430 111) 112),Z3422⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1410,Z7238,Z1410,Z1410⟩,(R u53 Z2729 53),Z3729⟩,⟨⟨(R u14 Z654 14),(R (R Z5624 u32 32) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1672 1),Z7504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u128 Z2894 128),Z4174⟩,⟨⟨(R u68 Z1006 68),Z6501,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z1975 u110 110),Z3072,(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5123 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1231,(R Z7003 u104 104),Z1231,Z1231⟩,Z2581,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R Z5510 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R Z7297 u80 80),Z1473,Z1473⟩,Z2753,Z3789⟩,⟨⟨Z711,(R (R Z5647 u32 32) u96 96),Z711,Z711⟩,⟨Z1765,(R (R Z7693 u46 46) u110 110),Z1765,Z1765⟩,(R u121 Z2932 121),Z4290⟩,⟨⟨(R u117 Z1062 117),(R Z6716 u80 80),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2083,(R u121 (R u117 Z3142 117) 121),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5241 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1290,Z7096,Z1290,Z1290⟩,Z2662,Z3581⟩,⟨⟨(R Z543 u91 91),Z5573,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1507,(R (R (R Z7384 u46 46) u104 104) u110 110),Z1507,Z1507⟩,(R u117 Z2785 117),Z3858⟩,⟨⟨Z877,Z5828,Z877,Z877⟩,(R u4 Z1836 4),(R u57 Z2950 57),(R Z4346 u91 91)⟩,⟨⟨Z1110,(R (R Z6814 u46 46) u110 110),Z1110,Z1110⟩,Z2160,(R u128 (R u111 Z3243 111) 128),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,Z6906,Z1137,Z1137⟩,Z2295,Z3337⟩,⟨⟨Z330,(R (R Z5350 u32 32) u96 96),Z330,Z330⟩,⟨Z1342,(R Z7189 u80 80),Z1342,Z1342⟩,Z2714,Z3696⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1567,(R Z7459 u80 80),Z1567,Z1567⟩,(R u117 Z2843 117),Z3886⟩,⟨⟨(R u4 Z976 4),Z6286,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1937,(R u57 Z3012 57),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5075 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1180,(R (R (R Z6942 u46 46) u80 80) u110 110),Z1180,Z1180⟩,(R u111 Z2438 111),Z3456⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7244 u46 46) u110 110),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u53 Z2736 53),Z3737⟩,⟨⟨(R u14 Z660 14),(R (R Z5629 u32 32) u96 96),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1698 65),(R (R Z7518 u46 46) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2908 u104 104),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6519 u46 46) u110 110),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2000,Z3076,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5147,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,(R (R Z7022 u104 104) u108 108),Z1235,Z1235⟩,Z2602,Z3548⟩,⟨⟨(R Z487 u78 78),(R (R Z5515 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1478,(R (R Z7316 u46 46) u110 110),Z1478,Z1478⟩,(R u53 Z2757 53),Z3823⟩,⟨⟨Z719,(R (R Z5651 u32 32) u96 96),Z719,Z719⟩,⟨Z1790,(R (R Z7728 u46 46) u110 110),Z1790,Z1790⟩,(R u121 Z2937 121),Z4306⟩,⟨⟨(R u117 Z1069 117),(R Z6733 u80 80),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u121 Z2121 121),(R (R Z3179 u46 46) u64 64),Z4480⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5260,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1311,(R Z7123 u108 108),Z1311,Z1311⟩,Z2667,Z3589⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1517 14),(R Z7414 u80 80),(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u117 Z2789 117),Z3862⟩,⟨⟨Z895,(R (R Z6014 u46 46) u110 110),Z895,Z895⟩,(R u68 Z1860 68),(R u57 Z2954 57),(R Z4362 u91 91)⟩,⟨⟨Z1116,(R (R Z6835 u46 46) u110 110),Z1116,Z1116⟩,Z2198,(R u128 Z3291 128),Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1122,(R (R (R Z6870 u46 46) u104 104) u110 110),Z1122,Z1122⟩,(R u111 Z2228 111),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u14 Z248 14),(R Z5325 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1320,(R (R Z7154 u46 46) u110 110),Z1320,Z1320⟩,Z2679,Z3596⟩,⟨⟨(R u4 Z560 4),(R (R Z5595 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1533,(R (R (R Z7430 u46 46) u80 80) u110 110),Z1533,Z1533⟩,(R u53 Z2810 53),Z3875⟩,⟨⟨Z913,(R (R Z6086 u46 46) u110 110),Z913,Z913⟩,(R u117 Z1900 117),(R u121 Z2977 121),Z4378⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,Z6915,Z1161,Z1161⟩,(R Z2320 u46 46),Z3355⟩,⟨⟨(R u4 Z339 4),Z5372,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,(R Z7195 u80 80),Z1349,Z1349⟩,(R u53 Z2721 53),Z3713⟩,⟨⟨Z644,(R (R (R Z5615 u32 32) u96 96) u106 106),Z644,Z644⟩,⟨Z1573,(R (R Z7477 u80 80) u104 104),Z1573,Z1573⟩,Z2859,(R (R (R Z4071 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z986 4),(R (R Z6386 u46 46) u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z1950 u46 46),(R u121 Z3027 121),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5114,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1198,(R (R Z6978 u46 46) u110 110),Z1198,Z1198⟩,(R u57 (R u53 Z2518 53) 57),Z3472⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1446 u96 96),(R (R Z7261 u46 46) u110 110),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u117 Z2742 117),Z3763⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z5640 u32 32) u96 96),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1724,Z7586,Z1724,Z1724⟩,(R u57 Z2921 57),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6654 u104 104) u108 108),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2026 u104 104),(R u128 Z3096 128),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1256,(R Z7048 u108 108),Z1256,Z1256⟩,Z2611,Z3563⟩,⟨⟨Z493,(R (R Z5520 u32 32) u96 96),Z493,Z493⟩,⟨Z1495,Z7344,Z1495,Z1495⟩,(R u53 Z2762 53),Z3833⟩,⟨⟨(R u1 Z814 1),Z5700,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,(R (R (R Z7819 u46 46) u104 104) u110 110),Z1816,Z1816⟩,(R u121 Z2943 121),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z1093,(R (R Z6775 u46 46) u110 110),Z1093,Z1093⟩,(R Z2131 u106 106),(R Z3209 u110 110),(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4920 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1126,Z6890,Z1126,Z1126⟩,(R Z2239 u108 108),(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R Z280 u78 78),(R (R Z5341 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1331,(R Z7173 u80 80),Z1331,Z1331⟩,Z2694,Z3647⟩,⟨⟨(R u4 Z566 4),(R (R Z5600 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z7440 u46 46) u80 80) u110 110),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2820 53),Z3879⟩,⟨⟨Z938,(R (R Z6156 u46 46) u110 110),Z938,Z938⟩,(R u117 Z1909 117),Z2999,Z4398⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1169,Z6925,Z1169,Z1169⟩,(R Z2346 u110 110),Z3384⟩,⟨⟨(R u4 Z346 4),Z5417,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R Z7200 u80 80),Z1394,Z1394⟩,(R u53 Z2726 53),Z3719⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5621 u32 32) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z7490,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R Z2881 u64 64),(R (R Z4137 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),Z6442,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z1972 u104 104) u110 110),(R Z3050 u91 91),(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5118 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1212,(R (R Z6988 u46 46) u110 110),Z1212,Z1212⟩,(R u121 (R u117 Z2551 117) 121),Z3519⟩,⟨⟨(R u65 Z422 65),(R Z5505 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,(R (R (R Z7279 u46 46) u104 104) u110 110),Z1470,Z1470⟩,(R u117 Z2750 117),Z3780⟩,⟨⟨Z707,(R (R Z5644 u32 32) u96 96),Z707,Z707⟩,⟨(R Z1760 u106 106),(R Z7646 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z2929 57),(R Z4274 u106 106)⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z6674 u46 46) u108 108) u110 110),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2052 u48 48),(R u57 (R u53 Z3122 53) 57),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R (R Z7076 u80 80) u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2648,Z3569⟩,⟨⟨Z517,Z5553,Z517,Z517⟩,⟨Z1499,(R (R Z7366 u46 46) u110 110),Z1499,Z1499⟩,(R u117 Z2782 117),Z3840⟩,⟨⟨Z859,Z5803,Z859,Z859⟩,⟨(R u4 Z1827 4),(R (R (R (R Z7833 u46 46) u104 104) u108 108) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2947 57),(R Z4334 u91 91)⟩,⟨⟨Z1101,(R (R Z6802 u46 46) u110 110),Z1101,Z1101⟩,Z2151,(R (R Z3234 u47 47) u64 64),(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1130,(R Z6902 u80 80),Z1130,Z1130⟩,Z2258,Z3325⟩,⟨⟨Z323,(R (R Z5346 u32 32) u96 96),Z323,Z323⟩,⟨Z1338,Z7179,Z1338,Z1338⟩,Z2703,Z3684⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5605 u32 32) u96 96),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1564,(R Z7451 u80 80),Z1564,Z1564⟩,(R u117 Z2834 117),Z3883⟩,⟨⟨Z966,(R (R Z6277 u46 46) u110 110),Z966,Z966⟩,(R u117 Z1917 117),(R u57 Z3003 57),(R (R Z4421 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5035 u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1177,(R Z6937 u80 80),Z1177,Z1177⟩,(R u112 (R u111 Z2432 111) 112),Z3427⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1415 u32 32),Z7239,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2731 53),Z3730⟩,⟨⟨(R u14 Z655 14),(R (R Z5626 u32 32) u96 96),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u1 Z1674 1),(R (R Z7508 u46 46) u110 110),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u128 Z2896 128),(R Z4194 u91 91)⟩,⟨⟨(R u68 Z1008 68),(R Z6514 u108 108),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z1976 u104 104) u110 110),(R Z3073 u64 64),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5124 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1232 u96 96),(R (R Z7005 u46 46) u110 110),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2582,Z3534⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R Z7298 u80 80),Z1474,Z1474⟩,(R u53 Z2754 53),Z3799⟩,⟨⟨Z713,(R (R Z5648 u32 32) u96 96),Z713,Z713⟩,⟨Z1782,(R (R Z7701 u46 46) u110 110),Z1782,Z1782⟩,(R u121 Z2933 121),Z4294⟩,⟨⟨(R u117 Z1064 117),Z6719,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u57 Z2086 57),(R u121 (R u117 Z3148 117) 121),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5244 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1296,(R (R Z7114 u46 46) u110 110),Z1296,Z1296⟩,Z2663,Z3582⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5583,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u14 Z1508 14),(R (R (R Z7388 u46 46) u108 108) u110 110),(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u117 Z2786 117),Z3859⟩,⟨⟨Z882,Z5837,Z882,Z882⟩,(R u4 Z1837 4),(R u57 Z2951 57),(R Z4350 u91 91)⟩,⟨⟨Z1113,Z6820,Z1113,Z1113⟩,(R Z2161 u46 46),(R u128 Z3244 128),Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,Z6908,Z1151,Z1151⟩,Z2313,Z3341⟩,⟨⟨(R Z332 u79 79),(R (R Z5351 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1343,(R Z7190 u80 80),Z1343,Z1343⟩,Z2715,Z3707⟩,⟨⟨(R u14 Z603 14),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1568,(R (R (R Z7464 u46 46) u80 80) u110 110),Z1568,Z1568⟩,(R u117 Z2844 117),(R Z3915 u91 91)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z6333 u46 46) u80 80) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1940,(R u57 Z3013 57),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5087,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,(R Z6944 u80 80),Z1181,Z1181⟩,(R u111 Z2441 111),Z3458⟩,⟨⟨Z387,(R (R (R Z5437 u32 32) u91 91) u96 96),Z387,Z387⟩,⟨(R (R Z1442 u91 91) u96 96),Z7248,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u117 Z2737 117),Z3738⟩,⟨⟨(R u14 Z663 14),(R (R Z5630 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1700 65),(R (R Z7562 u46 46) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2914 57),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),(R (R Z6553 u46 46) u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u111 Z2014 111),(R u128 Z3083 128),(R (R Z4453 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5159,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z7027 u46 46) u108 108) u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2607,Z3550⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5516 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1479,Z7323,Z1479,Z1479⟩,(R u53 Z2758 53),Z3827⟩,⟨⟨Z722,(R (R Z5652 u32 32) u96 96),Z722,Z722⟩,⟨Z1808,(R (R Z7737 u46 46) u110 110),Z1808,Z1808⟩,(R u121 Z2938 121),Z4309⟩,⟨⟨Z1076,(R (R Z6744 u46 46) u110 110),Z1076,Z1076⟩,(R u121 Z2123 121),(R Z3180 u64 64),Z4490⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5266,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1312,(R (R Z7124 u46 46) u110 110),Z1312,Z1312⟩,Z2668,Z3591⟩,⟨⟨(R u4 Z551 4),(R (R Z5589 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1518,(R (R (R Z7419 u46 46) u80 80) u110 110),Z1518,Z1518⟩,Z2806,Z3866⟩,⟨⟨Z899,(R (R Z6016 u46 46) u110 110),Z899,Z899⟩,Z1871,(R u57 Z2955 57),(R Z4366 u91 91)⟩,⟨⟨Z1117,(R (R Z6844 u46 46) u110 110),Z1117,Z1117⟩,(R Z2210 u47 47),(R u128 Z3292 128),Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4905 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1123,(R (R (R Z6874 u46 46) u108 108) u110 110),Z1123,Z1123⟩,(R u111 Z2232 111),(R u128 Z3301 128)⟩,⟨⟨(R Z275 u78 78),(R (R Z5327 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1325,(R (R (R Z7159 u46 46) u104 104) u110 110),Z1325,Z1325⟩,Z2680,Z3613⟩,⟨⟨(R u4 Z561 4),(R (R Z5596 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,(R Z7435 u80 80),Z1535,Z1535⟩,(R u53 Z2817 53),Z3876⟩,⟨⟨Z914,(R (R Z6088 u46 46) u110 110),Z914,Z914⟩,(R u117 Z1903 117),(R u121 Z2979 121),(R Z4382 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4987 u32 32) u79 79) u96 96),Z35,Z35⟩,⟨Z1163,(R Z6917 u80 80),Z1163,Z1163⟩,(R Z2321 u47 47),Z3357⟩,⟨⟨(R u4 Z340 4),(R Z5376 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1363,(R (R Z7196 u80 80) u104 104),Z1363,Z1363⟩,(R u53 Z2722 53),Z3715⟩,⟨⟨Z645,(R (R (R Z5616 u32 32) u96 96) u106 106),Z645,Z645⟩,⟨Z1594,(R (R (R (R Z7479 u46 46) u80 80) u108 108) u110 110),Z1594,Z1594⟩,Z2865,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z987 4),(R (R Z6388 u46 46) u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1957,(R u121 Z3028 121),(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5115 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1203 u32 32),Z6982,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3489⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z7263,Z1447,Z1447⟩,(R u117 Z2744 117),Z3775⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z5641 u32 32) u96 96),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1726,Z7635,Z1726,Z1726⟩,(R u57 Z2922 57),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u53 Z1033 53),(R (R (R Z6658 u46 46) u104 104) u110 110),(R u53 Z1033 53),(R u53 Z1033 53)⟩,Z2033,(R Z3102 u108 108),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5222 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),(R (R Z7049 u46 46) u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2613,Z3564⟩,⟨⟨Z512,Z5534,Z512,Z512⟩,⟨Z1496,(R (R Z7349 u46 46) u110 110),Z1496,Z1496⟩,(R u53 Z2763 53),Z3835⟩,⟨⟨(R u1 Z817 1),(R Z5708 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,(R Z7821 u104 104),Z1817,Z1817⟩,(R u121 Z2944 121),(R Z4322 u91 91)⟩,⟨⟨Z1097,(R (R Z6787 u80 80) u104 104),Z1097,Z1097⟩,Z2138,Z3211,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R Z6895 u104 104),Z1127,Z1127⟩,Z2245,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z301,(R (R (R Z5342 u32 32) u96 96) u106 106),Z301,Z301⟩,⟨Z1335,Z7175,Z1335,Z1335⟩,Z2697,Z3651⟩,⟨⟨(R u68 Z574 68),(R (R Z5602 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7444 u80 80),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2821 53),Z3880⟩,⟨⟨Z940,(R Z6174 u80 80),Z940,Z940⟩,(R u117 Z1911 117),(R u57 Z3000 57),Z4406⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5011 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1172,(R (R Z6928 u46 46) u110 110),Z1172,Z1172⟩,(R u112 (R u111 Z2428 111) 112),Z3385⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1398,Z7229,Z1398,Z1398⟩,(R u53 Z2727 53),Z3725⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5622 u32 32) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7502,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R Z2883 u64 64),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6478 u46 46) u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z1973 u104 104),Z3052,(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5119 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1229 u96 96),(R Z6995 u104 104),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2560,Z3527⟩,⟨⟨(R u65 Z424 65),(R Z5508 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,(R (R (R Z7283 u46 46) u108 108) u110 110),Z1471,Z1471⟩,(R u117 Z2751 117),Z3782⟩,⟨⟨Z708,(R (R Z5645 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1762 u106 106),(R (R Z7648 u46 46) u110 110),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2930 121),Z4278⟩,⟨⟨(R u117 Z1056 117),(R Z6682 u108 108),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2055 u48 48),(R u57 (R u53 Z3123 53) 57),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5238 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R (R Z7077 u80 80) u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2660,Z3575⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5558,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1500,(R (R Z7373 u46 46) u110 110),Z1500,Z1500⟩,(R u117 Z2783 117),Z3841⟩,⟨⟨Z864,Z5809,Z864,Z864⟩,(R u4 Z1831 4),(R u57 Z2948 57),(R Z4338 u91 91)⟩,⟨⟨Z1102,Z6806,Z1102,Z1102⟩,(R Z2157 u46 46),(R (R Z3235 u47 47) u64 64),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4978 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,Z6904,Z1132,Z1132⟩,(R Z2264 u48 48),Z3331⟩,⟨⟨(R Z328 u79 79),(R (R Z5348 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1339,Z7181,Z1339,Z1339⟩,Z2707,Z3691⟩,⟨⟨Z599,(R (R Z5606 u32 32) u96 96),Z599,Z599⟩,⟨Z1565,(R (R Z7455 u80 80) u104 104),Z1565,Z1565⟩,(R u117 Z2835 117),Z3884⟩,⟨⟨(R Z967 u91 91),(R (R Z6278 u46 46) u110 110),(R Z967 u91 91),(R Z967 u91 91)⟩,Z1924,(R u57 Z3010 57),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5043 u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1178,(R Z6939 u80 80),Z1178,Z1178⟩,(R u112 (R u111 Z2433 111) 112),Z3428⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R Z7242 u104 104),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u53 Z2732 53),Z3733⟩,⟨⟨(R u14 Z657 14),(R (R Z5627 u32 32) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),Z7510,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u128 Z2900 128),Z4198⟩,⟨⟨(R u68 Z1010 68),(R (R Z6517 u46 46) u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1977,(R Z3074 u64 64),(R (R Z4449 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5125 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1233 u96 96),Z7007,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2585,Z3540⟩,⟨⟨(R u65 Z431 65),(R (R Z5512 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R Z7300 u80 80),Z1475,Z1475⟩,(R u53 Z2755 53),Z3801⟩,⟨⟨Z716,(R (R Z5649 u32 32) u96 96),Z716,Z716⟩,⟨Z1787,(R (R Z7708 u46 46) u110 110),Z1787,Z1787⟩,(R u121 Z2934 121),Z4298⟩,⟨⟨(R u117 Z1065 117),(R Z6725 u104 104),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u57 Z2089 57),(R u121 (R u117 Z3149 117) 121),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5245 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z7119,Z1302,Z1302⟩,Z2665,Z3585⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5586,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1509,(R (R Z7393 u46 46) u110 110),Z1509,Z1509⟩,(R u117 Z2787 117),Z3860⟩,⟨⟨Z885,Z5868,Z885,Z885⟩,(R u4 Z1838 4),(R u57 Z2952 57),(R Z4354 u91 91)⟩,⟨⟨Z1114,(R (R Z6825 u46 46) u110 110),Z1114,Z1114⟩,Z2189,(R u128 Z3246 128),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1157,Z6910,Z1157,Z1157⟩,(R (R Z2316 u46 46) u47 47),Z3351⟩,⟨⟨(R Z333 u79 79),Z5362,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1344,(R Z7191 u80 80),Z1344,Z1344⟩,Z2716,Z3708⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1569,(R (R (R Z7470 u46 46) u80 80) u110 110),Z1569,Z1569⟩,(R u117 Z2845 117),(R (R Z3922 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z6334 u46 46) u80 80) u110 110),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z1945 u46 46),(R u57 Z3014 57),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R Z6965 u104 104),Z1182,Z1182⟩,(R u111 Z2444 111),Z3465⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7251 u104 104),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u117 Z2738 117),Z3739⟩,⟨⟨(R u14 Z664 14),(R (R Z5631 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1703 65),Z7567,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2917 57),Z4206⟩,⟨⟨Z1023,(R (R Z6554 u46 46) u110 110),Z1023,Z1023⟩,(R u111 Z2018 111),(R u128 Z3085 128),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5166,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R Z7038 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2608,Z3555⟩,⟨⟨(R Z490 u106 106),(R (R Z5517 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1481,(R (R Z7328 u46 46) u110 110),Z1481,Z1481⟩,(R u53 Z2759 53),Z3828⟩,⟨⟨(R Z729 u47 47),Z5654,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1813,(R (R (R Z7755 u46 46) u104 104) u110 110),Z1813,Z1813⟩,(R u121 Z2939 121),Z4311⟩,⟨⟨Z1077,Z6751,Z1077,Z1077⟩,(R u121 Z2125 121),(R (R Z3181 u46 46) u64 64),Z4492⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5267,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1313,(R (R Z7133 u46 46) u110 110),Z1313,Z1313⟩,Z2671,Z3593⟩,⟨⟨(R u4 Z554 4),(R (R Z5590 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1519 14),(R Z7424 u80 80),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u53 Z2807 53),Z3868⟩,⟨⟨Z903,Z6034,Z903,Z903⟩,(R u53 Z1874 53),(R u57 Z2956 57),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨Z1118,(R (R Z6852 u46 46) u110 110),Z1118,Z1118⟩,(R Z2212 u47 47),(R u128 (R u112 Z3293 112) 128),Z4702⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18921 ok18921)

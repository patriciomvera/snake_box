import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s14397 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 6936696432321592819738) (lf 155659) (lf 155659)) (lf 66524279119913) (lf 1958125) (lf 1135009369605242938)) (node (node (lf 9887797112474236461060) (lf 122058407919676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56630687948871) (lf 7852564533) (lf 8456699932)) (node (lf 12416393367) (lf 132506252353741) (lf 3359035) (lf 983126)) (node (lf 1400995) (lf 69825364418639) (lf 3416479) (lf 7969714092754625363980))) (node (node (node (lf 565253) (lf 127553684439066) (lf 565253) (lf 565253)) (lf 104466222637226) (lf 1974509) (lf 13690830876)) (node (node (lf 5435957261) (lf 127558247841886) (lf 5435957261) (lf 5435957261)) (lf 7047094345) (lf 1711436585663037500) (lf 131953475846196)) (node (lf 18143888236557) (lf 12544308436063486623764) (lf 3457359) (lf 983142)) (node (lf 1062946280492531852) (lf 123709890961617) (lf 8926461980) (lf 82472901722126))) (node (node (node (lf 1187975) (lf 96768029491236) (lf 1187975) (lf 1187975)) (lf 2072765) (lf 16175194287) (lf 98964502642716)) (node (lf 1812111379) (lf 14698520779) (lf 3293449) (lf 13690896460)) (node (lf 123156108083344) (lf 66526963769429) (lf 3359067) (lf 1135006070466002996)) (node (lf 1450033) (lf 129757943210180) (lf 14630838362) (lf 7969669061156398088212))) (node (node (node (lf 1006739467) (lf 104465416306736) (lf 1006739467) (lf 1006739467)) (lf 1597507) (lf 1085498367650955440) (lf 8053751836)) (node (lf 1252013892092182534) (lf 8707854109071898132676) (lf 3227927) (lf 16912449614)) (node (lf 3288670245) (lf 121510733373595) (lf 3375473) (lf 1135032458745413732)) (node (lf 33538930286629) (lf 66528037642281) (lf 918829990421299246) (lf 103364025614356)))) (node (node (node (node (lf 1204357) (lf 87971265249306) (lf 1204357) (lf 1204357)) (lf 1405189058262794264) (lf 1958059) (lf 8926462036)) (node (node (lf 9961593105863934074886) (lf 127556100358206) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 98531217821735768226848774) (lf 1693419988130267192) (lf 11677646894)) (node (lf 14563877013) (lf 1080987069898653896) (lf 3350935) (lf 125358956118106)) (node (lf 12550758563) (lf 1827034) (lf 3539325) (lf 7231952416195958210572))) (node (node (node (lf 1613957) (lf 990895282852429856) (lf 1613957) (lf 1613957)) (lf 104466155389082) (lf 16980484301) (lf 14630469660)) (node (lf 9731956877) (lf 14564270279) (lf 69826438225983) (lf 112162668904506)) (node (lf 33537051025421) (lf 52232775720983) (lf 3342673) (lf 138554572243056)) (node (lf 1433647) (lf 8302034753247350751392) (lf 12483338298) (lf 90169483231246))) (node (node (node (lf 1187973) (lf 122056797306916) (lf 1187973) (lf 1187973)) (lf 12819325103) (lf 13577312605488510992464) (lf 112155823800348)) (node (lf 10403111059) (lf 44535388872717) (lf 3260685) (lf 131955086458956)) (node (lf 10773348921001831055364) (lf 103972048137830297584074776) (lf 3514795) (lf 1135009369000886330)) (node (lf 1450159) (lf 13208364209916567371846) (lf 16107233392) (lf 990876590349172756))) (node (node (node (lf 10403029131) (lf 118759067680816) (lf 10403029131) (lf 10403029131)) (lf 13624729795) (lf 958515) (lf 8053768220)) (node (lf 1677910037) (lf 44535523106831) (lf 3277083) (lf 15033172052)) (node (lf 7046832169) (lf 123709890977997) (lf 3482023) (lf 5682263784414951669772)) (node (lf 103915996881045) (lf 131957033566408) (lf 95666438078510) (lf 999920073488187412)))) (node (node (node (node (lf 1335435) (lf 990895282449776666) (lf 1335435) (lf 1335435)) (lf 12416622761) (lf 8389533805) (lf 1135032459349426276)) (node (node (lf 95667109314694) (lf 8560262136579375169606) (lf 95667109314694) (lf 95667109314694)) (lf 4899528773) (lf 1007707) (lf 138550143057966)) (node (lf 1269787) (lf 1080987069898621072) (lf 3227973) (lf 14630764634)) (node (lf 11879620749) (lf 53332689952801) (lf 3441023) (lf 7969876222341210996748))) (node (node (node (lf 581639) (lf 108862389141536) (lf 581639) (lf 581639)) (lf 68723570860061) (lf 7584211047) (lf 16107044892)) (node (lf 10805715085) (lf 15638012101) (lf 14093884496544365527102) (lf 119859250413626)) (node (lf 33537050976269) (lf 12617996333166656897046) (lf 3490133) (lf 16912466044)) (node (lf 97318524477583) (lf 1013430876934635680) (lf 1089614) (lf 103363622961166))) (node (node (node (lf 1253521) (lf 8560118003799113007142) (lf 1253521) (lf 1253521)) (lf 12819243169) (lf 132507191877809) (lf 112158239719452)) (node (lf 83417800140907063963435012) (lf 114912724082829) (lf 3244303) (lf 688206)) (node (lf 1368103) (lf 15034163352) (lf 3457381) (lf 9298167921729048674362)) (node (lf 1450153) (lf 62129454243941) (lf 16912523388) (lf 7969714097152671875092))) (node (node (node (lf 11476787339) (lf 103366441533496) (lf 11476787339) (lf 11476787339)) (lf 97926681079912863791333380) (lf 8389599349) (lf 1080987063388209180)) (node (lf 2214797333) (lf 1712209) (lf 3244321) (lf 983124)) (node (lf 15637749927) (lf 138553297944780) (lf 3375481) (lf 8191020978444014092300)) (node (lf 103366241058964) (lf 1080992018976014504) (lf 1026919680013271092) (lf 7305604289999667413014)))) (node (node (node (node (lf 7158066364012550996100) (lf 118757591285786) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 94905178124558541550600218) (lf 8389501005) (lf 138547391594616)) (node (node (lf 3288473615) (lf 122059750096976) (lf 3288473615) (lf 3288473615)) (lf 5436416069) (lf 14020088513050675347516) (lf 12080300084)) (node (lf 119857170497674) (lf 6107619411) (lf 3227975) (lf 15301656676)) (node (lf 12684927117) (lf 123710025212065) (lf 95666437472284) (lf 14765096972))) (node (node (node (lf 1630343) (lf 999920074293493792) (lf 1630343) (lf 1630343)) (lf 16980091067) (lf 7449927759) (lf 1008901980485435420)) (node (lf 14027071633) (lf 5302231115) (lf 3178761) (lf 12483231802)) (node (lf 1297089471455625232) (lf 66526426882133) (lf 3211609) (lf 837768491972378676)) (node (lf 8781505959783715651750) (lf 57731139018789) (lf 704517) (lf 122055320911886))) (node (node (node (lf 1646745) (lf 127554489745446) (lf 1646745) (lf 1646745)) (lf 104466222612640) (lf 1085498367919587536) (lf 131948912164892)) (node (lf 83572884127876) (lf 130306960662733) (lf 3227925) (lf 15301640270)) (node (lf 1384489) (lf 1794139) (lf 3309929) (lf 131949449314388)) (node (lf 3959840803) (lf 66527500754985) (lf 1032199) (lf 8560027921910960783380))) (node (node (node (lf 1155085) (lf 108864268189756) (lf 1155085) (lf 1155085)) (lf 8412634141899923931268) (lf 8389566565) (lf 8456552476)) (node (lf 5972959257) (lf 101553310987325458780586000) (lf 3309873) (lf 15033172054)) (node (lf 15637881001) (lf 69825498701903) (lf 3187075) (lf 7969687071156861091852)) (node (lf 1515671) (lf 892971) (lf 918836587491065914) (lf 96767089967126))))) (node (node (node (node (node (lf 548875) (lf 7969714100451206758426) (lf 548875) (lf 548875)) (lf 1405154423310975000) (lf 1941707) (lf 1080976069681348684)) (node (node (lf 918813498284261508) (lf 127555966140476) (lf 918813498284261508) (lf 918813498284261508)) (lf 98530627489893313900199942) (lf 7852433461) (lf 138546921832476)) (node (lf 14563877015) (lf 123709085556881) (lf 3391803) (lf 16912449622)) (node (lf 1532075) (lf 12913288357932668993614) (lf 3441021) (lf 8191075021639542636556))) (node (node (node (lf 1155205) (lf 7674638256163890004000) (lf 1155205) (lf 1155205)) (lf 104466222637210) (lf 16980484325) (lf 639004)) (node (lf 3288604689) (lf 7047159881) (lf 16980476124) (lf 12080578612)) (node (lf 33537319477275) (lf 12544308434414017740820) (lf 3178833) (lf 16912449638)) (node (lf 1062952877965000844) (lf 123709890961569) (lf 11678031918) (lf 6493974567954688507918))) (node (node (node (lf 1253511) (lf 103365099356196) (lf 1253511) (lf 1253511)) (lf 1564735) (lf 16108085422) (lf 1008908577555300380)) (node (lf 1812127763) (lf 13758980235) (lf 3326217) (lf 13690912844)) (node (lf 11208532131) (lf 66526426865737) (lf 3391835) (lf 98964100251700)) (node (lf 62125695688745) (lf 129757943210148) (lf 1089638) (lf 5903651739295679725588))) (node (node (node (lf 1812045835) (lf 107763951239216) (lf 1812045835) (lf 1812045835)) (lf 4765294659) (lf 1085497268139327664) (lf 138546787287068)) (node (lf 10256777027746147745798) (lf 8707854109071898132620) (lf 3277079) (lf 1032270)) (node (lf 3825541157) (lf 999920078253801626) (lf 3408241) (lf 1135039055815114854)) (node (lf 33538930286613) (lf 108807751488355205353373736) (lf 95666437783598) (lf 104463537258516)))) (node (node (node (node (lf 1138823) (lf 90170288537626) (lf 1138823) (lf 1138823)) (lf 1515701) (lf 1663147) (lf 125353386082390)) (node (node (lf 783705509597364358) (lf 108864805060676) (lf 783705509597364358) (lf 783705509597364358)) (lf 109964519030918) (lf 1693419988130136120) (lf 123156980039726)) (node (lf 12416458905) (lf 1008921229187940496) (lf 3547567) (lf 131956025983066)) (node (lf 11879669925) (lf 1843297) (lf 3359103) (lf 101164465455116))) (node (node (node (lf 122887) (lf 103364830920736) (lf 122887) (lf 122887)) (lf 1548349) (lf 2072813) (lf 15033171996)) (node (lf 10805715087) (lf 15638012103) (lf 1720444884832075870) (lf 12482887738)) (node (lf 18143888187405) (lf 48934106488855) (lf 3375445) (lf 16107159664)) (node (lf 34637904994319) (lf 1013431976714764448) (lf 12483354682) (lf 91268994875406))) (node (node (node (lf 1253509) (lf 6789194543922755797030) (lf 1253509) (lf 1253509)) (lf 1564847) (lf 13577312605488510992432) (lf 112155958018076)) (node (lf 1220629) (lf 12249124497688531386436) (lf 3326221) (lf 13691191372)) (node (lf 12148088997) (lf 103972048137830297449857048) (lf 3375461) (lf 102262635135034)) (node (lf 16174686383) (lf 13208364209916567371814) (lf 983045) (lf 8191048004439824875540))) (node (node (node (lf 11476770955) (lf 14765391920) (lf 11476770955) (lf 11476770955)) (lf 1613893) (lf 811091) (lf 138546787303452)) (node (lf 2214797335) (lf 52232238784527) (lf 3490077) (lf 15301640276)) (node (lf 7046897705) (lf 139103322218715) (lf 3359091) (lf 5903624713299868942348)) (node (lf 103366442524836) (lf 131957033566376) (lf 1135002772535476270) (lf 14765162516)))) (node (node (node (node (lf 1597579) (lf 103364428267546) (lf 1597579) (lf 1597579)) (lf 34638710399027) (lf 7584194637) (lf 131950321729638)) (node (node (lf 1187857) (lf 14765572166) (lf 1187857) (lf 1187857)) (lf 5436416071) (lf 1007675) (lf 102266661453876)) (node (lf 50031738724379) (lf 8855446076609772716176) (lf 3260741) (lf 15033368672)) (node (lf 15906250917) (lf 53332287299617) (lf 3473791) (lf 8560172032700990390284))) (node (node (node (lf 1171591) (lf 7969930276531855818784) (lf 1171591) (lf 1171591)) (lf 68723570810909) (lf 8523751535) (lf 983068)) (node (lf 11879456909) (lf 14564335817) (lf 3162371) (lf 123157785346106)) (node (lf 10478020867438799962132) (lf 12617969311018801217558) (lf 3424599) (lf 6862999539014284247086)) (node (lf 131403519221927) (lf 827491) (lf 1105998) (lf 107761669537806))) (node (node (node (lf 1384593) (lf 101166210285606) (lf 1384593) (lf 1384593)) (lf 12685090977) (lf 132507057856721) (lf 1135019264605519900)) (node (lf 83418980732527781374738436) (lf 121509793849485) (lf 3260687) (lf 704590)) (node (lf 10846892702916925472774) (lf 14564262040) (lf 3359079) (lf 9298239979323086733370)) (node (lf 1450129) (lf 66527500755045) (lf 16912539772) (lf 990879888884105236))) (node (node (node (lf 13624270987) (lf 122058139484216) (lf 13624270987) (lf 13624270987)) (lf 97926681115941660810297348) (lf 8121131109) (lf 1135030259721961500)) (node (lf 3825410069) (lf 53331750412365) (lf 3277089) (lf 16912449620)) (node (lf 11879653541) (lf 138553499295948) (lf 3408249) (lf 81373255860236)) (node (lf 12819308695) (lf 909421) (lf 1080962875541815348) (lf 7305631311597431685142)))) (node (node (node (node (lf 106501) (lf 999920073890840602) (lf 106501) (lf 106501)) (lf 105016045559963) (lf 16175177957) (lf 11677319196)) (node (node (lf 5435957263) (lf 14765719640) (lf 5435957263) (lf 5435957263)) (lf 5973286981) (lf 1711436586065756220) (lf 119858847760436)) (node (lf 119859250946194) (lf 46734814781461) (lf 3260743) (lf 15301804132)) (node (lf 15906349197) (lf 123710025179345) (lf 98964972404764) (lf 122055186694156))) (node (node (node (lf 335889) (lf 14765260832) (lf 335889) (lf 335889)) (lf 12685107381) (lf 8523735119) (lf 1135002771930857500)) (node (lf 14027202705) (lf 5167996939) (lf 3211529) (lf 138550948364346)) (node (lf 10625756950164750401552) (lf 48934106603545) (lf 3227993) (lf 8264979113515059462196)) (node (lf 8781442908838841073806) (lf 107598678076773038304280644) (lf 1089622) (lf 127552879132686))) (node (node (node (lf 1646761) (lf 8560118009296671146032) (lf 1646761) (lf 1646761)) (lf 104466222547104) (lf 1085498367919587504) (lf 8053702684)) (node (lf 810731505810817156) (lf 121510062301325) (lf 3277077) (lf 835662)) (node (lf 3288670247) (lf 12765696389844703002698) (lf 3359083) (lf 8456699988)) (node (lf 3959840787) (lf 66528037642341) (lf 1106046) (lf 96766955749396))) (node (node (node (lf 9887580933094851559428) (lf 114361826410556) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1026930679425286276) (lf 8389566549) (lf 1135039055815114780)) (node (lf 5973155865) (lf 101553901350691461298454544) (lf 3178809) (lf 15301640278)) (node (lf 3959808043) (lf 52232909938767) (lf 3219847) (lf 8191048000041778364428)) (node (lf 1368215) (lf 909387) (lf 1026922978548154426) (lf 103364159832086))))) (node (node (node (node (node (lf 548899) (lf 990879889286758426) (lf 548899) (lf 548899)) (lf 1405189058262892568) (lf 1941675) (lf 112159112495180)) (node (node (lf 9961448974183116652550) (lf 118760007204926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 98531217785703672605851654) (lf 66527500640313) (lf 112161863598126)) (node (lf 10805780629) (lf 132506252353737) (lf 3440955) (lf 1032278)) (node (lf 1400971) (lf 15034212570) (lf 3473789) (lf 87970325725196))) (node (node (node (lf 1220741) (lf 96767761055776) (lf 1220741) (lf 1220741)) (lf 855787295844155546) (lf 15906676941) (lf 688156)) (node (lf 5436088337) (lf 13490512069) (lf 16980476092) (lf 138550545711156)) (node (lf 15944730714125) (lf 52232775721043) (lf 3244369) (lf 1032294)) (node (lf 1062952877562298508) (lf 123709890896033) (lf 11678048302) (lf 7674566188674247294990))) (node (node (node (lf 1384583) (lf 8560172045895129923620) (lf 1384583) (lf 1384583)) (lf 69823216705583) (lf 1974385) (lf 1080966172666970140)) (node (lf 10134659219) (lf 14698504387) (lf 3195149) (lf 119860458373196)) (node (lf 11476967587) (lf 103971162662587912732344344) (lf 3318163) (lf 9298239976024551850036)) (node (lf 1369121227842846736) (lf 129757741613220) (lf 1106022) (lf 6936669407425293664276))) (node (node (node (lf 1812062219) (lf 108863462883376) (lf 1812062219) (lf 1812062219)) (lf 13356277955) (lf 958563) (lf 8456405020)) (node (lf 83573018345606) (lf 44535523139655) (lf 3293463) (lf 704596)) (node (lf 7046766629) (lf 120960977551514) (lf 3441009) (lf 138546787582054)) (node (lf 31339638464533) (lf 132506789388489) (lf 1026916381478387758) (lf 107762072190996)))) (node (node (node (node (lf 1204359) (lf 96767358402586) (lf 1204359) (lf 1204359)) (lf 1515689) (lf 130857723052202) (lf 125353386098788)) (node (node (lf 79174434898054) (lf 127556503011396) (lf 79174434898054) (lf 79174434898054)) (lf 109964519030918) (lf 1024123) (lf 11677777966)) (node (lf 14563942553) (lf 1080978823225868432) (lf 3178821) (lf 14630715482)) (node (lf 11879669901) (lf 53332690018385) (lf 3383707) (lf 103363488743436))) (node (node (node (lf 188423) (lf 7674737335355692335136) (lf 188423) (lf 188423)) (lf 33539064504349) (lf 1941709) (lf 15301640220)) (node (lf 11879456911) (lf 14027399365) (lf 1720444884832075838) (lf 12482936890)) (node (lf 33537319477269) (lf 52232641372183) (lf 3391829) (lf 16912449656)) (node (lf 34637770711055) (lf 1013431976714698912) (lf 13690830853) (lf 7674638246268285353998))) (node (node (node (lf 1384581) (lf 8560081975002093977638) (lf 1384581) (lf 1384581)) (lf 12819341473) (lf 13577312605488510795824) (lf 1008918473160097820)) (node (lf 46731190542357) (lf 100344827885064449117683724) (lf 3162383) (lf 138552156323916)) (node (lf 15369412773) (lf 15034163400) (lf 3391845) (lf 8412724206189379584058)) (node (lf 11879702697) (lf 13208364209366475784230) (lf 983047) (lf 84672327663636))) (node (node (node (lf 13624254603) (lf 122057602613296) (lf 13624254603) (lf 13624254603)) (lf 55531042086981) (lf 811059) (lf 8456421404)) (node (lf 3825410071) (lf 52232104501263) (lf 3178785) (lf 835668)) (node (lf 11342766245) (lf 123160135155916) (lf 3424627) (lf 6936642381429482881036)) (node (lf 103366442524820) (lf 128108407095464) (lf 837768495663366196) (lf 122055723565076)))) (node (node (node (node (lf 1335443) (lf 104463939911706) (lf 1335443) (lf 1335443)) (lf 34638576115755) (lf 8389501029) (lf 8926462054)) (node (node (lf 1140973581) (lf 122059079008326) (lf 1140973581) (lf 1140973581)) (lf 5973286983) (lf 2072701) (lf 112162266251316)) (node (lf 10404368996933625331722) (lf 5839167571) (lf 3342661) (lf 138553498501216)) (node (lf 12685025421) (lf 123710025212121) (lf 229383) (lf 114358605185036))) (node (node (node (lf 1237127) (lf 114359947362336) (lf 1237127) (lf 1237127)) (lf 12685107381) (lf 7584211023) (lf 16912449564)) (node (lf 14026940557) (lf 15638077641) (lf 3416479) (lf 12483084346)) (node (lf 1318945) (lf 1777753) (lf 3473751) (lf 9297969756748374245422)) (node (lf 131403519221903) (lf 843875) (lf 1089620) (lf 108861181181966))) (node (node (node (lf 1646737) (lf 103365233573926) (lf 1646737) (lf 1646737)) (lf 12685025441) (lf 132507057660081) (lf 112158642372636)) (node (lf 83418980840614172431630340) (lf 121510062301381) (lf 3326223) (lf 14630469710)) (node (lf 11745435815) (lf 123159866572952) (lf 3424615) (lf 1135009369135480890)) (node (lf 1974449) (lf 57731273498665) (lf 1032197) (lf 8191075026037589147668))) (node (node (node (lf 11476885643) (lf 104466221613116) (lf 11476885643) (lf 11476885643)) (lf 97926681115943860034904068) (lf 8121131093) (lf 8053899292)) (node (lf 5972893717) (lf 62127843434573) (lf 3309861) (lf 1032276)) (node (lf 15637749925) (lf 1826911) (lf 3424633) (lf 5903651734897633214476)) (node (lf 1564857) (lf 893027) (lf 98964972961844) (lf 7969714098252183502870)))) (node (node (node (node (lf 172037) (lf 14765211674) (lf 172037) (lf 172037)) (lf 103916399583387) (lf 16980517101) (lf 12080021532)) (node (node (lf 2214731789) (lf 122060286967896) (lf 2214731789) (lf 2214731789)) (lf 7047028805) (lf 1711436586065690684) (lf 123157382692916)) (node (lf 119859250946186) (lf 48933972254741) (lf 3342663) (lf 15301853284)) (node (lf 846773498378748044) (lf 123710025179297) (lf 125353251864604) (lf 127552744914956))) (node (node (node (lf 598057) (lf 122056528871456) (lf 598057) (lf 598057)) (lf 1548469) (lf 8523735087) (lf 1008905279020367900)) (node (lf 1204243) (lf 6107553867) (lf 3227913) (lf 12483280954)) (node (lf 15100813465) (lf 66526963769431) (lf 3277145) (lf 8855274923874838855732)) (node (lf 8781505959783715651726) (lf 107598678076773038304280612) (lf 704519) (lf 5903633724897170210836))) (node (node (node (lf 7379454317793767374980) (lf 101166881374256) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 104465954111648) (lf 8892402629997261095088) (lf 138546787237916)) (node (lf 98966046916740) (lf 121509793800333) (lf 3162391) (lf 16107044942)) (node (lf 3825541159) (lf 122610379350219) (lf 3457387) (lf 1135032458745266276)) (node (lf 1482805) (lf 66527500738601) (lf 810743599364210734) (lf 990895282047123476))) (node (node (node (lf 81000833945388945089052676) (lf 118759872987196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1026932878649892996) (lf 8389566517) (lf 131949851967516)) (node (lf 10268893333) (lf 101553901350691461164236816) (lf 3211577) (lf 835670)) (node (lf 3959775267) (lf 69825364451415) (lf 3375485) (lf 84671790792716)) (node (lf 104465954029718) (lf 811051) (lf 1080966174076698682) (lf 14765178902))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8191075029336124031002) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11511308765289616048152) (lf 1958091) (lf 125353386082382)) (node (node (lf 9961593089371192508422) (lf 122058542137406) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 98531217821732469624815622) (lf 1693419988130267224) (lf 11677581358)) (node (lf 12416393365) (lf 132506252353681) (lf 3522875) (lf 123159932829786)) (node (lf 12550791339) (lf 1835231) (lf 3506557) (lf 96766418878476))) (node (node (node (lf 1351813) (lf 101165807632416) (lf 1351813) (lf 1351813)) (lf 103366643761306) (lf 1941733) (lf 704540)) (node (lf 5436219409) (lf 14027399367) (lf 139104060407996) (lf 12080627764)) (node (lf 33537051025429) (lf 52232775721031) (lf 3260753) (lf 16107110512)) (node (lf 1062952877964951692) (lf 123709622460577) (lf 12080701492) (lf 87970459942926))) (node (node (node (lf 1646727) (lf 108862657576996) (lf 1646727) (lf 1646727)) (lf 1564859) (lf 62129454063665) (lf 102263037575196)) (node (lf 10403094675) (lf 1679437) (lf 3244301) (lf 125358016593996)) (node (lf 1351717) (lf 103972048106303450790821912) (lf 3342687) (lf 1135006070600597556)) (node (lf 11216124826914795094032) (lf 57731273252903) (lf 16107217008) (lf 7969687075554907602964))) (node (node (node (lf 9597722763) (lf 114361021104176) (lf 9597722763) (lf 9597722763)) (lf 13624713411) (lf 958547) (lf 131948912230428)) (node (lf 1253401) (lf 52232238784583) (lf 3326231) (lf 14630469716)) (node (lf 3825606697) (lf 122060489179290) (lf 3457393) (lf 1135039055815180400)) (node (lf 101716973625493) (lf 132506789388457) (lf 1080959577006932014) (lf 114359142055956)))) (node (node (node (node (lf 1204363) (lf 101165404979226) (lf 1204363) (lf 1204363)) (lf 1515673) (lf 7584194661) (lf 125353252028516)) (node (node (lf 95667176464518) (lf 114362497499206) (lf 95667176464518) (lf 95667176464518)) (lf 1646665) (lf 1040507) (lf 11677925422)) (node (lf 14564139161) (lf 1080987069898653840) (lf 3195205) (lf 138553095848026)) (node (lf 12684976269) (lf 53332690018337) (lf 3408255) (lf 104463000387596))) (node (node (node (lf 319495) (lf 7969885240535582031904) (lf 319495) (lf 319495)) (lf 68723570860085) (lf 1957999) (lf 835612)) (node (lf 14026940559) (lf 14564270277) (lf 1720444884831944766) (lf 12482953274)) (node (lf 33537319477261) (lf 12617996333166656897094) (lf 3424597) (lf 1032312)) (node (lf 97318524510351) (lf 1013431976446263456) (lf 638981) (lf 96766553096206))) (node (node (node (lf 1646725) (lf 96768163708966) (lf 1646725) (lf 1646725)) (lf 12819308705) (lf 132507192074449) (lf 1080976068271767580)) (node (lf 46732801187861) (lf 12249124497688531386380) (lf 3211535) (lf 13691240524)) (node (lf 8412526037914533249156) (lf 123159866572952) (lf 3424613) (lf 8855446063959214129210)) (node (lf 16174686383) (lf 1908841) (lf 1106040) (lf 6936696429023057936404))) (node (node (node (lf 10403045515) (lf 127555160834096) (lf 10403045515) (lf 10403045515)) (lf 97926090784102505085681668) (lf 13651140117477859147826) (lf 1026943867054456860)) (node (lf 5972893719) (lf 100949364644900102929465414) (lf 3211553) (lf 16107044948)) (node (lf 11879653543) (lf 138553499295962) (lf 3252619) (lf 7969660049559096819724)) (node (lf 101167217803412) (lf 131957033337000) (lf 918833288956182580) (lf 127553281785876)))) (node (node (node (node (lf 1597587) (lf 114359544709146) (lf 1597587) (lf 1597587)) (lf 94905178124558541550665770) (lf 7315693645) (lf 1135039056419192944)) (node (node (lf 2214731791) (lf 118761215164496) (lf 2214731791) (lf 2214731791)) (lf 7047028807) (lf 1711436586065756268) (lf 12080234548)) (node (lf 102264984453258) (lf 6107603027) (lf 3162439) (lf 15033417824)) (node (lf 15906250893) (lf 123710025212113) (lf 1105948) (lf 118756651761676))) (node (node (node (lf 1368199) (lf 118757993938976) (lf 1368199) (lf 1368199)) (lf 1548475) (lf 8523735143) (lf 1032220)) (node (lf 11879587985) (lf 15638143177) (lf 3383707) (lf 131953878499386)) (node (lf 10625756950164750401552) (lf 53332287348821) (lf 3178841) (lf 9297996778346138517550)) (node (lf 7010555477762724118670) (lf 1876069) (lf 1106004) (lf 114358739402766))) (node (node (node (lf 1384601) (lf 107763280150566) (lf 1384601) (lf 1384601)) (lf 12416589985) (lf 132506789224625) (lf 5637783580)) (node (lf 810731505810817156) (lf 114912724033677) (lf 3195157) (lf 15033172046)) (node (lf 783718705347707014) (lf 123159866572952) (lf 3457383) (lf 119854821228628)) (node (lf 3959857203) (lf 66528037642343) (lf 1089662) (lf 87970862596116))) (node (node (node (lf 13624369291) (lf 107764756545596) (lf 13624369291) (lf 13624369291)) (lf 918844288368394372) (lf 8121131061) (lf 138546787434524)) (node (lf 3825475609) (lf 62127843434513) (lf 3309863) (lf 14630469718)) (node (lf 15637815465) (lf 69825498701911) (lf 3449251) (lf 6936669403027247153164)) (node (lf 12416508055) (lf 893003) (lf 1135006071070359604) (lf 87970996813846)))) (node (node (node (node (lf 303109) (lf 122056126218266) (lf 303109) (lf 303109)) (lf 105015911211163) (lf 16175177933) (lf 12482723868)) (node (node (lf 3288473613) (lf 14899970142) (lf 3288473613) (lf 3288473613)) (lf 5973352521) (lf 14020088513050675347516) (lf 12080431156)) (node (lf 18143888236565) (lf 12544308436063486623812) (lf 3457357) (lf 16107044966)) (node (lf 1062952877965000868) (lf 123710025113761) (lf 131950321729564) (lf 81373390077966))) (node (node (node (lf 79791760605869320014184452) (lf 127554087092256) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 16980091061) (lf 7449731119) (lf 1080962874132037660)) (node (lf 1543675923) (lf 13758980291) (lf 3260681) (lf 13690847308)) (node (lf 15100813457) (lf 53332287332425) (lf 3342681) (lf 837768495193604148)) (node (lf 8781505959783715618958) (lf 128108474179749) (lf 1106006) (lf 7305586274501646270484))) (node (node (node (lf 1138699) (lf 103365904662576) (lf 1138699) (lf 1138699)) (lf 103366442483872) (lf 1085498367919390896) (lf 131948912214044)) (node (lf 98966248267908) (lf 130306960629901) (lf 3211543) (lf 983118)) (node (lf 7046766631) (lf 122610379350171) (lf 3285391) (lf 9298240002412830916708)) (node (lf 31339638579221) (lf 66528037642313) (lf 837765197128482862) (lf 8560136008302017871892))) (node (node (node (lf 9887797105876965343236) (lf 14765490236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 56630151028807) (lf 7852564565) (lf 138546787581980)) (node (lf 10805780631) (lf 123709085556937) (lf 3309881) (lf 16107044950)) (node (lf 1433771) (lf 69825364451407) (lf 3391869) (lf 6936696424625011425292)) (node (lf 1515577) (lf 109412288176133264657432618) (lf 102263507845178) (lf 122055857782806))))))
set_option maxRecDepth 524288 in
private def p14397 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2446119875988fa126a3a9c47108f61d621a8c31506a11d1620581a28e7b1cf43a2822d0ea51cf611982310e79243e02980570281087e10f840c865f0c54197490d829a242e21383c4914f0c5418f4543830608822a0c47106b50fee20a847911790246038809087ef060c1fb43eb862e0faa1fbc2350441092612488a686b715041ad83f707f622f446184aa87d711ec1f5854106b6163c2a149098a3214921f9c8bd07e612aa483c8c309312416067823306461264298c5310b0d240e41a883105d21e9a480c0c901c923fe23d888a865f0ce419748fd919615c624385490ae123ee41b883106561fda47ac1ff03d523ce037808a91d312d42b9430f85720c3a27bc4f7097523960378090882f20fc41b8485104d071e25d84f7038d0eee20b83ba914305340f545758aea22821f5c2bf096a0faa470c0e309ba124246ac06f0119222e20c88bc8eef0ce444e458d815e023a2c0c429094915ee19e889c8af302e40a0430f891a05ec118830e857b0af41ad457788ea0d0424343bb84da0eea2bac873090a22722b7c339090d0fd624683f480e700cc0394535876a14d21f5c48d07d515ae1bf88ae8ad30ed447a4567825a1dda249c4931115157e01688d48ab30ed44704553884223a22a7c42111c90866249821887770ecc1dd40d1803a03421e4c3b50791052600f814884e30084138426f804209ba139c02104e501fe00d807e80f7006c03d407d803601f2040c01b0101038e01680e281c300b407040d5803a0352042c02b01090226015808882a700bc0a94275804209d2069c01d01a50a160188284850f00c4143428380620a0a144c03105110f2e1da83ca8a5b1604296454d8b021532237c58d08dd15262c685528a27157c28944c98abe1322269c55f09a5149e2af85268a37157c28d45118ade1442270c56f09c113662b784d88a3315bc28c45318a9214c2275c54909d50ffe2b483fe8a8f15a42b345458aee15d2297c5770a5d14fe2bb854e8a1314242a345158a121452294c5090a7d147628485288a1f142428e44f98a8a156227bc54509f113d62a284f68987151427a44c18af6143a003c579000d11be2b5846e807f130c01f44bb898200fa25cc4bb007d124625c803e842f124c10b435b89220d6a1dec3b3077923c601988f0892f05fc24b41b382de06ca146c0390519231e21d88c681af009406b4157806e055a145c0390515020e011808281bb009406e40d9804a0362048c0330121039601a80e4811f00cc047408b8066022a046c0330119036e01280da81bf009406f414f804e053a13cc02904f109de014827684f700a413d427d805209f2471c03311e512ce21088e2800f12cc0034073811601c4039840c91f30d7c08d48f790de21a4242885c872720ac43d839310f923d621b83ca91e702bc478c073011906ee01980370375223637083810e05215e42b888c91df2034090878691db002c006811891d7008c013822b11d307540d34801891a2002473c479082a1266246849891cb07540c181a09153210c3f081e510e1126e246849a911705ec45448338fae1e140928808900312642c5c8330b1514862b485208eff1ddc3bf812510011dde08f812b0eed215e42b83c71115238e0118027039605fc0d048d991b200fa2a8c5690aa1021e015808691c310dc1e444bd8ade12f401f48df8a9e15dc2c148dd8a6e13762bc84dc91b704dc468c8d109c114e629c84d78af6135a46cc4c50975235e278813a91ab02fc071456d8aee15b4237453b8ade14ea469c4ed099b15e426648d18ade13c229ac32f0a6a0f22262c57b0989233e08680b700b9181e121825c8a670a0430344bf8a560c821a5c34b007e12fc29e411d8a7615bc292411b823a003c08d4497839611040de43eb87d611ec1fb84968a1715dc29945078a16141a2abc5690aad162e2c584ac916b22d42be43cd876a0f32466c4370955232e14083c8919310742524743856201722bfc4bf007d13fe2a284fe8abb10cc255455b8882117a1ffc55d07fd1276246849c896b12d42bf454387f612aa258c48f0961128602a805902810d4619b8330869b0d3402c8350893f11ec3a14467883211ec250430f893e0ffc2be858d0ab50b0e1bf82bd0876123c23384ab061e0d6a15fc5810a85006616182bf00310c3e18785428aab15542c84225848e0892463c3810955147e2b4851e8ac715fc2c085628ac30fa42b048c5886612b624784ac9177109c45d48c39066162a2aac5770aa90f3614083cc8a6b155c2b4853491830c5419748bf882222f624684968957123c25548338b1a15f225fc55f097d0a36132828c836700dc0d98156905b20b44178293106520b614a829f105922ee0c1840c81af031c06b48b982fe10b4160840c916f00e4155805c8a2f20fc22388348a0b093c12b88608a0315e428b44b7884612921fec2b500b90fe623d848f062a0fd61fa849f0afa12dc280856b042e0ff423743f587ea0fe423782170ada15dc28248b58b1a1402187c4b50b1d0c261848055061d089611b8224916713842b784d091630b041b248af891e10ec25548ad848e0882257c48f095d22ae2c785038b02140a454c1d7042d229e0c38220914b0ac41f74541891e15042a184b7096a15f42c7849707e612aa451c4cd0af2148a1f5c491062e0d6a1f4c58d0b15016e1f4805b07d5) (q (ReplayFast.packedGroup 6 0xce41904a0b855e09da504c02700460672503c013002e045a502c10712a11d9e0c1823b044d1d8e1eb844a8ebf1d9c3af83d30ec51d961ed876487530d4c1d44573881e15ca501c06b0105229619c848a87870f0c45283c491fb11d447e4a01881608a24ffc1d508bf108422f496d882a11e41de419f8842060c0cf45218866103c46283db12d9074e0bf842108190606290844a802300440c081d2916b25ac45a8924927b03a449e49f980a22542265c2950995020614c808093770a7c4fc48a788f6229a46dc0c311b50bbe21d82ee937303bc4ff4973841625ca4d9c09b136526de04d89b693630a744d8495781de255a4d7c09b135d022e056808a92bf05e44af43ed855e0d4a0bac17507d90d56086835487370e6c4dd4975856226e2036c2af00d9232e21c88ca9047026c41147a3814e1e8a2afc0e90abd1626082895083f700ac0fd453981ea14e2283c5070b12126a29ec20b12e9132e0778263065609cc29e834687db0ac41f6408181420b2413a84cb010127fe19580c301c527f601680ef09790226175808893f702bc46a493b856224ea4fcc38d05d60be24fbc0fb097927d605688f29147228c17c49f3816a0b6c4a643fd880210240cf407782ee0ff203ac07700ea10324f8c2c713a1278e05a89e293df107c2064073835e02b403942cb85720b2a27cc56308990dee38286e306f61c420dfc939018613e2000c4cd09ba021c00080e0836f06fc20481b693db05fc0e481bd034527ae21682e093d302ac46a48fd867223f24f3c47108c5270614c826305ce27024aac0e912a9271e4e380e08293018404a807c800b00140a449e580420a642bf49b380ca26ca4f1c2d70105265e05a899693c30aa4086839d069d277e263807d058e09da46cc12500c6028446c89cc934707944d141a789c603820cec19d080a069a13dc01704f5269608f89a4802b00540ab43ed877e0fb24eec2a70515276e1af836e91a3234409c49d9824a272a4ebc0b105ba020a087c10f13ab0adc1a949d38162020a4e8c265054a09da4e7c2af069d273605082c900f9272e031807c91b703ac46d80e2939305e402e420981da05ac0708209138f13fc27249c580c2025404349c385520a2a054c0670152020a4e0c32d050526fe0ba88b68bb7176c2eb805c86ab0acc1d38354937b031c3b440098012003402e427985260b9c17c426784ce09e2036c2dd04ed01ae035806d081924f605f893c93770acc081834e93730efc13c49b785d6021a13dc2b104f526d60d6808493670ba4043499b803a266a4d8c263078e0a124d7c061059201fa4d6c103120113a6311862906fe18da0dac4e9099201f20d7c1af036a10324d5c399028126a625d89a789fe080a4d2c0eb0186236c070453981a614e41a249a382c6080a3b4c10901b108860518220851b0a9414643fd81760ff2045c1b102ae004404545678ace1da4091876c934318dc30f82450c3524fe04b893e933f1404142499d81d202fc070499b8afe136c0694991815226420d2c027004606924ccc06300f50d5e084835681fb03f406280d89213098c484499785b6020a4cac00b0082020a4c9c98501b12646033808a931f138c071498d820a037a4c5c0e311ba0d12484c3271211262606380dc930f02542bf4985801e020a4c1c0eb01c513de08380de844312f411041c589ee07123d0c0b506151b5e1c086d683f700b40fd87a092130a7c1c682e70506242417c41bd880210140de453d8a2614f23d5c2a906a50886278813883f700bc0fd87aa831306241104981815623ca4bfc45508a210321b1c2c106d20d8a205c40b06cd241e26984e888c7241c255446188c6100423048cb876a232a4bec0ff01c925ee45e88e9090d23f621a83b507ae23f22a4c5490af9235e25e88d692f30f6c2434977830608dc4564975829a25ce11e81ea8a9b15341de4521891215142b241df83be11ba13ec2b104f90bbe14088c70702164c29082ee8a6b0a0429a41d3833e06940e980828aa3164c2c8855111eb15141de8489028e23d24b6c96d0b2525c60f881eb020e03624b7c14d084e067a2b9c3db077a12242a6c54d0ae525b62a3844a92d711f411784988ac315842554913884e244a4b4c47b1179143e28784d492cf040c0724965817e035216fc2df05a610324b1c10501b1258600d80a10921257e08580ab0e85114e00a8011022d113e229844f08192576155828a92b7143c273495984de132e28a84ca803f058c00f802d01da15fa4abc32b01c5255605f80d292a70e841a74951818e036213dc3bf04f5253e060812501a525360348082929701d408c4949898a133a4a3c0d1125e038a27cc4f909a1251603380a90119250e1f484ac928312b410bc8ab042d24fe07589390186134449ec4e101c51d0e014874292770efc13e454186fa1502411c099012e208a49cc065010d1e8e052809b0f4513e627080e087c7026c25d84f907c5241623e8904926f042406f493591861272499c315064124c6055808e925f135c26f406f80de0462496c43d096124ae238849a8447091c11149298afe14f41a344a588561292493c42b04821292492c22f0925248e123820b046a0962490c47b0935247e05b8140923b08fc252491b86b20dba48cc14d03e1245e45e88c3095d14b6296858e884b10941e0491586720c7a489c14d0785) (ReplayFast.packedGroup 6 0xef43ec88450a960c6c0ef459b819e16621e8c9770342168c1e8841103de16a41228217116a08c42cd4503819e0f0210bc245042d109e0c181a4842f05ec10b43d18b6a171c1e8858f0a0612d447f85b103de06842f085ef084e25dc2fc45b18b1e12d420f88eb1241109e122892487a3012c024804d009e16c446685c2834323042eb85d1034211c40258049009a013c2d883d1084e12ce219841108c5109e011802702fe12cc0e487c50c050f46026804b0092013c2d885d70ba2068420c89e70bae10dc21984b30c2506862e88023004e182423d817f0966278c0e4872704560684208842d084e1814307888b07a218522e8c9cb0ba11f3e01688e08f031f443c0812510051276208849c8f8b10b40d0476d8eda1f3c09087c4918308ac4f14761850223022fdc5fb030a1802345c061012a01ec04241bd837a09c22d8c68b00ba16c42ed47518ec215ba2ddc3410ea116c62d883810b75278e0e48a0883df082c0f749cb848205fc21581a49393230c490468b8bb60ee62df83810b6500161dc80050d15261e00d802b130d0a8622382a1038d26fe04d89e48fbf07943ef49bb820a26aa4d8c263050522ce459899c934f04844e5411d853e0be408e83448ce303a433849a3852a27da4c5c38b028125ee07f890092f304340a049498162050203dc94900f50dce16d837292e303144b3496f898a26624b5c0f31345158e225856309311d5650786368c83191c3a3873f04621902323c647046608b43aa46478d0608bc3234009801203620b8c17102ad257e12581cf04b9251e11e825e8cf319e434083d70cf91e7e3f187db03561e7a245c3410915150618c85408f6f1edc176888e923311c43a848df9132225417487b89143011c021834e85df0ae417747ff84661262236c027137d11ae00b828a88d31bfc1c086dc88cb0c9c19587fe8843020c210806a820304044804217887a085a1fac46b08ca11b41fa4217900212b423482168933104424c43cd88720f321adc31906fa0d6a113c989044d08ee11d87671232281445041ef804e00940f748a787a6232a170c2c106d20b821ddc8df07751a4635d82450d2109b619c826d11fe14c445348df91be23fa4a0c9a709c90d061a08006887f10fc466493388761a1a48ec20b04bd23a619b8932917302cc4a648b187a21c82445c3bb11be1262442ca190891162e20889688a0f10f4122858b0a0d1d8647488fe8ae30da445845698ae215a222ec441039e11723a8c41107ae25ea2a4c4110796152445e474f87ae0f443b0474d83aa1c1a39ac2b513911c5e1bb855c810b0184042431d90d21f6c18e886281af041406b46b389b6035234ec96d11be0fea283c47b0a0d1a2e14e8a1a88ff026c4dd4089813602221ddc47f07751546019895e8847107448e43fd88e61542029c05307e10f1634583fa830b108c1e2414d83aa08f4486814d12de0ff42a9818513c627fa345c3d311d215da338c0bf128d19be21984488c9b03bc4c5463988e625e20dcc17f0882072c0dc41938602064a2adc3d7119512c621d8381096113f63f087d7024604bc3e6894d0ee512fe11687348327107c138418b8316064c20644a982521e1222dc30108c10c7e23a831e887f230c1fd43f78842116a1e0c475141907c60f880c712e10dbe08581408663222c46188c6864704140a04007924e001a18fc315087d0aee03489d2850b091c1fb4271839e156a10ac245087a05ec4a0407580ea045a0ecc475062a0ce423784be800f1c54003824703b1076e20481a283b3001c12184750e2e092c345862b0d6610f42c58506800f11d400383f70df20c5419c862b0d3a28b45198910800f1c5c1b784750df20c5419c8885000e0764321873b1222033c51941d988ea09140ec888b0a0e193431e863912d6104445c867083b30ce418a84750b0614bc5168320800f1be438b80070ea2077419c831508ea16142c1857d0aae14bc285854507d20c7c19088a50ade231c135829d01e60f3c0b5820309f6140426e899d0666098c4d88285079628c43a783c10e99001e44286f90e2e11d400385070a7a19ba003c1dd06720c5424684750b0a160c2be85570a5e142c2a283e9114a15bc463816b06460c7c190829d01e6080c27d84fd0a021374260899d06620ccc254803104c626c41428a31076a2874138821503b6076420c800705760ffa442c6f906722212519c5830a5e0c82442c34d11091d4629e875094630f4c2b447078842068a1b7c97706de1acc08d87070c56044c40e45078462126a0b7c22f0a0d022e0b7808a945f02ac0464a2d8d3a033c3154a2b90fa220c2428870945314bc2c1888a944f009c01281f0944b0df41f54a23887a12b236bc6d70df119be33983fb0cdd22e622088b88a0f141c2494a2190fa21dc18e87e080ff018404a807e83a711040e9421d843a10323a8c75107f61d3250fc15107951dd60988774878b00a401383c4941b0c5450642e386d20b04171443f867215bc21f831e8783106c1e04a1d88f6123450ac3151429286e1dc8270887f0f3c13583c0861f106421f830e94330b9c1e4476388621d8a50bc14302ad0f2e21883d70795234e469813681a303040684323803a0084191448987ae122250ac3b50ad9284e17a82ca8adf11d42b748a588ea229248ac3151229284602c805707e1283e0898710941b))) (q (ReplayFast.packedGroup 6 0x8cc39d474791361ff419588928e7f252c456473d8656085239bc87f107604bc3cc4647907604b43f5422d845a1d22322c6470e7e08c43a3463f8e7a18fc33d822f0c89179e05a894c80a701540294001800213b2107c5e709d90836107820d00b918ee2388916897f18ec25f87368e9f20ec44d838f113d01d606380748e8b1fb43cd812b10791cd639a87d50f06049440347358e6a1f2c09087708e6b04ac08f877a80e302bc038456b88322002161c2c3093615f41f4856a8b1722ac2c5471991e206ba27cc41109f2127238bc7e30f1e049440a402980521f6a1b1c06506c50a1e1318291050d185630a87da842b157c10a84e28e2702c44bc46e9909207943f640078e26001c3744363814a0d8a0d0c37f03411b5e07489648c7b02c431e4673820a25222f5c0f10bd516ee23a85ba8543029c150421b8436097208ac065022917de05085f68ba319cc2e887d302461f222e8c673025a1742339c7dd1052047c408464390361fa408f88388ac31584226463d930a258a2ffc5ff104910e621c87b711bd186604d80a70f5d17ce04f80a110cd013e027882a8b8720cc2e185f30f99185e097812d0ee5185609587868c2720d43ca812b0fcd181608f812d1025180628b85a30c02047c3024611824a049c3c645f382561df22f8c5f30be1183e17a865c8c131e1c3ce84470f2918163ed84470fdd180e41a87e7023e205a300c5a30a2e047c3f345ff8fb6047c40645178a2e20922fec8f106cd174609388048b8f015402883528acf159c2e385d10eea1f0a2fdc63d0ce608bc321454d93d6020a200c4030e89076e20081da88e7103c239854d0c7117e63a787650eb916be23e84988b5b16b438d83d70e3116b61ed88b0859b16b416685ae8be7028c2f945f18be6029c2f845f789b613244ec4145901a1e1c0a288628beb1ebc4d988648be7208c3d187ac8ac7104423885628bdb03c42f645f181321e922f7c2d712e90a9601c82a500b901ee03d89c48bdb03d407487f48bd703ac07c87c08bd3157c4978954821b04344e745e789ba26722ccc29911b1143e14c82630b31073617489b30a1e07322f2c0a1092212f426684c7138a0bcc03e45e3818a258a2f0c5e10bc605a40ad88508bc71784425815f10b517860ae816b02ce21322efc85302b621722eec32b12ae256c14445d781d225044ce45678b8e04bc2b345d1824e04a43b545c78efe1db22e1c121023e1dca141c2ed050516d607781be8a6b1ebc17488648873237c17582e70f690efe0b18167108100a6014878684e710e429a4267821602e413940d581da02fc0f180d48033050c0d9803705620efc0c5801904cd16c63aa86bc8b0300d401b81fc86371fb408f883c81ef03dc18d436d8b020db22d4c3290b35168e4068817088e20822d0c6d70b3f0de41bb86d283bf08b40ef421982f6091410c459d825a1e12245c475091514fe239853f11e9166e077834911ba012a169c0a113b101ae201840705a601ac4e94599939a0b244ac411581860452150c1690541162e122892c8ae703ec4d44565819607fc0f6416d82da285a189c2b50625155600d80210f261e2424287908aa7104449a871680d301a408b42cd8036008415c841305ea0b3203bc8cb0aaa231a011c02300ed006601180188a9f008c45b405d804601722a4c38106f514861238116893f03b4070400582ca0012240c0311345112e01589be885703fc0a0442781fe26aa20ec47d0ffd0fc623a891487a311c42a441cd852226c2042c0950109055612581cd02aa06da0cfc1d5046e067a0b7c47d02dd0ef62098a1282ef008c15b8177119d0d8e4db839111a50c6e0b38220828b0b240a2428381d202fc1968215131d023e2c588c30e2d01c6471808f011a0c441858071088227ba139c0230e6908fe19688da842b134c28d808700060a0a0f7c263052209ca0f0c06906be04620d2c47108f61d5a0d1c47108fa127a0d0c3810ded06161b180a8828b02744d3404f8fc204ac3c6404d853609ba025c0ef01c50126215819d034605140a7402791ba157a012c7bb111206b442c40238046012c024804d009e176a011c027004607bc2fa8241085606940c185ff004a08b42d040258342009c0118241085606940c185ff03de077c2fa4023804e008c11c842b084d008e01381ef004600940e0831a8047008c0d085fd0be6077c116859e804b009c0c281ef03420f4412080250bf617c40ef822d0b3900960268023009e009c0c283f1034210f40128473081e0f6c290844b030209142b285ed0a7e07841de402787a2068401381c1141208ac11b823d0c02077c2fb4029824a2032013c3d10c320f4401186170342009c10a8610804f009c014890a842b0f44290824512ee18020efc1d70429008e01180270aa609041e88023004e077c2a7860083bf08ac0d083d1042a075c11e85f68343077c0d083d10bd608fc51381df87a206842f585dd03be179c20e8573090216622b9c1a10bba00942b985e30b361f822b9c1a107a209042f541df8342077c2f14481834208ac11681a50306177a18dc2411411077e0d085dd03420f442f581850bca103c2198445090200940118027009a013c120819d038217a41f881df07b606040f0c1e10fbd077e0d083d10bd606142f2840f088a12041d9848f004a009c014804d009e17a41f883db0ae6) (q (ReplayFast.packedGroup 6 0xfda029c37100a60ebc1ba835f06ba27fc0e98409044e07d4115823d093a0656247819509ee1ae434784930d45127624e872e844f1d9c11b822709f9096e12d872e89ef098c36886870a0e1aaa24ec6f50e0a1cc436786a7019e191c233425b8dea0ce438241f583aa097c0fa825a87f3070430341558d9e1a1434a86a90d821b0c12283f880df031c03740ad815a1c62029c0530c62055402980cb0c6a18cc31386250c8e12a2029c15500a6101e39380cb0e521bbc36488ff0b0614bc1e086fe85eb1c9c39486ef0d921bfc17788fe80a705540298051075d0b36367872f0e0a1bd432388fe82a70a14041857d07d2161428f8433059a071c17786af0b7a1b4c11881530df90bbe2be83e90b0614bc1e088c70da1071e38088c70dbd020e24e81c7117d01461b8837506be0144367872f0e0a1b8c17a86f480a3014439686f30e061b3419c889680a310cc02884ab0b1e12d445f83fb08e2244c38d405181be037427b8051001e020c203818d024617e430281c1090a1cb42f884f882ab0554177867d0c9e19ec3a98419117a15f41f485df075d0bbe0aa82ef075d177e1ba88af0cb110863a583d70c5d0bd619c82f5112d0bbe17786790e810bbe17783750aba177c2c783d7096a12a433b42ef8ca21a04334865b05de19d20aac42102aa1c9c1d783750e561ca435086dd088708cc1314421847a0582155c5910b1e14bc25a81a3055505561b8805302a9068e0d188be85cb0f6c34e41d98d6a1bb4283868c832b1cb438186a50de61aec0ec872282ab0ebc1af860109fa06542e1405380a605520e3c23105c9014e1e783af00a61d042ef844280a70dc41d7835f06ea0f3c0e38053079e071c11e83c880a724340298a110841071e06f80dd00a2003c04182150246071c1f7855c8be31b2c17a86de82ab0f3c0aa874a8bbf10cc1ba84ab0b1e183c25a84a9917e11ec238866088871c9c327867b0cbe1d4433343ef8b22163c29784b507ce0aae35287030e5a140c37942158e5e1b3c39887050ea21bd20e3c7270dfe1ca437787510d91071636782f50dc505561c58155075d058610581ec82ab0dc41af84fd06e20d741af84a90b86180c0548195033217c40fd85ff088605540d4824b07de09740db828f055607dc0e38215038a04e40b084ed10161ea42ef88468887170c221818e8e9718cc31386210c4a1d4431a47418d021a0c33686550ea21992366c6e105ea1b321fcc1d707f11ce6219843b0cb1183e32986630cf6104c2c9858f0a8e12d422488ff0c1d1c5607581388013002427b457b86ee15ea03dc09500f50a4614d82908bcb08dc38a402b805617922ccc01d0b31177614a85dc8e670d7c1b845df899a26ca210c369132508460648068820f003402180d8816b02d416d84208013041c108800883d7082c0f54405877e26a2200c92f0dad06360c6883680eb1024202807485ef08cc17b42f385e6177a0edc1db033a100445d814e8baf055c0fe458b854e185a10ac8fb042913f62c585d709fa1f5a304c6450c1212fa349c2db06111a4611982310d25185e16d87a08c13091434882330d25035626b80d48c0b1e7441f812110410f2609183c8896f02c41b74215905a1f5c3d387f7120608544184049896e0122254c01d00421f92091c12309522022091c123025e1df22fcc827101e04843c5417582ea11822f6c0a9032626422f5c9f30b39175e30281271011167602785638c2e1e1409887d689fb048c3e644e18fd62074093887e881b03b43e743f789fa1e0216fc7bf023e1fc20c6c81902421e5a059c0b3031a280a116c4e1009508262428208835700ac0d541c78bd60fda0d5c1ab038d066e304822d05bd063e0c7819b081914c6175893887ef17b41fb80ef0f7913f627e876f02421f1a27ec12b023e1de21a4c29f06910b7e3048740831b063416f44bf897e08cc118873289f725342f385c7075d13d618a8904897710d41eb888488e711c445f432f9312253419743ff87b611ca0ecc3b503b10f2e29783f0879320ac3c6812110250cbe27e859d009d0c3e3cc887f02621faa17bc5f90ebd0b9623d84710e9509fe140832e84c7098c4574219848a08620ecc1d703b105f629883f082f708c41874153876a1234208847107ae12642b185850b06155c2a3854507960f242248489090e056c13f82f705ca03ec25d83ff09ea05ec0be8152866715f41f488cd0b0a151c2ab83c905ce19ba131c58f096a24aa101c5d704060ccc27d8263133d191e29883c083b3033c0ec4609846608c439c4517848a145a2acc09b114624e2231c87d0ff60ca444042ef85ea0bba1fac41108e210cc24c84630b0a160c2ab854507ae15641938486861f0fd4187459d8262167222fc4410396117a2c5c7e11056047c4094493848a162c24945a391de209210cc21909610c6e18d881e8a2f288c10cc8ab04311166323887e880f168c28b81210c11100e201840708b11d260b585d68583100c20382c114051cee19483270fe506fe04a81be87ef17ac2f687d085e705740b3884e836b07541fb411580ca026c39d811505e606d222bc70f0d6208bc34d43e7893a248437743e587ce0f9402e407391c61154228807285230a7414888908627073c4fa40bb8176115c189473b812a0454483893880f7018403d471583061d321fec3db07f917ee38a85fb0462) (ReplayFast.packedGroup 6 0x3c02584e30a4e137c26084e50986166c4e989d7058e218c486847f0f5e17b402d886f11ee00140f38840823b004c134854c800721ac2c487db0006218c0bd886707320e8c436886906520a7c4f487af0c320a0c2af886509c6274429382c708fd000e135858900060c741d1886a800716243ed80e902f6219c0d0838b02f2000c4a287870be621ac1cc83a310da0474434400382f6219c0bc81a105320e2c3d7861905f214942918511099a09bc001808682f327a43d782eb02f1068616382c905761e1a0cac0fd0ff1063e0ee81da80df0d7c037418d858e0b2449d886282fb0ab4038417b874a21aa0bcc86d073221aa00fc0bf003e0794359415b8fb605e40ad880c82f3042c05882bb049e21ac129814106d2150c08d411d865204720adc12704a6217a0aac1790a9d014602883b082a722cc4da413b80120eaa059c197016504be200855e8257092c06e412187fa2312076c0ed138e0812087c9c310f102361ca800880eb25dc004810f011a0da424a83a1072a0cd403a812b024226f427d813b0c261d142b189c3038a123c21c846912321b6a095c4950c6210843194121892a04840658937059a054c20341218b8e05f42e1408d892a05544bb8371058e171c1d083950716046c0bd81090ed21eac1a9800f051e039c04688990f72207c21c8558821f00241d0839502b60da44bb812b0b8e01d4090811109f6043c09789c308721b8c31186ab0d0e158c28b4121825606342e186370c42189c312812111fd06362e3817d85820d9a0adc9770012056c0aa817b872a039c08d831a82b705d449b41558c5218dc31985410c4d04ee2e388d4825f073c12581bc821f23cc189895f021e1182095c10912a22754201836682470df434c40f982ca210a073c37b025e0dec0d0837d0da5037622f80b583a6238c24b4009924e0022041c5eb09f9014e1fb873506520c9c16f873a8013020c0048051072e1bcc38186e100a61cb2041c0090e6101d6503819e80af07544a3400980a20e5c00486270c6e1894311863300a70ce41c0889c80130024028808306020c141838397041a014c4af805701f201d423880dd03aa02d412e825f047a10bc121822b0ad6055206ec4710b86048c065849b0afa0bbc1f486890d5e01e61228a2280eb1b2c36f86f10d721a3c23d824502f5015e0288305060e08344af8301071604444f9836113f60374503828b04ee01e423881fb00ae158c24d857d07d2075412e8243144624cc256405788a6254403a805701ce113c4bf815703b215542f0841711ee215c148822080f31b7c38086b90d1e08c410c405385e2014c07c86bd0dea1cbc36787050dc608c42338419057216142c1851f0a5e0b3c03c822681f3102c112405380a60bc412d86f50d9e1c143718419062a0ae44bb8a070d7a0a2c11884670b0a160c392851f0a5e0a041678321025620ba06ec361014e03e4228845501b903e6053823508a2115410f825880130024314871101f204be0d086d481f31c4407c870d0daa065435840f992461bdc38686d50d36152422140dd86c2087419740838012020c1b480dc810703e404186270c4a063c090c57d07d2127207cc637010703e4028839705e204bc208843301060aac0d181c70b0a160c2a3852f08920f5c37686fd0a061a7a041c43308220a141058121010504be37f872708d21ddc37741218b0a15f42a383e9089a0fe446240f98716014417889770dea1af412d85d90baa1cac249872f0dc605f410a8231106e10d4066829d07c2088427c40a78436097a004c00900a20e5c1c580a7058e0c0c16d835909d220f444e879b01f2027409d84ef098a01f40a4805f011a1ee2004c051072e00244bb83590236044c398881f06fe1b82089c1130d75002602882f1014e0c0c17f830105b604844bb83590236170c0048123031a17e41f382c30b0a1b7c36e8547090a1044337412180a2029c1cb812106b2046c2d8835906f6207a090c2db06b20dec41e87450f360484097881f110208d44c440a786b20dc2017c545082211ec218876307a2246424483d702b600bc1a18449014e15ca0cac23104c505d60ea823d123903760d2870b0e1a1b9c37b88bf0672160c297854507e215bc31c826b079e1094384405388e211ec3ad405180a20da41c483ae80a3014c0288175032a09ac1d7837503ea03744d082710cd619fc331865d07e214b425842718c6618ec2578625083216441e5864a83eb1ce425585930b1e147c25a81f5031e194c32e83bd0cf5063e0c7896883eb192432f83bd0cad05d60fa805100a618d41d7817506ea1ce431884ab118612a20fac05300a2065613586650caa19b434084750d0628a41f8418f88221064327417d8d9e1cbc37a870502fa23fa028c3af00a60dd4399827100a2117c13581d508c209f40fa814d04560654162405186e20d741ba80510c06170c27e81c50456063c11e83ef085e12aa028c0cb00b2124c17a80510a7a09f2249c2cd0e6109c6399827100a50b1636787310e0a1bd4353841909e909c63b3805904e107160e2872a84e308dc27e419f858a0d9a06ec1cf04e2118420d827c80b3037406f801700b105d60ea8175033d016602c827680a7014c24983ae893b231c31144938c6e0dd431a8625092623fc31044938afa0fa44578622891f1cb437889c9038d089e19c83c10196)))) (q (q (ReplayFast.packedGroup 6 0x12606b804900f60e741cc806180c216fa03dc0d5007200cc1dc80490b7e16cc03d83550871035e024804300820502037c2530b01012603788ed009201bc006800b0bca045a024c0d700922654021804706d20c041d440d7809216cc06b800711421d3a06bc04900de27cc060c039006610e2024c06f06be165c006806f0016045c1ba80d5018216cc2e7843b04c612ac119858f0b4e12d411d804881ab010c0208045008e176a037c06f044a060c037c0c10086010402280470bb616ac06a806f0b4903562cb85070b6d030606085d304722322060c5d300de108c2d585a50b4e165c0218041008a011c0ef85da814f0dac25140858866158203dc039006a2274232889480df05fc0e584410375019e020804708520c32030c039006a1d1a024c03907f6224c30585330c1900ae2418a1480530e64046400385ba18f2000c029104a000c3fc806710d203bc016800100f61f6c0828673064615e43c380930156219c00d87af053e00ac42f825310ba012406b80db101a005c05e81bf041214d44ae886e809307740f48404805700a4412800100f61f6c19186730f0e08ac015812913f22032015c0010052209403d87db0ce61e1c19180ab0f5e01840338869020a15e4433829f0036000c3fc80ef0c560674015886b0092079c42e82f302d6050c437806f099e13140c68148809300a44128001064602ac3d781050af2219c3398787121e000c3fc80d7101a012448d811480f700a44128001121e019c43480030ff201ec42f80850f0e04c4315819d014e078c42e836f0a0a093c04980ab0f5e01840a9884f0286063c4f689a0814f19c419e8632810b01ec42f8029104a0004033886900061fe425b885d03c602fc24f80ed09be0d0406a407b8052209400187f9017e094c42e849f09ca13fc4b58841033200a44128253049a000c3fc80bf10ba127c27284ff12d621043c3807b10ce021405387ae810b00a441280030ff202fc42e8861093e138c2698061012a054c042884f035205b2053c029104a000403ec4a100e101ee014882504a6000c42e87f9017e127c27284ff12d6210427184d309be13140338869041221bc00e80ef005a0a7c050857f05e6050c03787af00f627a4406407b831a0b4a037c085035205c2014c02910d2019e000834c805300a40008386805304d4436802906521fe407e80670bfe185408080a70421019e436838f000218aa014c00110da0e3c37c4003800203fc001857910cd000e07f80010282178c4bd80ff00aa02ac05880030052188a001c53508d60392000c86b000621a41d1882500021fe407e87db01e20e8443380a5072a21b41c580670f5e26b42ff813709de131427483a110ce0e8c4128395033e06141b48a0b0289019e412886d00021fe4081806712022032033c0f1023e0d8a001c0010ff200d419a8009074a0e644368003064e219407e80010ff225ec4068867053e21b407f83350fb6007407a80c100ce1e1c058894503f61ebc30c82eb1272134426c84bd02b201bc152831d01a5019e00087f912f62034433812500021fe4436897d001e28bc3d782eb0c45000e00087f9006a0cd4004897b00ce00043fc8035066a00241cc83a5000603f4406878700021fe407f838b10ce21b414f87db01ea030429c8335063a01ec3d780ab0be6006c2ca807d01a3131c4cc407d853e00043fc80350716146429d84bd06920564152874310ca21bc17383d9051101ee175807a8007203403380010ff200d419a8009074a219c14f839910da0e2c4a281fb0f5e186417580650ab2021c26884d509b214ec28e850905f60e0c209843300061f6c00e80f5097a0d241a280d108ea0f84100818080cf00043fc8035066a00241d28867053e0e64436838b00ce25140fd87af0c320bac4bd880d00ca156404382c709a2274c007896300df1f6c0ad801d01ea2174093885f03320efc25e406780021fe401a83350012000c4bd802880070654000c00310d600044338397074221b443483290b7e0022000c0670002000c43581070011019e03387af0002000c412886b072a26f4084886d101a0bac49f832d0f562192033c94500660004001886b0f0e01bc03385a280df00cc0008003104a029417880eb071604dc27684ef09ba131409689cd00fa218c16389d110ca01bc43683af047e26f4406406f90d601bc1ca880d137221a2096c00310d6018c4068067937a0022000c003104a0294075838b0fb6000430a8005841e04da000c7db00062094052838b000a21a44d28945000621ac1ca886d101a209405280eb07161ebc1758067000204da033c00310d60e544368067065a2194412812d10be08dc50389c280cf000c41280a501d60e2c468855e800b1f6c0018825014a21ac19a829f128a00243d7803910ca14d439e4003871605ec4338003101a030c4358399074621b44348329053e193402584df09c6131426980050fb60c740bc878713ae0b7403389d10be905e62f981251331001643583a310d20e64436832900062034061804b09c6134c1c5817b10ce041408380050f0e17cc0bc80ab0a621eba0bcc29f01de00b4194804b09ba25840ac84e30a4e166c0bc82c910c60a943a1886510de0b9c1ec85dc82f3056413c82fd10ca0f842a7886e800b21ac1d188690716000c40680c3073221b4194817b10ce0a7c08280df12c6) (q (ReplayFast.packedGroup 6 0x8440980c3000621dc4a287b10896069a00bc87f10fa003c0828159007600cc3c6800310ee00d416380171106153c43c89091376220201ac63d001d00ce0ac800f020a00d416382c910ee016400c803303ce03e44414035807621fc43e829f00361fec01088130186003c01a807913760bf4231822d0a4901e60078105131500d60078105131600ec43f887d053e006c3fd80211026030c007810513762204231807900960f8427189631106149c01a815504f221e2031c3a50af100c608283a3069d00862c4800e802f05a40b2885f0322210a007c029002e21f4007882b00361fec0168031131228144388063071601141d887370bce0b5c43b81f100420a6c0c880f70001018e018800f10fe276c1af836c8063005c1e4887f001200c44938372806321fc0048393000d005e007887f072a0d32007c82b1102003c1c58391071e21ec43e82b306ad003e415809700622204084801b0ff620ac06c89bd002e003c05e8813138621e411f832d0792260c43f899709c601b443d851b138221da018c043000d006e053810306a6006c04e806310560a3c15782a905660adc43b887910f6220c0108031014a020406088d68037018c415801b11020e441c7887b10fe21f40818082810305ac0af8080813b018c4d680a2812f027404b878c818303c407e87e0815b0e8443f40a780c6029c00d8042814f03f4031882b00362204003839110f601ec01440878c22204a040c08110e1019630b861080c7029c04680a70716018c43e80fd0fc203d400e897d001e25ec409801b110221ec14f80ad03f61ec4032809b05d6021c2ac84d1058e12f44e980350f1a18440f981f710ea030442a40ad92fa003c51740a780c621f400d8881014e21ec1c68006814f03fc2bc409f94420ab416a830a80c7018c1d1887e80e71a5c06786d080c725f44bd88130036220406287e10e26018c055897880c71e3400b87b100c62714176810e80c71e343d880950c2225bc267401b815a07e443880c91026006c1ce897112ce1f8407989e110f200c41cd887b006a018c3c680b1085500d6438815d02ce05ac0b1801910aa217c4418843006a21da031c599021a21da00dc0c9015a006c031878d012a028404f87b110f6217c471839f00e60d941c2401b80361e34031c0ad018e21fa00dc1f910e221f407d80c901aa204c05680ff003621e404580e501fa005c05e87e113ba21ec0118085059221dc05380191335008e1468a2080370324409801b03f221c443e80d50046120406840238192204c03180d503f221c405680ff02ce05ac07e801910be220c05d802310f5032643f80c906be1cfc47c40d5815a03f43f0881309c21844063c0b1084d03060d6868a817721dc510850e803321c40b18019108502b601480fd09fa11642ce80c903c1028e07e84fc81170a7c03f89dd10f500fe077832b10ee220c14b801b005a028c42f80ad03de132c28685150a020a1c1e383d910aa022c01f40ad805a220c43b832b01de028c42f8335052e006c05685010a6e0d1c51583dd0922027412b882a815b028c42f829700360a1c1e383d307aa2154494808b811602543d840a3852e006c04f81690972124449484c10a0207bc1e98286812f0294051809710f6217c3d880a9085a0b440d78990803321c40ae816702d6215442f888304f60062053c031051a21e2040c1f710a901fe14a829b10f2099443b4035806a01fc12b8870806b00d443e80b702e6041406280c708da008c3fd8813002a21e443d81b1065607343d8407f806a21f407d81ff0536050c0d9826b02e607b4510814f0322062c1db878d010221ec03f82c7017602361d2887e80ff09d428884c700fe238c3d840818f1a050c0a783b70fc20b240408085061e204c1b0811b04920052042c5f7129d020e159895280e701cc184858d05b202b203cc0c30b5101d620783fc80a324dc4c6805080df25dc35e4067924e1cc2030c1230d3501761a6857a80a71a5435481df0d09012602083b0808f082c07e81fc8053249c31a80290afa0fa431b862f086e12b4023861b009218c42208243016a27fa024c62f00920f5c3194049924e18d401486370866104431783330c45011e31b89270c6a00a42be83e912ee01e430f40298052248431240298052187411789770c3d00a629e83fb0c59002e0058028808b002c0464043801604ea020c00b00e9002600580088073002c133403780160f9201ac00b02ed008e00580228067002c3a1400d80ba002e2d9800d00160302006c0430082011402385db0b6616fc02485c906ea173c2ae85930aae156c2e2400b8066018402480350016019c03784a68017002c041803300920104023830d0852029a005c043001a036402180450082011c2ed85bf0b820df40058597001a046401a83890c8500d604185bf0066165c01c800d001600d41d2899707420dac1cb8119020e014a019c0370066169201bc5970ba6010c0228041008e176c2db850712ee16aa019c043008a010402385db01aa174c208806105e200dc01981b703820ee404240d580921722041c0490082011c188407b81061162030c00d00c2002c290406180f6010c020814100f60e9c1d2806080f7091c021800d01aa036c2d3807b0b56090402485c90486174c20888b50496169206ac043001a08f406c807b8b2e159c2e882db1329) (ReplayFast.packedGroup 6 0xe6493888c806f249c0284035924e1c0a019c9270dc100c6493872c805b249c3874027924e1bca012c9270e45008e49387288043249c320400d847a05840068409047a079c02b81050ce6247c383400d847a052c0b08175020a27fc00681b4803f08cc014401b80361a8c14286b900361a8c493872d003b00a4118823d0001006e493872d0e5e00a420e857d07d2071a00cc0ab13d217f2006c2b50172003200bc1d708ee15b200ac9770d71004e2c1859107e50046295852f07d2160c1f9400380061182007c0410759002e09e813f000600dc230400380520954252800b016e095c007825104aa0c8c0f68387121e004400186450bf60724304888706f2066a008c1890492175a007c0ff123e002e01481d504a2095c12a813d0392004c00d80170032074400581970006129431f801502ae0f0c02d8069002215c422b85ad0d22044c410400b832e264406f81fd0422129400084bf0c8a1384005806b07460d9c1e1805b001e009417b80608037095412885428033094412a81c90026249c09e80df0031005e09e801301be005a00cc0030c121e3c09887e2802f004c0e4813d04aa095c128816d03fa240411184a5032200a400186090e2d004e0e4825504a207ac0b0816d008d003e43985750dd21a8a004c6910051001608483ec8003000400180971055000e00080090f62026c04a809910f61e3442f8003073e21fc05984510d25000e00080090f62026442f80950f1a026c43d8093000a006c3fd80030fc2118c43f83a50322095c04f88a9025d00264a280010f1a028443d808d00f90006002887d00020e2c004887b071a004a004c0090f6200041c5800510fa006c3fd80030fc202fc074801710f200644408463071e012c415887f09be138c27380b9013e162c26b8529025e1e340078347130e08041b78870803300041c58386802f00243d880010716001443e801b0ff6000c3f082950506004e1c388808013001443e8001001222041c6887b0716000c009817d1441004e002887d00020024440838f1056006c23180030fc2006c3fd89e9128a204c30885e8801f001443e801b0ff6000c3f080bf01d20cfc01980d2801300041c5800510fa0024147829f00e221ea004c001000a002443c800f10f60e4c43f80131302092447c4013902602ac002887d00361fec19580030fc228bc49889450026017c3c686110176005c00e81590032042c006401d803a27f44ef40178352006c3fd80030fc202fc074801d005a0ac444182a110be095c00c87ce801f001443e801b0ff60e2c001894500e21e3415682b5144200fa004c0010716001400187e100361fec004800f002e0e4c05782a7061621fc16a8a210bd1005e000838b128a27a43c68813002e0a9c038401790f60a34002801b0ff6000c3f080e910ee28841648084801f00241c5800510fa006c3fd80030fc202fc0748337051a21dc06984db0992144c007887b07262514517878d00be2732007c0af054e27741858261058e0132004c005001e007c1c94001800600a400480170002008400fc0030fc225144f48086801f000c03d89fb073e0a9c0074017800a21f400d87fb0656022c43c400180061f8400d87fb01d2002400b87b1005200142318027004621c400f884310fa0cac43c801d005a001c005839f061e02c40c8800102ce0a341a5811d12ba28aa013c00308b201140034023800a21f400d87fb00120cac43c84630052000c3f080e9003a042c003800b073e0c3c43d80b1049e055443a825711060004223816903550026014800510fa006c3fd80030fc202fc019864d006a009c014803300621494002887d00361fec00187e1017e288443f859b0682002400583a5110221ec01c80230f6100e6002887d00061f8400d87fb050611fc4f88878804715440114035805200cc002887d00361fec00187e1017e03a400e802d092213740254027805200cc00d87fb00061f8405f801d10e21034002887d00361fec00187e101d200645108027068900ce002887d00361fec00187e1017e03a401e829f05360a8c03f887b10ee220c03d803910e2038c27284df09fe135c01988a90dae0d0c103403392ea17bc16a830e8063006c3fd8003127a1f82011c88302d2095c42f4017800a21f400d87fb065621e40018022800b006c3fd80030fc203a41a6838b002e20ac04b8005006200f41a680171056025c1c5801b0ff6000c3f080e900f6013c22c84fd10f6002c440813909da13cc2668527006602a445c87b100020bac04481c305f500ce1b480e680630d3400b882b012e0e2c00d87fb00061f84074801d005a00cc03d887b006212f4278871480670d3400b882b012e0e2c00d87fb00061f84074801d005a235c01880ad10f500c61a680171056025c1c5801b0ff6000c3f080e905260a6443c887704ca001400b8003009e01b422c4021928a013a007c81300061f8403284e08007003c001887b020a018c43f4003801e00844098003012602ac05887b10f1a00c443e803505d221e414688770066137c26289ae80670084409803110fa006c3fd80ef006500d600d85b50ff500c6007800300aa00c443f4003801e000c00bc87f07460d32001c01b0ff6008440980c3001e00b443e80ef053e21fc00b80030f1a258426e89bb08c6012a019c0c301c1000e00b800f10fe21f400d87fb01de))) (q (q (ReplayFast.packedGroup 5 0x1740334015802a0062002c0050031000e0018018801b003400c400b8016006a00cc6ef0052008c4bb86b704621c9c49085830a5e151400c86a10dfe08f4025401980461adc11887271242160c29785030dfd002e0058030802b11c4001801506fe00ca00ac35b07d61b92007c2c30065002e3978701000628943784003800a000c00a80330016003c0198003000a106400a847111fe16142c1857d0b0e0fa427580270dee1c1421d88af003212b41ba8243006e1abc02280dd0d1100de0ee8a01005204444c480cf046604cc3f5813500810066019851f006e0cd434c88af06ea010c00c803b04d6243201dc37505960bc41758439051a1eca01bc6990a8a0144243402791fe00ec2c1400f801e00cc00a800508e2000c37d83310e39003e0018005002a003c13683bb07a61bf2007c0330006001400a800b8dca11c419886f4800b001400a4003802a000c002c067006a00cc01c88c70b22142c013827f0049000e00a80050d8a005437b8711060200cc1c488c7001e16442a2800b079e000a005c56f0dcd0016002800b083e0c04171894500660b84146843906ea1c1412d86f5062a075422d83cf04e61c92005c6cf000b0014019800b0afa0fa446386c28017001400588e70d8e00040148237029a04ac029400b805208c44bb86a8800b00cc21d8301083e0b8c4a282e1051a10e41ba84ab0b26155c1358005001610ec180843906ea12ac2c8852f07e21bf421f86fa80171b9437588a70dd90016019843b0602107c171894505c20a3421c83750956163c25a892b083e0c0417083690456002c024800508b200a200ac445006217342e5870d006e1b2c20f830105c60b8439780150e0225141468033038e0e042c985910b1e155c28584b511ce1c843788077079a1d84140815f05460cec3da83e3111d00de00a872f006e00c420c86b9042e04ac3474037802a08dc0004015802a00fc018403392ee1b4402686e30dbe092c01b80070066015436e86db078a1b6420d8057079e02d422e405780aa1b740198037068211ec2b481510371015601b80330b761b6a026c037000e00cc36886ab0d0e1b8c122816f0d2e14f44b986d9028e1b7c00682e5009900de01b86dd00521b8c4bb86ab006608c436986db07ea1b7a01bc6d300661b8c36880550d7e0c040c981d5006d015636f86d1006623fc13685830db200ee297854508360c7a01bc6870052141c3558285048e01cc01b803b0f3d01461e78912809f23342c784b5122200a2026c727078a1c7a006c00d12e5012e1e0856511490116122843d1285006e00d8726807f08c4014403b80762394114403d86f2098a01dc1870121) (ReplayFast.packedGroup 4 0x8ac009800f0005004e014800508e212642c185450a1614bc25981dd00260fd41c086ed078215bc19c831507e2229406683e107be080a009c00508e212642c185850a8e16e4372802f0df90006002847102c2032c000801308e616142c1857d0aae14bc1f483c1118a090c0238a1f0df900061428007000a000c000835b005208c43574013850a1ab40f58147000a1b94009853d0dd5004e2088471091a0ecc03a83db07fe04842ae853f12da0c942c1854b08de084c24c400d800a0a1400e86bc800f001400680190e3a11e420a80130416001c38286f512d2160c29788e9019608f40f640198a7a004e002800d0d4e25dc35e802103ae1d6400d8582802324844bb8020801b001c002800d0022023c37e85bb0e0100460088005007e001c00686e50aa60012006c00d0031004600c81dd000e001401186ad08f61abc1bb8337062a004c00883210d72142c2a2835109161d242bb4023850a006600c8005004616840274019800e167c4bb8023000a1ad4117847d093615f41f480190955008e0118009800a25dc00440238d460014003803d0065006e002848d0e4a1c1401586f4803310ec0194005804a006c1ac801900ce00d401988c70b26155c018855b0009006e0338039006600d4463858f057e00b418c82bc803300d40188007070e)) (q (ReplayFast.packedGroup 2 0x1bd40088004801300cc00486f5000e002c39288fd0e0900260028007001600042388033001a002425983810d3100260008008801b001c005800508661044006801f13cd0036002801f00660e04003800b000a10442d785850aae151c25d86fc8003001c00580010019003e00380150009000600380050002) (ReplayFast.packedGroup 1 0x70016002400780070012000c000800b000a123437a86a7062e1c941da800d0b06005c037400d8002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14397 : (runProg 6 (evenMask 217) (s14397,get4 s14397 0) p14397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h86 h91 h96 h103 h106 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s14397 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z7297,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1409,(R u117 Z2737 117),Z4414⟩,⟨⟨(R Z254 u22 22),(R (R Z7767 u64 64) u128 128),(R Z254 u22 22),(R Z254 u22 22)⟩,Z1782,(R u57 Z2955 57),(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨(R u68 Z580 68),Z2070,Z3589,(R (R (R (R Z5026 u15 15) u79 79) u107 107) u124 124)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z2418,Z3875,Z6788⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1495 u89 89) u125 125),(R u117 (R u86 Z2783 86) 117),(R (R (R Z4739 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z347 4),(R (R Z7852 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1837 4),(R (R Z3184 u46 46) u64 64),(R (R Z4948 u15 15) u79 79)⟩,⟨Z654,(R Z2159 u46 46),Z3684,(R (R (R (R Z5048 u15 15) u79 79) u115 115) u124 124)⟩,⟨(R u86 Z1125 86),Z2491,(R (R Z4038 u78 78) u124 124),(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7511 u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u96 (R u86 Z1541 86) 96),(R u117 Z2836 117),(R (R Z4798 u78 78) u127 127)⟩,⟨(R u1 Z392 1),(R u117 Z1905 117),Z3357,(R (R (R Z4992 u15 15) u79 79) u106 106)⟩,⟨(R (R Z806 u78 78) u79 79),Z2254,Z3733,(R Z5371 u103 103)⟩,⟨Z1182,(R (R Z2607 u113 113) u122 122),(R (R Z4092 u15 15) u79 79),Z7048⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7659 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1659,(R Z2910 u128 128),(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨(R (R Z514 u15 15) u27 27),Z1971,Z3425,(R (R (R Z5010 u15 15) u79 79) u103 103)⟩,⟨(R u4 Z982 4),Z2330,Z3826,(R Z5860 u124 124)⟩,⟨Z1299,Z2684,Z4206,(R (R Z7136 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7306 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1419 u27 27) u32 32),(R u117 Z2745 117),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R Z306 u15 15),(R (R Z7796 u64 64) u128 128),(R Z306 u15 15),(R Z306 u15 15)⟩,Z1790,(R (R Z3074 u59 59) u64 64),(R (R (R Z4928 u15 15) u79 79) u107 107)⟩,⟨(R u68 Z587 68),(R Z2077 u103 103),Z3613,(R (R Z5030 u15 15) u79 79)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3879,Z6831⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7449 u46 46),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1499 u89 89) u125 125),(R u117 Z2787 117),(R (R (R Z4743 u15 15) u78 78) u79 79)⟩,⟨(R u68 Z361 68),(R u68 Z1853 68),Z3231,(R (R Z4967 u15 15) u79 79)⟩,⟨Z660,Z2196,Z3696,(R (R Z5052 u15 15) u79 79)⟩,⟨Z1129,Z2502,(R (R Z4066 u15 15) u79 79),(R (R Z6958 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7565 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u96 Z1581 96),(R Z2880 u64 64),(R (R Z4839 u78 78) u106 106)⟩,⟨(R u65 Z424 65),Z1937,Z3376,(R (R Z4998 u15 15) u79 79)⟩,⟨(R Z887 u22 22),Z2267,Z3763,(R Z5540 u103 103)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z2634 u59 59),(R (R Z4108 u15 15) u79 79),(R Z7064 u46 46)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7681 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u65 Z1698 65),(R u57 Z2918 57),(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨(R u4 Z548 4),Z1984,Z3446,(R (R (R Z5014 u15 15) u79 79) u106 106)⟩,⟨(R u4 Z989 4),Z2376,Z3830,Z6732⟩,⟨Z1331,(R (R Z2713 u115 115) u124 124),(R Z4242 u124 124),(R Z7167 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7358 u46 46),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1431 96),(R u53 Z2755 53),Z4686⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z7825,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,(R u4 Z1822 4),(R u57 (R u53 Z3122 53) 57),(R (R Z4935 u15 15) u79 79)⟩,⟨Z599,(R Z2081 u103 103),Z3635,(R (R (R Z5035 u15 15) u79 79) u127 127)⟩,⟨(R u86 Z1114 86),Z2463,Z3883,Z6858⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7473 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1510,(R u53 Z2807 53),(R (R (R Z4747 u15 15) u78 78) u79 79)⟩,⟨(R u68 Z371 68),(R u68 Z1860 68),(R Z3235 u64 64),(R (R Z4971 u15 15) u79 79)⟩,⟨Z669,(R Z2212 u59 59),Z3713,(R (R (R Z5056 u15 15) u79 79) u127 127)⟩,⟨Z1161,(R Z2506 u128 128),(R (R (R Z4078 u15 15) u79 79) u103 103),(R (R Z7000 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7586,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u96 Z1640 96),Z2895,(R (R Z4846 u78 78) u124 124)⟩,⟨Z461,Z1954,Z3385,(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106)⟩,⟨Z917,(R (R (R Z2291 u106 106) u107 107) u124 124),Z3780,Z5570⟩,⟨(R u96 (R u86 Z1219 86) 96),Z2667,(R (R Z4114 u15 15) u79 79),Z7077⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7696 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1735,(R u57 Z2947 57),(R Z4885 u78 78)⟩,⟨(R u4 Z557 4),Z2030,Z3471,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124)⟩,⟨(R u68 Z1006 68),(R (R Z2399 u78 78) u106 106),Z3858,Z6745⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z2718 u124 124),Z4290,Z7181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7391 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1471,(R u53 Z2761 53),(R Z4722 u124 124)⟩,⟨⟨(R u4 Z340 4),(R (R Z7841 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1831 4),(R Z3180 u64 64),(R (R (R Z4943 u15 15) u79 79) u107 107)⟩,⟨(R (R Z647 u78 78) u79 79),(R u57 Z2095 57),Z3645,(R (R (R Z5042 u15 15) u79 79) u115 115)⟩,⟨(R u86 Z1119 86),Z2484,(R Z3982 u78 78),(R (R (R Z6880 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7483 u46 46),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u96 Z1530 96),(R u53 Z2818 53),(R Z4777 u78 78)⟩,⟨(R u68 Z378 68),(R u53 Z1874 53),Z3351,(R (R (R Z4976 u15 15) u79 79) u124 124)⟩,⟨(R (R Z783 u15 15) u32 32),Z2245,Z3726,(R Z5329 u103 103)⟩,⟨Z1177,Z2576,(R (R (R Z4085 u15 15) u79 79) u107 107),(R (R Z7035 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7632 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R u96 Z1655 96) u128 128),(R Z2906 u128 128),(R (R Z4855 u78 78) u103 103)⟩,⟨(R (R Z488 u78 78) u106 106),Z1964,Z3415,(R (R (R Z5006 u15 15) u79 79) u103 103)⟩,⟨Z970,Z2295,Z3799,(R (R Z5783 u106 106) u124 124)⟩,⟨(R u57 Z1253 57),Z2675,(R (R (R Z4119 u15 15) u79 79) u127 127),Z7093⟩⟩,⟨⟨⟨Z228,(R (R Z7753 u64 64) u128 128),Z228,Z228⟩,Z1761,(R u57 Z2951 57),(R (R (R Z4897 u78 78) u115 115) u127 127)⟩,⟨(R u4 Z564 4),Z2052,Z3550,(R (R (R Z5022 u15 15) u79 79) u107 107)⟩,⟨(R u68 Z1016 68),Z2409,Z3866,Z6774⟩,⟨(R u123 (R u91 Z1377 91) 123),(R u53 Z2725 53),Z4374,(R (R Z7237 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7302,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1415 u27 27) u32 32),(R u117 Z2740 117),Z4498⟩,⟨⟨(R Z276 u78 78),(R (R Z7768 u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1787,(R u57 Z2956 57),(R (R Z4903 u78 78) u127 127)⟩,⟨(R u68 Z581 68),Z2071,Z3591,(R (R (R Z5027 u15 15) u79 79) u107 107)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2426 u15 15),Z3876,Z6790⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z7428,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1496 u89 89) u125 125),(R u117 Z2784 117),(R (R (R (R Z4740 u15 15) u78 78) u79 79) u103 103)⟩,⟨(R u4 Z351 4),(R u4 Z1838 4),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z4949 u15 15) u79 79) u124 124)⟩,⟨Z655,(R Z2161 u46 46),Z3689,(R (R (R Z5049 u15 15) u79 79) u115 115)⟩,⟨(R u86 Z1126 86),Z2493,(R (R Z4054 u15 15) u79 79),Z6934⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7530 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1553,(R (R (R Z2857 u103 103) u115 115) u127 127),(R Z4819 u78 78)⟩,⟨(R u1 Z398 1),(R u117 Z1907 117),Z3359,(R (R (R Z4993 u15 15) u79 79) u107 107)⟩,⟨(R u65 Z840 65),Z2256,Z3735,(R (R Z5379 u106 106) u124 124)⟩,⟨Z1189,(R (R Z2608 u113 113) u122 122),(R (R (R Z4102 u15 15) u79 79) u115 115),Z7053⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7666 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u1 Z1663 1),(R Z2911 u128 128),(R (R Z4866 u78 78) u106 106)⟩,⟨(R Z515 u15 15),Z1974,Z3427,(R (R (R (R Z5011 u15 15) u79 79) u103 103) u127 127)⟩,⟨(R u4 Z984 4),(R Z2345 u125 125),Z3827,(R Z5864 u115 115)⟩,⟨Z1300,Z2692,(R Z4214 u106 106),(R (R Z7144 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7319 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 (R u91 Z1421 91) 96),(R u117 Z2751 117),(R Z4600 u107 107)⟩,⟨⟨(R Z328 u79 79),(R (R Z7802 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R (R Z1813 u103 103) u107 107),(R (R Z3075 u59 59) u64 64),(R (R Z4930 u15 15) u79 79)⟩,⟨(R u68 Z589 68),(R Z2078 u103 103),Z3620,(R (R Z5032 u15 15) u79 79)⟩,⟨(R u86 Z1103 86),Z2454,Z3880,(R (R Z6838 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7452 u64 64) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1500,(R u117 (R u86 Z2788 86) 117),(R (R (R Z4744 u15 15) u78 78) u79 79)⟩,⟨(R u68 Z365 68),(R u68 Z1854 68),(R (R Z3232 u59 59) u64 64),(R (R (R Z4968 u15 15) u79 79) u103 103)⟩,⟨Z663,Z2198,Z3707,(R (R (R Z5053 u15 15) u79 79) u127 127)⟩,⟨Z1137,(R Z2503 u128 128),(R (R Z4068 u15 15) u79 79),(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z7567,(R u68 Z165 68),(R u68 Z165 68)⟩,(R u96 (R u91 Z1584 91) 96),(R Z2881 u64 64),(R (R Z4840 u78 78) u107 107)⟩,⟨Z440,(R Z1945 u46 46),Z3380,(R (R (R Z4999 u15 15) u79 79) u124 124)⟩,⟨(R u86 Z901 86),Z2268,Z3775,(R (R Z5548 u106 106) u124 124)⟩,⟨(R u86 Z1212 86),(R Z2635 u59 59),(R (R (R Z4109 u15 15) u79 79) u124 124),Z7065⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1712,(R u57 Z2926 57),(R (R Z4874 u78 78) u107 107)⟩,⟨(R u4 Z551 4),Z1986,Z3456,(R (R (R Z5015 u15 15) u79 79) u106 106)⟩,⟨(R u4 Z990 4),Z2377,Z3833,Z6733⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z2714 u115 115) u124 124),Z4246,(R (R (R Z7169 u46 46) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7361 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1448,(R u53 Z2756 53),(R Z4694 u115 115)⟩,⟨⟨Z334,(R (R (R Z7829 u46 46) u64 64) u128 128),Z334,Z334⟩,(R u4 Z1825 4),(R u57 (R u53 Z3123 53) 57),(R (R Z4938 u15 15) u79 79)⟩,⟨Z609,Z2082,Z3637,(R (R (R Z5039 u15 15) u79 79) u124 124)⟩,⟨(R u86 Z1115 86),Z2472,Z3884,Z6861⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7474,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1519,(R u53 Z2808 53),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124)⟩,⟨(R u68 Z372 68),(R u68 Z1862 68),Z3317,(R (R Z4972 u15 15) u79 79)⟩,⟨(R Z675 u46 46),(R Z2213 u59 59),Z3719,Z5194⟩,⟨Z1162,(R u57 (R u53 Z2512 53) 57),(R (R (R Z4080 u15 15) u79 79) u103 103),(R (R Z7015 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7587 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u96 Z1644 96),Z2897,(R Z4847 u78 78)⟩,⟨Z462,Z1959,Z3386,(R (R (R (R Z5003 u15 15) u79 79) u103 103) u107 107)⟩,⟨(R Z938 u27 27),(R (R (R Z2292 u106 106) u107 107) u124 124),Z3784,Z5582⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2668,(R (R Z4116 u15 15) u79 79),(R Z7078 u46 46)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7731 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1736,(R u57 Z2948 57),(R Z4887 u78 78)⟩,⟨(R u4 Z560 4),Z2032,Z3472,(R (R (R Z5019 u15 15) u79 79) u106 106)⟩,⟨(R u68 Z1008 68),(R (R Z2400 u78 78) u106 106),Z3859,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u91 Z1373 91),(R u53 Z2721 53),Z4298,Z7195⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7392 u46 46),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1476,(R u117 Z2780 117),(R (R (R Z4734 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1833 4),(R (R Z3181 u46 46) u64 64),(R (R Z4944 u15 15) u79 79)⟩,⟨(R (R Z648 u78 78) u79 79),Z2145,Z3647,(R (R (R Z5044 u15 15) u79 79) u124 124)⟩,⟨(R u86 Z1122 86),Z2485,(R Z3986 u78 78),(R (R Z6882 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u86 Z1531 86),(R u53 Z2820 53),(R Z4782 u78 78)⟩,⟨(R u68 Z379 68),(R u53 Z1881 53),Z3352,(R (R Z4977 u15 15) u79 79)⟩,⟨(R Z784 u32 32),Z2246,Z3727,Z5333⟩,⟨Z1178,Z2581,(R (R (R Z4086 u15 15) u79 79) u107 107),(R (R Z7036 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7641,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R u96 Z1656 96) u128 128),(R Z2907 u128 128),(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨(R Z490 u106 106),Z1965,Z3417,(R (R (R (R Z5007 u15 15) u79 79) u103 103) u115 115)⟩,⟨(R u4 Z976 4),(R Z2316 u46 46),Z3801,(R (R (R Z5787 u106 106) u124 124) u127 127)⟩,⟨(R u57 Z1254 57),Z2677,(R (R (R Z4120 u15 15) u79 79) u127 127),(R (R Z7117 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z249 u22 22),(R (R Z7758 u64 64) u128 128),(R Z249 u22 22),(R Z249 u22 22)⟩,(R Z1762 u106 106),(R u57 Z2952 57),(R Z4899 u78 78)⟩,⟨(R u4 Z566 4),Z2055,Z3581,(R (R (R Z5023 u15 15) u79 79) u107 107)⟩,⟨(R u53 Z1038 53),Z2412,Z3868,Z6776⟩,⟨(R u123 (R u91 Z1387 91) 123),(R u53 Z2728 53),Z4398,(R (R Z7256 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7303 u46 46),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1417 u27 27) u32 32),(R u117 Z2741 117),(R Z4502 u124 124)⟩,⟨⟨(R Z302 u15 15),(R (R Z7790 u64 64) u128 128),(R Z302 u15 15),(R Z302 u15 15)⟩,Z1788,Z3072,(R (R Z4925 u15 15) u79 79)⟩,⟨(R u68 Z583 68),Z2073,Z3593,(R (R (R (R Z5028 u15 15) u79 79) u107 107) u127 127)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z2451 u79 79) u103 103) u127 127),Z3877,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1497 u125 125),(R u117 Z2785 117),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106)⟩,⟨(R u4 Z352 4),(R u68 Z1848 68),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4950 u15 15) u79 79)⟩,⟨Z657,Z2190,Z3691,(R (R (R (R Z5050 u15 15) u79 79) u115 115) u127 127)⟩,⟨(R u86 Z1127 86),Z2495,(R (R Z4056 u15 15) u79 79),Z6940⟩⟩,⟨⟨⟨(R u68 Z162 68),Z7544,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1568,Z2859,(R Z4822 u78 78)⟩,⟨(R u65 Z415 65),(R u117 Z1914 117),Z3373,(R (R Z4994 u15 15) u79 79)⟩,⟨(R u65 Z843 65),Z2264,Z3756,Z5413⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z2611 u113 113) u122 122),(R (R (R Z4104 u15 15) u79 79) u115 115),Z7058⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7672 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u65 Z1689 65),(R u57 Z2916 57),(R (R (R Z4867 u78 78) u106 106) u127 127)⟩,⟨(R (R Z541 u79 79) u107 107),Z1978,Z3428,(R (R (R (R Z5012 u15 15) u79 79) u106 106) u107 107)⟩,⟨(R u4 Z986 4),(R (R Z2346 u105 105) u125 125),Z3828,(R (R Z5866 u115 115) u124 124)⟩,⟨Z1302,Z2704,Z4230,(R (R Z7151 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7342 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u91 Z1425 91) 96),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4676 u115 115)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z7817 u64 64) u128 128),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R (R Z1814 u103 103) u115 115),(R u57 (R u53 Z3110 53) 57),(R (R (R Z4932 u15 15) u79 79) u115 115)⟩,⟨(R u68 Z590 68),(R Z2079 u103 103),Z3632,(R (R (R Z5033 u15 15) u79 79) u124 124)⟩,⟨(R u86 Z1105 86),Z2459,Z3881,(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7468,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1506,(R u117 (R u86 Z2789 86) 117),(R (R (R Z4745 u15 15) u78 78) u79 79)⟩,⟨(R u68 Z366 68),(R u68 Z1857 68),(R (R Z3233 u59 59) u64 64),(R (R (R Z4969 u15 15) u79 79) u106 106)⟩,⟨Z664,Z2207,Z3708,(R (R (R Z5054 u15 15) u79 79) u124 124)⟩,⟨Z1146,(R Z2504 u128 128),(R (R Z4073 u15 15) u79 79),Z6976⟩⟩,⟨⟨⟨(R u68 Z166 68),Z7576,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u96 Z1635 96),(R Z2883 u64 64),(R Z4842 u78 78)⟩,⟨Z453,Z1947,Z3382,(R (R Z5000 u15 15) u79 79)⟩,⟨(R u86 Z908 86),(R (R (R Z2289 u106 106) u107 107) u124 124),Z3776,Z5566⟩,⟨(R u96 Z1213 96),(R Z2639 u59 59),(R (R (R Z4111 u15 15) u79 79) u124 124),(R (R Z7067 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z7686 u64 64) u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1729,(R u57 Z2927 57),(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨(R u4 Z554 4),Z1995,Z3469,(R (R (R (R Z5016 u15 15) u79 79) u106 106) u115 115)⟩,⟨(R u68 Z999 68),(R (R Z2396 u78 78) u106 106),Z3837,Z6738⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z2716 u115 115) u124 124),Z4258,(R (R Z7171 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7369 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1458,(R u53 Z2758 53),(R (R Z4698 u115 115) u124 124)⟩,⟨⟨(R u4 Z335 4),(R (R Z7831 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1827 4),Z3158,(R (R Z4940 u15 15) u79 79)⟩,⟨(R Z621 u15 15),(R u57 Z2086 57),Z3641,(R (R Z5040 u15 15) u79 79)⟩,⟨(R u86 Z1116 86),Z2481,(R (R (R Z3975 u15 15) u78 78) u79 79),(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u96 Z1527 96),(R u53 Z2809 53),(R (R (R Z4749 u15 15) u78 78) u79 79)⟩,⟨(R u68 Z373 68),(R u68 Z1863 68),Z3331,(R (R (R Z4974 u15 15) u79 79) u115 115)⟩,⟨Z758,Z2242,Z3721,Z5206⟩,⟨Z1165,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4082 u15 15) u79 79) u106 106),(R (R Z7021 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7596 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u96 Z1646 96),Z2901,(R (R Z4848 u78 78) u127 127)⟩,⟨Z464,Z1961,Z3390,(R (R (R Z5004 u15 15) u79 79) u103 103)⟩,⟨(R u91 Z948 91),(R (R Z2293 u107 107) u124 124),Z3787,(R Z5586 u127 127)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2670,(R (R (R Z4117 u15 15) u79 79) u127 127),Z7079⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7740 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1738,(R u57 Z2949 57),(R (R (R Z4895 u78 78) u115 115) u124 124)⟩,⟨(R u4 Z561 4),Z2033,Z3495,(R (R (R (R Z5020 u15 15) u79 79) u106 106) u127 127)⟩,⟨(R u68 Z1012 68),Z2401,Z3860,Z6764⟩,⟨(R u123 (R u91 Z1374 91) 123),(R u53 Z2722 53),(R Z4302 u124 124),Z7197⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1481,(R u117 Z2781 117),(R (R (R Z4735 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z345 4),(R (R Z7847 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1834 4),(R (R Z3182 u46 46) u64 64),(R (R Z4945 u15 15) u79 79)⟩,⟨(R (R Z649 u78 78) u79 79),Z2151,Z3651,(R (R (R Z5046 u15 15) u79 79) u127 127)⟩,⟨(R u86 Z1123 86),Z2487,(R Z4026 u78 78),(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7487 u64 64) u128 128),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u96 (R u86 Z1537 86) 96),(R u53 Z2821 53),(R Z4792 u78 78)⟩,⟨Z387,(R u53 Z1885 53),Z3353,(R (R (R Z4978 u15 15) u79 79) u127 127)⟩,⟨(R u96 Z803 96),Z2248,Z3729,Z5336⟩,⟨Z1179,Z2582,(R (R (R Z4087 u15 15) u79 79) u107 107),Z7038⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7642 u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R u96 Z1657 96) u128 128),Z2908,(R (R Z4857 u78 78) u103 103)⟩,⟨(R (R Z491 u78 78) u106 106),Z1968,Z3422,(R (R (R Z5008 u15 15) u79 79) u103 103)⟩,⟨(R u4 Z978 4),Z2323,Z3806,(R Z5855 u115 115)⟩,⟨Z1288,Z2681,Z4190,(R Z7133 u46 46)⟩⟩,⟨⟨⟨Z250,(R (R Z7762 u64 64) u128 128),Z250,Z250⟩,(R Z1764 u106 106),(R u57 Z2953 57),(R (R Z4900 u78 78) u127 127)⟩,⟨(R u68 Z574 68),Z2056,Z3582,(R (R (R (R Z5024 u15 15) u79 79) u107 107) u115 115)⟩,⟨(R u53 Z1041 53),Z2413,Z3873,(R (R Z6778 u64 64) u128 128)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u53 Z2732 53),Z4406,(R (R (R Z7289 u46 46) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7304,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1418 u27 27),(R u117 Z2744 117),(R Z4532 u103 103)⟩,⟨⟨(R Z303 u15 15),(R (R Z7795 u64 64) u128 128),(R Z303 u15 15),(R Z303 u15 15)⟩,Z1789,(R (R Z3073 u59 59) u64 64),(R (R (R Z4926 u15 15) u79 79) u103 103)⟩,⟨(R u68 Z586 68),Z2076,Z3596,(R (R Z5029 u15 15) u79 79)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3878,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7443 u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1498 u89 89) u125 125),(R u117 (R u86 Z2786 86) 117),(R (R (R (R Z4742 u15 15) u78 78) u79 79) u107 107)⟩,⟨(R u4 Z353 4),(R u68 Z1851 68),(R (R Z3208 u125 125) u128 128),(R (R (R Z4951 u15 15) u79 79) u127 127)⟩,⟨Z658,Z2194,Z3692,(R (R (R Z5051 u15 15) u79 79) u124 124)⟩,⟨(R u86 Z1128 86),Z2498,(R (R Z4060 u15 15) u79 79),(R (R Z6945 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7551 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u96 (R u91 Z1580 91) 96),Z2878,(R (R Z4825 u78 78) u127 127)⟩,⟨(R u65 Z418 65),Z1924,Z3375,(R (R Z4996 u15 15) u79 79)⟩,⟨Z864,Z2266,Z3757,(R Z5417 u127 127)⟩,⟨(R Z1207 u32 32),Z2623,(R (R Z4106 u15 15) u79 79),Z7063⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7677 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u65 Z1692 65),(R u57 Z2917 57),(R (R Z4872 u78 78) u107 107)⟩,⟨Z546,Z1982,Z3430,(R (R (R Z5013 u15 15) u79 79) u106 106)⟩,⟨(R u4 Z987 4),(R (R Z2347 u105 105) u125 125),Z3829,(R Z5869 u124 124)⟩,⟨Z1328,Z2705,Z4238,(R (R Z7162 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7352 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 (R u91 Z1426 91) 96),(R u53 Z2754 53),(R Z4682 u124 124)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z7822 u64 64) u128 128),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,Z1818,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4934 u15 15) u79 79) u124 124)⟩,⟨(R u68 Z592 68),(R Z2080 u103 103),Z3633,(R (R Z5034 u15 15) u79 79)⟩,⟨(R u86 Z1110 86),Z2461,Z3882,(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7469,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1507,Z2806,(R (R (R (R Z4746 u15 15) u78 78) u79 79) u115 115)⟩,⟨(R u68 Z367 68),(R u68 Z1859 68),(R (R Z3234 u59 59) u64 64),(R (R (R Z4970 u15 15) u79 79) u107 107)⟩,⟨Z666,(R Z2210 u59 59),Z3710,(R (R (R (R Z5055 u15 15) u79 79) u124 124) u127 127)⟩,⟨Z1158,(R Z2505 u128 128),(R (R (R Z4077 u15 15) u79 79) u103 103),(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7577 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u96 Z1638 96),Z2891,(R Z4845 u78 78)⟩,⟨Z459,(R Z1948 u46 46),Z3384,(R (R (R Z5001 u15 15) u79 79) u127 127)⟩,⟨Z914,(R (R Z2290 u106 106) u107 107),Z3778,Z5568⟩,⟨(R u96 Z1217 96),Z2666,(R (R (R Z4112 u15 15) u79 79) u124 124),Z7072⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7687 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1734,(R (R u57 Z2929 57) u59 59),(R Z4883 u78 78)⟩,⟨(R u4 Z555 4),Z1998,Z3470,(R (R (R Z5017 u15 15) u79 79) u106 106)⟩,⟨(R u68 Z1002 68),(R (R Z2397 u78 78) u106 106),Z3854,Z6743⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z2717 u115 115) u124 124),Z4266,(R (R Z7172 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7387 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1469,(R u53 Z2759 53),Z4714⟩,⟨⟨(R u4 Z339 4),(R (R Z7836 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u4 Z1828 4),(R (R Z3179 u46 46) u64 64),(R (R (R Z4941 u15 15) u79 79) u103 103)⟩,⟨(R (R Z646 u78 78) u79 79),(R u57 Z2089 57),Z3642,(R (R (R Z5041 u15 15) u79 79) u127 127)⟩,⟨(R u86 Z1118 86),Z2482,(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R Z6877 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u96 (R u86 Z1528 86) 96),(R u53 Z2817 53),(R (R (R (R Z4750 u15 15) u78 78) u79 79) u127 127)⟩,⟨(R u68 Z377 68),(R u68 Z1864 68),Z3341,(R (R Z4975 u15 15) u79 79)⟩,⟨(R Z780 u15 15),Z2243,Z3725,Z5233⟩,⟨Z1176,Z2560,(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7611 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u96 Z1649 96),Z2904,(R (R (R Z4849 u78 78) u103 103) u106 106)⟩,⟨(R Z487 u78 78),Z1963,Z3413,(R (R (R Z5005 u15 15) u79 79) u103 103)⟩,⟨(R Z966 u115 115),(R (R Z2294 u106 106) u124 124),Z3789,(R (R Z5765 u106 106) u124 124)⟩,⟨(R u57 Z1242 57),Z2671,(R (R (R Z4118 u15 15) u79 79) u127 127),(R (R Z7081 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7747 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,(R Z1760 u106 106),(R u57 Z2950 57),(R (R Z4896 u78 78) u115 115)⟩,⟨(R u4 Z563 4),Z2040,Z3505,(R (R (R Z5021 u15 15) u79 79) u107 107)⟩,⟨(R u68 Z1015 68),Z2407,Z3861,Z6769⟩,⟨(R u91 Z1375 91),(R u53 Z2724 53),Z4306,(R (R Z7201 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7396 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1487,(R u117 Z2782 117),(R (R (R Z4737 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1836 4),(R Z3183 u46 46),(R (R (R Z4947 u15 15) u79 79) u115 115)⟩,⟨Z653,(R Z2157 u46 46),Z3675,(R (R (R Z5047 u15 15) u79 79) u115 115)⟩,⟨(R u86 Z1124 86),Z2489,(R Z4034 u78 78),(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7488 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u96 Z1539 96),(R u53 Z2822 53),(R Z4795 u78 78)⟩,⟨(R u1 Z389 1),(R u117 Z1903 117),Z3355,(R (R (R Z4991 u15 15) u79 79) u103 103)⟩,⟨(R u96 Z804 96),Z2253,Z3732,(R Z5339 u127 127)⟩,⟨Z1180,Z2602,(R (R (R Z4088 u15 15) u79 79) u107 107),Z7046⟩⟩,⟨⟨⟨Z175,(R (R Z7651 u64 64) u128 128),Z175,Z175⟩,(R (R u96 Z1658 96) u128 128),(R Z2909 u128 128),(R (R Z4864 u78 78) u106 106)⟩,⟨(R (R Z492 u78 78) u106 106),Z1970,Z3424,(R (R (R (R Z5009 u15 15) u79 79) u103 103) u124 124)⟩,⟨(R u4 Z980 4),Z2325,Z3823,Z5858⟩,⟨Z1291,Z2683,Z4198,Z7135⟩⟩,⟨⟨⟨(R Z251 u22 22),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z251 u22 22),(R Z251 u22 22)⟩,Z1771,(R u57 Z2954 57),(R (R Z4901 u78 78) u124 124)⟩,⟨(R u68 Z577 68),Z2067,Z3586,(R (R (R Z5025 u15 15) u79 79) u107 107)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2415,Z3874,Z6783⟩,⟨Z1394,(R u53 Z2736 53),(R Z4410 u124 124),(R (R Z7291 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14397 ok14397)

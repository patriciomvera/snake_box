import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s17998 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138550143057966) (lf 155653) (lf 155653)) (node (lf 7046832169) (lf 8117288050842128351254) (lf 7046832169) (lf 7046832169)) (lf 2015430) (lf 1157564759124410608)) (node (node (lf 112711552868493) (lf 139652607492186) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 855771896439357472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1062975421309026468) (lf 3440955)) (node (node (lf 10805780631) (lf 96763667791920) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 140752253059160) (lf 103916399583387) (lf 103916399583387)) (lf 8389501029) (lf 3375485)) (node (node (lf 52231030431771) (lf 140746884366348) (lf 52231030431771) (lf 52231030431771)) (lf 7047028807) (lf 1859763) (lf 981897974504865820))) (node (node (node (lf 7158066364012550996100) (lf 16107044918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 82469681037334) (lf 3959808043) (lf 3959808043)) (lf 104576584825608357357961242) (lf 3244303)) (node (node (lf 1140973581) (lf 8043708269816829296716) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 140748494979108) (lf 797232803100295312) (lf 797232803100295312)) (lf 62129454227529) (lf 3457357)) (node (node (lf 102815008776331) (lf 1152999579327774732) (lf 102815008776331) (lf 102815008776331)) (lf 16980091067) (lf 8523751535) (lf 11543830572)) (node (node (lf 855771900802187414) (lf 6789122473134578204686) (lf 855771900802187414) (lf 855771900802187414)) (lf 13758980235) (lf 2089207) (lf 102265185058846))) (node (node (node (lf 1630343) (lf 113262180548666) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 1153022670011826202) (lf 33538393350157) (lf 33538393350157)) (lf 16980353243) (lf 3391773)) (node (node (lf 1543675923) (lf 9371981937213971415130) (lf 1543675923) (lf 1543675923)) (node (lf 12685090981) (lf 1153025970023153712) (lf 12685090981) (lf 12685090981)) (lf 9150634525732254580904) (lf 3318163)) (node (node (lf 51129237069845) (lf 7010456379322219577356) (lf 51129237069845) (lf 51129237069845)) (lf 140200551768223) (lf 17114718415) (lf 1035914782559158300)) (node (node (lf 10773096719422698307588) (lf 1153022669206519822) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14832738445) (lf 1007707) (lf 95669054717996))) (node (node (node (lf 9597722763) (lf 131955086458956) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 7010510433512864399392) (lf 26941189349391) (lf 26941189349391)) (lf 17181671584) (lf 3359023)) (node (node (lf 1237015) (lf 1130507969604599822) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8117459208518689669180) (lf 1515577) (lf 1515577)) (lf 2056429) (lf 3375473)) (node (node (lf 1302559) (lf 6936768482219049484300) (lf 1302559) (lf 1302559)) (lf 15369543875) (lf 974965) (lf 138546787041308)) (node (node (lf 96218610196643) (lf 8117288049742616723476) (lf 96218610196643) (lf 96218610196643)) (lf 16174932113) (lf 2089087) (lf 9371927868729675431980)))) (node (node (node (node (lf 155659) (lf 9150503890549486485550) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 1153012774138593302) (lf 12416524455) (lf 12416524455)) (lf 16510402710) (lf 3514795)) (node (node (lf 918828891447050372) (lf 138553766936676) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 990879885260718112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 108203214782563847118798886) (lf 3195197)) (node (node (lf 12416458905) (lf 1130531062436134972) (lf 12416458905) (lf 12416458905)) (lf 9224227824150620029098) (lf 8389500973) (lf 3473789)) (node (node (lf 52231030431759) (lf 6936651389728249266190) (lf 52231030431759) (lf 52231030431759)) (lf 1646791) (lf 8389566565) (lf 1117012562409111580))) (node (node (node (lf 565253) (lf 981896874993221686) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 6493974574551758274586) (lf 11611234467) (lf 11611234467)) (lf 137453719216282) (lf 3195157)) (node (node (lf 3288473613) (lf 9371927886321861476428) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 1153022670817132582) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 132506789404873) (lf 3211609)) (node (node (lf 120409073868939) (lf 666609716570521612) (lf 120409073868939) (lf 120409073868939)) (lf 1564735) (lf 7449927759) (lf 16107217008)) (node (node (lf 1318945) (lf 8117288046444081840142) (lf 1318945) (lf 1318945)) (lf 14698504387) (lf 66527500640313) (lf 119857371365406))) (node (node (node (lf 1187975) (lf 131953878499386) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8117423161029972967450) (lf 97318390292621) (lf 97318390292621)) (lf 2072797) (lf 3211553)) (node (node (lf 10403094675) (lf 9298194966416557129828) (lf 10403094675) (lf 10403094675)) (node (lf 103366442500260) (lf 1153042462697816112) (lf 103366442500260) (lf 103366442500260)) (lf 893027) (lf 3391845)) (node (node (lf 18143888187405) (lf 1153006176397639692) (lf 18143888187405) (lf 18143888187405)) (lf 1144019321196232862) (lf 1657386792662171752) (lf 1144001175226662940)) (node (node (lf 11611185315) (lf 8117423154432903200782) (lf 11611185315) (lf 11611185315)) (lf 12322920488879339946054) (lf 2056411) (lf 102266124582956))) (node (node (node (lf 10403045515) (lf 119860592590926) (lf 10403045515) (lf 10403045515)) (node (lf 61027123601455) (lf 8117360113933724549152) (lf 61027123601455) (lf 61027123601455)) (lf 1892579) (lf 3244337)) (node (node (lf 10671562903) (lf 1130491477735243802) (lf 10671562903) (lf 10671562903)) (node (lf 1405189058262794264) (lf 8560280145480326545468) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1958091) (lf 3482023)) (node (node (lf 52229017165851) (lf 1153022669072302092) (lf 52229017165851) (lf 52229017165851)) (lf 1630279) (lf 974947) (lf 13825064988)) (node (node (lf 1035920284480454790) (lf 990873288190951444) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1974473) (lf 14093884496544902398014) (lf 981880382318624814)))) (node (node (node (node (lf 548883) (lf 9372062977818008420398) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 828744801116946454) (lf 15637749925) (lf 15637749925)) (lf 1794139) (lf 3227913)) (node (node (lf 81605370651179753903570950) (lf 138553901154406) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91882494582086001678942224) (lf 8117315080136474017828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9076870068535266394310) (lf 3260741)) (node (node (lf 50031738724379) (lf 140754334302278) (lf 50031738724379) (lf 50031738724379)) (lf 9224227823600260169882) (lf 16175177901) (lf 3383707)) (node (node (lf 88521357582479) (lf 675618015739559950) (lf 88521357582479) (lf 88521357582479)) (lf 1908937) (lf 8121147447) (lf 1117018059967332380))) (node (node (node (lf 1613957) (lf 1144034160575987766) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 8117288053041151606810) (lf 12550791339) (lf 12550791339)) (lf 68725718605901) (lf 3211543)) (node (node (lf 11879456911) (lf 9372062994310682837068) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 1153025969352065062) (lf 1466531) (lf 1466531)) (lf 132506789388489) (lf 3359067)) (node (node (lf 981886983952621706) (lf 5903633720499123699724) (lf 981886983952621706) (lf 981886983952621706)) (lf 69823216705583) (lf 7449731119) (lf 16643981319)) (node (node (lf 10805829777) (lf 7305658328797149446158) (lf 10805829777) (lf 10805829777)) (lf 51132458639373) (lf 140754200477928) (lf 136350046027806))) (node (node (node (lf 1384601) (lf 9371927876426256826426) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 8117459189826991996954) (lf 130304007577741) (lf 130304007577741)) (lf 69825364451359) (lf 3260709)) (node (node (lf 12013756563) (lf 9298276032309361573990) (lf 12013756563) (lf 12013756563)) (node (lf 103366442385556) (lf 1153024871048380472) (lf 103366442385556) (lf 103366442385556)) (lf 909387) (lf 3424615)) (node (node (lf 51129505521677) (lf 7010483400919983849484) (lf 51129505521677) (lf 51129505521677)) (lf 13356277955) (lf 16175194289) (lf 1116987273641295900)) (node (node (lf 125905692598437) (lf 990869989656068110) (lf 125905692598437) (lf 125905692598437)) (lf 16040714439) (lf 14020088513050675347516) (lf 119858310889516))) (node (node (node (lf 13624369291) (lf 136353267253326) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 828750298675085344) (lf 105015240155303) (lf 105015240155303)) (lf 107598678076773038304280644) (lf 3522871)) (node (node (lf 2214797335) (lf 137999044821018) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 990896377800884286) (lf 1531963) (lf 1531963)) (lf 2056363) (lf 3473779)) (node (node (lf 34636831121423) (lf 1153024868095590412) (lf 34636831121423) (lf 34636831121423)) (lf 15503794375) (lf 811059) (lf 16107044892)) (node (node (lf 2751782949) (lf 7010456384819777716246) (lf 2751782949) (lf 2751782949)) (lf 6107586579) (lf 1153061709118554302) (lf 9150422825756193669166)))) (node (node (node (node (lf 1335435) (lf 13690830902) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 1153024868766679062) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 52232909905947) (lf 3195149)) (node (node (lf 7600770206283894702214) (lf 139654083887216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030849709) (lf 8117414159328276348964) (lf 132503030849709) (lf 132503030849709)) (lf 62129454243941) (lf 3260743)) (node (node (lf 85232590957989897477251082) (lf 5903597691702104670220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 68723570860061) (lf 16980484301) (lf 3506559)) (node (node (lf 105014032031895) (lf 8117261024846317568014) (lf 105014032031895) (lf 105014032031895)) (lf 6107553867) (lf 17114800375) (lf 1144050653250650140))) (node (node (node (lf 581639) (lf 1135043453861691446) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8117315074638915878938) (lf 1417261) (lf 1417261)) (lf 1567303803656044572) (lf 3326231)) (node (node (lf 1187981) (lf 9298239990318203011150) (lf 1187981) (lf 1187981)) (node (lf 12416606373) (lf 7010609521500759752752) (lf 12416606373) (lf 12416606373)) (lf 136905372803241) (lf 3490139)) (node (node (lf 33537319477275) (lf 5903651734897633214476) (lf 33537319477275) (lf 33537319477275)) (lf 69823216607263) (lf 16175194287) (lf 86865042718748)) (node (node (lf 11208532131) (lf 8117360104038119899150) (lf 11208532131) (lf 11208532131)) (lf 100344827939107644646129676) (lf 140754200363192) (lf 9298086841542593069086))) (node (node (node (lf 1138699) (lf 113263388508236) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1153042461221421082) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2105565) (lf 3260711)) (node (node (lf 1243006692703223812) (lf 1130491476795719692) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 140749837156408) (lf 34638307581975) (lf 34638307581975)) (lf 614443) (lf 3391851)) (node (node (lf 51131384569877) (lf 1153009474932572172) (lf 51131384569877) (lf 51131384569877)) (lf 1613893) (lf 17248952553) (lf 442396)) (node (node (lf 1368103) (lf 5903651739295679725588) (lf 1368103) (lf 1368103)) (lf 1695949) (lf 1153060609606910172) (lf 136350985551916))) (node (node (node (lf 80999653353768227677749252) (lf 126458467762266) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 846764697184600096) (lf 105015105904783) (lf 105015105904783)) (lf 128108474179749) (lf 3277113)) (node (node (lf 3825475609) (lf 140754333990944) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 1153049060707205182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7584194661) (lf 3449251)) (node (node (lf 34636696870935) (lf 990868890010189836) (lf 34636696870935) (lf 34636696870935)) (lf 8486430125394151096454) (lf 2023651) (lf 927853678659469340)) (node (node (lf 3288670245) (lf 6789122477532624715798) (lf 3288670245) (lf 3288670245)) (lf 1605780) (lf 17249067249) (lf 125356003328046))))) (node (node (node (node (node (lf 548869) (lf 139649654702126) (lf 548869) (lf 548869)) (node (lf 7046897705) (lf 720658410059857942) (lf 7046897705) (lf 7046897705)) (lf 1622166) (lf 3195139)) (node (node (lf 774698310208405636) (lf 126459138850916) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 8117459193125526880288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1892455) (lf 3473723)) (node (node (lf 12416393367) (lf 140754334122032) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276715) (lf 17180639320) (lf 105015911276715) (lf 105015911276715)) (lf 7315693645) (lf 3391869)) (node (node (lf 34636696838159) (lf 5682272792713718054926) (lf 34636696838159) (lf 34636696838159)) (lf 5973286981) (lf 137455464104114) (lf 1117005965339246620))) (node (node (node (lf 106501) (lf 16643981366) (lf 106501) (lf 106501)) (node (lf 3959775267) (lf 990874387702579222) (lf 3959775267) (lf 3959775267)) (lf 104576584825608357357895706) (lf 3260687)) (node (node (lf 2214731791) (lf 9298086866831360507980) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026328744) (lf 8117360117232259432486) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 132506789404901) (lf 3359055)) (node (node (lf 120407194820747) (lf 5534689831825006821388) (lf 120407194820747) (lf 120407194820747)) (lf 139100906021037) (lf 7584211023) (lf 12483354682)) (node (node (lf 855771900802187406) (lf 6936696425724523053070) (lf 855771900802187406) (lf 855771900802187406)) (lf 13893198019) (lf 2023655) (lf 9297996769550045495326))) (node (node (node (lf 139269) (lf 119859250413626) (lf 139269) (lf 139269)) (node (lf 33538124849165) (lf 7010609509406131847194) (lf 33538124849165) (lf 33538124849165)) (lf 14832853197) (lf 3473693)) (node (node (lf 1812111379) (lf 9372026973210245202010) (lf 1812111379) (lf 1812111379)) (node (lf 12685090965) (lf 1153029268558086192) (lf 12685090965) (lf 12685090965)) (lf 9150666052579047833768) (lf 3342687)) (node (node (lf 33537051025421) (lf 8117261023746805940236) (lf 33537051025421) (lf 33537051025421)) (lf 105015844126878) (lf 17114718383) (lf 1080950779503951900)) (node (node (lf 10773348921001831055364) (lf 8117414147233648443406) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 15906480269) (lf 1007675) (lf 8043564137036567134252))) (node (node (node (lf 10403029131) (lf 136353133035596) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 8117315077937450762272) (lf 34637904994343) (lf 34637904994343)) (lf 827491) (lf 3457327)) (node (node (lf 84022336846697872777953286) (lf 140754333892628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136297) (lf 1153030368875036732) (lf 66524279136297) (lf 66524279136297)) (lf 1941707) (lf 3408241)) (node (node (lf 18144022454295) (lf 8117360102938608271372) (lf 18144022454295) (lf 18144022454295)) (lf 15369576645) (lf 958563) (lf 12482723868)) (node (node (lf 127005338427555) (lf 1153009475469443092) (lf 127005338427555) (lf 127005338427555)) (lf 16174915785) (lf 69826975096895) (lf 9298276000423524368428)))) (node (node (node (node (lf 286731) (lf 9298086850338686091310) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 8117360108436166410262) (lf 15637749927) (lf 15637749927)) (lf 189121973256216) (lf 3383707)) (node (node (lf 918828891648401540) (lf 139653278580836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 8560280130087163756576) (lf 1450033) (lf 1450033)) (lf 108203214782563297027211302) (lf 3350935)) (node (node (lf 1269787) (lf 140754334220348) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 7315497005) (lf 3506557)) (node (node (lf 88521357615255) (lf 7010438366023221690382) (lf 88521357615255) (lf 88521357615255)) (lf 15638012103) (lf 2023543) (lf 1135026961187029020))) (node (node (node (lf 1155205) (lf 1035940071326974006) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 6789122479731647971354) (lf 12550774955) (lf 12550774955)) (lf 1126020867820175514) (lf 3277077)) (node (node (lf 3288604689) (lf 9298194953222417596492) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8117414160427787976742) (lf 1466419) (lf 1466419)) (lf 136904835915977) (lf 3227993)) (node (node (lf 837756402512576650) (lf 8117234002149041668108) (lf 837756402512576650) (lf 837756402512576650)) (lf 34638576148527) (lf 7449927727) (lf 16107044871)) (node (node (lf 10625473221738958618640) (lf 720654012013346830) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14698504331) (lf 13872496543863466164280) (lf 125354929586206))) (node (node (node (lf 1253521) (lf 136351925076026) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 855768597904474138) (lf 95119232770189) (lf 95119232770189)) (lf 16980353229) (lf 3244321)) (node (node (lf 12013707411) (lf 9298276031209849946212) (lf 12013707411) (lf 12013707411)) (node (lf 103366442500244) (lf 140749300285488) (lf 103366442500244) (lf 103366442500244)) (lf 893003) (lf 3424613)) (node (node (lf 33537319477269) (lf 6493974566855176880140) (lf 33537319477269) (lf 33537319477269)) (lf 139650795946142) (lf 13577312605488510992432) (lf 94561624227868)) (node (node (lf 125905692565667) (lf 855762000834707470) (lf 125905692565667) (lf 125905692565667)) (lf 12322920488879339945998) (lf 2056379) (lf 9150422824656682041388))) (node (node (node (lf 11476787339) (lf 125358150811726) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 1153018272367902752) (lf 34637770711055) (lf 34637770711055)) (lf 1859779) (lf 3309873)) (node (node (lf 10671546515) (lf 1130506870898262042) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 1153042463503122492) (lf 16711622825) (lf 16711622825)) (lf 1958059) (lf 3359091)) (node (node (lf 18144022421519) (lf 7010609501709550452748) (lf 18144022421519) (lf 18144022421519)) (lf 12027628456416746422278) (lf 974931) (lf 14630469660)) (node (node (lf 1035923583082487942) (lf 1153042460818767892) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1974417) (lf 115457101795695841518534718) (lf 1116988373153005614)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1153022669743390742) (lf 12416589993) (lf 12416589993)) (lf 52233044189267) (lf 3260681)) (node (node (lf 96217938911371) (lf 139653412798566) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124826914795094032) (lf 8117360116132747804708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 9076870068535266394278) (lf 3342661)) (node (node (lf 50031738740763) (lf 17181925464) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 16980484325) (lf 3408255)) (node (node (lf 105014166282391) (lf 1153003977508569102) (lf 105014166282391) (lf 105014166282391)) (lf 1663051) (lf 8523800679) (lf 1117019159478976540))) (node (node (node (lf 122887) (lf 1117019159478976566) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 720660609083113498) (lf 11745452171) (lf 11745452171)) (lf 51133398229021) (lf 3227927)) (node (node (lf 1187983) (lf 9298140911126400680014) (lf 1187983) (lf 1187983)) (node (lf 1466515) (lf 1153042462026727462) (lf 1466515) (lf 1466515)) (lf 132506789388457) (lf 3391835)) (node (node (lf 981886983751221386) (lf 7010438364923710062604) (lf 981886983751221386) (lf 981886983751221386)) (lf 69823216705567) (lf 16175194343) (lf 16912449541)) (node (node (lf 88521290481808) (lf 8117315068041846112270) (lf 88521290481808) (lf 88521290481808)) (lf 12249124504285601153092) (lf 1153058410315186360) (lf 138549069316126))) (node (node (node (lf 1646745) (lf 9150611983537613340730) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 990876586591584282) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 69825364353055) (lf 3309861)) (node (node (lf 801725406134829203) (lf 9372081023002843512934) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 34638441930791) (lf 8117423177522647384120) (lf 34638441930791) (lf 34638441930791)) (lf 909355) (lf 3457383)) (node (node (lf 51131384602653) (lf 8117288045344570212364) (lf 51131384602653) (lf 51131384602653)) (lf 13624713411) (lf 16175177961) (lf 1144008871808172060)) (node (node (lf 15369314469) (lf 1153042460416114702) (lf 15369314469) (lf 15369314469)) (lf 13893165199) (lf 14020088513050675216444) (lf 125355869110316))) (node (node (node (lf 7453250302387237781643) (lf 138552290541646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1153022670414479392) (lf 97318524477583) (lf 97318524477583)) (lf 107598678076773038304280612) (lf 3178809)) (node (node (lf 3825410071) (lf 140754333941786) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 140750239760446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1663147) (lf 3252619)) (node (node (lf 52229017165839) (lf 855760900920426508) (lf 52229017165839) (lf 52229017165839)) (lf 13893165251) (lf 679987) (lf 16643981340)) (node (node (lf 3288670247) (lf 8117261029244364079126) (lf 3288670247) (lf 3288670247)) (lf 14832672917) (lf 1148555360443678910) (lf 112161863598126)))) (node (node (node (node (lf 1597579) (lf 13825065014) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8117423158830949711894) (lf 1400875) (lf 1400875)) (lf 52232909840411) (lf 3244301)) (node (node (lf 7600842263877932630150) (lf 138555109113976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849705) (lf 1153024869706203172) (lf 132503030849705) (lf 132503030849705)) (lf 66527500755045) (lf 3342663)) (node (node (lf 85232590957989897410068490) (lf 6493893502061884063756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 68723570745373) (lf 16980484269) (lf 3539327)) (node (node (lf 105014032031887) (lf 693632414249074702) (lf 105014032031887) (lf 105014032031887)) (lf 13893214411) (lf 16712130791) (lf 94568603549726))) (node (node (node (lf 1171591) (lf 1144050653250650166) (lf 1171591) (lf 1171591)) (node (lf 26941055131685) (lf 8117360110635189665818) (lf 26941055131685) (lf 26941055131685)) (lf 1567320846287716380) (lf 3162395)) (node (node (lf 11879587985) (lf 9298276019115222040654) (lf 11879587985) (lf 11879587985)) (node (lf 12416606357) (lf 8117414165925346115632) (lf 12416606357) (lf 12416606357)) (lf 9150666052579048063176) (lf 3539291)) (node (node (lf 51129505521691) (lf 6493947545257412608012) (lf 51129505521691) (lf 51129505521691)) (lf 105015911243935) (lf 17114718439) (lf 10603446300)) (node (node (lf 11476983971) (lf 1153018271159943182) (lf 11476983971) (lf 11476983971)) (lf 13758980237) (lf 2056315) (lf 9298194927933650157598))) (node (node (node (lf 1006739467) (lf 119860458373196) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 140747823890458) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810593) (lf 3309863)) (node (node (lf 10268876947) (lf 1130524462145044492) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 8117423179721670639676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 109412288176133264657432618) (lf 3457387)) (node (node (lf 51131384569869) (lf 8117306059743079727116) (lf 51131384569869) (lf 51131384569869)) (lf 55530505183301) (lf 16175145137) (lf 119852807667740)) (node (node (lf 56628540203047) (lf 8117261028144852451348) (lf 56628540203047) (lf 56628540203047)) (lf 1695945) (lf 1153060609606910140) (lf 138550008840236))) (node (node (node (lf 81000833945388945089052676) (lf 131956025983066) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 8560136014899087638560) (lf 105015105872015) (lf 105015105872015)) (lf 130307497435301) (lf 3309881)) (node (node (lf 5972959257) (lf 140754334023716) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 140750642462788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8389533805) (lf 3473785)) (node (node (lf 52228882915351) (lf 990868890144440332) (lf 52228882915351) (lf 52228882915351)) (lf 1646665) (lf 2023603) (lf 1080976068271767580)) (node (node (lf 3825541157) (lf 6936696430122569564182) (lf 3825541157) (lf 3825541157)) (lf 14765555860) (lf 17249050873) (lf 126455514972206))))) (node (node (node (node (node (lf 90119) (lf 8043699246124900122670) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 1153009475603660822) (lf 11342766245) (lf 11342766245)) (lf 2015382) (lf 3293443)) (node (node (lf 918813498284261508) (lf 131956697071716) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 990879885126467616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 57731273252903) (lf 3506491)) (node (node (lf 10805780629) (lf 1130512370738184252) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 140752253075548) (lf 105015911276699) (lf 105015911276699)) (lf 7315693613) (lf 3416479)) (node (node (lf 52228882882575) (lf 5903633721598635327502) (lf 52228882882575) (lf 52228882882575)) (lf 7047159881) (lf 8389599349) (lf 1144027563506122780))) (node (node (node (lf 172037) (lf 16912449590) (lf 172037) (lf 172037)) (node (lf 3959775243) (lf 1153042460952985622) (lf 3959775243) (lf 3959775243)) (lf 104576584816600607743361050) (lf 3326223)) (node (node (lf 3288473615) (lf 9371873843126332932172) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328720) (lf 1153018272770555942) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 136904835916005) (lf 3457359)) (node (node (lf 120409073901723) (lf 5682263784414951669772) (lf 120409073901723) (lf 120409073901723)) (lf 16980091053) (lf 7584210991) (lf 15436144742)) (node (node (lf 855771900802154638) (lf 7010483402019495477262) (lf 855771900802154638) (lf 855771900802154638)) (lf 14698537163) (lf 2039929) (lf 112160789856286))) (node (node (node (lf 598033) (lf 125356808634426) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651596) (lf 8117414153830718210074) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16980353243) (lf 3490077)) (node (node (lf 1812127763) (lf 9298276025712291807322) (lf 1812127763) (lf 1812127763)) (node (lf 12416491669) (lf 1153030368069730352) (lf 12416491669) (lf 12416491669)) (lf 9150666052578913616040) (lf 3514795)) (node (node (lf 51129237069837) (lf 693631314737446924) (lf 51129237069837) (lf 51129237069837)) (lf 139650796044462) (lf 16040714415) (lf 1116979577059786780)) (node (node (lf 10773348923201055662084) (lf 846754801579950094) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1695823) (lf 2072827) (lf 9150368781461153497132))) (node (node (node (lf 11476770955) (lf 138552156323916) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1153012774809681952) (lf 26941189316623) (lf 26941189316623)) (lf 843875) (lf 3178801)) (node (node (lf 10256524826167014998022) (lf 1130488178931875862) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1405154423445192728) (lf 990895278289256508) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1941675) (lf 3441009)) (node (node (lf 18144022454287) (lf 1153018271025725452) (lf 18144022454287) (lf 18144022454287)) (lf 15369609413) (lf 958547) (lf 981886979388424220)) (node (node (lf 783718705347707014) (lf 1153018271562596372) (lf 783718705347707014) (lf 783718705347707014)) (lf 1974477) (lf 14093884496544902529118) (lf 11677384750)))) (node (node (node (node (lf 548875) (lf 8412697177994545545262) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 1153018271696814102) (lf 11879653541) (lf 11879653541)) (lf 1549304248486395928) (lf 3178761)) (node (node (lf 43433863667727) (lf 131956831289446) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 1153042461624074272) (lf 62125695688749) (lf 62125695688749)) (lf 131407277777095) (lf 3547567)) (node (node (lf 32437673631771) (lf 140754334236734) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150619963546) (lf 16175177957) (lf 3539325)) (node (node (lf 88521357615247) (lf 675618015336906766) (lf 88521357615247) (lf 88521357615247)) (lf 1646789) (lf 8523817079) (lf 1144034160575987740))) (node (node (node (lf 1220741) (lf 1135019264605519926) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 6936696432321592819738) (lf 11611234443) (lf 11611234443)) (lf 137453651968154) (lf 3326229)) (node (node (lf 9731956877) (lf 9371981929517390020684) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 1153024869840420902) (lf 3959873587) (lf 3959873587)) (lf 136904835915945) (lf 3277145)) (node (node (lf 981871590588432522) (lf 666609716973174796) (lf 981871590588432522) (lf 981871590588432522)) (lf 34638576148511) (lf 8523735119) (lf 16107233392)) (node (node (lf 1297054836638023696) (lf 1153009475066789902) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 8043708269824413548682) (lf 141303956299961) (lf 126454441230366))) (node (node (node (lf 1384593) (lf 138550948364346) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 1153025968546758682) (lf 97318390243469) (lf 97318390243469)) (lf 69825364451407) (lf 3195173)) (node (node (lf 10403111059) (lf 9372063007504822370404) (lf 10403111059) (lf 10403111059)) (node (lf 101167016476820) (lf 1153049059767681072) (lf 101167016476820) (lf 101167016476820)) (lf 892971) (lf 3457381)) (node (node (lf 51129505521685) (lf 6789122472035066576908) (lf 51129505521685) (lf 51129505521685)) (lf 1597507) (lf 1657386792662171696) (lf 837764092583575580)) (node (node (lf 15369281699) (lf 1153025967741452302) (lf 15369281699) (lf 15369281699)) (lf 13893198023) (lf 2072701) (lf 112161729380396))) (node (node (node (lf 13624270987) (lf 126457662455886) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 828750298272432160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1859747) (lf 3408183)) (node (node (lf 711652314142883974) (lf 1130507970409906202) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622809) (lf 140750105591868) (lf 16711622809) (lf 16711622809)) (lf 1859787) (lf 3391859)) (node (node (lf 34636831121431) (lf 8117414146134136815628) (lf 34636831121431) (lf 34636831121431)) (lf 12027736542807803314182) (lf 974899) (lf 15301640220)) (node (node (lf 1035923583015338118) (lf 140747421237268) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1080977173958426768) (lf 1153061709118619886) (lf 1135002771930923054)))) (node (node (node (node (lf 1138823) (lf 918836583665713206) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 8117414151631694954518) (lf 15637815465) (lf 15637815465)) (lf 52233044189211) (lf 3293449)) (node (node (lf 113811198828687) (lf 136355548954736) (lf 113811198828687) (lf 113811198828687)) (node (lf 11216124826914660876304) (lf 1153018272636338212) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9076870067985174806694) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 140754334482524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 33539064438813) (lf 15906676941) (lf 3441023)) (node (node (lf 105014166282383) (lf 5903651735997144842254) (lf 105014166282383) (lf 105014166282383)) (lf 5302231115) (lf 8523800631) (lf 1117024657037197340))) (node (node (node (lf 188423) (lf 1135033558256894006) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 1153009475872096282) (lf 12550758563) (lf 12550758563)) (lf 68725718605853) (lf 3277079)) (node (node (lf 10805715085) (lf 9371927887421373104206) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 8117396151526836600880) (lf 12550824099) (lf 12550824099)) (lf 136904835899561) (lf 3440987)) (node (node (lf 18143888236565) (lf 8117243009348296425484) (lf 18143888236565) (lf 18143888236565)) (lf 69823216672815) (lf 17114734831) (lf 16912523388)) (node (node (lf 1335331) (lf 1153012773601722382) (lf 1335331) (lf 1335331)) (lf 12249124496039062568972) (lf 140754200477880) (lf 139648580960286))) (node (node (node (lf 1646761) (lf 9372062984415078187066) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 990876586725834778) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1576312102422429726) (lf 3162407)) (node (node (lf 1220629) (lf 9372081032898448162936) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 1153025970560024632) (lf 34638441930775) (lf 34638441930775)) (lf 811083) (lf 3539303)) (node (node (lf 33537050976269) (lf 720652912501719052) (lf 33537050976269) (lf 33537050976269)) (lf 13624729795) (lf 17248952557) (lf 11677319196)) (node (node (lf 15369347237) (lf 140747018584078) (lf 15369347237) (lf 15369347237)) (lf 16040714383) (lf 14020088513050138345532) (lf 126455380754476))) (node (node (node (lf 1155085) (lf 139651802185806) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 7010609512704666730528) (lf 131403519221927) (lf 131403519221927)) (lf 107598678076771388835266596) (lf 3211577)) (node (node (lf 5972893719) (lf 1130506871300915232) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 1153042463637340222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9224444023323630321834) (lf 3408249)) (node (node (lf 52231030448159) (lf 8117423153333391573004) (lf 52231030448159) (lf 52231030448159)) (lf 15503777987) (lf 111830139851395718072385586) (lf 16912449564)) (node (node (lf 3825541159) (lf 693636812295585814) (lf 3825541159) (lf 3825541159)) (lf 1802436) (lf 17249067261) (lf 113261375242286)))) (node (node (node (node (lf 1597587) (lf 14630469686) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 855766398881218582) (lf 3154485291) (lf 3154485291)) (lf 50033349713947) (lf 3260685)) (node (node (lf 7600842271574581174406) (lf 139654620758136) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 132503030833321) (lf 8117423166527531106340) (lf 132503030833321) (lf 132503030833321)) (lf 66528037642343) (lf 3375437)) (node (node (lf 102815008776339) (lf 6936615359831718608908) (lf 102815008776339) (lf 102815008776339)) (lf 1423171021246398492) (lf 15906480301) (lf 1089564)) (node (node (lf 105014031999119) (lf 1153006176531857422) (lf 105014031999119) (lf 105014031999119)) (lf 13758980291) (lf 2040055) (lf 95668115193886))) (node (node (node (lf 1237127) (lf 1144052852273938486) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 1153018271965249562) (lf 33538393350181) (lf 33538393350181)) (lf 1810651) (lf 3195163)) (node (node (lf 1319057) (lf 9150612001129799385178) (lf 1319057) (lf 1319057)) (node (lf 12685041813) (lf 1153024870511509552) (lf 12685041813) (lf 12685041813)) (lf 9150666052579048063144) (lf 3342685)) (node (node (lf 15944730714125) (lf 6789095450437302304780) (lf 15944730714125) (lf 15944730714125)) (lf 140200551866543) (lf 16040911055) (lf 927828389891653660)) (node (node (lf 8338730055520019054755) (lf 8117396132835138928654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15906480325) (lf 1024123) (lf 9298239963929923944478))) (node (node (node (lf 1812045835) (lf 125358016593996) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 7010501426313609642016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 17248788641) (lf 3375405)) (node (node (lf 1220755) (lf 140754333827084) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 1153025970828460092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1958125) (lf 3539307)) (node (node (lf 85837127663780156267462668) (lf 8117315066942334484492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11953832472922519257092) (lf 17248952497) (lf 126450682740764)) (node (node (lf 88858040197222780681601030) (lf 693635712783958036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1974479) (lf 1153060609606779068) (lf 139649520484396))) (node (node (node (lf 81000834017446539126980612) (lf 136354072559706) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 1153024869437767712) (lf 131404458745999) (lf 131404458745999)) (lf 1062977070778040516) (lf 3359035)) (node (node (lf 5973155865) (lf 1130506871703568422) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559979) (lf 1153042464174211142) (lf 105016045559979) (lf 105016045559979)) (lf 7584194637) (lf 3187075)) (node (node (lf 34636696870927) (lf 8560280119092047478796) (lf 34636696870927) (lf 34636696870927)) (lf 4899528773) (lf 2056419) (lf 1117004865827602460)) (node (node (lf 7046766629) (lf 7010483406417541988374) (lf 7046766629) (lf 7046766629)) (lf 14765555860) (lf 17249050865) (lf 131953073193006))))) (node (node (node (node (node (lf 548871) (lf 8412634127599762243630) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 8117315072439892623382) (lf 11879653543) (lf 11879653543)) (lf 16510402710) (lf 3416479)) (node (node (lf 7527046280383705464964) (lf 136354743648356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 87967239176224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 108203214782563847118798918) (lf 3522875)) (node (node (lf 12416393365) (lf 1130524465366270012) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1153049062720471132) (lf 105015911211163) (lf 105015911211163)) (lf 8389501005) (lf 3441021)) (node (node (lf 52231030431767) (lf 6789077437138304417806) (lf 52231030431767) (lf 52231030431767)) (lf 13490512069) (lf 8121131109) (lf 1080983764853276700))) (node (node (node (lf 303109) (lf 17046683702) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 140747555454998) (lf 11745468587) (lf 11745468587)) (lf 137453719216330) (lf 3178773)) (node (node (lf 2214731789) (lf 9150566957436944203852) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026295952) (lf 8117396146029278461990) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 136905372803303) (lf 3178841)) (node (node (lf 120409073868947) (lf 5903624713299868942348) (lf 120409073868947) (lf 120409073868947)) (lf 138551150198956) (lf 8523735143) (lf 16107044869)) (node (node (lf 855771350710796430) (lf 720654011610693646) (lf 855771350710796430) (lf 855771350710796430)) (lf 13893197963) (lf 66528305946681) (lf 113260301500446))) (node (node (node (lf 79791760605869320014184452) (lf 126456320278586) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1153024869035114522) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1810637) (lf 3178785)) (node (node (lf 10134659219) (lf 9372063002007264231514) (lf 10134659219) (lf 10134659219)) (node (lf 12684927125) (lf 140749300236336) (lf 12684927125) (lf 12684927125)) (lf 909421) (lf 3375461)) (node (node (lf 51131384569883) (lf 8559982881516640485388) (lf 51131384569883) (lf 51131384569883)) (lf 139650796044446) (lf 1974385) (lf 1134993975837704220)) (node (node (lf 11342749859) (lf 1153024868229808142) (lf 11342749859) (lf 11342749859)) (lf 52232104501263) (lf 2089211) (lf 11543167020))) (node (node (node (lf 13624254603) (lf 139651667968076) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 7010555469509138186272) (lf 34637904994319) (lf 34637904994319)) (lf 1876195) (lf 3211569)) (node (node (lf 10256632912558071889926) (lf 1130507970141470742) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511308765289750265880) (lf 140750105542716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 2056431) (lf 3457393)) (node (node (lf 34636831121435) (lf 8117396131735627300876) (lf 34636831121435) (lf 34636831121435)) (lf 8412634141899923931268) (lf 958515) (lf 13690830876)) (node (node (lf 8486285992611741450374) (lf 1153024868632461332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1679505) (lf 14093884496544902529086) (lf 918829986595913774)))) (node (node (node (node (lf 286739) (lf 9298276001523035996206) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 828744800714293270) (lf 12416524453) (lf 12416524453)) (lf 1549304248486395928) (lf 3211529)) (node (node (lf 81604190059559036492267526) (lf 136354877866086) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11216124826914795126824) (lf 140748226543648) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128108608413863) (lf 3227973)) (node (node (lf 50029859676187) (lf 140752723673156) (lf 50029859676187) (lf 50029859676187)) (lf 9224218816401005428890) (lf 16980517101) (lf 3359103)) (node (node (lf 105014166282395) (lf 8117243010447808053262) (lf 105014166282395) (lf 105014166282395)) (lf 15638012101) (lf 8121147495) (lf 1035953265466703900))) (node (node (node (lf 1351813) (lf 1135026961187029046) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 7010483408616565243930) (lf 11745452195) (lf 11745452195)) (lf 1810525) (lf 3162391)) (node (node (lf 10805715087) (lf 9298276018015710412876) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 8117423167627042734118) (lf 1532083) (lf 1532083)) (lf 136905372803301) (lf 3342681)) (node (node (lf 981886983952621714) (lf 1153002877862707212) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705591) (lf 8523735087) (lf 16643981317)) (node (node (lf 10805829785) (lf 8117306060842591354894) (lf 10805829785) (lf 10805829785)) (lf 1679437) (lf 136905775456441) (lf 131951999451166))) (node (node (node (lf 1646737) (lf 139650460008506) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 8117450182627737239578) (lf 103915728511117) (lf 103915728511117)) (lf 52232909873183) (lf 3227941)) (node (node (lf 12013723795) (lf 9298240003512342544486) (lf 12013723795) (lf 12013723795)) (node (lf 103366039732372) (lf 8117414170323392626744) (lf 103366039732372) (lf 103366039732372)) (lf 909411) (lf 3359079)) (node (node (lf 33537319477261) (lf 6936696424625011425292) (lf 33537319477261) (lf 33537319477261)) (lf 4765294659) (lf 17248952559) (lf 11543085084)) (node (node (lf 11611218085) (lf 78071634526222) (lf 11611218085) (lf 11611218085)) (lf 13893197967) (lf 14020088513050675347548) (lf 113261241024556))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 8117396142730743578656) (lf 97318524510375) (lf 97318524510375)) (lf 1876069) (lf 3424567)) (node (node (lf 1677910037) (lf 1130524463084568602) (lf 1677910037) (lf 1677910037)) (node (lf 136351858360472) (lf 1153049060572987452) (lf 136351858360472) (lf 136351858360472)) (lf 1859755) (lf 3424627)) (node (node (lf 52229017165847) (lf 8560136003903971360780) (lf 52229017165847) (lf 52229017165847)) (lf 12027736546106405347334) (lf 811091) (lf 15435874332)) (node (node (lf 1384489) (lf 5903651740395191353366) (lf 1384489) (lf 1384489)) (lf 6107586627) (lf 1153061709118619838) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 1116994970222805046) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 846759199626461206) (lf 15637881001) (lf 15637881001)) (lf 51133398278171) (lf 3326217)) (node (node (lf 6420178585566483398790) (lf 138554572243056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526761) (lf 8117396144929766834212) (lf 97318524526761) (lf 97318524526761)) (lf 1908841) (lf 3227975)) (node (node (lf 85232590957989897477251090) (lf 140753059471464) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (lf 68723570860077) (lf 15906676909) (lf 3473791)) (node (node (lf 87421577519247) (lf 7010456380421731205134) (lf 87421577519247) (lf 87421577519247)) (lf 6107537483) (lf 7986798647) (lf 1135043453861691420))) (node (node (node (lf 319495) (lf 1144040757645852726) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 8117306067439661121562) (lf 12550758539) (lf 12550758539)) (lf 68725718491165) (lf 3293463)) (node (node (lf 11879456909) (lf 9298194954321929224270) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1153022671488221232) (lf 12550824083) (lf 12550824083)) (lf 136905372803273) (lf 3473755)) (node (node (lf 18143888236557) (lf 1153003977374351372) (lf 18143888236557) (lf 18143888236557)) (lf 69823216672799) (lf 16175194319) (lf 16912539772)) (node (node (lf 2617548835) (lf 6936768483318561112078) (lf 2617548835) (lf 2617548835)) (lf 12249124504285601153036) (lf 136905708339384) (lf 9298077834343338311710))) (node (node (node (lf 7379454317793767374980) (lf 9372080998813587701818) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 8560280126788628873242) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1576329145188302878) (lf 3227943)) (node (node (lf 10182728842672787832836) (lf 1130488178260787212) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 1153042463234687032) (lf 31339772698647) (lf 31339772698647)) (lf 811051) (lf 3359083)) (node (node (lf 51129237020685) (lf 8560009903114404757516) (lf 51129237020685) (lf 51129237020685)) (lf 1017924579749298371) (lf 16175177905) (lf 102258474139676)) (node (node (lf 8412490009117514285188) (lf 6789077440436839301140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1071970524325265550) (lf 114852565098911132447113276) (lf 131952938975276))) (node (node (node (lf 42334217805837) (lf 125358956118106) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 8117414157129253093408) (lf 105015240155279) (lf 105015240155279)) (lf 130307766132933) (lf 3227961)) (node (node (lf 5972893717) (lf 1130524463487221792) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 140750239809598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941613) (lf 3424633)) (node (node (lf 17044242358287) (lf 8117459182130410602508) (lf 17044242358287) (lf 17044242358287)) (lf 15503843527) (lf 2056439) (lf 17046683676)) (node (node (lf 7046766631) (lf 1153006177068728342) (lf 7046766631) (lf 7046766631)) (lf 1802388) (lf 17249067257) (lf 119858445107246)))) (node (node (node (node (lf 1597603) (lf 15301640246) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 1153025968278323222) (lf 3959791659) (lf 3959791659)) (lf 104576584825608357357961290) (lf 3162383)) (node (node (lf 7600842271574514024582) (lf 139654889193596) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132503030833297) (lf 1153042461892509732) (lf 132503030833297) (lf 132503030833297)) (lf 66528037642341) (lf 3391821)) (node (node (lf 120407194820755) (lf 8117206980551277395980) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 7584211047) (lf 1105948)) (node (node (lf 720663361889681550) (lf 6493974567954688507918) (lf 720663361889681550) (lf 720663361889681550)) (lf 14698520779) (lf 17114783975) (lf 10603642910))) (node (node (node (lf 1368199) (lf 112162668904506) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 8117396139432208695322) (lf 26941055082509) (lf 26941055082509)) (lf 14832853197) (lf 3244315)) (node (node (lf 1450129) (lf 9371972930014716657754) (lf 1450129) (lf 1450129)) (node (lf 12013838485) (lf 8117423173124600873008) (lf 12013838485) (lf 12013838485)) (lf 8855486620552901755048) (lf 3162463)) (node (node (lf 33537051025429) (lf 6936669403027247153164) (lf 33537051025429) (lf 33537051025429)) (lf 140200551866527) (lf 16040911023) (lf 981871586225405980)) (node (node (lf 1351717) (lf 828740403070435342) (lf 1351717) (lf 1351717)) (lf 13758931085) (lf 1040507) (lf 9298275992726942973982))) (node (node (node (lf 1812062219) (lf 126457528238156) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 8117306070738196004896) (lf 1433647) (lf 1433647)) (lf 2105505) (lf 3457325)) (node (node (lf 1253525) (lf 1130488178395004942) (lf 1253525) (lf 1253525)) (node (lf 93696104730988573316399126) (lf 1153029269363392572) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1941731) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 1153012773467504652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 13758931139) (lf 9445818464107210014896) (lf 136347495350300)) (node (node (lf 88859811120682653817520134) (lf 1153006176934510612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1695889) (lf 1139548160517701820) (lf 9150566939844758159404))) (node (node (node (lf 112711552835723) (lf 138553095848026) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 8117423164328507850784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1062977070778040484) (lf 3391803)) (node (node (lf 10268893333) (lf 990883184131145766) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 140750776680518) (lf 105016045559963) (lf 105016045559963)) (lf 7584194605) (lf 3219847)) (node (node (lf 52228882915343) (lf 1153042460281896972) (lf 52228882915343) (lf 52228882915343)) (lf 5973286983) (lf 2056371) (lf 1135019264605519900)) (node (node (lf 3825606697) (lf 720658409657204758) (lf 3825606697) (lf 3825606697)) (lf 16577519767) (lf 17249018097) (lf 136351119769646))))))
set_option maxRecDepth 524288 in
private def p17998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26601d8098810f00ac043408b8056022a076c03d01d911fe233847e892711a4249449188d212421b3c03106cd0c262e583088617172c185430d8b960c32187c5cb061d120623384808bbf17142ef45db8b8a176a2ecc5c50bb12e9e01d8ba6972f17245cb4bb1812e01ac03684f4975f2b3456385a9156d2eb644b8801051a1f6a5d5c4ef0b052b86570848515552ea62938488974f02cc1e78b54974b0f341aa837896ab01b404c4b3b807600fc14144af895e16c24e6c0410805244e4e68265156124462ce85b4921b04d40a489429213040c2da490588ca14ac2cb81db0911179e2de85e691fb162428085d18b7a174232fc6e90cbd174e2de85d291f7278c4ac813d1469179e2e88b550bcd1a9637486a491c7170c110832b05e5198638886608e4b14cc24947238b3a16c2160c2c1005b00b401883f88d9b1ba436643498b8e172c13b83488ddb0cdc409464f8a4e121a308c6f30c22011a307c0470c1e0702317c6cb0df21c1a2ddc10300ad16ce35384b78dfa18ba203c1090b650f8638286ed0ae90b0616083e10c9e12e424b84b707d6101c2bb85b50b12140423185bb16920fe41fb8359085e11c436586f90e0e173a203c577007a010420347218d5218a637f862887c315dc1f085b48cdf171c59d44e787d6015a1f0c3e10b8e172c23e889e894f1be433743e18c9e12e425b83e105da1c8a1f0cba707c202cc024864f094e12e425b857709e2139c390828303d2007c1bc84008e471cdc02b46ef8df21bbc2ba46ab8de61aaa30fc6fd0c3d1c862e385cb068a243223ec47d109919b636986828c331bfc30c45b38176015a23ec32f10490b0625b857d0aee139c2e582c10cda238c257855f08fa16cc23f8213017e00c402b8b430082124c39b87230e4a23ec18b81d50e4123ee48488fd090a241225bc577096e16c247cc0bd00ad238e160890b11c6172c42248e391120c643b6466d8aee0bb42da42c1858215dc2da460f8c9a183a309c67f0cd90b0632786130582156c48142c183f20b0447d46138c9e12dc5d285a5174e184c47c82c308b60fda309c9030156244c07d82c311c600941fc803112260f941b38351122200e41bf861296a3011c5a886ac974f156c3274613808e184c36f86ad081d193e2bb85b082631bcc327412f8262005c0974ba58afa15dc25785b3058211fa5d1c2990a720a125d0c1f903812e7e1a883f48d0f1a1c34686ba96bf170c1978b9496af17145ab4b2f8b8604442198b2e96b71a3434346d38dd21b4a387c4db16be1a0a33ec5c3065e2d6a2f3c70f0cfa15b62df85e70ada0bca5cecb250e011a8e38886a29737164c29385e4884319e42104b99871e015a5cbc39f088610aa31dc6fd0c752dfe5a880468cef1bcc33b467b8d8219ea5aec5210bc91b6e36d84da8e0716842f646b38b960ad415b8b7f0859181e30387028c1710d42e0870f0e26182c30387010d662d7426585d496d717041cb850716d52dde11884f48d63172c118833d0a860c242bd85f289a31c4435844218b82108c21084d116ed2e562ca85e88cf316f438787130c16181c38086b317290ba6023867905d12e562118421099615942e74b938b960cfc2f942a5842a0a82151c2a5009a0a8a5c8c5cb024a10b25c7c52f0b7e165419a85e6874f0e9c1d18020971b16fc2e78b61171716fc2c985270bcd122e232848a961f11a429e83770b46125236bcb0f0bc91ae630586d709b5182630486b89713141c2188b87889a16fc5c285cf0e02182c358870f16392e1622683990a5a16fc2b085650bca2c8420f4b838e0a1aca5c0c3ab16ff0ea4010439d87420e740104b2196421aca5bec01d02590c8e191851b04a92dee13882a696f31b4438a4b778ad617925bac46b08da0082350c6e90d412dce27f8b71872a2dbe03b83b696db2c243704b6b8e26181c359870f0c161c0421885cf0aca107a5b4c52116cf16fc2f34b6588ce144c23f4b63812a08c419d828496c32d5438746d18df21b4236cc6d909b52d7e37486da96bb170421a841f0aca174a5adc2ad05e52d6611082ad05f517962df85e496af11242ec469d876e1ac4388869c96ab1c4438046638dd2198a5a9c03f03ca14fc59b46798cf22d4636f861282330d441bc40838056093c04141178232002408b40cb8196160a5a7c2af06112d361c483d107d92d2e2bd8400969300b40838056968f172c11584f4968b14f41cd84f4968700fc1048056968307fc1724b3f821206ca59ec0410716015a59dc5cb068d2ce601580828c9b1bfc3264b37840a00fc0dc81e8966b09c4599c03f040e07aa34ac6fd0d292cc62de867d0d0a182c30487010d72108421185650996175a597c2f90ae61092596c5c50a26176a595c39100ad2ca659485d70e02182c33e86eb05e6135c2ba4b29899213342ba82f30dde1be43404b27887a2c6a091c54507ad047e08f812300412c96388867c964716fc156859505f62c5c2f34b218c0e1c4a123c50b048d2c7e233847c963b16fc29683990bca15ac20f4b1b8b920e942134b138b922c4a58cc1d508ce0d942404b178e2619fe382867e848f01dc1234b158b7e1ac4359860b0c0e1c0438985cf098e1792589c3a508592c462df852f043a179c587c4db0e261b6638286d8961b161428385d096170ab417c4b098e221c3a25ec445084d12ee25d80550979) (ReplayFast.packedGroup 6 0x13ec2ea87c3886a10dc3fb839f0fe5145627d87c30626175421784370ff21fcc1b2c3650a2a120416383fc900b049421447c389f6318c2178435086e1f0c2e88585100e119c1578b59100a20242ce86de900f20341cf88068f8710dc21a831b0ff21fcc1b2851517ea0e7c3e14c6389f617542e7831b0ac21f0427d852104562d3c1948b670e2e1b0c63184970a960a2c3fc8c6583aa145c12a4c6398c607543fc4c6398ba1fe2362c6c50dc530fe61f87148deb127c23986f50b5511c624f84708deb1b1437a4c6196122d9a5ffc25d04b207241168020972f04945cb4b6d8a2e2ffa36acb6d0a9119c636a867105bd033e0678582981b01840568b39010a311404b839b87361514606469b86d61a6c31240258182009262fc2b5046a0c3a62ec51708fd0016002807a88ef11dc1de836698b71a6c31c4c598a7617ca60dc0511835315e06c800f03b917c62a183410be1303628e8c0c98ab146c2ef43c387760f0c27a4c53878614441f645758da615d2068c0d10b05314606080d6989f08140f24c4d80c60212625c5a308093126037812c988f035c61380e28c7f031408a80e30c6618fa622c061015a02622b6c5c3188a1b2c34187170ad931162b4857118872d9c58bcb1705e52e6603280b9010900c60188b98808f2dfc02386350d360394008836a98830d1404a8346987f1b042d54c3d898e2d9a317c62f08e130ee02f80909873041c1674c3780a601541774c35809a012c1774c338b262e2c5da86c10e2930c60db81c0985f09dc05882a0985b0c6c615c5090ba9057e03b815e985302d40454c278c5218c2612c0630259308e0df8246984301a409641fd83fa2dfa60fc5850ba5307630e862a9837012c1534c1984620c421dcc3970771305e28385d4982b146c2ed45e98a7a168c1bb8490890f0cdc2434339867217a2609c4cd05f130461138258981f089c1424c0d844e13d2605c5990b612c86590842298130e9c27a4c078b9e2d842f44b31863204445984c0588d2168c2c14c03962a1082600c0ff01d92ffe0ea847e96f32de44824bfd8b46124a5fdc2af06152fe608786790bd10c3611b830c97ef125c2494bf583aa120230ac6150e010f2e2798258811b0e64046853107952fce15682f496632cc417a4bf1841207aa5f7c04f06cd2fb608482ee97d70d7c1fa4be9855e0b2a510c5a10be5273e510816b139d2f9e08080ec97cb075428b848097c70c842ef4be184560c225efc2af0b052f76118834a97b7182438c85e897b31c4c30385ce97af14042c485ce97ab08ac5a74bd380ca2ce221fc1c904a90e7e1cf843e97a3167c29d85ec979f125c1b48490979b2d842e84bcb8ba22e7417a4bc98a022e1a5e3c20b03c91a4e0738693008d2f1628985d8978708c41444bc185c20b225dfc069012d2ef60668bbb820603b25dcc401003a0de25dbc217097d2ed62c3849b0b552ece22483f6845f0a14143822f03d12ec6118830897530754164444388862d625d0c4b70c092e562238b5986ca0fd2597c5190bb12ca603480989647150c3814b1d8a0e173a585c51506ca2c7a25ec3a5097924365ce82f68e2302cc04e47058a821c0a21fc43f084d1bfe06680ec8c1b183433582948dfb15042f646f98162027237bc5bd16511bce01d8bb08de30e5c59746eb889a2c72374c32f16451b9e2328ba88dbf17242c146dd829a2432327c4650c9d101e10984068db7009c5d046cf86562d62243c5bf17290bde2e182f688e3118c238435d88ca121a0e1c0270385070601381c081cf00a41ae407d804601f203cc02300f101ee011807a81cb00d407340e3806a039206cc03501c5009601280d8811f00cc0474091806602420efc03703bd077601b81dc838b009c0e240d7804a035a364c5c316150db601c836c86d700e41b5436f80720dba2f4c5bf0bd1122623284888c831c14320469f8e0a1a7a362c7050d91185638886148d331c4436746918dbe1a4232cc6df0cb1194636f86508c3b1b7c30e46238dbe188a34bc6df0d311a3e379868e8caf1bcc32b46338de618ca346c6f30d2d19c634686708c8b1b1432246cb8dd21b6a361c6e90dcd1b0637c86f68d7f1be4365468b8d161b0a35ec68b0d791a4e34586928d5f1a2c357469b8d161a6a335c6c10cd5196e360865a8ca71b0432946038dfe180a344c6ff0d1118f637f863c8cab1bf435f46178dfa19522bac6f10ae91856375857489b71b7426d40478c2e011a306c615008d181630680468027181400946038c06004a179c5c305e50bee2e182fa85eb170c17a42f98b860be22e7c5bd0b9d175e2de85d68bab16f42ea4b0d8b7a2c322f5c5bf0bd5108e2e08422883f170420f44258b821092239c46308e511d62318474974b01045d24b5580762d52392c4690e490b062e282c09747089c5d147038b8e1c0a5a9c20516a5020e05b80828233010408c432384560c8a5b1c54516c52d3e2e58b4e83cb00fc0f241e7807e079a0f4c03f03d107b601f81ec86f301041bc45ef8b8e17ba2f8c5c70be117b62e385ec8be7171c2f941eb807e07aa0ebc02f03ad10a62e484288623172c188442d8b9210b2213c5c9084d10ae2e4842a897b172425e45dd8b8a1772044c02b011102160158084837b11b40de435788d60d5a04dc03b0135027e01d809e892b11a424a409d8076027204bc03b012d)) (q (ReplayFast.packedGroup 6 0xbc0158252938b15c436547258b461c92122c0770a1609124dfc213054126a60e4825a934f27fc0c289a69347268c4fd818514f126864d48a01030a2a224c4c9a1142e05cc4c449a182de05ac4e24987930e29c44fc81851341261e4df8a1102e6261a498c955123206144984d3784560abc18f830e97ab0c7c5ea454d8a461532641c49d0a951ace64186b3061d34d6279830e9a67127c4684d318b3a1012537ca3f14de04dc4b346f589f21bd2697c397084932be657806304b533ae675830e9a5b14942a54b7d80362df2695c33b1a3134a602780530365349e020837500412ce605c8b389a4b1a6437040bb817606ca691c25900c209fa607c25900c2303a690c4e9084d347e118833b0621136e1cb84db0d962d6c35b86f09a3b018c04444c58716131221fc229087d08f636686c308e608f42a54d1b892e0b842d54d1984622d3a68bc4d316cd3456280858908e52e061598b810859344e1d580209a230ea42134d0f98720b22686c1c9037910862288435021e1082685c22b04a930fe24f8c3f191d342624d89049a0f089c28884f49a0b16fc297822106621b2c34186b705f615cc2124c6798ce152a680c019045232ba5e6cbcd16cd139e1f484e699db12644824bd989f62f62001c37f00051a461c18690997b07ec65e4ccd81e633325d5c5cb175531c62ca8c70808f03f40234cb981e232e2671c58d19c5331602f8cc49803031c6004b31886a2cc265fc2ad1a0132062908c8085cf03d417340e7870a039a47cc03d11f1325e0548cbe98b303d40714c5381ea0092622c0b918a52ed62c78bb4981717dc605424d816e0932260c211098111de1c8847687a30e2c1e843bd871a0ef21d0c32119d901ce1d08072815b02b462241e9841607a2618c1f1186111c627c84708dcf164c373464f8b26193a367c5c30d9d0a4e0528293192e1992143c5fd050d14662cf8c58889714642254ba587122e92160c4e105812d4e0dc8b5282330e1c08c4d038a8a02541444c71865e31c433e4d01843e0cbc17949bf82d605bc4df4bd997b2320223dc2b308f5304614c8c10811b113c0464c43889a108a154c4c7099a310a043c3670036021a126c20d049a0aa267fc0b9011513061c784c085cf031407240478b520b9a001c039008e000c000863501c933f658f81d68d1f14dc15340c3818603dc0a080d6881f03f430840e781fa103a003c0290d1e184400380e687af13ac27983d684bb02e412e4cfb8a8e0fb267cc0b301352cae10a8b2a80df01c403784f487a312341e8837899af02e466b447b856200821dec3bd08f60d9a627c1b9189d0ece283839708620eca47cc10111f1184e15682df0c260bca348c69101cd2f7e2e58bde99ef02c43794cf5872a0eca679c46b08d215e42008cf187120de25abc10503650a1e2878b5684ff0a1c275827e99df144c2ef4ced969e33ae27285de99d31c4c33f8bf299cf1c2436684748ec316543b04ce5815e2ca259cc0631671338e2c28c7c80e701fc116807299c308843744c5181de314266fc50d08fd2586050896099bb014402681b299b706dc0ee4cd987860212207c5a9081d335e1df80848aa70e4428b8553098909761e08c4c84a7094c272825c898311e42604cd5831a3032348c691081507a624781e899a702d40424cc18b423302668c21700ad333e0798203199b03641738ccb8cf618da664c4e307ad328602d80a10121018603080ad01093116622833b19412cf61088b3c80f70ec403d4cc780ca019c27a4cc582ee09940474cc38e7a1cfc2268748879f0f3c1ea84f4998315042f94c55864a315265fc23f00f932f633d82e483fb009c07a8035070a07f265dc0c302821c8607b80d70e42102a65cc1fb05aa0b9265bc01b0135070e0f881b7038532d610b820f08fd1a5e07780c102f6050462340038d2e2dfc001836a965702fc5954cb380520e0c5bf4cb180be023a657c25504b602dc0424883893a220a007c00f038132b6017802b04b532ae02e807899530d042f94c3998720bba307c1b70c1d329e0588277054d329628d8325009311242ef4015802a01240424ca384260bba650c0610135202627c8808993f04040c981b2993b038c2d9840a99371264447478f893a127c3c74c9981422dfa64bc61f011d325628d8b568f2b0e341b347918f221e5424c879299271c4c33f82f4992315e41c885b098271c2438086c3164a304c2a44c8f8a4216345b34b5196a2102a142c4dd09ca0a12646c517163d322e21e84288d5b322415d89108d231a443564c8987fe160a643c64b0359321615a823506112f1e24a8bc7092111c62c384708b5b16b42c145578aae154427a403b807a00ec0d34c73824a1acc6394c8389e610b2640c59516cd31fe280849b0ff1176e28783210bb531f65e685e498f71a643804c798e121b0c2a446b3885a0eac3594c7786ee168c2004c758a2e0962639cb91024a13cc188444b8896177a5a2c469168931c65ad871b16cd31be10682a098db08040548079052218643334c6b8566032c1674c6996ce134c1794c678b561b043724c638b4612425fac5350e052f061c7836696331c5c35283c8901b125c145854a901314842c6849f0daa2d9a3e1c51d1631145627d85150b121f0c2e747f98e2e1c5436686c108e616ac0df8bc08a2b14543fc83190fdd201e2bd82c88ff3) (ReplayFast.packedGroup 6 0x134c5af82ad0b86070212ac32f0b22004c5b3852d10e6366c3b442258ed6366c43f42238b0a161c44b88911a9e22220e0c1c105f61a045ad86ef0e1a104c2e78d9283830cbc2c8801316be0ab420c841507c2364a009c01303821c4c33f8325050e11246778223197e1f5c40487d284471dc4404876c839331dc3b741c1864a004c015c51b0091004e009867d1b320c643a780130cfa0c642c287130c0e1c5436087170d9a0c941978591055a07043b684630a022f5c21784710ee207243b58575083a1d9c3aa82990055072633e8319055a164438a832f064a1b040e0876d0e2e1b34389860717ae10bc23887710a22118c28085c907261d54113829904aa09640158c0683831c7c38e85850f8607043b385750ed507065b68d1b05a1004e389867f0eea32fc3ed87170d860c9419782ad039217ac67082fb1002086c26684d30e4a22242c387130cfe1dd465f87db039217ac670880110fe1ccc1568591065e1c5425382df064a1c5c36182fb0436133426987251112202444b82990446089426b86cd0b860b6c37782e105c60fbc1f880130cd6194c0e0847508e60a3c1ac849707ea11645d74725901a319414c889683931c4c33f8775197e1f6c39b8735064a169421e842707ee344427184f301ba037c0e48ca316a50b460ea8be50a2e1f0c1b08ba91a020b44159847b07e632b41168caf08550b6e36084a70b220b6c2d581d9092e2db44448bb5187e2244392889687f70d441b343e382ee18fa040c5210a9100ae11385391676147412a81cf04b2020401583fb077e0f8a603c0610a720a0c05c8b37010a11a466343fb8a3a089c1e0825887c70fec1f18d868a6f14dc6044b8181ea327216fc037006a0b7a406cb6d101a3192404c32f1011072612a82590392008465680630855107615685c31702338438b87150dde10746cb45758a0e10c46038b1d07c210643808b09164a15d21c9cd970726109a6cdc3190cf9366618b867c9b2f170c29782210d9511c62388d9586b20fd26c8cd9102b6054c4a84d9194fe053c4ba423d8b0e08f26c7c03d01d2139a6c3c0df00ad36162c3850308e51c6e2a28d848bd7363c3ba43258bd62c9c189832f0cfa0c946c88d930e261c6c33f8d869b270cbc5c58c7711213646189867d064a21fa2f5c5eb0e370c4c33e83250ee917ae18983250cfa0cbc38d85eb0e2619fc5f98d8f822221fa2f5c32f0b2217aa38dc59106260c9433e843d0b920cbc156842902160bd41fb8b5b057a1c6c6028b67171614b445b4281844e14e414c82808bd721cc2f5887e9b1710146c1c5a30231324e08c83f88cfb16442c2867c864b0c946c5828706260cbc1568c930fae11146c18c8e9b170c4c10f8c710a4e14841438d8b1b1b31dc4464d8b8626087c638852d0a423626143886e9b0f04445f94d85812a0a0a649c313064a1d3c3eb8c930fa1360e389867f17e6042c21444bd897a21ba649c1111926323a508ca11084936060888d2f886634ba6bfc4e3084d35f608887f6979b087c6be45eb8a5a11342f5467d855a0cbc15485d10cfa2f326bec52118e1345e03082828927168c29f849286e3168c1b88400920b050c4ac45759a2e0bea299c4650aea2412254c4a90b4614cc1b8849099c314bc6704c75845631d21bac5c90b4630141ba840098c708ac1504bcd85522f3233ec70109a62c9433e4c618a7e318a264cb9d0bad128e29984a287c30f8426484cf18c2173a50bc49f142d08f624f823c9af713ec2e74d7984262d2230ac4630c2a2f5a6bbc37306ad2e0619a8d5e86eb0ac45c08375023d32fe18a8cbe9aeb087c6384d73893a164436886c11a720b4c2d54bcf872a15245e783c89a1b1c2438386d30d8219b668682d31a71143624e86cf0cda2412251c50d094535c62908bd88a6308842984d6f841607aa61ec1db1a710f862de83e10dde1c4c3838c3c9adb12741ae4d218b1a2d72669c06f0265271618a821f09fe271248bc4690976245a510c06319a51ae66908a208947128c2af45318a620e5435c4d3f873234fa6b5c095034935a62758258963f143458f4d678a22095a61ecc3d0b9d344e6888d13084d1b9e24d86e69acb144412c490d921a174a69ac4f90d95198e14c8662995b13cc1d483ab195a00825e3c5a10b052e460928d35172114f61bb85a30a7a2f1a2f9c57b0be5358e3858b1c9ac3025413f4d5f8a5e2d9a6aecb09191d356e29084fb1799318663087009ab306940d0806901352dde29c8b7680fb016c050807c9a0f14e46834d57840e0a82294c465073214a22f7c5a10bdd355657689c7030a28626a9c30109e92ec62d08b92867b0cf45d84ca98b42150e2a18ca89aa314e41a54d4f89462db24e2c9c505f12e061588b809a9b11ec2c14d4b89ae15c41794d49855e0c426a3c13d12a535161a58bd49a870abc68f4d418af616da69fc5310d9534f627982568cb3077432c86349907147c6414d3b872e0eda429c49716da214a69cc51f093a163c2444d238b421002686c49d0b1e16aa607c3290a312fde1d2842a96a70eac1d4847b0042072416445298a521ae226cc42509b20bda53cc5230a9129c60c781b2942f11c4362c6c50a91198e1138d23181e2d4c12a44c58926131424a454b8cc61b0c136854b03b22fda4fdc2b113f528462e186b50d761bbc5ad84d705f527ee1148d0c8057))) (q (q (ReplayFast.packedGroup 6 0x42405d41f586ca18820eec1f505ae07725cec32f0fdd2e5e0ca81b296ef02bc5ab4b75967a22625b7c5010b12339c5eb40498092227239ac84f0e6a227a5b2c28306951a56427832b104d0dae34a836a962f0e6458b4b5f820206ca59ec803051a1f72550c4e509d6157a396c72d146a05144ac472d827605444a44729872e0e6442c46df95422b2c11f89808d7313ec5c346b394be29a411f895289a71fdc14687d0897b17dc2f644418a0e161424e8c7916390e9626e8cc8860b14b4269411f9a22047c2144129904a0cac400402f805e2cf2093c127109204a444c830508a612f444b41cb8a2e072c6804305912e110440287ae8253049c44c81290b56114c1d2886e82531ebc0938899109204a4092803b0e5231ca094c8490676049439688210e521ff43598b8f06261c4c3038b9710c2141c2ea842f1009049e42486b90e5a1ca42d08c8b060a049c0948b750dbd1ae621e86b889d313a42d5408b810a022c2888cc68c7f03d431f43cd87122d341f683cd09e92d4e0648c488ce30464201448b8ce2122a5a2c52f0bcd2cee2188b1c89db05944e543ab8b9213b41d58d4c962f113c2114aab88c634d248bc7010ba91bde2b785630ad215c437b48e38a0e10c469d471f8e3e1c022f3c5e711c6159c58b48e396ce15842f348cb865e3202449c4fb0ba1222e2ca8c6890eb313c0f28209059120d610881d6856b0ad411a8310901328640b589c68ff30e6462147f197b6108a3f5c1a100d20692111cb9d04451eee24f849b1119110e01b84428a63118c29886e10e3b148c38e47378a223042298c5c30a611cd618c8776816302c41398d568e67063467240498092209a387c70f108d1c9619887248dcf1c2438386d30d821b9c1698bb48e4b0cd4409471f96122e3a38ec49f0a911c3e00988348df72aec4e1826515551bd63f5832f0fe11bbe1108d3e8c871a84321447586320cbc23a46cb8b2a208a363c1251a6d1aee1948bd4898b313c0e784c48d6b13ec69c8c7b0b9d1a3e296844d0bc91a0624e8499119519f62ce85b68caf30746284633887a109c5d28d228c1f0e4466845df93aa05ac51345ab887a109a257c5ff095d134e2c685e4888b081c0dd826f03c9110e0f8860e86cb18cc32b8c56847702c467b868f0139033e076859d019d01261b2889f0902213c0248881088a0c846bf85de80930d9444f8481109e08ec445851306420122191c0891a3a08dc187423b86ca227c143823a84ab0d2c5a7423b8b220d9444f8481109e0c84157844b10ce140c237825511320e5c2c384630b82172c60288930a3e110c37a85ab18ce06fc37d828b0d960c8c11d87dc8887147c28182e1059206fc3628d84873710c42c2870916390d963bb85850b9a120442785cb0b4a134c44c860109f619f434087dd0456147422185cf06ca1c2443a86d3168a224c24e8c3d0a520e6c40144438cfa10d41cf888086cb134c44c84fb0b0a173c38486c309a622642918481109e1a043ee822b0cfa13ec1b28313101a110a340c31b06cb134c44c84fb0b0a174433e83650887222c22384d311321c24366847086cb17342d286010886220421a844706ca2baa33ec86709a622642c28437163a1c2435084fb0d6a19f45b787dc8cfb161421b8b1d0e0e1b0438486cd0902213c2c8867d0b560b84157831f05922ea40df8d85111519f635d84d38902213c26988930baf0abc2e58c048aeb18246b144d387ca1204427848309a61f7418f8d370a2208ac65781bf03aa2cdc445867d0936345440186c70d323422269c4d307ba21d2269c3e510ce10dc2c285070636175c38486a116e1120600987770902227c18c8585055a1a043ee8575113213ec2e88701164a198c36484d30d76304a2bac0130eee120444f85850d021f742888319055a1bbc38487010d9a2c941478803044e0a641f2866305ea0ca45d1806104ae07542ba888a8cc7042c0888c8b110115d614c82270a7214445d1866300c2095c0df82c71a2a125c2ba46ef91fa2c3444587c310cd1a0618c8509043e17443808b250d021b2421e811111011aee24b8b6d04a91ad61cb839511022c9c43a448180260a1c44c84490eee32943ee8315043e1a0434186cd0d42197c36184711116144c67786b5092e12041b28866890313fc03b8247037e12041ac83b911022c9c53c8874877310cc1dc46b596162d9461188668d03087c18a86c90216044421488808cfb14e411382991a2e0962000cb8100022d422bac5110abe153622c83f68a53119c48b451b8b8214a2101c5cb16ed011e101804689af029466244cf8b923012264c58918fd131e2c387f888eb13245f9441d843e1f02209cd7f0bb10fc626e870287df0884387828e864b1ad435d86ef16b6135c17c405380a60c921f1c1bb03d90f862fc8770872717d42fc889685f70cb417d4123812a048a192c04b07d90b8e02f83e285bf2f5c63d8d0885b717e45fa42d18f7612743de428f855a238a12ac88b093e2262112c0c1188d088e11082f2838313f42a6401384460704009832f1716323c1438d8c84470704197859100262d9c2968c8f1b1107060e082230cfa366418c874e8447004c1978591191e0cbc5b3852d112e0f7443941c1865e004c5c58c8f0446089412a843d038108961978013191e2e2c111825516360706112832f0b22004c5b384cf098e) (ReplayFast.packedGroup 6 0x24fe0a8813b127d26c60a789429307254c0a18a3092df280453f81791461255e67b89b889df0b1c12b42e981f20ba2128c24904a213d226fc4df09de0962464c8c912ae25bc0a9897c92af053c0a88ae89193255c53d815b15150f2e27183ca8f2313746b4478f8a8e1e3c3c846ed91921f62199c3330dd923263e384810f91220e6c387d88d27138c69e435786ae0082340c6811a662322019c039006e00cc4d8407b80f6220c44340058762001230dc7ff0656212a03dc49f193500360b98982800f058c0b6816f1495001600380050052184430d83b100f6003434940058c36001201fc03f040e015a6c6cd8503a60fea0eec1b703b9267e17585b68147028c4cf80a1129510e620a843892371e8419787b48147029c051891a9b131ec424f87aa88f311e441a44a5871e0d441fd84a506f118be47e85890c5d07ce0f987cc9b0f0a343ff4d8580820e1c02b4d7f8b462cda48cc0a5015224626b1c0c101c9243e01a890e870300e41c043ab818a0eaa665c36510052a5e0ce8c0095270664600444381fa110a15fc2bf0b0507e65498ab503f22a5a549c1fb03fe2a4a65cc273040e0792007c1fb05aa32e43398675096e193400780d8997f332c172430d861a0082004c2650011264609b8135125d059632b816502c605a44c841138ec61cec089876a8caf195c0b28cbe8caf26544f78185146501e632b807886bf0d7c0104ceb83b61ad22a1c2af0ec633ac2bd8d630eb20cac2a187549ac71d6419787769aaf0d445a54ceb99d21cec196875899d30abc3b14cd988c2183e08480bd0c1d331611384670a2e13d22f3c21f0bcd222e5928b09055a0cbc4454b7996f22e3a612c0c9184927a61c280fb16a100561df80b9071a041466b8cff002a015c00d81d10f29277605f855b07220fb20b2c16519891fae3f58132925b27744bd892d028225124eec9e914aa055c4ee49e9827a05144f443b78d420eda105c03f0416015a067c103019d2e9e1ef83db00ad2e861fd84088f03330c22884530f011d9619a87548db71e343b2832f0eb50a1604a82848ccb0c54332466993ea05ac4cd4665843e142c26d427984f22e9c27a43a9855e0c84675409f8892118204ec09f013a006402681e4805b0ea4016446b88d6160a30fcce91195176e2fe85da856f0adc08e830a859b084410b82cc8017029433486650262187c36d800b011d2e76109820f04a5285e16482b103c9092e05c824b0b67331c66c42e7806a0b9c1bf8ba0881b03d420685b318b11afe35f84708e4b17d4382465987ea0d6450b43658e4a2e743f241f390c20a343f9400983e60d94310808f0012002c32c490d841a0b222b9c57305e9197e08884351219091e283831b086e197c1234d2d851a34b2570cae115d112be2ce84ae8b3317dc2cc85b49aa30e346a7c0b907d9349e1c683ec8773142c1dc4caf835e06c402b46418c821c4a5a0c51704560c7c69b81d50f8632ba1d5c17901e60b5438e8ccb168100b601683aa823f00b408f4537805a14da68dc02d1b1d0dd601683749a2700b46894cdb805a349a639c02d18e5139e01684e691f300b447c447b805a11ea595c02d16552ffe0168bfe880f00b420343a7805a0e9a1cec02d07392d0e0168b42804300b40104057805a015a5c6c4310ed51bd621b843310fd14d629a8d508dcf1bd419a8331102d0eb603883ac8b0f14042c38bd70dce2e325e3c5c7178d069607481a48e3b03cc06c423d8a0a08f2207c039081d110e01384428ddf13e438e45c18b821bba2dec5890b791ad62c286b4987f161c61f49c58166346a0f8c1f119b518562e189c48b7b16f430a4d3f8b8234fa61fc58d187d000e07a80029a9b062c600490d863224326a3c59d0b051c7e38f8b1c9a7710dc58e4d35864233ba68ec17102da2642462c4810f61183e016860e914f229c3cb88c5086622ba453c8a7086e10c43c4449b836e070c24d81de9a370f4c04c4bc3974a155a261ccff010a094466344098b3a1002027c04f009a130a1bbc0950a8a0cec5e14123805a15142d18377092a048c0f183a701d6102268bc4350e752f3e29186c30d4a2f3a684c3950a460f22681c0bd16ad340624e808099ef099c1328aae937326e44d982631391339e4f3814912e1007600d801d0265339605280a9123d1a163428b5b0c121c3421284cb0ba916ee016803d0b75229e3be8435114d197e32f87090ba91bf62cc85f70df914c627c853089b7170426d4b4586622d12670c31304a52d161108b448bcf0c5c2f34bd98a420cdc5ec4cd18daa3482664c4fb0ba933160bf8177140532fe4d5817b130927864f08d47146132de04a83d71a0532b62d08404993b13ec5c64c998bf616c263fc0b318fd0fee1c383fa98ff0e241e983ec98f702cc1c483d3196e0de2634c02300663262633c5e9108d14ce2cb853298cb03140bd8b8088d736542354c578472071232cc65901b10e061c08b7e98a30dfc5a84031842e00c2623c0c517012d2610b8b4898870f4c08c4a1789f2285a611c0ef0449307602d8292982730041fb4c1183262eea604c0bd0365301e06a83f6881f0dfc207490f81ea2d42450c90f114610d4450490f886610dc459446b921e119c235838d06ce0f64679490f87ea11644874bf5818a038a5f9c26705252f6e05e8b5e976b02d4538c10914e12ebe0578b3e9753)) (q (ReplayFast.packedGroup 6 0xb542d48cce8fdb16342ca87ec88db0f8c0f6846d10ad20de2c788369307172c6a9488391062252185c30b1aae0c324a7c9f3133228ec4d88a388fdb164c41946cb8b1a1b2a000c03500011fa63f684350fd124fe4c1893f1ad2253a537ca7f026e25d24fcc0fb13f112b642088710902206a255c4ab095929a6412881d1036244c413494b92961f72515ccc1162606646564a299926348a4a6c19319591b5e44d884d090220922dfcbcf113d14be2df852f043a1b5a26dc52509b513e619a881c88e713e4239486790ce1fca4a5c7c7066a1f0249dc94b129a054409d893a929b28ec09b8962929728a45348145129524f6537894d02a204ec49e494d945605144a6486790ce0cd440c4939893a24e260dcb831a5d2fde18d87d897e3148c5f7c49d0a912f4e24e8878979f200419a88248cbb16146bd4245843e091432e84d1164a1bc2332c3970cca0c541924b85862a35d2192c5630649290e0a28a4294fb29f44b88137148d2dee60d8b2a96df26242da46878d0e36021aec51f093a34e41ae81d906d232da212c32f10390c962b785690ae20c94212471f8b0a1c7a501c4fb0b0a127463c85d0917f10d448947e19062231a2b9c31909f62da45a285158e26181c28a43ad86b21f8445f849719190d561aa83ac85030a645d182811a0e018459b869289b315cc26c4939987a349449c49f59a4a1522092cd3904c6320a01dc125007631ca4f7c4fd179d0c962e183248b0315e42c0460b8c162e6a4ebc88b0e0110b61188c62829b279c53e8135148d052e0a6814b15d5019e1cf8c4d010a019c21649b1814a26c22c4c4350b1113b657a8a2515ae2b241d58a5882c713b40b18a808f772874517818713dd01ee03d88850f76225226fc4df057e094a4cdc89716de22122c0c58108d507461fd81d11b0912c61628252860712cc258805681a7317c181823701a60082276c16314050e3e1c7820a82e303d407b80fd13ad059e0b8816709d905c652581711335058e0b1800713ea05d44f845af8b5e160a50ec17b030227f20b1c16702c6287238ec2d50e39272e5f5802082d7272c50e816b1501018e0318ce696ab03045c044c7893e131a2c4c5891ae128b618c8694929f253c0a28a2c951b2fbc6264251817e09424fcc0f513f12a2605c8a8919fd27e607e89f8941f03e40788a0e84a3130c1288a8997a60f0a501ca3302f2280a0a5c14d151a052c4f54a658a8a331252ec0b9189927fe07989fe83cb08240f24a2389ca0a0a50dcadb02a229d2502c32f0eb12626176898893b327646cc87c9063621324ecc7630e9e0c5c3ba49d1845200820c1c9ab0306280a42bc54f10ad20c6418848110a105264f6898102922a3a4d6c8ef11b723dc09b88da827b296c4c0813d13d923163cf88c50f41268e3b1877300261d624b7c04910862074009887c90af155427a422f92de08bc0b68163149108be4f981671435078e0f18a690152254a0f1c0ab014e258a0f0c27f0a72078c0f0822e907b21242408820853f235442b848110790a7614e829f00ad268619788208e671ccc533498985d6015a489cb850ba61c042688b090dd51d361338c1c89b7088426d43f187e2176234ac4fb168919a64d0874d144605ac4e8465782fe26921bec91304c6099c4da436d86ca1a546654165869e0df41b6400d82ca195c334816f00190b4616887be92f728142efca650bbd25564c489a2924f2fc44934945840e2dea0b2c10b02c918be280862e813f17ec04f493989fe34b2012c0ef004921560778d629023167464c4751896a07421d1c3a31aed152e292854a898b0754262400181ea0002264c58f0991126e0fb849a8883147c220474d82de05cc4c7474b8ea21d34009874a8e67254411f8a5c801329ac4d680a5001110ae5fb8b5508551b166458b270e6511ce36284728dcf1b9c4088855065620ea408c6e7102124ae4958939027605444a24939946605144aa492b92f6295409b8a8891d723ac09c815311dd23ae483813b11d5249e62781ed05620b2224cc85d0932217a36ec92b0dba249c49c815713b1249e0a28141124d07460e88c5c9b0f365c6c3816902de27ca6cbca31140205ec5444bbf81662efa396c72d151a25fc09b8a5899cf03240994a6582e605bc4c9414d829a365c4f1414d829a299264dcc4d033d28165028a8f030a26b2417c437086620ba4c8c2790de524666738a7c91f723ec4c88c9b13bd1dfe27d84fd0efd028e48c80a29b3b053c0a5892e9b3729644f5813d12fd366618a83190fb520264048a7c9b2f054c4f34a6582b229f2004ca6b135a3654502800914c936565398a0505ae29920f2c1bb03c9249609a814b148d1b7636e892b027605444924919815624626c9c15b1291363e28e8258993705244a44a77814a0022504c2d905ae2b524f0ca1f14120b4c50949b984ee1be24c1c93f130629da4a3c9b9128e054452b49b9826e04ec4be492b92562782256c4ad00ad255e4ab89b919362afa6a4cd49064d361e52a81631445276e6888b7c936303cc4ed4323855e0c8a49fc9b1127e25b409b8a449ad3051c0ad8938936304e40a989b09a7b0ad40f6439d846e026a1afc39d06be0d5a186cc85056e0c32699c3ab157533de3a7828d0ea9326e1358aa295d311ec16549db85ae0022495c6dd13b604dc4954a8b8e7629ee3d083190f65) (q (ReplayFast.packedGroup 6 0x2dba08ec459085e059c17a811d02aa09741ee84ad117e2e2418c883e84bb1eec27d8b87095a31dc191870904ba107c43143238b9e17542c282eb8632212a12ec4fb0d421b0c1d988e301020d6403b807b17ca1bb20aac9110666055417582ed063213ec5d38b8710810556698872306662494218411d8522059c2088bdf0b16172c1578d470bae0bd422c842f08420c4c18d8d2b0646042c12e811d02aa0fcc32083350f9a15844308b4109310cd619a858508ea34ec5ea870106522c2430443359046223c3ff8895066a2292210c2910b960abc6a3891308422064431885910be161460f83dd0e0e21846b98d7088430a445ef858b0bae104460b87090e021a8458483b311c60d6403b83f901aa10845ea832906761822210c2910bae172c1578d47182e1c0458484210e1619143bf84758faa11043eb4421911e1f6435d8b8a85eb116417a873500920cce1488409122234c439182eb05da2e9c1c086ad0586242a17ac2910b960abc6a3804882cf10840b38411025e10bc1a3833314f61e943cf87a10a0e0ab40888475065e0bd42b286868667043c22883331495059e22c8411025e0d1c3da816700c223ec2bc44218f321e24217878708421e945c487a68f3301243c3c78908b21e1a3c4c459085e0f743c480cf084231dc3d287b10f5e11043d6478988b20124067c2910b9624440678d308f0f34c43918c0107011d961ac83b28d731dc435c87688cf31d943ac412589f635ec38487010da61b0c5848c8f171e04943ae459390e224e43fa44878b261a3c4394421821e11442108679090e208a3a3c5210a4e233a3a2c4fb0a0e1dea3a1cb5d0e26181c6bd85850f321e2239ec16d0ee116462c884510e7916462c887428e7f16342ca875e8e7b1cf43c345918e7e1d1c2c887448ccb044433244f989f21fda1dcc07707711f7e5eb8c171a760c6c2c287df168222f2405c9eb13c61e823f3c52d0ad62d9a3c1c7730efb1d8c24087588eb70f743b58b890ed107263b38585163a1c0458483051736072238fc77d0f122e243c147198632211c409884b0b0e2112320c291062634ac4938bdf0b160c6c02487190c821f1a38cc2910b9614441158bd517ca27ec19485370e321c4c3038bd710ee21745c4886a8c830c6c3ad87cd0e3e1f020aec87f10ca22443ed839700ee119428587e71a860f74085887302ba190434747e7900216fc588477f8522175c5ef858b0e320f745348b8f0efe350c085815d0fce216c45f88588fcf01dc3e88b890f9d1dfe43387f717121fd238ccb8b16ce14b41ee886c8243321409046099716357c3fd442188a2108219cc10f113616343bf8b170c121c6419c8800884316342c28b1508411dfe45988a31016043c1cb8b2106711d6e5fb889a8e931e6c18d87b289df1444113829909de1cda387c70f11a5160619f85190edd107e2c28d7b0e022c2438486d30e0e13ec1e28c771066107c64783290b0220ac40a835d06322d143f341c983921da239ec7890b0a1cfc5ec875a8b2316146bd870116121c1c3bf8749170e323c39e8c770b211e663be816d0f31217e42c8c7710bd1ede2c7865689971edc1cb85210b4631dc20087b906d2113458c83048847114469087170e261b0c5c18b170846132c1cb88a318ee340445548ad91aa22bc22883970846182438c8487107122962c98c9d16d2159460d8712906716146bd87090d8613ec4528c77115a1fce28f8bee8f7710c444c8861104221244eb8c168e8327ac47845af85220aec2d7473985222f7a191c3230b75195e28f8d6c8bcf179c4d3817302de26322f3c9cf150d164639c8d730e8116064658d73108d15f6465876288630c64424400782c610c43dd800713e115e60b187bb000e05d44994575991e2e2c640883282fb05d43dd41678aea059c0c08175031226520b3c57502ce28cc0be89aa8aeb15d42bc8657145d15e60b48173132d15d60b38a80864734dc191456b8e760cdc3ac456190321fcc5bc885e861b0c34488400f81e2003a234c55b16f510c60b48a1c85f70ab417d441f8b1a16420b6c43116d62d742b083970ad615d420f400f82da003a173c0f505cd119e1bf890e878314242f342918afa16041e084590af211a4233829091eb064460048eb84220b222bcc57d0b0215e4233846908b216c42da8c91176e0f061ee8cf2848b0c5412240b981720f04045452991d623dc474814711e90a4603d85288017002c148439d864e35241578d1f073923ee60088fa93d7043c0868842804b309c01249e193c20b544f549ff826e2572499c9fd126604dc4f849e382221ea20a6cab11412287a09fc14d027e31344f149f9983a2a12482c9f9141e27fc53645bb920a29f21c5c43514890c36698872308120e2c2dd4121861a0484010483780c2326a1c0c3f9094a10220fbc1f7070116462c888368d971b2c02449eb85b22aa2482c9eb120a28d24f5c139029e25224accb4d080105664ac89eb028e05644ef4959948e279c0a08aea924b12e468d491984ba246209fc925027e28d248cc91902ab36744ac815513c531761c683f8989b04e44ef49eb93d6296409f8aea987b0df45608aa504d626ea60ec13712f12f3e5128ab315ae2b244d889d288d711ac1fa8d8308052b3e5678abb138625b43a6c1ff0e9916ce05c85b2929f253c51f4b13959e28fc0a1896694ff) (ReplayFast.packedGroup 6 0x39e1c8820a806f014c230803700a62b240088a0d007a33645668385197628f4066818b177500de0298ac9006e030c51e8087808a00440be8a0c808b014c230403780a6118455b812b12ca18b435780e7159a18ac3288011141a040405a8045072223e410581ef04222a9454a8037038632cc618846f158608e41df8086808b18b43578044825718b435780e70c52192435e862b0ca218740958045808a102a095cacd0722014c5648157002228340958a6b020202f447c817d04162b2c1088a3d154a105454a8439195610ec0e183b1048618ba095c12b0355014e0088a0d007a116c029417d819a062c5f34011802204ce23080418af2014a008c0bd08b62b2c5638ac901ea01045618383083e31944f28a3d0b5a2e040088691075e0ec4510896480832b2c563845b1592240c0c683510082279434b841f147a0e141b58acd12ca11dc1e8815700de05f40b08185138a26ea020c18d01c201046258c42808302f456585ad158e03d422d8ac901c2240c4dd8041147a031420a8c5905c618e40a3868b157a115415e83c508d501060c680bd020a36140f783510082116c563890301920dac4b280230142243c1c28acd19b211dc017838f07a201bc010847b037a0b242798301084e04ca1b5c3bf144106365658ac701ea116c56480bd158a0dfc20f89e50b5a063409689bb1702102c1e3801106d61a9a0c6c0bd15962b1c22d8ac9158a0dfc20f89e50b5a311c51e412d8192063403486c5025916b60b08b56883f240c0608cbb16aa1c8451e818502ae26ec20f89648b2310540a2805d0c7d161e6008a0c895f1d2c3a9416985ca19dc643412b825628340b78aca82570584565817302d205d44dd8a3d158230040668bbb00d204ac17f8be887f30874146854a858317fc39184af0b3a0f942ff82c10b6a2e842d783f88a8b246c19b832d109d0a9e2ae82a68a7f151429f81188b0726d416b8992875b081c1d64579807a27321f7c5c307dd15d627e8a788ac32cb460a87d28aaf16142c68d5a8a6f131c647450b831e34da154c2a91116245a208c59d02690eb66278a16871714242e8415382b6054c4984381820a0fda1bbc31902220e2a112c22d13a105f607a822482c72b64539816f1425001e0b1817d000d052628881488667109442141c98b3a1ce209fc497093a319a08ec4fd0a161f5a029c44900a502e648c813e80a702e416d80b900a611642f88bd1085e0ccc08e81c8866702e4029844708b217bc2d08bd10e0a171c5148135080a348c15e81990712353c2dd41c9824a1d520b3c97b0e7504963ba87590ede1dc4675877281db13bc1934053888e049405c82db08b22f4402985a1080a30040768c5d177105563d6879f03b61e72092c0b908b21c1208ec459088e047205cc0b9024a10f443f4125817204940e483e507ba0fa41f580b908b205540b3842f087a25bc2eb881d10fa216c43488790a0e1f7c2c3870910ee1a845a08b710fa1059e22c81c907d60fa40b3427d8e2209f413c41c9888e072419980b908b210f408e842f10f60ddc2eb896e86ef13ec43e85851af61c243618bd301010cce05c8459085e10f445488c30666231c08ec30d07be0472199c5070b0a110458e88c10e1231dc35086c3116a2dcc67a86ef075a29e20e4c0b9024b10f43b5410f81662ca205cc0b90eea02e42088459021e0fac1ee83e5061a1ddc38f8125089a1d6c3bc4125885e0722087c0b9085e043c1ec86b90eed043e05c842f0eee1ae4208874508b210bc1ed83df18ee0c343c183330b221dcc2c285cf0e022c243b885850aea0494194810f0ea90cce208842f0fda1cf43a1877a861b1c8c4888217061904762ce8d310e4624241c080dd0e720ccc076410f86ee2d8c6b580e9007d02e6223811d08b202e408785370dae0cce39189111a620ccc1c8892513ba0e0416182c513b2353c129453787b60f7c0aa86d6821f02e4208811d08b204bc44f810f08fa0d1c526410f821e04443d14291852216ca27ac29113050afe14882be84a30a4412844cb85222a22261c29110ad126614885ac890f0a444c84279852209e223ac29119a5092e148824a88470a445e144218522130a20fc29119a90f3e1488bc681170a4404543cd85220f3211dc29104750f0e148853684070a44101406f852201ba1d9c291198d0ce614883ce81a30a4406843358522155a191c29119110bd61488c6a85a30a44606428185220f0a0aec2910de5032e14880ca82930a445a34139852213d209ac2910b0502e6148811d08b210bc2e582f501720abc2c185d71a8e162c0a482d1082221943948873089a0a0454787f1027204d40858d3702b90a0614883970b960ca42df82811a861f6c085850b00ee1a743fc42d18e8e0b4422688a3117622e445b84fd090e127436a414985220abc2e585830b16351c2eb83dd112e209444d8891029212743728b790da2200419d835c85a31d1c2f287170d86052643288971136224427e8d0081730bd408e8459085e0ecc19182d107d61ecc14885cb082210bc22883390a7202e4228810f14b62a3c0a48b291802177a168c3350f7a1efc3dc84cb089a0b421d9c2f5023a10bc1ee832318ee0b4422887b285a31d1c43283350f7a1efc16884fd19a10cd608788ad0846225a191c459019d0bd644f811d888e047212ec4fb0101059e02481558b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x158210ec11f03b203dc10e85250a46147c3fa822998ee1fea10ec11f03b203dc10f8077072e047421981110ffa09a417b83b70d050766219839702220c9408e87d709b61f020e5c2210a4a0e5c08885c315561a0c36787c6823f33dc3b8408d83b21ddc291858509f6173408f87670e9e072c2a486e30dc2181c351889306262764157833d0eaa0874046851b0b021cea0e5c497093e072a0ecc11f03b2125c24f8b6d0ed90766291858509f6152437286e30c0e35ec21787670f861afc3b641cb96161db208fc76906c2070408f877504da1dda08fc3610eea07643b9811f04b607643b48523039608a43b7858d09fa12742208081085e1b844028b090fcd08a62c284fd0e9608a43ab8847093a020437286e11ae63572114c52300260c5c501875c839717242d184cf0bae0e3c2a183c10e95047e12d81d90ed2172417a83130b0a0ebc08f83050e2e1c4c361860704ba2c7424b842f16da1e3c2748490823f114c39d843d0b56322c688811f07ea138c0e58a8d04510bd627e8557161a150c38481350d86168c5f8876e84b707043bb41d983821ddc3b4839506c2096c0ec826d97121daa0ecc43d03b1096e2ce825b089a0fc43c5425b8a46096c38b86a507920da4204425b8ec217920ecc59d03ab00b421341c18382166460585f70af211aa0e0c3610ed207040ec87970b1e07541b48d2283b31da41b081c10ee6120c1d784410c66090a0eac4fd093a195c6928a78838307043b7859f0a762e4c39d877303aa113c4f7839b0ee907562cf83f10ed507063b181c10eaa1dbc2c38bd083831dbc12f85c7072a13f42cf853b0a320ca40e0828b19ee1dd43b985850a621db45f28b6d03aa0d6424b8a790dc61a7c30383b5112601d467041c18442170c1ca852309fa07042a586e30dc21a0c34f86d90cc2118c6a5826d0eda0c4c4ec81d90a2e2f940ea849506b20d4417a83b5044a096a1f8c02d0b550d86224809f8ed2027c1b085f507e10d863b9877706c21134229876b0e7620143be43618ee61ddc18287170d861bbc3b6851317c61e0a04fc4490a8e0ebc04f80bd1a4e0fd215bca050ec5048615b812081972f940ea880d06c2201c27880ca8a5717142fd852b102112462d183f507f612422c3c459090d15e622d8040890f32a41c5c3f7180232b21a0cb27191610f411183f701fe1bfa03fc07f068108a611489a8853321ec22887ae84b701d412d414b8166121a0a4c31b071502b629c8d19055e08c42e5851102920a6439b8d0b087e052c0568541826a35fc141415d89d61394059815c8a671c8c295c9110b5e0fda286c4611a060fda0edc57903b5032e2bc80ca844b15e411241218af2048227cc5790c1d0c2e2bc830a895715e425544698af211a2273c579195d034e2bc80d2860715e4181448b8af235e223dc579139511be2bc8988853b15e414e43578af20d5a1afc57906bd11ae2bc8cd888af15e45d340318af200c2091c579024510ee2bc8b48805b15e4016411f8af2047a1e1c57907850dd62bc8374887315e4689441d8af2139a203c57908f50e9e2bc8b2a868315e45ff432b8af2101a0a5c579074d00862bc802080af15e402b411799520d042a385f5024a045c19f8bd510da206c2fb814a822f151c2fa812510821fd440d832b022d0d0628c8341067e0ca42a385f5024a045e2fb887310e221043fa881b055a045a1fcc4ff07f1052e17185930f9d02e605c814a82df05bc4d242f385462dd400842eb8ee60bac44d428f855a0a3c20e82f2884b1fac0d0441f8a8e0f1a20bc07b11910b8e17183c78e4a04921b5c81306321d62171c5f90e09049663b812519520b8c1b58848876310c43b8436b8ffa2234295882106560ab42d084051a4603841b483b083b711ec09a41258dfa31dc1e3836b024a226c4488b270bd632a42868800824b0dac1e38ca9024a223c3b987ff0b2e0c64110832b03b6168430980e1080904961e38ca906d60ab409287fb0ede0cac08b41258b0a0f1c65484fb06d60ab46608a2b0652049418c81171afa2f2a092c49d0b0a0ab42e18755024a1dac28684170a650f1e1b58825104616146548cc114561f94194881d0442197c3ac422d91060632065c22d019608921d8c59703b6122a1c7cce90269032e0658ae886d71bf41b582e310960e3c63b8846871f0b8c4098b270ec6210c21a8ca90d6a076c3f7436b85c621321aec51f093a27d41ae430192ea258c131895c85c715045d84243971a1d9a111c4031b160fd20d5cc61108d0636151801082571adc38b86ea822f13ec2c2831901f7088c2e840f788661992043c78119861e34227878480a71a6c61d403d857a04d201bc4f9110100460088a0d006e2b1c07d8a6b01fa2adc07b89e5018e30440298011141a00f401b8ac701fa2adc66c87231592021c51e8acb082a10a407b89e5158217bc161804597f60ccc3f04037958e011402980bd15920044506803713ca353451e8acb082a10a408b8147028a300455e896503260c3456085ef07ea0efc6148c95063e229c1998830822f014c0088a0d006e27940228d4d08522b2451e8acb082a045c205838507060dfc5668ac3158a0ffc1a883d10e0604ac0c9878d0e720ccc560412b8022161a08bc053002228346a68429147a2b2c3538c010caa18ec0298ac9082a004450681610326045c22b84251581) (ReplayFast.packedGroup 6 0x1f1c129831f08be17bc1b64003808e2ddc0148047180227cc4a18a31127e0b1c1618a37147e0164001806b127608fc0078a4904f60272035c2730df1000e02c8029008e24fc1618a3f058e28dc0fd8c0113e602cc00182d5149209ec04b80190a7a07b2001c00314a501660148047127e0b0c51f82c7146e300452989f314720b5c0fd89431462029c07880350046000c059871104be07c430b860506f60264388801b00da01ac02c4003928628c4053800313e5016601a88ef08ce29441bc8493091a2d4409c838308ee293a001c3c500060f4c5284029808e02c449f82c3016224f409684e309ca038c09b80b1008e236c60080e500521c4413d811505ae02cc04c80591372078c49d80f3018a00d449f8d87058e03640db80ee826f02c449e8047025a038c600813681c700a40ce84e309ca038c09bc3d30805038e0588047127e0b1c0778029033a039407980c5006a058446d80b301c618dc32d81590136059402c81b4825b02c449e88db127e00a4023812d026e05840ce82c701ca03bc01a80c501e602cc07186370cb6056404d805900da01ac0b281b5822a06d449d81e3036f07ec01386310c6a12dc30c864716fe0dec0db83ed075e325c0d68952836f130c39641b5866a25120b2c0f305ae036465e863682b3097c13d81dd022904de09680b111b609f4014412d805202c446d80d705c602c449f802911b60ce417e8c4081af0f5413c815d067102c60148047015e04145cb4029836a01140238029036a0b0c15e82c702b2035c46d816501de24f401389f9025a03f41918411150602c401c837f03c62d42096c137036a011c46d8c0102c200a416380ef004e0b0c49e80d702b2059415e89f9025a1044058412d81f2078c0d6864b081e0c8c4bb40b1857a04b462a80b0836b00a40ac80d7008e117c11780e5018a29bc4fc80f5058624f40da871d12a612dc3238a7f128e06b40f1827308d105960b282c3127906d60ac80d7016606d41038273054d06d606b802908be011c072893d018a08bc537871d0c6218640b2805d026e0b1c07780230c6e19ac16a893b03c61acc64b82e7052a0ebc541854718fd05960fd82c701dd03062bb84048053011c49f88f501820564014827307590306023893f020a02bc0ac820905762d0c0228b3f06f6022c0b080c1018a0b1420685a5187100a6589808b0052050c6998ada82b3056422f80d682b3011c49f8115058624f40ac82d314dd056608a8047127e0b1c07781b7058624f40fd82bd11b6035c4958429082204d41e7858b13f203f417286730cea185c32681f103be30c40e1825f08ca14140ac812d103a0124190841b06ca2c420acc93b047e0c02096c55d079e180206bcaf5008e1cb44bf8143002a0b1c1618a9f15ae23d451282d515ae07ec08280af01c203140bc871d199a13b431b865b0ca606cc2f780d719722acc0f88c310936097c11c82a5160d04564ff8a6281df297c09b895a81cb24d409b8a0081af064415a836d012a088a060c97902862b92045c93502862852023c6dd08be366a022c0af03222d7a021c48f14ad00a649a8963128625d41d58966804b132c21082490501005e2a8808b07760942000c017004a2b9c0228a190002279c077840b0d5218a4629402595ce011450c800113ce03040778383070a0dfc56f8aef15c602e427c8ad1005200940724029808a286448582d703762ab200bcae7008a286400089e7018203bc485872101ae308c1c1838506fe09a4313816115be2bbc5718477096e0f4442a81bb155a0b6416b8add15a2052c27c8808802b011450c801502f62bb200ac0451432031400a804514323164573401595ce18c431e8015138e00a456f8383008a005c50c4029808a286406281cb12e201740148aeb028a045420a8aec8053116c0994015808a28640628133020a017c00a8043014202944b88abd074e00a456f838d077e335c614801b16da0d9a014c133020a0e9c57786370cf618c40228a1900522ab40968ae307120cac56882d7008d04b62428164805304cc05e8105008a286401a890b007e081c1c48ae3069e05943018483036a079c13a826f0502108200ac05f008a286407a86350c4618c40628133017a041401a8cb104be005455e83a715de07f454d820d00ae0e341c48adf15c600a41a7816503ee180c2418aad036a079a00ac045143203d43118133017a041401a84d7155a039c5778385040207f46598c6915362b7c00a897080cf02d40338c24800304cc000845b07e9005e6328aec80030114201838706a204cc485800112e202d41f983bf19ae30a45cc83670446006400b851707860f32000c04515da2b9c50c83f315d60004523817b0b2100060998105008a100c05e8d8503de0fcc5738a19025a088c20289c71aaa0f6405080011b1a0e1440384f915dd011609982f508b62bac05e8aed0216105421482f702b230040c9830d15ba17bc02242f788b6042c5758aed082a301c4f38c0103262b742f78bfb19161b6a17ac17d148d09b666f879484d30dfc1c18ae306a22b7a12dc2bd064508762a38d2683970efc030416598b2316c0b241bb86a20f4423b81e9091e06ec5d2813880eb01d46c88a1a823b047c0888433023a0e5c10e83150f82072c5ba8d05066215bc2b185690ae228420e5c11f043a0c543eb87c105e2276418981cb0bea)) (q (ReplayFast.packedGroup 6 0x2fa419f80b702aa010c0b2c30f18be05da021c01102c2000459c818f0e9e1d641208d95008625a40b2895e82ef02dc15782c902822a8424b883509461ddc3ac8b790edd05562e58199018e0c3c62f832309e608dc550847906ad050605f8c6e80632db40188be4826f0c9c00040cf856e1dda03dc6790eed00161c18004805700ac3d782c1019e00ac3d783410f5204dc226807a826f033c3d8858d026e0d043d481410f661614601810b013a1ecc39d80cf06821ea42eb8d370f5a1d24305414180560a1c3d741378e7600ac3d783410f5210d409b40cf8f6a00ac16d87ae80f70f743d3402b80f61ec42ce80cf0e0200ac3d984fb02aa05042ea415580560552067c02b019e05561a087a91a2e1eca067c07b0f6200ac3d984fb06821ea40aa87a7170e1ed42fb8b230bde033c1a1415580f61ec42ce86990dfa31dc20087b5080a1eb41b4864f092e16c422c8c1280f700ac0aa870100f62c9426887090d861ecc27d83410f5205dc3d0873b1516027421a84d9065214643f987ac82ef00ac0aa870100f605a615783ce82ab1ecc2c284fb06821ea468b85ce80f71ed42c685210a8e1694015860106821ea45848699191e1a3c19487a718ee1eb424e84890f6e0da42018b4b118a04cc0aa817d183100ae224852b0056112403d85f5118900ae01584490751058e224807a80572ecc1a08b7d0e761ea4612816302d2112c3d28433089200ac1fa8cef0f3636245e0807712f9058e2e28163082105a61a08321025d058e2bd82bb0bf616d20acc43d0b4207520a0c739151504de14387b2822717fc08985b88187116c0d78159020a0504061845f12fd030e0ac8137018a31643188629020a030c22f892e826f05640808105026e1cea0a0c9791252050439d415982b205ec22f898082b3040422f8936827b0d246178ca704ee144411d4137926a0504491412d913610dc4314127828a0504497411582ee275207cc4dd144502ae22e813c80cf34dc5ea80ab031e2ed40338be8815702ac07c8127022a117c2dc411584a608ac09380bd05720454184412781f202ac2e581271a821042093c2530156010415c84610b96126207cc253045635940558c7504220e4425f859b0e7102ae096815904561ce42bd8309061e058c09b8be90652162c12c84f704a606fc6b28d8f194a0f2c63a8601002202ac68181690c020bc454780f900922a3c5b48451024e06760208426824f21f4263887681f3226409382988157180400081ff05e208e405580f9033a225c3938861110a1cac306829506b6199c4cd8689086e0c720cec22b0af60c24194858b033a2da4024419d8e26181c0ce888910ba221c2c28d3b0ed9067638b86cd098e1cc444d872f05d2128468a41698f6a1eac3d785370f6104de1158d65194a04da0b2c9b104ca24dc0a7875482c708ac39c857b061e0c240968d65194a058c09bc18f026d058e0ac8be904561ce42bd8309065204b46b28ca518ea30043008d0302c601243d587af187e1ec20aecd2b189d05665ce8bed045635940968ca5026f1804099412d8b421e44096822b055e0c3c19f813715262ef45f441378f2217b422f8136829b206c435886d10e20b7c3fa41378f2217b4096822b1aca04dc22c825318ea0abc187833f0d6206fc12c814d177e05640e784c50aa6105a0a9c66902a625520acc73b0eaa179c4c383e10ee61db429285a70b5211ca0a6c7910bda04b4115813708b20cfc63a8d8f055e0c3c4ed8c3709620d9c1fe41378f2212f2096c5f317c104763a68998822b29c4187411387d60fa423740f184861dd2077c2bb0269039620882bd07ed036619782ad0b2a0aa204fc199044501ee03d809f0bb2143c2ee8321165e315443080d9082621ea06cc8490fae091407b811d16462264293852d111a31dc437407b8bb2138c2d585c518aa2cbc2ec84dd0996027c28785dd06260c845e280d90a562ecc15e83cf180a25bc25d807b01c601dc219897c81c70124290883f1aea206206cc09f0bb2143c2ee831306422cbc62a87cd0f921f440ec8c55090e14ac37640d38f2a0fd204fc0d30bba315418983210e9e1d8c10f809f0eee14846388758813f034c2f0809e81a717642878770813f2cbc3b387770e0a027a05bc2a3023e0042059c84913422262058c0b1014a2582058c9b701522472053c32f0c3d016617e8058813b202c0894025816e009200bc0bf002d025e26a8324812b13c40ae4059860e034a023c24b0995010e2c189c080730d8c1818b1e806b27840a640298e1e2342007cad515e616a457c4003800601841df83f4800700e40018029008e2a5c4f98035001e28c449f82c3147e03e41638a3703f6250c0538161004606b432586770c220b9416b8a3904f6294c2018385008631ea01cc029001e28c40238003127e0b0c51f80f9058e28dc0fd82bd1286029c0b08023149205a407c88ef05aa27cc1918a5114a600e4628400f8006011c01488f5032a003c51d80591982088a02cc059015e0654524836d17f60c8469b82a307ba0e7202cc0af11ea065452480590852295404a8ca900d501b6226833280d701ac40e400f808e00a405788f50006065452480590852295440e800f012a32a4035c81b089a209a02cc9f3020a0b5416c8a3f14722d0c6988c36801f00a4001819514920a2c4a187e504c628e46278a37047e) (q (ReplayFast.packedGroup 6 0xca41b68545014612b4016806c81471b2c1ae8123108d01ae2fd80750bfa116404a8cef0626026441e8c550dda012429088130f06028c690802d12de01ac07b83d91031028e409821f0092148438b8713170619fc016896f02221bc430a881907320f6425640998092212c41188950a4235d462a87d8812b01d42fd8049013217f444a8521194a1bb404a8782813301d42fe883d00ea02642fd80490a42116432c4099908a120440f409590962e14411407180ea1802027c3bf1aa100b62bc8b1b04460d042bc802d0852062c099402d88b22c6c68880951826117c0ce802d073e11642148a5d08be2c6c68880950332065c40280cd0872067403884e3009e17f42ae8d1b03c213cc2038375038e1a4c0de8327124d013e58d8375009d025e4ec8136812b312c6788402805b1674016404f87ea1e5469381cd009e11fa046c5d30baa15942b384cd0d0a0be2044c15f0c860ee203ac459071617d403a8169072617e422c8159024a213441285c70eea17ac2d08ca9195a348c1fb83cf07ea2004094838706a2046412d84070d9e146429d8683013e064c1fc893f011a1f6a03ac5f900ea02240ac887a811317e403a80a310c2022404a81691092025c2fa812510de161459d8701013213442b78d8107c1028e2fc8075011202540b48849012e17d4092886f0b0a0e7c43d8b95110a118c04c83b10ba1026638485c119521ff204bc5070a12140443087d70f86221203ac5f90bea0254092816908b2171c03a87630b4232b469183f707ea0f3c01e8b9f070e046420385190a76027c0c9893f0996023662283b280eb022404a80970bf217d4092807508b2148c04c81c10ece0e7c3b585e10119026627d81250b0a171c18c85a11952348c1fb83f50ba200f408c80ef0e121c0428c83750d9a1b0c5928329013e11c41478377019621da04bc5f90bea025409280890b0a05a422c8813104213ec1b58ca91a460fd41e787e502320aac60780fa812b11641c540898bee05a42fa88230bf2116404a8089071621c44318395112a148c44d84fb109632a43ff861b0ee60bac09686f707dd02262fb85f9104617d444d816910960254438839f10fa02240158399112a148c04b81110ee5025e425889b112a13ec3b982eb086a025c1f78ca90ffd0226156844f065a022204ac5f50bf204940b48cc10b0e0d0a044cb310ee5001e003802a80eb1da408b886e80df30d461b8b4280b3047c37a81f280a30aec208404b95ea099c4e94047808e29244ba814315b5011e023896b028e2502023c15b1485010e4018b8b0ff61f942ca8b670a5a31dc3fa403983a600e402b403387f6100a017c055009a0b3402b843b11d5009e612815280030abc1e7802f0066010c1578027061e000437f85cb180a053a021c5cb004e0cd4157830f169e0004089853506961bfc09c80d101f2010c04c8d0e806700bc1578027061e037c5a7402f855e009c1878b4f0b96130c01781990806175c5d2402f8b96009c2aa855d0a9e0abc5a78001029610740218b64804f009c118834b000210740138cdd17f6009c2798041084e2d4c1fb4027855e2eac2d18235046221d4115823709d6139410d80010226151c2e58b91005e048426585db07ba0f942bc841d19f207bc0048051041e085c65a855f173e117c01980490096011c464802700b216fc01b8867086a2e240a64059814601bc03a805880df299c4d2873314c229d44a8805b04ca3644636405993d225ca028c2af00122fec5c88235046221d4115821b059206fc111818b008f011c02580751b2225aa025c75501e2255a023c5bf00f6219c123894a805f139427582af00960b242e58047022600041158231028200bc1838b911756168c02085db07ca107449f81d30eaa03c43b687750ede1dcc16f8758805f13ac2728193017a100c017845f0abd012e27584e50002044c65182ef042e157c22f81130002139417782af196a0b8418383291756168c115823707ca0224020893f00921db43b78c330ee5000608982af00a2012c03780ad046e08c45d585a3012a03a405c83071a1e10b455084c10002041c0848059074633e40cf40018456000205cc0e9055e2eac2d182310456012c089812101b62fa41648105028202e206dc0e90b46012c0288109187226fc05ccaa109820e8c6ac4095815a01bc06d81070212040c11880950171036e0878bfb015a2fa406d83411891043e5ee80ad855e0c3c5a7806f015a037e0c78132815b0954157830f00de014408985cb0a7234ac6878099015a043c07f80de821f02b429c82cb0206037e06882830846100a068c069138a100a056c539161e124c087855b05050266157830f169e172c13881b9166e128c2d181d701a202b2037c04b055e172c2a7855d0ab2155406f810702060b3c1ee8165061e130c03781671a5602642a04167989e2ff40a741658206014411582350462079467e8bfd0ce1055611b8020829f2e94201411382260bb406fc0df17d1044e20e84b9022502e605c81668087082410282c88013084c4864001855e0cec19f80010eaa010c0cd816480030abc164833b028200440ae8be902c200040aa830f16722a4c0c7819b120a00240a78969126e257c4d8892082ab0abc164815d02c2172c00084e509d60c1c02385bb017a327c0ca8579179e051c6c94043855e0b2419d814102ba) (ReplayFast.packedGroup 6 0xa343e4404d80560364026813106760ca4016809f07b2048c1ed83df107e211c04b851f0af213ec038846f0cfa125c2a486e30dc21a7c5848b8b02a6214204fc5790676025c22f83f5013e1d8c071804f127d0366026802b01b20cec02940d9826203a403881c90689013606c81310062042c10f84ff01b20bc41948521005a032c07b804d0732036c2b640f7805a032c29083d9013203dc03d410b81be0366098802b030a148419483c1014f1f1c17880db01b2029c0a6810b19161f420c2c2f1012e01c422c80e30eee00b4440859d080a06641bb4081828202020a9c76507e900960a9802481d3151c074404f8a8e013a009c547002500e601c802480030004012417784da009205bc547016d05be6b3802482d3151c179416785820092076c0ed00490596277802482c711b4012415f853a00920adccdf00490566254802482af080c0124151883a00920a4cba3004901c62a38070827f156401241298aaa0092090c54f004904462a382a28167157401240a387ca0092046c3dd0049020e1f5802480870a6c012403b806e0b040464037806e04fc40140378146010c2f08329007600dc3aa85e10106252c18d88bf011a0f743fa404381461d5404185e10ffe1f042c2814916c2010a051c0a3011b02cc3aa808317aa1f0418d8131100600ec3fb88bf0fea08a4059803b0fee1d5404180250262200c3f2843502520232059c131004a0ca4059875501ab020c28a8042811b2f540e4808c816704c4401408d82821f12044c1870241016601e84de804b00940988898804b1dc402c88210b2a0cdc0ac8451004a10d45fc4059811a00ac3b882af0b9610440a8808d0b960abc2088071026606a42bc83f506b20fdc06a8159004a10d402c886f0fae0f6418d808910c10236424815702b200943b8843508620444046870109a22c9405984d882af00ac0ab80598056056c1e2877102b2009421a857900b2088a0adc07502b2009444c8b8910c22e543b88885086a2f220acc02d10f5055e1e3886e82ab0d441de4103855e0b22068c0d1027101be081806e82a712cc20e4151863e049c0a5414f944a2c140bd8a58829b10d43a74131826204e20a5c133028f0004038402f805e267a03fc1e90511008628e843f00fe00820a2c07319b5044e5b6878e821b1c3461540d7825a035c0868d4502d204363ff80d7005604b4089884b021a01b4516883a821b0434110852505f61ba45ad80650e1a0c6466488fd086e23343e188b08227035c1a1813881af1ffc06b854700e204e44a6813281af04b408986c716822f5419488230092035c43e8589110d044e4258113113a1a5406b4141847204b62a3812c827f0cfc09c413b85660ac4203835106bd04e603a85ee826f10d4414413180ea0344099412d80e208b2094c5851af634346b841278a162f5208ac4e109e2095c07140f994b60454513405793ee06144ce403380c210a423080bd19fe2e641c0830d010a006c69b83f5071a1e5402b8b6d0966085407380330e0a337438d834506da30f457a87ef01f2043e240810e817302e46cd40e981d20632092c3f5081236143a883fa824306140b740f581ea29da08fc5b509f216c208bca2500b3016457a819308c101661948015802a29640c58460802b17bc00a84608027004c02c4029802600a2076c01301d9044e00982ea821f004c3f44107802620ba07ec0131a9103ee009868081f3004c45340f180262282074c013175901c6009807081c7004c19340df80261f6a04cc01310c9024600988248107004c400408180261f8a03dc0130ee901b6009883880d7004c407406580262352029c0131099013600988728063004c44f40258026225a00bc013105900560168191021606bc0d88af513a6245458283f700d60fd41c68031002a0294050801112fe005c012848b049a01941df880712b100560c889d300be058400a8090806311340368d43006d005600986250d16188409880eb122a0fd41c688f903de2c1457a806b0bc6042c03d85330322274c0b08455083200c412d83ff0646005418582bf0556276404c8a9f0b7a315a018c6ab0d1a2c0448a8af502162d2c57e8c0506fe014c1b7840b069a03f4040804d012e026427c82c3168600c438c8ae080cb004c041824f00ca352206dc01313b1035e009889a81a3253403a8bd10e0a1684694840517722f9a066c0cd11d2051446c40cd8276054446b40cb802621fa05cc12713be055c4a440ad91e6051446e40778eb21f1c18d88bf00ee0f6440d40778eb220643e38435185a1c24350807711c5028e18f80008133004c23e829e812f004c04b409581ae09f2003c1a1000d020615a8155062101ee03d8d43019d01ae48a83290bde14cc024404d95b2290420a8ad68027004c0b1403380aa01341f6401380260c8422c83a90742112c0358bb307ea2a4c019406b8026116469a40138bf601d404a85fd08b233bc1898099107a315437684ff00d6028c38b86c30092004c056813f010102b62fd8075095a01242fe8459012a33bc189809900d6004c41e8c550dda13fc365802d12de11341cc80ad0fde0a8c297828d120102b62fd8075095a0124016896f089a02542fe845919de0c4c04c883d18aa1bb427f806b01461c5c36186a5002602b407185751a12125c24e8369035502b65ca8094814701240098d21191e)))) (q (q (ReplayFast.packedGroup 6 0xbf41f18956802f05840048239024e05940b7834506da0f8c54e89c9157e255c052800a802b172c08a40138852015c06584330131000e00480030322004604682228007000c007c4290012059c098892b011a012402b80f1089a032a004c00f08b2004c0048015002e0044030806d01ca01c2008c017002a00240098011001e1164038800502c2067c0d182c30cfa03fc02683f5081204941ef84a4802f004400482bd002a004c007845907ea0f64027806d082201c200ac45f001d00260098011001e116403a8015020a00140388161036216742008d310e72031c022801907ea04945cf8073004204ec0048d84802b003c22c80130a5200440028017002a067a00bc013001e116449f806107ea0f6402740138022003c22c8075005a004c60080ff02c20fd403880150b3a072420484e109e215fc0318019002e0b1c161867d074e095a00bc02f04b202fc6c2401581fe01c402880528027003c6988070802315340074007868a001a007c5790a1a04cc007859d023d003e007801102fa312a008c00f002206c458785a30af210142eb83f507ee03740228097080208744fd81448023003c2d181b1035e15e407385e90bae025c625817d032600541fa83f706e2013c01f80ad00b1003e009817d0326003c0088d431a7900460d781b1001e039c59b801302fa03ac2bc8045012e0fd41c6803f002233ec0e8803307ae0e9412b401197d614741df822504ad003e009817d01d615e40c98015008a00b40088097001e27ec00b807308f500460338d430076044461e400f802615e40c98015006a04e402281af012e0fd41c684e7006e00441d3829700520db4007403782720a2c1be827f0fde120406b4035832604e402281af005a328c037827f187a035c01b810f0fdd004e0d881af005a05842bc8013186e328c5a18011006a04e4201822307b20f4c6b08c3d01ae00dc3f78481002e024201ac57900ee088a009c1610af2004c0c7804d026203042018d37068a2e94111857907b20dcc53280d2802706c40d7802d0af2100c1c484e703de01e41e283d906e60f4c0d38a21006a081c59b820b00220fd43ca81d108fe025c142803b0026012a01ac161006a005c57a89d3022e25fc56b8ab3194203cc13581f480f315e4111406d819a26b2035cd4301d900c603d809f010201ac226876900620232035c06b00da175c3b7406d810201ac01881670e7e019c3a785090ee616141788527173631f45b583130ece33a45ca84c90ed901ae040803102ce268a018c03100d601b409981b1061900c603c802d006101e60e4806d8102027c03d8079005611440b6852100da019c39f874f0bca1c5c2b587730ece155c2238b59047a1db2040c1310eed01e6098804900da058404f806700f613ec0358521009a02dc68c83130ee6161467185571126113438487070da61b043ac87690cda048c3b7406d82621e0a035c07500e203dc3b1877700f6033c3ac857d0b2a0ab438b87150d86129c69880e105ba0b8433e849704b901960168c20805301e40408065005201b40358b79092e2db407d407980f2021c06b8776810f1b9c0a087ed19021c5c36980870ae61e4c257875516f2125c089408782821fbc3e5884719da214c5bc40798dce20ec40b87ed0ae61d7a02bc435086e216a00bc107026e005a018c12f0009008e0188092801b28fc08e8a3a800f001c22d800d0056029c0d3400d82c2001604e8023001a00ac02b800502f605fc60481011325008e0438005801a2f6c0158057000a0034011817908be2bda011c45f144d0016002800d0056117c07c4005801a02241688b77000a02ac4964005801a15e422f8057001a022416880af0366030c02e802301722ebc5bb817119ba04f40158ad9002227b4513814f012a07fc0548079000a119c36f8afb02aa2bfa05cc00d08be2c0a02bc00d08be296c0068cdd1a5223e4043809d00ae00aa043c09d0af20034057842b16ee011404482d101a2100c1e980b9010d027622f800c811319bc04485cb0b9200ac3a0800d005602740c0817f02f6239c02288e0813b003401588ed030e0624472804511bd02262e585c90b8e00ac3b58777013a1144478400d808200ac0448c13001902260448c010082029e20183d30445022602083f6806300c4044898b02e627f2049c09302d5027e016876a80cf0c7c0a3831f0266049c0338ba9017604145f44067863e019c09940939a3a060a03bc0770212302403b8109017a02340b0841f031e013469b8345044e0f6c1958b430e3502465128b01156603d44e9407780ee04ca03fc2ff000101de04683db07be11bc03840538b3a10242db805307ea2e7c1ec8457096a1e52029c59d081216dc1fa8119094a0f9c2554031811205d40c489848033006406d80df006202445e680528033025c03880e301b61164026802b013e01dc3b1802d08120fd442183f70b3a2e7c21a8907003101de03b80a70fb901de10f80770eee209c331802d0d9222045ad8435021901de2908d75005a01dc40e40198a7e076c09a80ef0032024c119807f1a81027e026809f06da044427d80db01c62ae459e8cf7168a035204fc111009a1fbc04f80db06da038c55c404d805604c406c804d068a03a407bc1c900e103a6157803b0b960444194816900220a343e38c810e26181c01684d30822053432e812c813f) (ReplayFast.packedGroup 4 0x1c058896d13862aec00082c5186e0bbc5a18a9903de1bec11f800a800329144b6805d138602c40b0800916262b3c0238193011603cc5fa86350c46023c12f80010689001e08281610012007c4a189991476016c0108b13001a07fc02382930326097c4a78007189e040a010ca3b057630dc2588b4301b6008451c401f8286258c48f805f003e0aec61b84b11686036c4ae80219a3e099401d401f82c2002458981ff17e60a4c023825f04ca0d144ae815d0205005e0828009002a04c4009815108be0004021811701c2001a00ac013000604140d88015002e00640048131058e0b0c00f812705420854010819302b6100c1fd83f48043069c070845f022d007e00480e3068a0db411c815f13922b4c4ba8aaf153a0dec050844315e10066004806a802f0024222803f02b22cd4599814901f9005616182bd058e00240988013000605840fc8015007a168c00b80e305e2347c01d801901fa064c0108d6f03d607b40ad8055003e0d9c1fa402183f2253c0108a0b15462ad40798bf505ae32fa010c021005208fc48f826512b900a64d782651521008667281310f8e1f74014826500422a42014c9b3131e0b5c4de402180be09941308aa712ba281c47f80f3018a2fd431b86310c6a194c30c863d0c46071403e811b1876140c69f812a8033)) (q (ReplayFast.packedGroup 3 0x484051808302ce00b40d283f5000a00741a984f5029500160bb80390f29000e015800300020fdc60080c900460194000400380020fdc0648065068e0fdc0008c0100560bfc0168026800315e41fb85790002000c05a81050012028c67f8151010a073c1fa801b02ee00943ca4003800a00240008133027e028c0418cff024204a45cc8291106e15dc07f840103a20fd2000c0090146001400480030002001c005819f01c202cc08b400b8002003a003c001001e000449f82c3057a0b1c03680030012067c07080ff022e30141fa813f02ee054400c835302c60862000c00302c20024082801302ce04c40d88015002e) (q (ReplayFast.packedGroup 1 0x324001802d011a04cc04180a3024204a40038005032e01a404d842508060d540ab4007800200240cc807f018211d2002c009000600040998129027e) (ReplayFast.packedGroup 0 0x62000c2bc800102fa0024008400382620104000800907ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17998 : (runProg 6 (evenMask 217) (s17998,get4 s17998 0) p17998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h91 h96 h104 h106 h107 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s17998 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5245 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),Z7198,(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u111 111),(R Z3312 u96 96)⟩,⟨⟨Z270,(R (R Z5631 u32 32) u96 96),Z270,Z270⟩,⟨Z1177,(R Z7458 u111 111),Z1177,Z1177⟩,(R Z2611 u122 122),Z3593⟩,⟨⟨(R u68 Z577 68),(R Z6481 u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,(R (R Z7845 u64 64) u108 108),Z1481,Z1481⟩,(R u53 Z2758 53),Z3873⟩,⟨⟨Z721,(R (R Z6882 u64 64) u111 111),Z721,Z721⟩,(R u4 Z1828 4),(R u121 Z2943 121),(R Z4851 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R Z7284 u108 108) u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2318,Z3385⟩,⟨⟨(R u4 Z335 4),Z5655,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),(R (R Z7565 u64 64) u111 111),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2678,Z3675⟩,⟨⟨Z639,(R Z6730 u64 64),Z639,Z639⟩,(R u90 Z1533 90),(R u53 Z2808 53),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R Z754 u111 111),Z6935,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u117 Z1907 117),(R u121 (R u107 Z3037 107) 121),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5510 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z7352 u64 64),Z1090,Z1090⟩,(R u112 Z2377 112),Z3452⟩,⟨⟨(R u1 Z389 1),Z5831,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1325 90),(R Z7659 u64 64),(R u90 Z1325 90),(R u90 Z1325 90)⟩,Z2716,Z3756⟩,⟨⟨Z659,Z6770,Z659,Z659⟩,Z1599,(R u117 Z2846 117),(R Z4746 u78 78)⟩,⟨⟨(R Z885 u26 26),(R Z6991 u64 64),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u104 Z1965 104),(R u57 (R u53 Z3122 53) 57),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5594 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,Z7414,Z1132,Z1132⟩,(R u112 (R (R Z2503 u108 108) u111 111) 112),Z3536⟩,⟨⟨Z493,Z6068,Z493,Z493⟩,⟨Z1394,Z7750,Z1394,Z1394⟩,(R u117 Z2739 117),Z3826⟩,⟨⟨Z705,Z6819,Z705,Z705⟩,(R u106 Z1746 106),(R u57 Z2914 57),(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z944,Z7078,Z944,Z944⟩,(R u104 Z2066 104),Z3211,Z5171⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5255,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z7226 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3337⟩,⟨⟨(R Z279 u78 78),(R (R Z5641 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,(R Z7483 u111 111),Z1181,Z1181⟩,Z2635,Z3599⟩,⟨⟨(R u68 Z589 68),Z6564,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1495,(R u53 Z2762 53),Z3877⟩,⟨⟨Z725,Z6907,Z725,Z725⟩,(R u104 (R u68 Z1851 68) 104),(R u57 Z2951 57),(R Z4880 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5446 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z7295,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2344 u105 105) u111 111),Z3413⟩,⟨⟨(R u4 Z346 4),Z5686,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R Z7587 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2698,Z3726⟩,⟨⟨Z645,(R Z6743 u108 108),Z645,Z645⟩,Z1553,(R u53 Z2818 53),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨Z758,Z6942,Z758,Z758⟩,(R u117 Z1914 117),Z3072,(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5517 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,Z7366,Z1105,Z1105⟩,(R u112 (R u106 Z2386 106) 112),Z3470⟩,⟨⟨(R u65 Z418 65),Z5855,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z7684 u64 64),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,(R u53 Z2722 53),Z3776⟩,⟨⟨Z663,(R Z6778 u64 64),Z663,Z663⟩,(R Z1603 u96 96),(R (R Z2880 u40 40) u64 64),(R Z4750 u78 78)⟩,⟨⟨(R u90 Z895 90),Z7005,(R u90 Z895 90),(R u90 Z895 90)⟩,(R Z1998 u40 40),(R u121 (R u117 Z3148 117) 121),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5600 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1138,Z7430,Z1138,Z1138⟩,(R u121 (R u117 Z2544 117) 121),Z3547⟩,⟨⟨(R u107 Z526 107),Z6236,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1420 u26 26) u32 32),Z7764,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R u117 Z2744 117),Z3830⟩,⟨⟨Z709,(R Z6838 u64 64),Z709,Z709⟩,Z1765,(R u57 Z2920 57),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z967 u91 91),(R Z7167 u111 111),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u112 (R u104 Z2073 104) 112),(R Z3234 u64 64),(R Z5214 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5311,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R Z7245 u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2295,Z3353⟩,⟨⟨Z303,(R (R Z5645 u32 32) u96 96),Z303,Z303⟩,⟨Z1205,Z7497,Z1205,Z1205⟩,Z2660,Z3637⟩,⟨⟨Z609,(R Z6652 u64 64),Z609,Z609⟩,Z1499,(R u117 Z2783 117),Z3881⟩,⟨⟨Z736,(R Z6914 u111 111),Z736,Z736⟩,(R u104 (R u68 Z1863 68) 104),(R u57 Z3003 57),(R Z4891 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5487 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z7303,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2356,Z3424⟩,⟨⟨(R u68 Z366 68),Z5706,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7604 u64 64),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2704,Z3733⟩,⟨⟨(R Z649 u78 78),Z6749,(R Z649 u78 78),(R Z649 u78 78)⟩,Z1568,(R u53 Z2822 53),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R u112 Z793 112),Z6964,(R u112 Z793 112),(R u112 Z793 112)⟩,Z1942,(R (R Z3099 u108 108) u122 122),(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5565,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,Z7379,Z1118,Z1118⟩,Z2417,Z3493⟩,⟨⟨(R u65 Z430 65),Z5866,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z7696 u64 64),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,(R u53 Z2728 53),Z3787⟩,⟨⟨Z667,Z6784,Z667,Z667⟩,(R u65 Z1689 65),(R u104 Z2895 104),(R Z4765 u78 78)⟩,⟨⟨Z903,(R Z7031 u111 111),Z903,Z903⟩,(R u104 Z2009 104),(R Z3180 u64 64),(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5605 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,(R Z7441 u111 111),Z1160,Z1160⟩,Z2581,Z3579⟩,⟨⟨(R u4 Z551 4),(R Z6284 u111 111),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R Z7787 u108 108),Z1447,Z1447⟩,(R u117 Z2750 117),Z3839⟩,⟨⟨Z713,(R Z6847 u64 64),Z713,Z713⟩,(R u107 Z1799 107),(R u57 Z2927 57),(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z973 4),Z7179,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u57 Z2102 57),(R Z3261 u111 111),Z5232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,(R Z7256 u64 64),Z1018,Z1018⟩,Z2308,Z3373⟩,⟨⟨Z329,(R (R Z5649 u32 32) u96 96),Z329,Z329⟩,⟨Z1212,Z7527,Z1212,Z1212⟩,Z2667,Z3647⟩,⟨⟨Z623,Z6716,Z623,Z623⟩,Z1510,(R u117 Z2787 117),Z3885⟩,⟨⟨Z743,Z6928,Z743,Z743⟩,(R u53 Z1885 53),(R u121 Z3026 121),(R Z4902 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5506 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z7328,Z1076,Z1076⟩,(R (R Z2370 u42 42) u48 48),Z3430⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z5748,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u90 Z1316 90),Z7643,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2710,Z3739⟩,⟨⟨Z655,Z6764,Z655,Z655⟩,Z1573,(R u117 Z2836 117),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u65 Z840 65),Z6978,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1949,(R (R Z3104 u108 108) u122 122),Z5010⟩⟩,⟨⟨⟨Z175,(R (R Z5587 u32 32) u96 96),Z175,Z175⟩,⟨Z1126,(R Z7394 u64 64),Z1126,Z1126⟩,(R u112 (R u104 Z2494 104) 112),Z3503⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z5972,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1358,(R (R Z7731 u64 64) u111 111),Z1358,Z1358⟩,(R u53 Z2735 53),Z3803⟩,⟨⟨Z671,(R Z6792 u64 64),Z671,Z671⟩,Z1712,(R u104 Z2902 104),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨Z917,Z7053,Z917,Z917⟩,(R u112 (R u104 Z2058 104) 112),(R Z3205 u122 122),(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨Z249,(R (R Z5627 u32 32) u96 96),Z249,Z249⟩,⟨Z1169,(R Z7450 u111 111),Z1169,Z1169⟩,Z2602,Z3585⟩,⟨⟨(R u4 Z563 4),(R Z6348 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,(R Z7796 u64 64),Z1472,Z1472⟩,(R u53 Z2754 53),Z3861⟩,⟨⟨Z717,(R Z6874 u108 108),Z717,Z717⟩,Z1814,(R u121 Z2936 121),(R Z4838 u78 78)⟩,⟨⟨(R u4 Z982 4),Z7191,(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R u112 Z3298 112),(R (R Z5241 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5246 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z990 4),(R Z7199 u111 111),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R u107 (R Z2237 u105 105) 107) u108 108) u111 111),Z3319⟩,⟨⟨(R Z275 u78 78),(R (R Z5638 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,Z7470,Z1178,Z1178⟩,Z2613,Z3594⟩,⟨⟨(R u68 Z580 68),(R Z6492 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1484,(R (R (R Z7847 u64 64) u108 108) u111 111),Z1484,Z1484⟩,(R u53 Z2759 53),Z3874⟩,⟨⟨Z722,Z6901,Z722,Z722⟩,(R u4 Z1833 4),(R (R u121 (R Z2945 u105 105) 121) u122 122),(R Z4856 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),(R Z7287 u111 111),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2319,Z3386⟩,⟨⟨(R u4 Z339 4),Z5661,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1230 u96 96),Z7574,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2693,Z3680⟩,⟨⟨Z640,Z6731,Z640,Z640⟩,Z1535,(R u53 Z2809 53),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R Z755 u111 111),Z6936,(R Z755 u111 111),(R Z755 u111 111)⟩,(R u117 Z1909 117),(R u121 (R u107 Z3039 107) 121),Z4977⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z5513 u32 32) u96 96),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1093,Z7353,Z1093,Z1093⟩,(R u106 Z2379 106),Z3455⟩,⟨⟨(R u1 Z392 1),Z5834,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1326 90),(R Z7666 u64 64),(R u90 Z1326 90),(R u90 Z1326 90)⟩,Z2717,Z3757⟩,⟨⟨Z660,Z6775,Z660,Z660⟩,(R (R Z1600 u91 91) u96 96),(R u117 Z2847 117),(R Z4747 u78 78)⟩,⟨⟨(R Z888 u26 26),Z6997,(R Z888 u26 26),(R Z888 u26 26)⟩,(R u104 Z1966 104),(R u57 (R u53 Z3123 53) 57),Z5065⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5595 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z7419,Z1134,Z1134⟩,(R u57 (R u53 Z2512 53) 57),Z3540⟩,⟨⟨Z514,(R Z6168 u64 64),Z514,Z514⟩,⟨Z1403,(R Z7753 u64 64),Z1403,Z1403⟩,(R u117 Z2740 117),Z3827⟩,⟨⟨Z706,Z6825,Z706,Z706⟩,(R u106 Z1752 106),(R u57 Z2916 57),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z956,(R Z7081 u64 64),Z956,Z956⟩,(R u104 Z2068 104),Z3230,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5266,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),Z7234,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2264 u42 42) u43 43) u48 48),Z3341⟩,⟨⟨(R Z280 u78 78),(R (R Z5642 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z7484,Z1182,Z1182⟩,Z2639,Z3613⟩,⟨⟨Z599,(R Z6568 u64 64),Z599,Z599⟩,Z1496,(R u53 Z2763 53),Z3878⟩,⟨⟨Z732,Z6908,Z732,Z732⟩,(R u68 Z1854 68),Z2999,(R Z4881 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5449 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z7296,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2346 u105 105),Z3417⟩,⟨⟨(R u4 Z351 4),Z5700,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z7593,Z1235,Z1235⟩,Z2700,Z3727⟩,⟨⟨(R Z646 u78 78),Z6744,(R Z646 u78 78),(R Z646 u78 78)⟩,Z1564,(R u53 Z2819 53),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R Z780 u48 48),(R Z6943 u111 111),(R Z780 u48 48),(R Z780 u48 48)⟩,(R u117 Z1917 117),(R Z3074 u64 64),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5518 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R Z7367 u111 111),Z1108,Z1108⟩,(R u106 Z2391 106),Z3471⟩,⟨⟨(R u65 Z421 65),Z5860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z7686 u64 64) u111 111),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,(R u53 Z2724 53),Z3778⟩,⟨⟨Z664,Z6781,Z664,Z664⟩,(R (R Z1604 u91 91) u96 96),(R Z2881 u64 64),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨Z897,(R Z7006 u111 111),Z897,Z897⟩,(R Z2001 u40 40),(R u121 (R u117 Z3149 117) 121),Z5112⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5602 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R Z7433 u64 64),Z1146,Z1146⟩,(R u121 (R u117 Z2550 117) 121),Z3550⟩,⟨⟨(R u107 Z532 107),Z6256,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u90 Z1435 90),(R Z7765 u64 64),(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R u117 Z2745 117),Z3833⟩,⟨⟨Z710,Z6839,Z710,Z710⟩,(R Z1787 u43 43),(R u57 Z2921 57),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z968 u91 91),(R Z7169 u64 64),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u112 (R u104 Z2076 104) 112),Z3237,(R Z5219 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z7247 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2296,Z3355⟩,⟨⟨Z321,(R (R Z5646 u32 32) u96 96),Z321,Z321⟩,⟨(R Z1207 u32 32),Z7508,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2661,Z3641⟩,⟨⟨Z615,(R (R Z6688 u64 64) u108 108),Z615,Z615⟩,Z1500,(R u117 Z2784 117),Z3882⟩,⟨⟨Z737,(R Z6916 u64 64),Z737,Z737⟩,Z1871,(R u57 Z3010 57),(R Z4895 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5500 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z7304 u111 111),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2357,Z3425⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z5730,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7629 u64 64),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2705,Z3735⟩,⟨⟨(R Z650 u78 78),Z6755,(R Z650 u78 78),(R Z650 u78 78)⟩,Z1569,(R u117 Z2833 117),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6967,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R Z1945 u40 40),(R Z3100 u122 122),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5574,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R Z7388 u108 108),Z1123,Z1123⟩,Z2421,Z3495⟩,⟨⟨(R Z436 u105 105),Z5868,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1346,Z7701,Z1346,Z1346⟩,(R u53 Z2729 53),Z3789⟩,⟨⟨Z668,Z6789,Z668,Z668⟩,(R u65 Z1692 65),(R u104 Z2897 104),(R Z4767 u78 78)⟩,⟨⟨(R u90 Z905 90),(R Z7033 u64 64),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u104 Z2010 104),(R Z3181 u64 64),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5606 u32 32) u96 96),Z225,Z225⟩,⟨Z1161,(R Z7443 u64 64),Z1161,Z1161⟩,Z2582,Z3581⟩,⟨⟨(R u4 Z554 4),(R Z6292 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,(R (R Z7790 u64 64) u108 108),Z1469,Z1469⟩,(R u117 Z2751 117),Z3854⟩,⟨⟨Z714,(R Z6851 u108 108),Z714,Z714⟩,(R u107 Z1802 107),(R u57 Z2928 57),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z976 4),Z7184,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u106 Z2180 106),(R Z3263 u111 111),(R (R Z5235 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z7261,Z1023,Z1023⟩,Z2310,Z3375⟩,⟨⟨Z330,(R (R Z5650 u32 32) u96 96),Z330,Z330⟩,⟨Z1215,(R Z7530 u64 64),Z1215,Z1215⟩,Z2668,Z3651⟩,⟨⟨Z625,Z6719,Z625,Z625⟩,Z1520,(R u117 Z2788 117),Z3886⟩,⟨⟨Z745,(R Z6929 u111 111),Z745,Z745⟩,(R u117 Z1900 117),(R u121 Z3027 121),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5507 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,Z7339,Z1077,Z1077⟩,(R (R Z2371 u42 42) u48 48),Z3441⟩,⟨⟨(R u68 Z377 68),Z5750,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1317 90),Z7648,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2713,Z3741⟩,⟨⟨Z656,Z6767,Z656,Z656⟩,Z1593,(R u117 Z2843 117),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z6981 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 Z1954 104),Z3105,Z5049⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5590 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R (R Z7396 u64 64) u111 111),Z1127,Z1127⟩,(R u112 (R u104 Z2495 104) 112),Z3505⟩,⟨⟨(R u90 Z469 90),Z6016,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1363,Z7737,Z1363,Z1363⟩,(R u53 Z2736 53),Z3806⟩,⟨⟨Z672,Z6802,Z672,Z672⟩,Z1724,(R u104 Z2904 104),(R (R Z4805 u78 78) u91 91)⟩,⟨⟨Z935,Z7064,Z935,Z935⟩,(R u112 (R u104 Z2061 104) 112),(R Z3206 u122 122),(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨Z250,(R (R Z5628 u32 32) u96 96),Z250,Z250⟩,⟨Z1172,Z7451,Z1172,Z1172⟩,Z2605,Z3586⟩,⟨⟨(R u4 Z564 4),(R Z6400 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,(R (R Z7816 u64 64) u111 111),Z1473,Z1473⟩,(R u53 Z2755 53),Z3862⟩,⟨⟨Z718,(R Z6878 u111 111),Z718,Z718⟩,Z1818,(R u121 Z2938 121),(R Z4845 u78 78)⟩,⟨⟨(R u4 Z984 4),Z7192,(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R u112 Z3302 112),(R (R Z5242 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5250,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R Z7201 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u111 111),Z3325⟩,⟨⟨(R Z276 u78 78),(R (R Z5639 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,(R Z7479 u108 108),Z1179,Z1179⟩,Z2623,Z3595⟩,⟨⟨(R u68 Z583 68),Z6544,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R (R Z7850 u64 64) u111 111),Z1485,Z1485⟩,(R u53 Z2760 53),Z3875⟩,⟨⟨Z723,Z6902,Z723,Z723⟩,(R u4 Z1838 4),(R u57 Z2947 57),(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R Z7289 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2320,Z3390⟩,⟨⟨(R u4 Z340 4),Z5662,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),(R Z7577 u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2694,Z3684⟩,⟨⟨Z641,Z6732,Z641,Z641⟩,(R u90 Z1544 90),(R u53 Z2810 53),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R Z756 u111 111),Z6937,(R Z756 u111 111),(R Z756 u111 111)⟩,(R u117 Z1911 117),Z3052,(R (R Z4979 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5515 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1100,Z7358,Z1100,Z1100⟩,(R u106 Z2380 106),Z3456⟩,⟨⟨(R u1 Z398 1),Z5835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1328 90),(R Z7672 u64 64),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2718,Z3763⟩,⟨⟨Z661,(R Z6776 u111 111),Z661,Z661⟩,(R (R Z1601 u91 91) u96 96),(R u117 Z2848 117),(R Z4748 u78 78)⟩,⟨⟨(R Z890 u26 26),(R Z6998 u111 111),(R Z890 u26 26),(R Z890 u26 26)⟩,Z1977,(R u121 (R u117 Z3136 117) 121),Z5070⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5596 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z7422 u64 64),Z1135,Z1135⟩,(R u57 (R u53 Z2518 53) 57),Z3545⟩,⟨⟨(R Z515 u43 43),Z6172,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z7759 u108 108),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,(R u117 Z2741 117),Z3828⟩,⟨⟨Z707,(R Z6828 u64 64),Z707,Z707⟩,(R u106 Z1755 106),(R u57 Z2917 57),(R Z4818 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z7117 u64 64),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u112 (R u104 Z2070 104) 112),(R Z3232 u64 64),(R (R (R Z5209 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5286,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z7237 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2267 u43 43) u48 48),Z3351⟩,⟨⟨Z301,(R (R Z5643 u32 32) u96 96),Z301,Z301⟩,⟨Z1186,(R Z7485 u64 64),Z1186,Z1186⟩,Z2645,Z3620⟩,⟨⟨Z602,(R Z6600 u64 64),Z602,Z602⟩,Z1497,(R u117 Z2780 117),Z3879⟩,⟨⟨Z733,(R Z6912 u108 108),Z733,Z733⟩,(R u104 (R u68 Z1857 68) 104),(R u57 Z3000 57),(R Z4882 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5452 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z7297,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R Z2347 u105 105) u111 111),Z3420⟩,⟨⟨(R u68 Z361 68),Z5701,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z7596 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2701,Z3729⟩,⟨⟨(R Z647 u78 78),(R Z6745 u111 111),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1565,(R u53 Z2820 53),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z6945 u64 64),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,Z1919,Z3085,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5519 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R Z7369 u64 64),Z1114,Z1114⟩,Z2415,Z3489⟩,⟨⟨(R u65 Z424 65),Z5861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z7687 u64 64),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u53 Z2725 53),Z3780⟩,⟨⟨Z665,Z6782,Z665,Z665⟩,Z1659,(R (R Z2883 u40 40) u64 64),(R Z4754 u78 78)⟩,⟨⟨(R u90 Z899 90),(R Z7008 u64 64),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u104 Z2004 104),Z3158,(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5603 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z7439 u108 108),Z1151,Z1151⟩,(R u121 (R u117 Z2551 117) 121),Z3574⟩,⟨⟨(R Z540 u91 91),Z6260,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u90 Z1436 90),(R (R Z7767 u64 64) u111 111),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u117 Z2747 117),Z3835⟩,⟨⟨Z711,Z6844,Z711,Z711⟩,(R Z1789 u43 43),(R u57 Z2922 57),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z969 u91 91),(R (R Z7171 u64 64) u111 111),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u104 Z2079 104),(R Z3258 u111 111),(R Z5220 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5419 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z7253,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2299,Z3357⟩,⟨⟨Z327,(R (R Z5647 u32 32) u96 96),Z327,Z327⟩,⟨(R Z1208 u32 32),(R Z7511 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2665,Z3642⟩,⟨⟨Z621,(R Z6700 u64 64),Z621,Z621⟩,Z1508,(R u117 Z2785 117),Z3883⟩,⟨⟨Z739,Z6917,Z739,Z739⟩,(R u53 Z1874 53),(R u57 Z3012 57),(R Z4898 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5501 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z7306 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2358,Z3427⟩,⟨⟨(R u68 Z371 68),Z5731,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z7639,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2707,Z3737⟩,⟨⟨Z653,Z6760,Z653,Z653⟩,Z1571,(R u117 Z2834 117),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z811,(R Z6970 u64 64),Z811,Z811⟩,(R Z1947 u40 40),(R (R Z3101 u108 108) u122 122),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5585,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R Z7392 u111 111),Z1124,Z1124⟩,(R (R Z2423 u43 43) u48 48),Z3498⟩,⟨⟨Z440,Z5872,Z440,Z440⟩,⟨Z1347,(R Z7704 u64 64),Z1347,Z1347⟩,(R u53 Z2731 53),Z3792⟩,⟨⟨Z669,(R Z6790 u111 111),Z669,Z669⟩,(R u65 Z1698 65),(R u104 Z2899 104),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨(R u90 Z908 90),(R (R Z7035 u64 64) u111 111),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u104 Z2013 104),(R Z3182 u64 64),(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R Z5607 u32 32) u96 96),Z228,Z228⟩,⟨Z1162,Z7444,Z1162,Z1162⟩,Z2585,Z3582⟩,⟨⟨(R u4 Z555 4),Z6312,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,(R Z7793 u64 64),Z1470,Z1470⟩,(R u117 Z2752 117),Z3859⟩,⟨⟨Z715,Z6852,Z715,Z715⟩,(R u107 Z1805 107),(R u57 Z2929 57),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z978 4),(R Z7185 u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R u112 Z3293 112),(R (R Z5236 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R Z7262 u111 111),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2313,Z3376⟩,⟨⟨Z332,(R (R Z5651 u32 32) u96 96),Z332,Z332⟩,⟨Z1221,Z7535,Z1221,Z1221⟩,Z2671,Z3671⟩,⟨⟨Z637,Z6721,Z637,Z637⟩,(R (R Z1521 u26 26) u32 32),(R u117 Z2789 117),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨Z748,(R Z6931 u64 64),Z748,Z748⟩,(R u117 Z1903 117),(R u121 (R u107 Z3028 107) 121),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5508 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z7342 u64 64),Z1087,Z1087⟩,(R u112 (R u106 Z2375 106) 112),Z3443⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z5825,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u90 Z1320 90),(R Z7651 u64 64),(R u90 Z1320 90),(R u90 Z1320 90)⟩,Z2714,Z3749⟩,⟨⟨Z657,Z6768,Z657,Z657⟩,Z1594,(R u117 Z2844 117),(R Z4740 u78 78)⟩,⟨⟨Z859,Z6988,Z859,Z859⟩,(R u104 Z1962 104),(R u57 (R u53 Z3110 53) 57),Z5052⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5592 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,Z7402,Z1128,Z1128⟩,(R u112 Z2496 112),Z3527⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z6028 u64 64),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1364,(R Z7740 u64 64),Z1364,Z1364⟩,(R u117 Z2737 117),Z3809⟩,⟨⟨Z677,Z6814,Z677,Z677⟩,(R Z1734 u42 42),(R u104 Z2905 104),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨Z938,(R Z7065 u111 111),Z938,Z938⟩,(R u112 (R u104 Z2064 104) 112),(R Z3207 u122 122),(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨Z251,(R (R Z5629 u32 32) u96 96),Z251,Z251⟩,⟨Z1175,(R Z7452 u64 64),Z1175,Z1175⟩,(R Z2607 u122 122),Z3589⟩,⟨⟨(R u4 Z566 4),Z6412,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1475,(R Z7829 u64 64),Z1475,Z1475⟩,(R u53 Z2756 53),Z3866⟩,⟨⟨Z719,Z6879,Z719,Z719⟩,(R u4 Z1822 4),(R u121 Z2939 121),(R Z4846 u78 78)⟩,⟨⟨(R u4 Z986 4),Z7193,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R (R u106 Z2188 106) u108 108) u122 122),(R u112 Z3304 112),(R (R Z5243 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5252,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),Z7223,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R u107 (R Z2239 u105 105) 107) u108 108),Z3331⟩,⟨⟨Z277,(R (R Z5640 u32 32) u96 96),Z277,Z277⟩,⟨Z1180,(R (R Z7480 u108 108) u111 111),Z1180,Z1180⟩,Z2634,Z3596⟩,⟨⟨(R u68 Z586 68),Z6556,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,(R Z7851 u64 64),Z1487,Z1487⟩,(R u53 Z2761 53),Z3876⟩,⟨⟨Z724,Z6906,Z724,Z724⟩,(R u68 Z1848 68),(R u57 Z2948 57),(R Z4879 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z7291 u64 64) u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2342 u105 105) u111 111),Z3412⟩,⟨⟨(R u4 Z345 4),Z5684,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1233 u96 96),Z7584,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2697,Z3725⟩,⟨⟨Z644,Z6733,Z644,Z644⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2817 53),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R Z757 u111 111),(R Z6941 u108 108),(R Z757 u111 111),(R Z757 u111 111)⟩,(R u117 Z1913 117),Z3068,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5516 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R Z7361 u64 64),Z1101,Z1101⟩,(R u112 (R u106 Z2385 106) 112),Z3469⟩,⟨⟨(R u65 Z415 65),Z5836,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1331 90),(R (R Z7681 u64 64) u108 108),(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u53 Z2721 53),Z3775⟩,⟨⟨Z662,Z6777,Z662,Z662⟩,(R (R Z1602 u91 91) u96 96),Z2859,(R Z4749 u78 78)⟩,⟨⟨(R u90 Z892 90),(R Z7000 u64 64),(R u90 Z892 90),(R u90 Z892 90)⟩,Z1995,(R u121 (R u117 Z3142 117) 121),(R (R (R Z5089 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5597 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,Z7425,Z1137,Z1137⟩,(R u121 (R u117 Z2538 117) 121),Z3546⟩,⟨⟨(R Z517 u43 43),Z6200,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1419 u32 32),(R (R Z7762 u64 64) u108 108),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u117 Z2743 117),Z3829⟩,⟨⟨Z708,Z6835,Z708,Z708⟩,Z1761,(R u57 Z2918 57),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨Z966,(R Z7136 u64 64),Z966,Z966⟩,(R u112 (R u104 Z2071 104) 112),(R Z3233 u64 64),(R Z5210 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z7243 u108 108),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2268 u42 42) u48 48),Z3352⟩,⟨⟨Z302,(R (R Z5644 u32 32) u96 96),Z302,Z302⟩,⟨(R Z1204 u32 32),(R (R Z7487 u64 64) u111 111),(R Z1204 u32 32),(R Z1204 u32 32)⟩,Z2649,Z3635⟩,⟨⟨Z603,(R Z6626 u64 64),Z603,Z603⟩,Z1498,(R u117 Z2781 117),Z3880⟩,⟨⟨Z734,Z6913,Z734,Z734⟩,(R u68 Z1860 68),(R u57 Z3001 57),(R Z4889 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5486 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z7298,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2348,Z3422⟩,⟨⟨(R u68 Z365 68),Z5705,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z7601,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2703,Z3732⟩,⟨⟨(R Z648 u78 78),(R Z6747 u64 64),(R Z648 u78 78),(R Z648 u78 78)⟩,Z1566,(R u53 Z2821 53),(R (R Z4457 u32 32) u96 96)⟩,⟨⟨(R u112 Z791 112),Z6955,(R u112 Z791 112),(R u112 Z791 112)⟩,Z1924,Z3087,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5520 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,Z7373,Z1116,Z1116⟩,Z2416,Z3491⟩,⟨⟨(R u65 Z427 65),Z5864,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z7693,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,(R u53 Z2726 53),Z3784⟩,⟨⟨Z666,Z6783,Z666,Z666⟩,(R u1 Z1663 1),(R u104 Z2893 104),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨(R u90 Z901 90),(R (R Z7028 u108 108) u111 111),(R u90 Z901 90),(R u90 Z901 90)⟩,(R u104 Z2007 104),(R Z3179 u64 64),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5604 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,Z7440,Z1156,Z1156⟩,Z2560,Z3575⟩,⟨⟨(R u4 Z548 4),Z6280,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7768 u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u117 Z2748 117),Z3837⟩,⟨⟨Z712,Z6846,Z712,Z712⟩,(R Z1790 u43 43),(R u57 Z2926 57),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨Z970,Z7173,Z970,Z970⟩,(R u57 Z2100 57),(R Z3260 u111 111),(R (R Z5222 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5428 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z7254 u111 111),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2302,Z3359⟩,⟨⟨Z328,(R (R Z5648 u32 32) u96 96),Z328,Z328⟩,⟨Z1209,Z7518,Z1209,Z1209⟩,Z2666,Z3645⟩,⟨⟨Z622,(R Z6710 u64 64),Z622,Z622⟩,Z1509,(R u117 Z2786 117),Z3884⟩,⟨⟨Z742,Z6923,Z742,Z742⟩,(R u53 Z1879 53),(R u57 Z3014 57),(R Z4901 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5502 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),Z7316,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2368,Z3428⟩,⟨⟨(R u68 Z372 68),Z5745,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z7642 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2709,Z3738⟩,⟨⟨Z654,(R Z6763 u64 64),Z654,Z654⟩,Z1572,(R u117 Z2835 117),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z6972,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1948 u40 40),(R (R Z3102 u108 108) u122 122),Z5000⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5586,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,Z7393,Z1125,Z1125⟩,(R (R Z2424 u43 43) u48 48),Z3501⟩,⟨⟨(R Z462 u42 42),Z5968,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1349,(R Z7729 u64 64),Z1349,Z1349⟩,(R u53 Z2732 53),Z3801⟩,⟨⟨Z670,Z6791,Z670,Z670⟩,(R Z1706 u105 105),(R u104 Z2901 104),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z913,Z7042,Z913,Z913⟩,(R Z2029 u111 111),Z3183,(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨Z248,(R (R Z5626 u32 32) u96 96),Z248,Z248⟩,⟨Z1163,Z7449,Z1163,Z1163⟩,Z2598,Z3583⟩,⟨⟨(R u4 Z561 4),Z6336,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,(R (R Z7795 u64 64) u111 111),Z1471,Z1471⟩,Z2753,Z3860⟩,⟨⟨Z716,Z6865,Z716,Z716⟩,(R u107 Z1808 107),(R u121 Z2935 121),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z980 4),(R Z7187 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R u112 Z3296 112),(R (R Z5239 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z7264 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2316,Z3382⟩,⟨⟨Z333,(R (R Z5652 u32 32) u96 96),Z333,Z333⟩,⟨Z1224,(R Z7563 u64 64),Z1224,Z1224⟩,Z2677,Z3672⟩,⟨⟨Z638,Z6727,Z638,Z638⟩,(R u90 Z1531 90),(R u53 Z2807 53),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z753 u111 111),Z6934,(R Z753 u111 111),(R Z753 u111 111)⟩,(R u117 Z1905 117),(R u121 Z3036 121),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5509 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z7349,Z1088,Z1088⟩,(R u112 Z2376 112),Z3445⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z5827,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u90 Z1322 90),Z7656,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2715,Z3750⟩,⟨⟨Z658,Z6769,Z658,Z658⟩,Z1595,(R u117 Z2845 117),(R Z4743 u78 78)⟩,⟨⟨Z864,(R Z6989 u111 111),Z864,Z864⟩,(R u104 Z1963 104),(R u57 (R u53 Z3116 53) 57),Z5054⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5593 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,Z7407,Z1129,Z1129⟩,(R u112 (R u104 Z2500 104) 112),Z3531⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z6040,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1367,(R Z7747 u64 64),Z1367,Z1367⟩,(R u117 Z2738 117),Z3823⟩,⟨⟨Z678,(R Z6817 u64 64),Z678,Z678⟩,(R u106 Z1743 106),Z2907,(R (R Z4810 u78 78) u91 91)⟩,⟨⟨Z941,(R Z7067 u64 64),Z941,Z941⟩,(R u112 (R u104 Z2065 104) 112),(R Z3209 u122 122),Z5169⟩⟩,⟨⟨⟨Z264,(R (R Z5630 u32 32) u96 96),Z264,Z264⟩,⟨Z1176,Z7457,Z1176,Z1176⟩,(R Z2608 u122 122),Z3591⟩,⟨⟨(R u68 Z574 68),Z6433,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,(R (R Z7831 u64 64) u111 111),Z1476,Z1476⟩,(R u53 Z2757 53),Z3868⟩,⟨⟨Z720,(R Z6880 u64 64),Z720,Z720⟩,(R u4 Z1827 4),(R u121 Z2941 121),(R Z4847 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z7197 u108 108),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u107 Z2235 107),(R u112 Z3307 112),(R (R Z5244 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17998 ok17998)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s35711 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 6124994650483552600078) (lf 90117)) (node (lf 2617548835) (lf 119855828041818) (lf 990906279579484216) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 102262098051124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 138003474448404) (lf 909387) (lf 909387))) (node (node (lf 1253521) (lf 8925904924) (lf 846773496901402644) (lf 1253521)) (node (lf 3959791659) (lf 981880382318559260) (lf 3959791659) (lf 3959791659)) (node (lf 1071978771065159878) (lf 119855089664054) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007219) (lf 138003474546720) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 837765192095219719) (lf 990888685379911706) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 8456503324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 981896877409255500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 16845865028) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416458905) (lf 8456159237) (lf 846773497975144484) (lf 12416458905)) (node (lf 103916399648923) (lf 94566456721452) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 8456634464) (lf 1827031) (lf 1827031)) (node (lf 3457325) (lf 7010402336126691033100) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3359079) (lf 846773496498749454) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 8926494816) (lf 972886383780364358) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 117654187327540) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 1022425977131155478) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 8926265372) (lf 999902481302142996) (lf 10403029131)) (node (lf 11068532859376786292772) (lf 8456142876) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912656949392) (lf 8456732726) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564565) (lf 124809335046180) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 95666438111278) (lf 846768000148488224) (lf 12013707411)) (node (lf 1466419) (lf 783720901618548780) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 116556554829908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 127555966140515) (lf 3260681) (lf 3260681))) (node (node (lf 14698111115) (lf 102263507779642) (lf 8560081975002093977638) (lf 14698111115)) (node (lf 1432213954964701238) (lf 95665028251694) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1859779) (lf 666609717308719116) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 8559955859918876213260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155205) (lf 3482023) (lf 8191327224318187470862) (lf 1155205)) (node (lf 127004935774371) (lf 126451354222597) (lf 8191291221909447508030) (lf 127004935774371)) (node (lf 44535388921869) (lf 125352647884852) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 138001327013914) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 783720902088310828) (lf 846764700942467094) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 102261024309276) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 963872582355566650) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023641) (lf 103365904982064) (lf 2023641) (lf 2023641))) (node (node (lf 954846693886673028) (lf 6442876933) (lf 8191183119025716002848) (lf 954846693886673028)) (node (lf 11363716797751741530148) (lf 837764097147093036) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564368537) (lf 117655261151318) (lf 14564368537) (lf 14564368537)) (node (lf 3326229) (lf 124809065988164) (lf 3326229) (lf 3326229))) (node (node (lf 10805764239) (lf 1035940073407561804) (lf 1044956070969933862) (lf 10805764239)) (node (lf 1548449) (lf 954858786970566702) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 1022435872064864268) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 990883186882166796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598021) (lf 3473789) (lf 846764700808249364) (lf 598021)) (node (lf 3825606697) (lf 9060728956) (lf 8560262142076933308496) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 981896874993221686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 1022418281220735008) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222795) (lf 1026915281966759980) (lf 999902481436360726) (lf 11745222795)) (node (lf 25841409253391) (lf 981902372551442460) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109332) (lf 1035930176393625658) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1024123) (lf 1022421581366280248) (lf 1024123) (lf 1024123))) (node (node (lf 2214797335) (lf 8456142855) (lf 972865486348386336) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 981879283209945132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 1026940569324912730) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 1044959922079203408) (lf 3211553) (lf 3211553))) (node (node (lf 855771900466610318) (lf 117656670437462) (lf 7969930285327948841008) (lf 855771900466610318)) (node (lf 97926681115941660810297348) (lf 1026916381008625710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 1044959917650018318) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260753) (lf 1044938477039058956) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3277151) (lf 6493974567954688507918) (lf 155655)) (node (lf 11476983971) (lf 119855693938778) (lf 999920075904106552) (lf 11476983971)) (node (lf 5973286983) (lf 981896874993221684) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 1022401787874983958) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 9060139036) (lf 990888684977258516) (lf 1646745)) (node (lf 12550774955) (lf 95665967710236) (lf 12550774955) (lf 12550774955)) (node (lf 1071978771065127054) (lf 7516979254) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023603) (lf 1130531060557086752) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 954858787440328750) (lf 1044938477978583066) (lf 11879456909)) (node (lf 62125695688745) (lf 125352782102556) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 1026932873548824652) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 124808529936464) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 918836583665713157) (lf 8560118002699601379364) (lf 1269787)) (node (lf 9224227824150620029082) (lf 963865983540690990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287299617) (lf 125352647983204) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457327) (lf 5534689831825006821388) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3211625) (lf 936852086116188174) (lf 1204363)) (node (lf 774711505958748292) (lf 8456503303) (lf 120960239239248) (lf 774711505958748292)) (node (lf 6107521091) (lf 117656200593460) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 124809334931478) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 125353386082332) (lf 8560145015501272629268) (lf 13624270987)) (node (lf 97318390292621) (lf 117653515976732) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 918836586081779770) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 1022413883576811558) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 3624304645) (lf 6789194540624220913696) (lf 14161207443)) (node (lf 3691405347) (lf 94566321913900) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348761) (lf 1035944470044786772) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 1022431477373730878) (lf 3244301) (lf 3244301))) (node (node (lf 981886983751221386) (lf 102263507877946) (lf 855787294433984550) (lf 981886983751221386)) (node (lf 12819325103) (lf 8043618181331607306286) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 1022405085738827788) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277113) (lf 990876589812301836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3424627) (lf 6051207677487115059220) (lf 188423)) (node (lf 8486285992611741450374) (lf 126452763689062) (lf 1044956072580546622) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 126452293746740) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 1022431474957811738) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 94566925910060) (lf 7305658333195195957270) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 102263037575196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623764) (lf 8486484160886587736122) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577667257) (lf 1130507971886301232) (lf 16577667257) (lf 16577667257))) (node (node (lf 10256632912558071889926) (lf 125353251864628) (lf 936852087324147744) (lf 10256632912558071889926)) (node (lf 31339772796967) (lf 918828890305691692) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844703002698) (lf 1026938371241181270) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 127558583386180) (lf 3277079) (lf 3277079))) (node (node (lf 14966595727) (lf 112159112544332) (lf 855787295105073200) (lf 14966595727)) (node (lf 1450145) (lf 963865986091106350) (lf 1450145) (lf 1450145)) (node (lf 108203214782563297027211302) (lf 1022405085873045518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293509) (lf 7969786150348663422988) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335897) (lf 3383707) (lf 8560009907512451268628) (lf 335897)) (node (lf 11879653543) (lf 918828887084204060) (lf 1044957174105440350) (lf 11879653543)) (node (lf 14966989003) (lf 116554675683382) (lf 14966989003) (lf 14966989003)) (node (lf 958547) (lf 138001327063072) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 94565516541957) (lf 7674737329858134196246) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 117655261069340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232775721043) (lf 102263038017594) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056411) (lf 1130517868027969592) (lf 2056411) (lf 2056411))) (node (node (lf 3825410069) (lf 112159112134710) (lf 990900780410650656) (lf 3825410069)) (node (lf 1515689) (lf 981879285223211052) (lf 1515689) (lf 1515689)) (node (lf 14832845012) (lf 1035947769384976474) (lf 14832845012) (lf 14832845012)) (node (lf 3195173) (lf 1022439175700070488) (lf 3195173) (lf 3195173))) (node (node (lf 999903581619536014) (lf 117656670568534) (lf 999920075367235632) (lf 999903581619536014)) (node (lf 56630687899719) (lf 95665968250926) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257893) (lf 1022408384810631188) (lf 15638257893) (lf 15638257893)) (node (lf 3473749) (lf 120955674853388) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 7674566188674247294990) (lf 548875)) (node (lf 1351717) (lf 126450683084805) (lf 936853188714823742) (lf 1351717)) (node (lf 7047028805) (lf 963886874261880884) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 1022408384944848918) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 102263641554972) (lf 7969822183543728963604) (lf 1006739467)) (node (lf 11745452171) (lf 116553870114844) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 125351842578486) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 103365099675684) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 95666437881902) (lf 990910675612794906) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 8322416668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 963886874932985940) (lf 118211661586583) (lf 118211661586583)) (node (lf 3416479) (lf 138003206340696) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707979) (lf 102261024309253) (lf 999902482375884836) (lf 50031738707979)) (node (lf 12685107373) (lf 95665028235310) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 126452293828710) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 6493920523659648335884) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3342697) (lf 7969849201842958352398) (lf 1597587)) (node (lf 1026915284316102788) (lf 1035953267681312868) (lf 1044953873423073368) (lf 1026915284316102788)) (node (lf 14698520779) (lf 119854284357684) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 1044959918186889238) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 9060614172) (lf 990900779605344276) (lf 1155085)) (node (lf 103915728511141) (lf 126450682740764) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 8486457139288823463994) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 138001327112230) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 102263507337268) (lf 7674638256163890004000) (lf 1220629)) (node (lf 12550824099) (lf 94564442882092) (lf 12550824099) (lf 12550824099)) (node (lf 12691760790363645214744) (lf 116556689277012) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244303) (lf 138003474792510) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 102263642112058) (lf 999902482510102566) (lf 18143888187405)) (node (lf 1564857) (lf 837765196524503086) (lf 1564857) (lf 1564857)) (node (lf 107598678076771388835266596) (lf 1022418279878557708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 7674566187574735667212) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3252619) (lf 990874391325884436) (lf 1237127)) (node (lf 1384489) (lf 8322416645) (lf 1044949469739221060) (lf 1384489)) (node (lf 121509793849485) (lf 963872580610506806) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 138003474497562) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891648401540) (lf 918828890909671468) (lf 990888685111476246) (lf 918828891648401540)) (node (lf 1433647) (lf 112158642372636) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 1026922976333529146) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443580633) (lf 1022435874480783408) (lf 16443580633) (lf 16443580633))) (node (node (lf 10256777044238822162438) (lf 126452897726516) (lf 1044938478381236256) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 954857687458938924) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825607806998102042) (lf 117656066588758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 1022439174492110918) (lf 3277083) (lf 3277083))) (node (node (lf 14966546583) (lf 1026937272199315540) (lf 972880885416919088) (lf 14966546583)) (node (lf 5033730115) (lf 981880384600621102) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 1022418280012775438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 7010591487311040937996) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 3506559) (lf 7010501419716539875348) (lf 1187975)) (node (lf 12416524453) (lf 1035922479140667420) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 117654187327542) (lf 14027382927) (lf 14027382927)) (node (lf 974899) (lf 137999447261216) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 94566456066053) (lf 8191327228716233981974) (lf 5435957263)) (node (lf 105015240155303) (lf 1035947767908483100) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598884980) (lf 1022439173552586808) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5973155865) (lf 8926265398) (lf 8191291205416773091360) (lf 5973155865)) (node (lf 34638576050203) (lf 94566322274348) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 119855224160346) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326245) (lf 127558584336488) (lf 3326245) (lf 3326245))) (node (node (lf 53328528777233) (lf 117656804884566) (lf 972880885953790008) (lf 53328528777233)) (node (lf 12027736550504451858438) (lf 6442893364) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241481) (lf 103364025933844) (lf 15638241481) (lf 15638241481)) (node (lf 3490135) (lf 990910674673270796) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 8560009904213916385294) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 8926396512) (lf 1044939579771912254) (lf 55528894308389)) (node (lf 14027399367) (lf 116555749425204) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 103364160151574) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 117656670355484) (lf 103364025679892) (lf 1812062219)) (node (lf 1417261) (lf 125351036878876) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078722576) (lf 126452159529014) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007157) (lf 1022425978070679588) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 1035923578652311557) (lf 6789140497428692369440) (lf 1812111379)) (node (lf 11879702673) (lf 6862972516317008347180) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 981901275321548884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3383707) (lf 16846127292) (lf 3383707) (lf 3383707))) (node (node (lf 10404369013426299748362) (lf 1026922978548154426) (lf 1044956070835716132) (lf 10404369013426299748362)) (node (lf 69823216705591) (lf 963865983540707374) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 16845865059) (lf 811075) (lf 811075)) (node (lf 3424565) (lf 666609715228344332) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3285391) (lf 7969930266636251168782) (lf 106501)) (node (lf 88858040197222780681601030) (lf 125353252061284) (lf 120959030296638) (lf 88858040197222780681601030)) (node (lf 1663115) (lf 7516979252) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 1022408385213284378) (lf 7315693613) (lf 7315693613))) (node (node (lf 42333143965709) (lf 9060712476) (lf 999920073488187412) (lf 42333143965709)) (node (lf 130304812916909) (lf 918836583665713180) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569923) (lf 8043744288718243676218) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 124809335062566) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 116557158711348) (lf 8560081971703559094304) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 7896044227642150830124) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384981) (lf 981902374833176662) (lf 14564384981) (lf 14564384981)) (node (lf 3178773) (lf 1130531062570352702) (lf 3178773) (lf 3178773))) (node (node (lf 10805797015) (lf 963882476215304199) (lf 8560145025396877279270) (lf 10805797015)) (node (lf 12685090977) (lf 918829989817319470) (lf 12685090977) (lf 12685090977)) (node (lf 9003074085041039229092) (lf 1022421578413490188) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162431) (lf 846766899294666764) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598023) (lf 3375485) (lf 8191048004439824875540) (lf 598023)) (node (lf 7046766631) (lf 8926511216) (lf 990906280519008326) (lf 7046766631)) (node (lf 130306960629901) (lf 102262098051126) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 1022407286104293408) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215997189231337478) (lf 981879285692973100) (lf 891816090379272214) (lf 1215997189231337478)) (node (lf 26941189316623) (lf 1035944469373550620) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206549) (lf 102263037886522) (lf 134705007206549) (lf 134705007206549)) (node (lf 1908921) (lf 1044959919931719728) (lf 1908921) (lf 1908921))) (node (node (lf 14429642899) (lf 8321925125) (lf 8191210140623480274976) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 8486466138791496826924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 119854284406874) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473693) (lf 124809335406672) (lf 3473693) (lf 3473693))) (node (node (lf 12819030159) (lf 116557159039060) (lf 990896383437815856) (lf 12819030159)) (node (lf 55531042054213) (lf 95665028595758) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 1022425976594284558) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 103363488808972) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187973) (lf 94560953008135) (lf 846767999343181844) (lf 1187973)) (node (lf 15637881001) (lf 95661001654300) (lf 15637881001) (lf 15637881001)) (node (lf 13624729743) (lf 117656066375734) (lf 13624729743) (lf 13624729743)) (node (lf 2023669) (lf 1130517866417356832) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 95666437537838) (lf 8191075029336124031002) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 125351037239324) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641372183) (lf 963882478899740748) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975096895) (lf 124807321976894) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14563877015) (lf 8926396470) (lf 999920074293493792) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 1026915281496997932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312652513886294) (lf 126451354222688) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3260711) (lf 5903597691702104670220) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164750401552) (lf 119855827910746) (lf 7674701319752812838968) (lf 10625756950164750401552)) (node (lf 14430036163) (lf 8456159284) (lf 14430036163) (lf 14430036163)) (node (lf 893027) (lf 1022431474555158548) (lf 893027) (lf 893027)) (node (lf 3277145) (lf 7010429358823966933006) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 990874390923231246) (lf 155653)) (node (lf 11208532131) (lf 119855089664005) (lf 8191291218610912624696) (lf 11208532131)) (node (lf 1646665) (lf 102262903357492) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 1022439171136667668) (lf 909355) (lf 909355))) (node (node (lf 1384593) (lf 3489890311) (lf 7010555462912068419604) (lf 1384593)) (node (lf 3959808043) (lf 95663954444316) (lf 3959808043) (lf 3959808043)) (node (lf 999913480043151502) (lf 119855223881782) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056439) (lf 1022439171941974048) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 918829986595848197) (lf 990893083426488346) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 1035953265466703900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 112157703012428) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544365527102) (lf 108864268427334) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563942553) (lf 8926511158) (lf 990888686051000356) (lf 14563942553)) (node (lf 103916399583387) (lf 95661135921198) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018385) (lf 8456732768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506477) (lf 7674485122781442850828) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1138823) (lf 3408231) (lf 7674638246268285353998) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 8322285575) (lf 120959568150598) (lf 88255274414894044227608580)) (node (lf 15638143177) (lf 1026938369496236084) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 1022431474689376278) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 6442680327) (lf 1044938477575929876) (lf 11476770955)) (node (lf 11068532859376786292748) (lf 102258474139676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 7896125300132025040954) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 138003474579492) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 95666438127662) (lf 990883188224344096) (lf 14161191059)) (node (lf 3691421747) (lf 963864884029063212) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 116556689047636) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 127558584074344) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 102262098051079) (lf 7674674288259443916838) (lf 14698373275)) (node (lf 12819325103) (lf 95665833558062) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 1022398488668962828) (lf 1859747) (lf 1859747)) (node (lf 3178809) (lf 846759202713157644) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1220741) (lf 3539313) (lf 999920073085534222) (lf 1220741)) (node (lf 127005338443943) (lf 126452763590758) (lf 990910678028714046) (lf 127005338443943)) (node (lf 42336231399437) (lf 125352782102580) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1022421579353014298) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098436) (lf 94561490010117) (lf 7305631311597431685142) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 1026922976333217820) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972254741) (lf 963872583160873018) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023609) (lf 124807187660848) (lf 2023609) (lf 2023609))) (node (node (lf 116558232961156) (lf 8926265396) (lf 8560118000500578123808) (lf 116558232961156)) (node (lf 11363716797751741530132) (lf 7896125292435443646508) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 977398781112287384) (lf 117656066457686) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162391) (lf 15235514436) (lf 3162391) (lf 3162391))) (node (node (lf 12819112087) (lf 112159112429644) (lf 846777896827027504) (lf 12819112087)) (node (lf 12416589985) (lf 8043744282121173909550) (lf 12416589985) (lf 12416589985)) (node (lf 57731273252903) (lf 1022439170599796748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 846773496364531724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204817) (lf 3506557) (lf 7969714097152671875092) (lf 204817)) (node (lf 7046832169) (lf 94561490010140) (lf 999920077514719312) (lf 7046832169)) (node (lf 1062970472097464460) (lf 112157702848566) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488510795824) (lf 1130504672277626912) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171595) (lf 1026915282100977708) (lf 1044938477710147606) (lf 1171595)) (node (lf 34637770711055) (lf 117654187327516) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269653364884) (lf 1035930177198932026) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040507) (lf 124806918340664) (lf 1040507) (lf 1040507))) (node (node (lf 3825410071) (lf 9060728884) (lf 120957017030688) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 8412697176895033917484) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733455565) (lf 1026940570130219098) (lf 121510733455565) (lf 121510733455565)) (node (lf 3244321) (lf 1130531063778312272) (lf 3244321) (lf 3244321))) (node (node (lf 999887088542466190) (lf 117656804655190) (lf 990906279042613296) (lf 999887088542466190)) (node (lf 97926681115943859833552900) (lf 1035923579323858990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273498665) (lf 1022401787740766228) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 7969849200743446724620) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 846764700405596174) (lf 548871)) (node (lf 12013854883) (lf 119855223881735) (lf 1044956072177893432) (lf 12013854883)) (node (lf 7047028807) (lf 112157702848564) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 1022405086409916438) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 102258473926661) (lf 8191147083631627206676) (lf 1646761)) (node (lf 11611234443) (lf 3624304668) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 8322285622) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056419) (lf 1022408385884373028) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 963865986695086126) (lf 990896381961420826) (lf 14026940557)) (node (lf 62125695688721) (lf 126451354222620) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415303) (lf 112158508449868) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 138002669469776) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 918836587491065914) (lf 855787294299766820) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 981880382318608430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457315920) (lf 125352782200932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522863) (lf 5903624713299868942348) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3228009) (lf 972880883135217678) (lf 1335435)) (node (lf 8412490009117514285188) (lf 9060728928) (lf 999913479102775376) (lf 8412490009117514285188)) (node (lf 6107521035) (lf 119853210615860) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 138003474464790) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 126452897726492) (lf 936830091722784788) (lf 11476885643)) (node (lf 103915460059301) (lf 119852807667740) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430150867) (lf 918836586887086138) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1022418281623388198) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013756563) (lf 8925921332) (lf 846773497706709024) (lf 12013756563)) (node (lf 3691405331) (lf 94566456131628) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438565960) (lf 1035944470984310868) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260685) (lf 1130517868430622782) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 102263642095674) (lf 936852087726800934) (lf 18143888236565)) (node (lf 1564861) (lf 837765194645454894) (lf 1564861) (lf 1564861)) (node (lf 64328208785445) (lf 1022407284762116108) (lf 64328208785445) (lf 64328208785445)) (node (lf 3309881) (lf 8191048000041778364428) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3473779) (lf 6789077440436839301140) (lf 319495)) (node (lf 1035920284480454790) (lf 126452293746693) (lf 936857579513495620) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 8322416692) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 1130517866014703642) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 837764092583575557) (lf 7674593214670058078230) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 112156629106716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308434414017740820) (lf 981886980865081402) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007273) (lf 124806381469744) (lf 2007273) (lf 2007273))) (node (node (lf 10256777027746147745798) (lf 125353386082356) (lf 972880884343177248) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 918828890439909420) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696389844703002650) (lf 1035945569556414550) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 1022431477910601798) (lf 3293463) (lf 3293463))) (node (node (lf 14966841505) (lf 963886877416013908) (lf 103365904728112) (lf 14966841505)) (node (lf 855787295642878112) (lf 963865986225324078) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 131407277777095) (lf 1022407284896333838) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 990888684440387596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 3408255) (lf 6493992585651732906004) (lf 598041)) (node (lf 12416524455) (lf 954857684640038940) (lf 12416524455) (lf 12416524455)) (node (lf 14027415695) (lf 116555749425206) (lf 14027415695) (lf 14027415695)) (node (lf 958515) (lf 1022421579755667488) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 94566926385196) (lf 990900779739562006) (lf 1140973581)) (node (lf 91277957880799342247591950) (lf 117656066375708) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232775721031) (lf 102263038115898) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 1022435875017654328) (lf 2056379) (lf 2056379))) (node (node (lf 5972893717) (lf 116557158711350) (lf 8560181050895361425440) (lf 5972893717)) (node (lf 1515673) (lf 1026915279752134700) (lf 1515673) (lf 1515673)) (node (lf 14832845004) (lf 1035947769519194202) (lf 14832845004) (lf 14832845004)) (node (lf 3227941) (lf 1130525566756962392) (lf 3227941) (lf 3227941))) (node (node (lf 999903581216882830) (lf 117656804786262) (lf 1044956071641022512) (lf 999903581216882830)) (node (lf 12027664485213765386246) (lf 95665968349230) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608659657) (lf 792714904921833492) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490133) (lf 999876089398984716) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 7969714093854136991758) (lf 286739)) (node (lf 29140078338083) (lf 126452763508832) (lf 972881985733853246) (lf 29140078338083)) (node (lf 5973352521) (lf 981901273039798324) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 1130494776001740822) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 112155286536197) (lf 990893083023835156) (lf 1812045835)) (node (lf 12550758563) (lf 117653515960348) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 125352647884854) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 124807187562532) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252850316) (lf 95663954444295) (lf 999920073890840602) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 8456634396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 963886876946251860) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 14765490275) (lf 3449251) (lf 3449251))) (node (node (lf 10404224881745549475850) (lf 102263507648570) (lf 1044938478649671716) (lf 10404224881745549475850)) (node (lf 12685099180) (lf 95665833541678) (lf 12685099180) (lf 12685099180)) (node (lf 1859683) (lf 126452293927014) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 6789068428839538032652) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3359083) (lf 990896381156114446) (lf 1597603)) (node (lf 1368103) (lf 125353251962980) (lf 122060556173406) (lf 1368103)) (node (lf 13758980235) (lf 119855089664052) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 1022405086678351898) (lf 7584194605) (lf 7584194605))) (node (node (lf 42332338626571) (lf 8321728517) (lf 990906277163565076) (lf 42332338626571)) (node (lf 97318390243469) (lf 7516635164) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 954865383100809274) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 1022421580158320678) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 112155286732805) (lf 7969786161343779700768) (lf 46732801187861)) (node (lf 12550824083) (lf 1026915279751790636) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438467608) (lf 981902372954128470) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260687) (lf 1022439173955239998) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 954875280114745420) (lf 7674701309857208188966) (lf 1279039888305635340)) (node (lf 1564849) (lf 837765196658720814) (lf 1564849) (lf 1564849)) (node (lf 130307766132901) (lf 103363489062924) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473723) (lf 990879888347234316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3449251) (lf 6051225691885624573972) (lf 1368199)) (node (lf 2751782949) (lf 8926494832) (lf 1044953867785797700) (lf 2751782949)) (node (lf 130306960662733) (lf 981886979388424246) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927727) (lf 1022439171539320858) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 954857684640038917) (lf 7674674279463350894614) (lf 1171471)) (node (lf 26941189349415) (lf 963886874261880860) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 1035930175722487866) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443580601) (lf 124809335144496) (lf 16443580601) (lf 16443580601))) (node (node (lf 10268893331) (lf 7516618757) (lf 7674701306558673305632) (lf 10268893331)) (node (lf 34638307680279) (lf 8043744281021662281772) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350171) (lf 117656200806486) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 1044959921408114758) (lf 3375389) (lf 3375389))) (node (node (lf 12819062927) (lf 1035944471454072916) (lf 120958896963632) (lf 12819062927)) (node (lf 14161600707) (lf 981880384734838830) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 103363623280654) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 7969822179145682452492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 3539327) (lf 738671707312914452) (lf 1253511)) (node (lf 15637749925) (lf 94565516541980) (lf 15637749925) (lf 15637749925)) (node (lf 16040845521) (lf 1026938369496236086) (lf 16040845521) (lf 16040845521)) (node (lf 811059) (lf 1022425977802244128) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 94566926499884) (lf 1044956069896192022) (lf 2214731789)) (node (lf 97318524477583) (lf 119854284357660) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641470535) (lf 963882476886474828) (lf 52232641470535) (lf 52232641470535)) (node (lf 208915598884972) (lf 1130525564609478712) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10268893333) (lf 125353251864630) (lf 8560226086891635212320) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 94566456492076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 125351842578528) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 138004280344680) (lf 3162407) (lf 3162407))) (node (node (lf 1297054836503805968) (lf 117656670683222) (lf 120958897029176) (lf 1297054836503805968)) (node (lf 14430052551) (lf 126450682740788) (lf 14430052551) (lf 14430052551)) (node (lf 15638241449) (lf 124807187431444) (lf 15638241449) (lf 15638241449)) (node (lf 3178841) (lf 999920072951316492) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 846767998940528654) (lf 1138821)) (node (lf 55528894341157) (lf 7516979207) (lf 118759872987204) (lf 55528894341157)) (node (lf 14564270279) (lf 116556554731572) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 124807187447830) (lf 1958091) (lf 1958091))) (node (node (lf 2885902347) (lf 117656804573212) (lf 936852086518841364) (lf 2885902347)) (node (lf 26941055131685) (lf 126450682724380) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461164236816) (lf 126452293746742) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566565) (lf 1022431475628900388) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127763) (lf 95666438012974) (lf 846766900636844064) (lf 1812127763)) (node (lf 11879686313) (lf 7895990184446622285868) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571222) (lf 981901275455766612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 122058407960670) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 1035930177802911802) (lf 6789194543922755797030) (lf 12550627475)) (node (lf 69823216705583) (lf 981880382318624814) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 15234719812) (lf 811043) (lf 811043)) (node (lf 3473717) (lf 7674512144379207122956) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 3375473) (lf 990906276760911886) (lf 172037)) (node (lf 88859811084653856798556166) (lf 125353386279012) (lf 990900782423916606) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 8322285620) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1022413882771505178) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217805837) (lf 8926511132) (lf 1044956069761974292) (lf 42334217805837)) (node (lf 130304007577741) (lf 954865381221548060) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 963872581281824826) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 1022439172344627238) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371656237060) (lf 117653515960325) (lf 846777895753285664) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 837764095133827116) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 981902374967394390) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 124807857881156) (lf 3195157) (lf 3195157))) (node (node (lf 10805797007) (lf 981896877879017548) (lf 990906278371524646) (lf 10805797007)) (node (lf 1548473) (lf 918829989951537198) (lf 1548473) (lf 1548473)) (node (lf 1062977070778040484) (lf 124803965550604) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277119) (lf 846767998806310924) (lf 3277119) (lf 3277119)))) (node (node (node (lf 139269) (lf 3391869) (lf 6051252713483388846100) (lf 139269)) (node (lf 3288670245) (lf 9060728944) (lf 990910678565584966) (lf 3288670245)) (node (lf 1062970472298815690) (lf 102262903357494) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1958063) (lf 1130493677161185312) (lf 1958063) (lf 1958063))) (node (node (lf 1215997189164187654) (lf 94564442800133) (lf 936852086653059094) (lf 1215997189164187654)) (node (lf 61026184060967) (lf 116555749425180) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269854716114) (lf 8486529196882861523002) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1777849) (lf 103366441852984) (lf 1777849) (lf 1777849))) (node (node (lf 963853893275631750) (lf 8926494772) (lf 8560145022098342395936) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 963864885774172204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 119855089713242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 138003474939984) (lf 3490077) (lf 3490077))) (node (node (lf 14966513807) (lf 116557159055444) (lf 8191210149419573297200) (lf 14966513807)) (node (lf 55531042086981) (lf 95665833902126) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 1022431474152505358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440973) (lf 972880883000999948) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253509) (lf 95666437472284) (lf 7010510426915794632724) (lf 1253509)) (node (lf 8560118009301034123428) (lf 95661135872028) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845511) (lf 117656200593462) (lf 16040845511) (lf 16040845511)) (node (lf 2056437) (lf 1022435873407041568) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 95661135872007) (lf 846766900234190874) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 126450683084828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907479) (lf 981896875395989580) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826438225983) (lf 138001461510206) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780629) (lf 9060614198) (lf 1044956070567280672) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1035922480751755308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070935) (lf 126452159529056) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 6124958620587021942796) (lf 3309863) (lf 3309863))) (node (node (lf 1319065) (lf 1026940570734198874) (lf 990896383974686776) (lf 1319065)) (node (lf 15503777987) (lf 963872580610506804) (lf 15503777987) (lf 15503777987)) (node (lf 893003) (lf 1130517865612050452) (lf 893003) (lf 893003)) (node (lf 3293529) (lf 7969660050658608447502) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 990876589946519566) (lf 548869)) (node (lf 11476967587) (lf 119855693922394) (lf 990910677626060856) (lf 11476967587)) (node (lf 4899528773) (lf 102263037575220) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 1130525562193559572) (lf 811083) (lf 811083))) (node (node (lf 1646737) (lf 9060122652) (lf 792714902841458708) (lf 1646737)) (node (lf 11745468587) (lf 95665028186140) (lf 11745468587) (lf 11745468587)) (node (lf 1071971074081079438) (lf 125351037239350) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023651) (lf 1130525562998865952) (lf 2023651) (lf 2023651))) (node (node (lf 14026940559) (lf 918829990421299246) (lf 855787293628678170) (lf 14026940559)) (node (lf 1450033) (lf 125351842578460) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 112158508318796) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457101795695841518534718) (lf 124807858847814) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14564139161) (lf 8456159239) (lf 8560081973902582349860) (lf 14564139161)) (node (lf 105015911276699) (lf 837765192095268910) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 1035953266943115364) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 7969633027961332547596) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3424615) (lf 990888684574605326) (lf 1204359)) (node (lf 125905692565667) (lf 9060712544) (lf 999907981544636486) (lf 125905692565667)) (node (lf 1663051) (lf 117655261069364) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 1130517865746268182) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 9060483100) (lf 855765297624760340) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 112155286749212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 918836585008037946) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 1022439172210409508) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 95665967710215) (lf 8191102054232423186464) (lf 10403111059)) (node (lf 3959857203) (lf 981879282806980652) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1026937271595335764) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 124807320993854) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 102263641997370) (lf 990893084231794726) (lf 120409073868947)) (node (lf 1564859) (lf 95665967775790) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1022399588180606988) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 990874390789013516) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1351813) (lf 3359091) (lf 1044956069359321102) (lf 1351813)) (node (lf 127005338427555) (lf 126452897808486) (lf 8191327250706466537534) (lf 127005338427555)) (node (lf 44535388872717) (lf 126451354222644) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 124804905074714) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 94566925893676) (lf 990879889018322966) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 102262098051100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623812) (lf 963872583295090746) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577798361) (lf 103365905178672) (lf 16577798361) (lf 16577798361))) (node (node (lf 116558434312324) (lf 6442876935) (lf 855787294031331360) (lf 116558434312324)) (node (lf 11363716796102272647188) (lf 918828888426643500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 117656200675414) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 124809468690500) (lf 3211543) (lf 3211543))) (node (node (lf 14966595735) (lf 112158508154885) (lf 990893084902883376) (lf 14966595735)) (node (lf 1515697) (lf 963865984212058158) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798918) (lf 1044959917515800588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 7010555458514021908492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335889) (lf 3539325) (lf 990879888884105236) (lf 335889)) (node (lf 7046897705) (lf 94561624227868) (lf 1044956073788506192) (lf 7046897705)) (node (lf 1062970472298815628) (lf 112158508154934) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 974965) (lf 103364831240224) (lf 974965) (lf 974965))) (node (node (lf 11745222795) (lf 1035922479140667397) (lf 7674701301061115166742) (lf 11745222795)) (node (lf 61026049777679) (lf 1026938369496236060) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716052) (lf 1035930177333149754) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1007707) (lf 1022425979412856888) (lf 1007707) (lf 1007707))) (node (node (lf 5972893719) (lf 102258474139653) (lf 1044923081460056096) (lf 5972893719)) (node (lf 1405154423445192728) (lf 981879284283686956) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 121510666338508) (lf 1026940570264436826) (lf 121510666338508) (lf 121510666338508)) (node (lf 3277089) (lf 124809335472216) (lf 3277089) (lf 3277089))) (node (node (lf 999903581619568790) (lf 1026938371710943318) (lf 8191291214212866113584) (lf 999903581619568790)) (node (lf 97926681115943860034904068) (lf 1035923580263383086) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282128667113555558440) (lf 1022405086275698708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 990896381021896716) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 7010483402019495477262) (lf 155659)) (node (lf 12013887651) (lf 125353251864672) (lf 104466221662270) (lf 12013887651)) (node (lf 5436416069) (lf 112158508154932) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 1130491477466808342) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 102263507337244) (lf 846777894947979284) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 102258474123292) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 8456503350) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1022413883442593828) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 981880385204600878) (lf 990900780007997466) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 126452159528988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 112158642667596) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 118759873077336) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442059) (lf 954865384510095418) (lf 972880884611612708) (lf 50029725442059)) (node (lf 9224218816401005428890) (lf 95663954493486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738332016672) (lf 125352782299236) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3260777) (lf 120958896685070) (lf 1597579)) (node (lf 1026913085091496068) (lf 1035953265466703877) (lf 120960776110168) (lf 1026913085091496068)) (node (lf 1679563) (lf 1026940568519524404) (lf 1679563) (lf 1679563)) (node (lf 7584194661) (lf 1022439171270885398) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 7516422149) (lf 120956211724308) (lf 13624369291)) (node (lf 95119232770189) (lf 6442893340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 918836587021303866) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 103365233893414) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 9060139060) (lf 7010555469509138186272) (lf 14161240211)) (node (lf 3959840803) (lf 837764092583657516) (lf 3959840803) (lf 3959840803)) (node (lf 103971162662587912732344344) (lf 116556554960980) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162383) (lf 1022435875420307518) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 102263037575173) (lf 972880884745830438) (lf 18143888236557)) (node (lf 12819308721) (lf 8486340039101441851438) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280644) (lf 1022408384273760268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 6493974566855176880140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3506547) (lf 846759203250028564) (lf 581639)) (node (lf 1035923583082487942) (lf 126452763705446) (lf 120959567183940) (lf 1035923583082487942)) (node (lf 12249124497688531337228) (lf 8456634420) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523751535) (lf 1022435873004388378) (lf 8523751535) (lf 8523751535))) (node (node (lf 7527046280383705464964) (lf 837764097616855084) (lf 990883187553255446) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 112157702848540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486509076) (lf 981886981670387770) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007257) (lf 1022425978875985968) (lf 2007257) (lf 2007257))) (node (node (lf 84023517546404981246148614) (lf 126450682724357) (lf 120958896832544) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 954857686519414828) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844702937114) (lf 1035945570361720918) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 1130517868967493702) (lf 3326231) (lf 3326231))) (node (node (lf 10403111055) (lf 981901275925528660) (lf 891816092124102704) (lf 10403111055)) (node (lf 1597507) (lf 981880382721572910) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1022408384407977998) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 8191147079233580695564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 3441023) (lf 6789140490831622602772) (lf 598057)) (node (lf 15637749927) (lf 981879282806915100) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 116556688949302) (lf 14966988999) (lf 14966988999)) (node (lf 974947) (lf 1130507970812559392) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 94566321848325) (lf 990906277297782806) (lf 2214731791)) (node (lf 91277957943850287122137102) (lf 117656200593436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65427317923927) (lf 954875278705459276) (lf 65427317923927) (lf 65427317923927)) (node (lf 1711436586065756268) (lf 124809335210040) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825475609) (lf 117656670355510) (lf 7969930276531855818784) (lf 3825475609)) (node (lf 1531963) (lf 1035922479141093420) (lf 1531963) (lf 1531963)) (node (lf 14832795852) (lf 119855089844314) (lf 14832795852) (lf 14832795852)) (node (lf 3260709) (lf 124809469722718) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 117656066375685) (lf 855787295641944120) (lf 1318945)) (node (lf 12027736542807803314182) (lf 117653515976756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 1022413882368851988) (lf 15638257865) (lf 15638257865)) (node (lf 3359063) (lf 990900779068473356) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 990879888481452046) (lf 548883)) (node (lf 55528357404707) (lf 126450683084807) (lf 120959031279678) (lf 55528357404707)) (node (lf 7047094345) (lf 116554675683380) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 1022413882503069718) (lf 1941675) (lf 1941675))) (node (node (lf 2885787659) (lf 116553869918213) (lf 8560117993903508357140) (lf 2885787659)) (node (lf 12550758539) (lf 119852807651356) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632368042000) (lf 125352782102582) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1728691) (lf 1022421580024102948) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1026916379263352837) (lf 1044956070164627482) (lf 1204243)) (node (lf 11879702701) (lf 8456732700) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 981901273442500692) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 15235514556) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930962) (lf 102261024309255) (lf 8191291207615796346916) (lf 10404369013426366930962)) (node (lf 1564735) (lf 95665967759406) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 8456732784) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 846758103201513484) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 8191210130727875624974) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 125351842578439) (lf 127558114312296) (lf 56628540153895)) (node (lf 1663171) (lf 119855223881780) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 1130491477735243802) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957888523) (lf 8926494748) (lf 8191291198819703324692) (lf 24740957888523)) (node (lf 130304007577765) (lf 8321941532) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 954865383906115642) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 124805710381094) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 112159112134708) (lf 990888685782564896) (lf 83417800140907063963435012)) (node (lf 102266595197074) (lf 94566321930284) (lf 102266595197074) (lf 102266595197074)) (node (lf 12691792317210304249880) (lf 8412697199984778100822) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293455) (lf 1130525565012131902) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 963882476215304197) (lf 990896382766727206) (lf 1279038238836817932)) (node (lf 1564833) (lf 7896125293534955274286) (lf 1564833) (lf 1564833)) (node (lf 134705812644005) (lf 124807187365900) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506491) (lf 8191075021639542636556) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3187075) (lf 846761402273316884) (lf 1630343)) (node (lf 3288670247) (lf 9060712560) (lf 122060555403332) (lf 3288670247)) (node (lf 121510062301325) (lf 102261024309302) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 1130525562596212762) (lf 8523735087) (lf 8523735087))) (node (node (lf 1215980696489771014) (lf 954857687928700972) (lf 990893083158052886) (lf 1215980696489771014)) (node (lf 34637904994347) (lf 116554675683356) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510599237781) (lf 102262098362426) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443449529) (lf 138003474677808) (lf 16443449529) (lf 16443449529))) (node (node (lf 118207768879251) (lf 8926396468) (lf 7969849211738563002400) (lf 118207768879251)) (node (lf 34638307581975) (lf 963864884700430380) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439131) (lf 117656200904790) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 1022435876628267088) (lf 3391773) (lf 3391773))) (node (node (lf 14966546575) (lf 116557158940756) (lf 999902483181191216) (lf 14966546575)) (node (lf 1017928978064261315) (lf 1026916379263762478) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143297191) (lf 124807187382286) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 990893082486964236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384583) (lf 9060712453) (lf 7969732111551181389844) (lf 1384583)) (node (lf 12416589993) (lf 94566321848348) (lf 12416589993) (lf 12416589993)) (node (lf 14966988943) (lf 1035945568885194806) (lf 14966988943) (lf 14966988943)) (node (lf 679987) (lf 1130512368859136032) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 95666437521454) (lf 846764701210902554) (lf 3288473613)) (node (lf 105015105872015) (lf 119855089664028) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641470487) (lf 963882477960216652) (lf 52232641470487) (lf 52232641470487)) (node (lf 1711436586065756268) (lf 1044959920468590648) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780631) (lf 126450682740741) (lf 990910676015448096) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 1026915280557473836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 125352647884896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 1044959923018727518) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164750401552) (lf 117656804900950) (lf 999902483718062136) (lf 10625756950164750401552)) (node (lf 15503794375) (lf 7516635188) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 124804502421524) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211609) (lf 1044956069225103372) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 990883187016384526) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 9060614240) (lf 14765490244) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 116556688949300) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 138001326981142) (lf 1958059) (lf 1958059))) (node (node (lf 5033385995) (lf 119855827861532) (lf 972880883537870868) (lf 5033385995)) (node (lf 24741897609229) (lf 7516618780) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 8322416694) (lf 14027432137) (lf 14027432137)) (node (lf 8389566549) (lf 1130517866685792292) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 95666572230702) (lf 990882088712699936) (lf 10134659219)) (node (lf 11879686289) (lf 8412499018511429255212) (lf 11879686289) (lf 11879686289)) (node (lf 9076770979996205891734) (lf 1026937269984690260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 124809469460574) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 1035930177937129530) (lf 846773498109362214) (lf 14698111123)) (node (lf 69823216672815) (lf 95663954509870) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 127558583541864) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 990873291277369356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 303109) (lf 3408241) (lf 8191291195521168441358) (lf 303109)) (node (lf 88859811120682653817520134) (lf 125353252077668) (lf 7969930293024530235454) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 8456503348) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 103364428587034) (lf 8389500973) (lf 8389500973))) (node (node (lf 80999653353768227677749252) (lf 8455946247) (lf 990876590483390486) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 963872580610506780) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 8412679170193105797178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 1044959919260631078) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 117656670355508) (lf 7969822190140798730272) (lf 117108257235091)) (node (lf 64325255864357) (lf 8412553061706957799468) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384921) (lf 1026938369496318038) (lf 14564384921) (lf 14564384921)) (node (lf 3277077) (lf 124808529051716) (lf 3277077) (lf 3277077))) (node (node (lf 12819112091) (lf 112159112298572) (lf 8191291208715307974694) (lf 12819112091)) (node (lf 12685025441) (lf 954858786031042606) (lf 12685025441) (lf 12685025441)) (node (lf 1099005867797004452) (lf 1022425976460066828) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3350935) (lf 7010510422517748121612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204805) (lf 3416479) (lf 6493974571253223391252) (lf 204805)) (node (lf 3825541157) (lf 8456732677) (lf 999920076843630662) (lf 3825541157)) (node (lf 990906280989769868) (lf 102263037575222) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129454063665) (lf 1022408385615937568) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745239183) (lf 94566926254124) (lf 972880883672088598) (lf 11745239183)) (node (lf 34637904994319) (lf 116556554731548) (lf 34637904994319) (lf 34637904994319)) (node (lf 990910679573217428) (lf 1026922977944174650) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 15638143161) (lf 124807187726392) (lf 15638143161) (lf 15638143161))) (node (node (lf 1253401) (lf 8456142853) (lf 891800691847757856) (lf 1253401)) (node (lf 1515577) (lf 963864886579478572) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 119855223930970) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 1022439175163199568) (lf 3522845) (lf 3522845))) (node (node (lf 14966841495) (lf 116556688949255) (lf 972874282441408560) (lf 14966841495)) (node (lf 97926090784102505085681668) (lf 95665968119854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1022435872199081998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 120958896668684) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384581) (lf 95666571690012) (lf 990883187419037716) (lf 1384581)) (node (lf 1400875) (lf 837765192095219740) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 119853210615862) (lf 14966907023) (lf 14966907023)) (node (lf 2007267) (lf 1130522264463933472) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 837765192095219717) (lf 7010510430214329516058) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 7516979228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426780905495) (lf 981896876469731404) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529118) (lf 12617277508) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393365) (lf 8321941509) (lf 8560289137286418513952) (lf 12416393365)) (node (lf 105016045559963) (lf 94566322405420) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070935) (lf 126452293746784) (lf 14967070935) (lf 14967070935)) (node (lf 3375405) (lf 6493893502061884063756) (lf 3375405) (lf 3375405))) (node (node (lf 1319057) (lf 1035947769988956250) (lf 120958627643448) (lf 1319057)) (node (lf 127008023044291) (lf 102261024309300) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1022435872601735188) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 990873291411587086) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 6125039686479826386958) (lf 90119)) (node (lf 12013838499) (lf 119855828140122) (lf 8191327247407931654200) (lf 12013838499)) (node (lf 5436416071) (lf 963882476215304244) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1044959918052671508) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 8925921308) (lf 7969786154746709934100) (lf 1384601)) (node (lf 11611234467) (lf 95665833492508) (lf 11611234467) (lf 11611234467)) (node (lf 1071978771065159822) (lf 126450683084854) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023635) (lf 1044959918857977888) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 954858784151683077) (lf 120958896783386) (lf 10805715085)) (node (lf 62125695688749) (lf 125352647884828) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 112158642536524) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 114361826566224) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576596) (lf 9060728886) (lf 990893084097576996) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 954858784151732270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689952801) (lf 1035953267077333092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440943) (lf 990869992742436876) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335431) (lf 3457383) (lf 990893082621181966) (lf 1335431)) (node (lf 125905692598437) (lf 8926511200) (lf 972891881338503248) (lf 125905692598437)) (node (lf 6107537483) (lf 117656066375732) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 1022435872735952918) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 125351036682245) (lf 990896381558767636) (lf 10403045515)) (node (lf 97318390292645) (lf 116553870131228) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 8486421110491804434490) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 1044959919126413348) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 95666572345390) (lf 8560036935707285307424) (lf 12013723795)) (node (lf 3959873587) (lf 1026915279751774252) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 1026937271729553492) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 1022425979815510078) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868939) (lf 102262903357445) (lf 8560118003799113007142) (lf 120409073868939)) (node (lf 1564847) (lf 7896044228741662457902) (lf 1564847) (lf 1564847)) (node (lf 57731139018789) (lf 1022401787203895308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 846761401736445964) (lf 3227961) (lf 3227961)))) (node (node (node (lf 122887) (lf 3391859) (lf 5903633724897170210836) (lf 122887)) (node (lf 783718705347707014) (lf 126452159528965) (lf 999920076306759742) (lf 783718705347707014)) (node (lf 12248998395249496195084) (lf 126452159529012) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307430383788) (lf 1022425977399590938) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552868493) (lf 94561624227845) (lf 8191075027137100775446) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 102262903357468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544182333624451366932) (lf 981886979791339578) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577798329) (lf 138001327194160) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237015) (lf 125351036878853) (lf 103364830986272) (lf 1237015)) (node (lf 11363716797751741415444) (lf 918828889500385324) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232909840411) (lf 8486529212276024311894) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 138003608223812) (lf 3227927) (lf 3227927))) (node (node (lf 12819112079) (lf 112159112527948) (lf 8560118009296671146032) (lf 12819112079)) (node (lf 1515681) (lf 963865985285799982) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798886) (lf 1022399588314824718) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 7674638245168773726220) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598033) (lf 3359103) (lf 8191075026037589147668) (lf 598033)) (node (lf 11342766245) (lf 837764092583575580) (lf 999920078051590232) (lf 11342766245)) (node (lf 14027415751) (lf 112158642372662) (lf 14027415751) (lf 14027415751)) (node (lf 958563) (lf 124807187529760) (lf 958563) (lf 958563))) (node (node (lf 1433743) (lf 1035922481221517356) (lf 990896381692985366) (lf 1433743)) (node (lf 91276186993368266130636814) (lf 1035945568885194780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 102262903799866) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 1022431476971077688) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 102263507337270) (lf 7674737335355692335136) (lf 2214797333)) (node (lf 1405154423310975000) (lf 981879285088993324) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510666338508) (lf 1035947768579670106) (lf 121510666338508) (lf 121510666338508)) (node (lf 3178789) (lf 138003475005528) (lf 3178789) (lf 3178789))) (node (node (lf 999903581619568782) (lf 1035945570965700694) (lf 8191327243009885143088) (lf 999903581619568782)) (node (lf 1630279) (lf 95665834033198) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 1130491477332590612) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424597) (lf 8560145011103226118156) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 7305631307199385174030) (lf 286731)) (node (lf 8338730055520019054755) (lf 125351037239303) (lf 891817192441036862) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 112158642372660) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 1022407285433204758) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 102258473926663) (lf 7674674278363839266836) (lf 1138699)) (node (lf 12550791339) (lf 112155286732828) (lf 12550791339) (lf 12550791339)) (node (lf 62127843418185) (lf 1035953265466703926) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056371) (lf 1022418281489170468) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 95663954444293) (lf 990906277566218266) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 126452293746716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 112158642765900) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 124809066807384) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 981886979388424197) (lf 120958896865316) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 1026916379263402030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315872) (lf 126452159610982) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 6124985642184786214924) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3309929) (lf 999902480899489806) (lf 1335443)) (node (lf 1026915284114751620) (lf 1035953267547095140) (lf 999917877149286488) (lf 1026915284114751620)) (node (lf 13758980291) (lf 1035947767908483124) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 1130525562327777302) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 8926396444) (lf 999880487445495828) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 125351036895260) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 954865382027067450) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 124807187578918) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 102258474123269) (lf 792721499911225376) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 963864884029079596) (lf 3959840787) (lf 3959840787)) (node (lf 12691792317210438565912) (lf 116556689178708) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211535) (lf 124809335259198) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 102263507894330) (lf 120958896881702) (lf 15944730714125)) (node (lf 12819308705) (lf 837765195719196718) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280612) (lf 1022413881831981068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 846764700271378444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3539315) (lf 7969669061156398088212) (lf 1171591)) (node (lf 1035923583015338118) (lf 126452897923174) (lf 972891874627551300) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8456732724) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 124809334964250) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828891447050372) (lf 918828887084204037) (lf 846773497035620374) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 112158508154908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237843) (lf 981886981804605498) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007225) (lf 1022431476434206768) (lf 2007225) (lf 2007225))) (node (node (lf 10256777044238889312262) (lf 126452763508788) (lf 999902482107449376) (lf 10256777044238889312262)) (node (lf 65425170178103) (lf 954857687324721196) (lf 65425170178103) (lf 65425170178103)) (node (lf 12765696388194831515674) (lf 1035945570495938646) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 124809335324742) (lf 3162395) (lf 3162395))) (node (node (lf 12819062935) (lf 116557158809684) (lf 936852088397889584) (lf 12819062935)) (node (lf 4765294659) (lf 981880383795314734) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 1022413881966198798) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 846777894411108364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 846766899831537684) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 94564442800156) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 981902372551442486) (lf 16040730823) (lf 16040730823)) (node (lf 974931) (lf 124805307727904) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 94566926483500) (lf 8191291199919214952470) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 119853210615836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 954875279510765644) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 138003474743352) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972959257) (lf 119855693643830) (lf 990906277968871456) (lf 5972959257)) (node (lf 34638576115739) (lf 94565516967980) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 119855224062042) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 138003609256030) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 117656670666838) (lf 936852088934760504) (lf 53328528777241)) (node (lf 98531217821732469624815622) (lf 119852807667764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 1022418280415428628) (lf 15638257833) (lf 15638257833)) (node (lf 3424599) (lf 990906276626694156) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 8191075022739054264334) (lf 548899)) (node (lf 29140078370853) (lf 7516979205) (lf 999903583498125374) (lf 29140078370853)) (node (lf 7047159881) (lf 1026937269984591924) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 1022418280549646358) (lf 1958115) (lf 1958115))) (node (node (lf 5033271307) (lf 117653515763717) (lf 855787293226024980) (lf 5033271307)) (node (lf 6862972516324592599178) (lf 6442876956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226405969936) (lf 126451354222646) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224480056518695862450) (lf 124805576163364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 1026916381478387758) (lf 6493992592248802672672) (lf 1543675923)) (node (lf 11879702697) (lf 783720896786710572) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 981901274516242516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 14765490299) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426366930954) (lf 1026922976333217797) (lf 999920074561929252) (lf 10404369013426366930954)) (node (lf 34638576148527) (lf 954858784151748654) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 124805710831654) (lf 843875) (lf 843875)) (node (lf 3375413) (lf 7010429357724455305228) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3539307) (lf 990900779202691086) (lf 1089541)) (node (lf 56628540203047) (lf 125352647884805) (lf 1044957171957956702) (lf 56628540203047)) (node (lf 1794251) (lf 126450683084852) (lf 1794251) (lf 1794251)) (node (lf 7315693645) (lf 1022407285701640218) (lf 7315693645) (lf 7315693645))) (node (node (lf 24740957921293) (lf 8321728519) (lf 990910675210141716) (lf 24740957921293)) (node (lf 103915728511117) (lf 8456159260) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 954865384040333370) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1022425978204897318) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 116553870114821) (lf 8191147090228696973344) (lf 83418980732527781374738436)) (node (lf 31339638579221) (lf 94566456148012) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764553) (lf 981902374027870294) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326223) (lf 1044959920871243838) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 963882479369502796) (lf 8191210143922015158310) (lf 1279039888305586188)) (node (lf 12685090993) (lf 8043699246124900122670) (lf 12685090993) (lf 12685090993)) (node (lf 1099008067021611234) (lf 138001326899212) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3522875) (lf 6493992581253686394892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139271) (lf 3219847) (lf 990876590349172756) (lf 139271)) (node (lf 3825541159) (lf 8456634373) (lf 1044957166320730180) (lf 3825541159)) (node (lf 130306155323533) (lf 1035930175722176566) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 1044959918455324698) (lf 1958119) (lf 1958119))) (node (node (lf 9961448974183116652550) (lf 963864887183458348) (lf 855787293360242710) (lf 9961448974183116652550)) (node (lf 34637904994343) (lf 1026937269984591900) (lf 34637904994343) (lf 34637904994343)) (node (lf 134704738771093) (lf 102262903668794) (lf 134704738771093) (lf 134704738771093)) (node (lf 1908953) (lf 1022439173015715888) (lf 1908953) (lf 1908953))) (node (node (lf 14429659287) (lf 9060614196) (lf 990896382364074016) (lf 14429659287)) (node (lf 93696104730989123407855654) (lf 8412679162496524402732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 1026940568519573594) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 1130522267685158992) (lf 3440925) (lf 3440925))) (node (node (lf 14966841499) (lf 116556554731525) (lf 1044938479454978096) (lf 14966841499)) (node (lf 46734412161093) (lf 1035923578652721198) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394310) (lf 124804099768334) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 855787292689154060) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 94560953008133) (lf 990882087907393556) (lf 1646727)) (node (lf 15637815465) (lf 94566456066076) (lf 15637815465) (lf 15637815465)) (node (lf 16040730767) (lf 117655261069366) (lf 16040730767) (lf 16040730767)) (node (lf 111830139851395718072385586) (lf 1022431475360464928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 95661135872005) (lf 990879889286758426) (lf 5435957261)) (node (lf 131403384938639) (lf 119855223881756) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834326425623) (lf 963882478765523020) (lf 47834326425623) (lf 47834326425623)) (node (lf 208915598835820) (lf 104466221916222) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416393367) (lf 126452763508790) (lf 8560262115688654241824) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 1026915281362780204) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 125352782102624) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 1130531064717836382) (lf 3227943) (lf 3227943))) (node (node (lf 1297089471455625232) (lf 119855693693018) (lf 1044938479991849016) (lf 1297089471455625232)) (node (lf 127008023060679) (lf 8321941556) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1022425976996937748) (lf 909421) (lf 909421)) (node (lf 3227993) (lf 6124985643284297842702) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 8191102044336818536462) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8322285573) (lf 122058407919684) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 981902372551442484) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 124804636639254) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 6442680325) (lf 120958896734228) (lf 9597722763)) (node (lf 26941055082509) (lf 8321925148) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 8456634422) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 1022435873675477028) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 95665833492485) (lf 6494001599448057430048) (lf 10403094675)) (node (lf 797232803100295312) (lf 783720901484331052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061472918) (lf 116555749523540) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 138003608993886) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 102262098051077) (lf 990888686185218086) (lf 12550627467)) (node (lf 1432179320012849198) (lf 1035923578652377134) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1892579) (lf 1022395190134030348) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 8191020978444014092300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3457393) (lf 990910674807488526) (lf 565253)) (node (lf 96218610196643) (lf 125353386295396) (lf 990906279982137406) (lf 96218610196643)) (node (lf 1679437) (lf 125351842578484) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 124807187480602) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 9060728860) (lf 6789122477532624715798) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 981886979388424220) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 8486466146488078221370) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 1022418282294476848) (lf 2023657) (lf 2023657))) (node (node (lf 83572884127876) (lf 119852807651333) (lf 990893083829141536) (lf 83572884127876)) (node (lf 64325255864341) (lf 837764097012875308) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368585) (lf 1035945568885276758) (lf 14564368585) (lf 14564368585)) (node (lf 3293461) (lf 138002668585028) (lf 3293461) (lf 3293461))) (node (node (lf 14966595739) (lf 1035940071326973957) (lf 8191327237512327004198) (lf 14966595739)) (node (lf 1548465) (lf 954858786836348974) (lf 1548465) (lf 1548465)) (node (lf 1099008066820260004) (lf 1022431474018287628) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 7969741114352389636108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335877) (lf 3441021) (lf 6789122476433113088020) (lf 335877)) (node (lf 7046766629) (lf 8926511228) (lf 990910679236673616) (lf 7046766629)) (node (lf 1062963875027697804) (lf 963882476215304246) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992464) (lf 1022413883174158368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187983) (lf 1026915279751708677) (lf 120958896750614) (lf 1187983)) (node (lf 61027123601455) (lf 116556688949276) (lf 61027123601455) (lf 61027123601455)) (node (lf 9003002018649834406036) (lf 1026922978078392378) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019664322756792) (lf 138001327259704) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1677910037) (lf 8926511156) (lf 936836688792551456) (lf 1677910037)) (node (lf 31339772813337) (lf 963864886713696300) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224362949183415074970) (lf 8486529214475047567450) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 1130525566220091472) (lf 3178785) (lf 3178785))) (node (node (lf 14966841487) (lf 981902375437156438) (lf 999895880608284720) (lf 14966841487)) (node (lf 97926681079912863791333380) (lf 1026916380874407982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 124809334865934) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 999902480765272076) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646725) (lf 3489890309) (lf 6789194534027151147028) (lf 1646725)) (node (lf 3154485291) (lf 963865983540641820) (lf 3154485291) (lf 3154485291)) (node (lf 16040648847) (lf 119854284357686) (lf 16040648847) (lf 16040648847)) (node (lf 2007251) (lf 124809335013408) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 837765197128482862) (lf 846773497304055834) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 8322285596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 981896877275037772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 15235252292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877013) (lf 8926494774) (lf 6789194542823244169252) (lf 14563877013)) (node (lf 103916399648939) (lf 94566456623148) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 8322416736) (lf 1827035) (lf 1827035)) (node (lf 3440941) (lf 846754804666581004) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 119855693824090) (lf 999900278654795832) (lf 1335331)) (node (lf 15503909063) (lf 1035930175722176564) (lf 15503909063) (lf 15503909063)) (node (lf 909411) (lf 124809334915092) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 5903633721598635327502) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p35711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2329b6c7bf0f6d209e4208826a5ff1b9c1cc92fe90cf219c3d686ff8dc61bfc3388372a6d7290c42c53698cc20c1417d5367895215c42a4536590ba203a9b1c6ad0ca21bf22afc61f0d22157a9b0c4370c514c964099324a6bf1a0426d535d8cb618a2997c42d08b549c621884ad0ac6157a936c6eb24da0e34938833106664cba3a7c8550e9d4d6e3b293598e4201ba936c6eb0c4e0a4c14a926ca6af1d8c3d3c8510f4d1fee3fd87ab90161eaa9aac4a90a014cb638c86fca603193437e4835906a182a400c6eb0d2a0cc4199932d0ac11c46388885a8e331b94433886b0e321c4442c8801260217ec37953138dca109c31d9312a6a71bac14783a307154d4607384868fff1b9440993250ffe1bf438c86650de94d3e43487fea64b1b942a6854b0c024c92381c6e30e054a16358870090271b84433886b0e321c4442c880125091c5638a8812a5cf01bc9738366a69b193435886fca67718f499d86fca69712bc2588034a6431bac99053498dd6068c98f451f847e0c0a28cc51f0d0e14629a3c6550dc61ac41ce86fea68b08dc8da5343887210d401a46ed8dc61bb43c593418dc61ab432886fe8b93165c2e4533f8b3e195c1ff86bd0bb94cf621693168def1a7437b533b8f161bca99cc26d04ce16e299bc59f0b460922419c7191066182a99ac60b10b221a441953338e2a2012998c85d10014cbe21e932d887600d2995c433085e00d2994c6fd1a5334a440053278bc2171a412c82510d94c9633786fca64716842d18034a6430e941c7531f896615f42b047dd90821f7298ec6612637216c42e883ca63349d441d53178c8a4b4a98ac4270dc64c4e43587111002219c38c88590dda19a42a453118c9a4c3e37186fea61b1904314530b8416093a984c0e7051e0ea417f5307851e0bfa3c5d2f110cd1c5e38b878a8f0f171c3c3882590a62092982c27f060e0ba2977c70525de0ba2950c6e505060e6c0c792a10e094c0e0c792a2a6031b942a486690de14bfe1938372a5fb129427f52fb8c5e4be637086ec8dfb1b8c37e52f7891a197a97ac54908921ffc43487d8a5e71ffc978c86910b11e264208788a5df1e24420886ea5db091c32c824aa5d7014c123865925614ba61b2806f25cf1ea4390c8390e414b960228267040608b2971c05304d20bc412340c980820adc06452e18e76215c3b041978966156a0cac197001a065296fc0f303e54b7609181210d2d4b6e003800903254b6602186a902894b5e021817d01194b162e9841d25894b56101822aa2d719042fa515da2ba45ac2029164a2bb102c208915ca5a71bac1448628a5a3061421192caa59f195c2168628a59b0104160845701994b1602992c4a597014c135808ca59309841b052c7823e05f409f52c5849600cc20052c380aa107404652c18bd208b295fc04125754af615e92b6a577047c09f52b9a56e032c32282c6a56f01040645167883a10848b3476990ae1da2957c053255d4ac613392b0a56b003c000821d0c720882959c3af07860ee48e452b180a6080c12552af8496007c04652ad8022001c000806f07d61c6c3e6c8550f994aa638c86f590b21bd2945c6e10f5a1ed438c871510b22014942c54b0a9a19a4939c5fb0de9491e1b4836b01193646210808c9acf359c37a88590e321eb442283730c0e19da6b3c5f90bfa19dc1b9884910a61ec26a5c1a3192f0e9495347db823a050a389c3db0d4202ec2ca85b110361c4c3bf87db250a18242254c458102150a3f6cd910dc61fb41ca8c970d62359c6a585751889359e6c892731ace491c3f6527d8cb6122a937c6bb0a76145a923c57d192e0e5437483a5074e33845f1865505064a440c4927c948b06740d08034948721a43d647eda4e6359c3748d91148a290c3f68189033a06840d18ce1086e15fc923926f0aea352c9458be3073619541418c9725231b8c19386b106f64a1c37f528b81ce196c243848b08320fe401a85a3051a18a417f845306321282937c7ed034633843718c970d620e64622c70110ce1c6462252478afe1ba4937928b248d4a3e94b858a9a531c4443547ed8dd24a3c38c87ed10ce15fc948857f25521b8c25184ad096634a46a586af0a4a1bf42808655028e2f8c07381ea9b1f1ba42bf855c988b21646228d8ea4d749ac2b052ab87f200d2954c6e90aea49f46a552a78dd60a241c8838aa54b039c17f52858c7e4a12951c6e307361954141870325434a1c1bb52739b222c2c9398719251f21649478d8ea5031654351863925014a7e09984c8a5170e6464b52738ae6219c3ff86e325161c0437e83950c0249cc2a6818f19c14a76292858a8b6f16742db529b8dd249f294cc21b026641ba94bd27510194a5637484b30af610dc2ac52938dd212cc2bd9291886e1582947c6e3188916fe2ce85bea51b1a7c31e86ee988b1bc434f8c44a5171ac464b52898dc61c0438186650bee1bba943c86b0f5f21743d7528581760a92941c32506e54a0610d85b0a4ff1b8c3ff88010e321c4442c886b0dda17dc37e52738dd61b8c37e92730c0219542a68be303120a3c1c7527d886e12cc2b0527b864e0de293cc331049549de37284a70a9149d64348866a4e7325c3588331148a1c0437e8395073a19245f1828f01ce0c0c17f8269049549c62af8695071949be2b785750ab212cc6a5526d8abe49ae25c84bb0069) (ReplayFast.packedGroup 6 0x49ce2ce93e28e5b1b8439648058dce2012935c6e124e521a6374926a90bb010495c47878b2e1e1a42bc0fb2701215631793148e2718fc389485387324a42428c59727d5213e37493d8909b1b9c941484b80924e8a422c59727710bc602982f090831b8c978483f8d764f6a41cc6e526cd139601e84e4906b193c982451f851a147a416c6e325090dde37383768b5b16542d64135807604d22e2c5970b89087e01e821e844300f4110421d807a08721f1c03f07c50f7e01f83de87bb00fc1ee43e1807e0f82060c039018102f601c80bc817f00e405f414d809205320a5c049029505460248150829f01240a741498092052209cc03b0271035e02380d681b7011c06d40d9808e036211dc04b047508f6025823c8473012c11c413b807604ea1f2c03f07c9088e01e8222826f00ec09b482b8dce49ea1f6c04d07d90fbe02683ee87d701341f543f1809a0fc2380c6e30e01171e2cb85c68eab21743aa47e590ba1f9240cc85d10311c8e4348722904321a4410470b90721c2a3e3c8390f8d1de641c87788edb20e43b6472b90721caa40ac83910591e4e41c87928e6720e439947e190721f823e9c8390fa51f46428882a8f8b21443e2477790a21dda3a3c8510e8d1efe42887d08f431efc3d0479d8f7e1e723c2c7bf0f091d763df875c8fe320543f847eb902a1faa3adc8150eb520c642088348fcf210441f479990a61e623e5c8530fcd1ef63de87ca905f1ef441847fd8f7a1ff23ebc7bd0fad202e405882e8f2b202c3ca477b90161dea3b7c80b0edd1c2642b87088f87215c3e1470790aa1c1a3dcc8550f711dce42a87728cef213c33b4837909a19da392c84b0ced1c8e42286768c1720dc305406f8e4a01ba38ec72300dd1c6e38e806e8e1f1c6c03740198e1e0062385c70b00311c3638680188e131c2400c53278c96165c99343738dce0dca1bdc6e706f50dd6373837486f31b9c1bc46f38dc21bca382c6e30e091536372854c8aa31b942a845498dca15222a5c6e50a95153e372854e8b5f16542d745b18b2a16c2985c05326154bae13392eaa5db014c97640c98212032299cc59d26714c2632d9308a63f1ba498f41978dd2065a96ac26725a94b1e02192c6a58b09b496252bb80864aea966c10b25994afe0be92be848f014c123424980a60922125c0530495093e029824e88030154200424d80a60932115c045045549e602992788abb1ba42ae455b8dd2156a1c7c6eb071d158637485608ab31ba42ac40cf8082033a065c0410195083e2d1820e87ab16841ea41438086050a09fc043027d17762cf85dc8fb7010c3ed415b80a2056a066c0410199034602080d08283010c0a04145808605122dcc59d0b7116f62ce85bc8bb7167c2ed45d98b3e17622ebc59f0bad08a6022822884630114118422d808a08b2117c045045d0e1e375838687131bac1c4438b8dd60e2a1c6c6eb07194a36370928c8b7716742dd53e58dc24f92938c6e924e12076022881c8abf1ba42af533780a64cda383c707003102a60548628a7f310042d083d30d2d4fde34b812f27e14fd6310829505261a5c9f9c4b5096e00d29f8c62127e14ebe0b5803f275d4fc630f80af26454fbe8ce91c306a2433a9f6d2230b8646ba9f5c6510b8d4fa6027805305f94f9e31c821b05414f9637286e31ae14f8e2d18621045a0b229f0c6ad0d5e35329efc4ab09c14f767f290a70362455a7d4c1ab03623ea29edc53d0a394f6635484ad0d2d4f5e85c81b11fe5207603a802704591ede3db87bf10391eb637087aca6cb165c32986b527ad216e9b2885aa7af08dc2e346ef8dc21bba9eac16925d11bd634d86350dc21bd29e9c69b0c6a4be29e8d0f520a91e064208780a79f06bc71946f18dc21bc2941c28325054bc625485770a951bbe3778867a5e2219a906d2190b4e4832854c5770df93f9e8548fe70362456a87ad2a91f5e06bc87a52a9835606c47d347ada5521eb29d7c4c3275d4f362818696a7970cd434b53c98dce0a0c1cb8372903b21cc9a0479b903a21043cd53c7836222d240dc81b10a61dfa3c3c6530d6a08dc3c382eca78b086c74953c384a63af29d4d3a900dd030e03793a901854f0602184e10a46162a9dfc5390a2d4ef6420881c8e5b15cc99d40d5808e215439680d4a777011c06a53b98ca2171238fc8510e3e01ba24cc49926ff4dfc03753b79036214c42f42f185e209229dac5070a1a07a29d9c1f7272a14ca9d8c7f30e8721543a1484790ba211c33b53afa75604dc9d6c7f50e77215c39d53ab881e14d29d4c7270e394e9e3b181f8a74b1e544058734a747045c0a553a18dd24e7e6c1939d9ab615dc6a1539b864a0c9c5fb479f90a61e7a9ccc6a31093214c42486768fef21443fb539790aa1cb29cac7f710a21d8a9c9c8270f654e461cb8ca08e4f215c393538f86a24ba29c6c183021a02329c5c39907362e8a9c4c18f1c814e1e2b98d34a70b1f8c26453838a6a1c8603787210ff14dfe9bf871ea703104c0b785890a6a126c3fb937f90a21f7a9bec04f06051dae428876a947f28f451f808ca6f704140465379830a0232402c6af0aee12a42a58805102a1ed443883770c061c12950c6550d5e4a82939d2770d3a49ca272c25b0439137626e867f09c94dde1e984daa6eb0ccc198932aa6e71edc3df8806a6e31b9c1cc92848fdf214c3f7536f8222)) (q (ReplayFast.packedGroup 6 0x4d240d18627071d29feab28a7f0c9a1bf443587112aae2a1a53fc575150229faac3c0a107152a062b98a81096655f2967c59f259d56169b68873261d560e0c4958188624c7aabfc6ab0b7d55f60d194eaaaf74c3c3018372aaf320cc3be557790621c92abac5e90dbd55ce99988630de529e653c8a86aae3193431884910cbd29e634f8a78aadf177c1828660aadb177c9f5556b858e0b3418e80caaad3206441e48558c9a15cc42a86fc90871e1442155678c82116c23185b7021617cc2f8808caacb1ac453d556389b6558634386deaabf49d437e555da6321bf2aadc62f28fd5566248858aaaaf18bc3794d798fda35e2aaac4a1020a122aaa9c12702521b1636886c50d2d0556017802902aa5342aa8c2e30471553e19d821caa9b4b3c200554b82b6552609481270d2d551e216865b29251cde1f587d70e6d54e626a9538aa8b130c08b813888cb183430d845e88bb1194309845caa8711642288628aa830cc4149838caa7f04d41b0953d8f561cfaa9dc405079e04dca9083dcaa7305ec0a0553785ee524a11dc5c3047554d63ef8494aa670d542e1823caa631d0c0a4552f807203dc387552d8b9e142c200552b836204da492c119035604da10cc21907c124063eb874c8913130c1e783dc8907120c244430f8e3a1e5418748fb924a24041cc88faaa530444250552788aa1282a92d51b0941548e0a4801304714ff621893fca9271914a4955218f7a1d02a8fc74310954c76317931caa3b102c38f551b889e115c314551984ba00f4024816326b1545e0b5811709e20532a8ac5430d521ae434b551382561a5aa88c117026d543e103822caa1b099c123550b8a1a056aa84c6410b75541e04185f4aa0b174c2fa550389ce150aa80c11f028153fe08c81af026d20263998808a9fb028406554fb8ede1cfaa7cc351040208f2a7bc091277602fc393872ea97304d4a5c814aa9eb024406b54f389aa050237fd27514861bfa339c66d0ce653c698794efa50e0dcaa76c0a30216032aa75c4370afe1582955d3f329a2145c0ac92aaa9d309bc116531da63a4be2a73c271045553960b094d702361cc43a3814a802b4d6403787490fae053400a83ea9c27012c0248e12897b12f434b54e38952129468c54e18a4a489e91792270b0e452aa6fc5750aee355aa6ec67106e5536e08d8148a9b303bc0769130a9af02649dd54d581f603c480454d3882610348ee5073807600fc01e90728bcf1c7440585e6a9a34fcc28d542f8d3e50baa67c12f00695336100821ca9970acc11553879a924e1c69e54c98d361bb294bd2970b21531e31e86f2a98b05fc0a254c385120e2aa60c78b0de552fe2928133297b129426454bb820e0342a5cc73b0e8952de32a870486871e641a154b582660d0aa47c69d280d18de31b948ea9671cac39e54aba6b252aaa58c65517b152be9a78752a95b30e46b9821b16dd52ae3fc8530a7eb4fd41c354a98cde18042a454a790e2218c94452918caa4a42a52c6570d7a0ffc2eb54a382662c4aa50c21b0d4616baa4fc60906f5527636585d6a9370e44a2b54998d3a1bc2a4bc5fd0de5525614282fea9270a143144b478c762d1aa48c6350c7a2dd2a47c3db0b6152361c08696a9171e443d38366a9134be43c587008fcb1f94435544f8cae513aa43c6a7267152163028548a90718ec6815481813e00d25f1c65517c520160c78804a8ff1a7c97c547d8c7a0a8293fc69f24fe4c925a3c63d168d51ee4129364a8f31ac493554778b2e1ad44245475852a0e2aa39c5df0bb151c634f86f0a8df17e497c546d8e4621629add35b03e551ae38f8730a8d3189c1655467864e0dd2a32c26b0499518e2ff86fca8c3020425042bf857e18a2a2fc6430b7d517634e93fb25e649daa2dc32506f1516694b858ea8af0a241c3537f85020de224bd37f092d515614982952695514e05192b6a4d7129c93553398d724ce2a28c75b0365513e1ff8480a89b195c33f867907fe175c3688516a8971a7435785252882163aa24c5e92819511e1d19410a88b49fc2a485fb0c0250aaa1dc6a5109149ae34e926b24fe1524435943aa8871efc3ef5441901e20343889275287f4be42fb86fca87b49d42a4943b8c021bf299cc5e9267150e6999854aa85750d437e53398bae176c3068659267250ac1235437895a136aa1ac78b25f150ce32c85d6a863081c114542f8266132c97c942d8fd6218aa15c2030b7150a697c936b06e9509e3f88836a84b09b41235423a6621522a10c69d27f5507e1ee87bd00dd5076423886aa8370a3c181541984f217d2a0bc2ff06020a3412554158f2a1c72a09c17d027d50461478386a81f4ee42a6540d8c8216daa05c59d09c2502696e813e86231c743ca8310a5e318dc97854078c7a4be2a02c4ad0ac6136a935d3310e2249aaa01c7430e1d5006320845a86330c6418b808ca7ff109c41c53fd8ac612b42ac53fb8c764be29f5c64127c71aac2db53dba5e61bc29d1c28327454f6631d936727734bcc97c53a3a5f24e069b58376a6cf12a499dc4270a914c561378230a60b09dc2fa52f5863a0c6c04643138e3a1e5418952f187b616b2977c28306f54b062ce85b70b7619ec1378629054e08a2241c61b09054ae60b692e8a4ef109c93b40c38072030a948c6e325dd4a1637292f4a5071b8499d527b84e24b026b3c6e11acd) (q (ReplayFast.packedGroup 6 0x4604b6486a704595b26128802f24f6475c12f96bd230149ee128801d005e3b0c76386c7083a1b4c36e96cb25ba47448ce908104a646048e584c324f647442da806d00d201940148025003a00bc0188ec31d8e100427393f30a3614c434b847d0fe604ac81093972d915b2e2e9824aad93535c87f56c78b1216148e7846d23a95b16123919cad87154c2b456c1879e0faa10cc06d00d255142618218ad7f107420056bd84525704116560dad7a3f0aacfd60d03e516d609381290b6a470c1e38ec31d8e0ec4acf56bd887e5aee08380caad7313ac0e291d48b6b09748c0826523ae3b0c7638251005e095c8ce824b0ba216d4aa456b7835644aab5ac6d52a910bd617a9020ad67041c95b56b1878e44aab1ec73b2c795abe21f84452d5b032c7e156ab84964672b54c4c323955a9e07b8445017d5a9604980bead470f1c8e156a1880e0faab4fc27901195a760b1826502920d94b4dc7ab0e955a668e7969788e24082b4ac61309155a4e04880eb27750bd617a91c8a6af07cc9ab8364ad2304940ad568f813e03fc065568d88e247341e784f907d55a2e13992c2ad13028442e5687823e53caa8ec04d2a395a1600e802501195a0e10383348037006c011808ca5b34b640a05681a5ba050209dd53d027559fe024935aacfb04fc96cd2d925b959ee35d86b90801507e02683cf283d59e621084a0acef195c2ec5675809a00fc20293a6924b059c4925673825a12b40d4567181460294314566f883e05e4284854283f300ec0fc87610ec61cec38f8009026d59b617180d6ab67099cad9563f807658fab35c3cf0b860fb2b34c4532cbd599e04884450181599607f92b6acc70104083808cacc311ac23b8628acbf107c250565d880a0f3c1f583dd2cb71f0c3e756598afe1562b2bc47908fe18a2244c403010a1f04244843f01955956278814aaca7046419d8134a72b07d49ca852c8b6b16d4972565184ba0d341b054f382fe53ca622c0851889593e12982010441593625585390d521382002c7d326b200141f555e181f25782970c1f525c204da6c8c1111b21592e01f840f26b14aa604c80d689b31364af64f2da5523e5240cc5af1032208a794cf2d0b123ca2a72c0a72645285650a8af89c9b03b4a724e499c9a1624724538f82da4e3ab24d6331db9376e0768ddaac8f197473b4ad78d2219f426184e115ad591626a87daac8737940b58e7aac831f341f6562d82be045c0a45629ac523d242068f60a78758b49e18ea69bfb05bc0b38dfcac7f4d6439e8136ac7b1d840f955358e3e54d2a8fd51f0e1d58ee0799639812602f2a74c59d0b4653a2b1bc0fd01de376ab1ac34d06a23acab19cdf306763a4ab18cf090b123c3ab17c455019558b612f82591d1558ae01f803d1d2d58a620a84111e79589e6f981ab1c7d588eb11871aac4b03cc07d8dbeac471cec09d55f18cba57c2af9d5f31db2095475e55f384c609647544a0f8096283c75e4f69883657ca7aecf5d1cf63a0c2c18e769ebb3da47aa85851eb93da62c485871ed137e66fe85891bf158863a4814aac3f39bc0d58e44ac3b06ac9d7c119275d586e41887b306f158667ac865d1da549ce03c9272ac2f05ec0a256158eb61ed2b09c14b276214b2a21c4eb2885584608f8142ac1f4aec03995d4ab7f05ccadf560daa621d7a773c59d0b4657626d8cee71dc611146d8560b8b4e39bab04c1610295581e3e38748ac0b01340248e20ac071a1434896018a3a11b428d55ff81be121aafece7f1eb216247b255fb86f218242a755f98b3a168c139822cabef39bc2618e7aabeb15c4254854aabe7167c2d08507080157c616c830e91032204442808c90f721ec43e808cabab010caea55ef9d4e381c19d8ef4abdb05f40a24ad78b3a167c56b8ada95b301bc3de83e495af2b642f08ad6abd716742cf8a9d1536178454c55d7abae2a42af4c59d0b3e01dc03a85f48f6f0e6c3db884cabcf01cc95d55e5aba61b7aaf1ce8f0b4e3b8a50acafb0bc22bf2507c59d0b3e283c50a85e11435549e0859526abc31c7cadc5415a82a0c32aefd2e505f557760d0819d2645576e30b861f009e015424555d984e208b2aebce611cb20cec6f255d5823e028499155d38b3a167cae8c089010e17d2939c083021a041c93955cf89aa5312403c80726da0dd2ae6c5770ae632eaae5ccb90aea331a390c7210a591fee1b287fb0a61510e209858307d6510c24a55c98c1a185417f55c78fa61fe2ae2c20b0669570e97295b32b83190c2db550b82f2542aadfc11d027d56f621b8486ab77144428a8696ab731d8c0fb55b784d6092aadac11d02e6056aad9c203045156c608492b6ab5f56bc16e82e3233956bead782d7204207548ea55afa362075480d4b8f8d3e1a6c5c755ad86620a4c1c355ab82f604faa12c5dd284a175aad4c5bf04e616daad3d34902b543ee87d8fb9035e41baad2c6450599568e0bf92baa93b1ae4a4e8696ab433f7c8c8829f23a9567e1e5959d8d861b3c34b559b80a2013c0f54a7f94fe2a12accc1a31002068cacb838e90031a5440055978c4e0a4c14a8868ab2b1ac49875593805e08b2ac8c6af09525112ac7c3230d6e1c8a53fca7f151120864108858ab1b21843f3865e9003158421e880094ff29fc541558b87fe1af428b50a98d5e42a29d3c71f274d562632182caaacb12342ef865e9503) (ReplayFast.packedGroup 6 0x5acb6c90cea58b3f0caa980b721020454012801d026e4b1407480f301ee03ac89591cf20421084b6b808d23a205d4ac990cf0e721d0c08a9654a58b554c05b811521025b7c10c963f2d8a420405b95532dbe045410c963f026e1ce43a191d12396100c0188ec31d8e101420691cd239e54b4b6b95492256433c36e92c4ab2711c48e65553a10253b405b8153230242047618ec72b26554c8675593843204540af94d38dba470c19d813507af1cfc3d58366816f42047618ec7016e534cac98fc3035e0f5aac9c0250da653b6b5491d08da7108c36954d39d863b1c89581ab07af43fc096812b2d525512167c10b08aa53b442e40b7a10200ec10c811507ae4bb4867815f016e44ac0d581b121fe3f0c8e9812d02560b3c8e894d3239a564cb5b96c5881e472ab5bc15f009200ec10c93590eca5b1c0fb559381d203eca7e8455239d534e024840909e259543a4874d26b21ff40f8852c859f3b0c76386c4816f42041eb92ed219e054c8c08ec31d8e534c87f812d025602dcb4282cf2a8b1b148e842cf821e473c074815f009200ec10c811508264d6439e813906765a8a05bd08102a60f5c97690cf2a8a3f0c0af80492302086408a802f030606048e891c3067604e439e876d016e0874a668017233a0b3cb6591cc859f1024b6940b7843202dcb2591ca858b0b1430a82ceaa8b057c8c08219022a00a4012802f2cc6041c95b818110ba0a648e18285067604e439e876d299a5b12a69d2ed219e057c10c8029004a06bc7e191d32cc6041c95b80cb08aa060c0c08299087e473c8e591d12386534c19d95450e7a1db43e3821d002e0f72976c025024a43fc0d581af22563f0c0ba966287af0214201841d0842108c8e691cf23a2472c0b592ed219e04941eb96b721fd4bb621191d1239610748e683cf0842473c20184f125da1f34b5043d780760864014812521fe06bc7e181c10196408421f96e882a7420401d8219005200941eb90cf024a43fcac98153225605d4b7196dd2dce06bc7e191d32cc6041c0e080cb08aa1074810843f239e472c8e696e981e2507ab6ecec31d8e5b748e556e7a1020f5c86796e32dbe054c89581752b26086408a8029004a0074b1f91cb01d202349618421239a473ca9d80f7087e5ab2b71cec31d8e05acb6c56df805e5b9a0a9d1cb07ae433c012801d2dbe5b8c8e7842102a60232b73c04d00964734b65919cadc70f5c867812521fe420497096e323a14b8607d81ab02ce045497056dfa1020f5c867812521fe06ac0b39593022a03a4b6f91cf2dc64744970c4c30b124b82b72c47d23a95b8e1eb96e1a19e3b0c7639552adbf03a409290ff0356059c10c81151d863b1c0829021008e58fcb6ec4c32db3554c8e8559387ae433c093812900623b0c76384032d9247348e5840f23a205e4a95c50d2673545420043d7a1024ce48e691cb2b2610348e7969702be103c8e8801d022a10348e7841d2dae44ac1eb92c32db21d14014802f1d863b1c05f8fc3259a119c2378629055a08a205fc091017d0f5e20691cf00ce057c082810b20423f0c04880bf0e5e4eea05fc1b100ce1c9c39d80bf07ae54aab6bc183021e5a12ac9d339239a472c20e908102be012401d8219004a00bcac996d7010203a4387871f0e861ca436e92c52256598c08781011f86473c8109667053208a2b6bc15f009200ec10c801d25865b643a496d726b15b660c1912b030a4b1608a81472c12052427392c527dd5b5e0c196d6ab274ce48e691cb083a420401791d12b26169411496d90b661694261841d02be012401d8219005200c47618ec72dba0f943e187f50e365b7c15680cb2a9a139c29856df9f865a6607b80eb2d315b76014843f01963f0c2229679239d5b66261815f009200ec10c8115004a03a4037963f0ffa1ef41f296d9225606c47e1810b239e5b6e2c48534adb30204b31810f1f8611148e756d7a25603ecb6ac0ed2d314ce684096c9267247448e596d189e200bc1e784c3045a16941f096d10f815b4e27887392da31f341f55339ad924ce401796d104590bd60a38025003a00bc074808d030a060c8e193ef22560d3412380ed05e95b460a3802f0bd2092c36e93eead9310148e55339a102057c024803b04324ce48e8842323961b748e196c909f247549748025003a03a4046818322565b3e07d80ed239e11d481056cd88aa474ab64c3cf022a0534b20c7490fa60faab03c90107dd4ce601791cb2672169411652ed82be012410c80290842473c8e5952f09123f0a10cc2192386095c8ce8251005e4bb4125533989860f3ca8b960707c14bb610c91c304ba460413291d7005e09442f4822ca4f70fbc3eb874d02951b4e0c196628d8f0ab4aa180ca8b6b59043af423580524ada10cd27b04a200bc369821923ae097c12c9181233a08b499c824a84331b4c93d91cd0b6a433c0368251005e3b0c76386dd23a213c410c85a525da092c8ce91cb079e1b1c84084c307c21f043e6874307de08d4a8b46c78d8e4b72976c5b5219e473436e91d109e201b403481150b820fc43eb874d2ca917461d891c8843316d48678251005e3b0c763822d2302094c8ce824b0b82174496e908123960f3c03684f107de1f3c39d87c304311b4e93d802f0cf21b4c976565b87de596c1f052ed84a2475c12c919d04964bb42eb527b84a200bc93d91d704be)))) (q (q (ReplayFast.packedGroup 6 0x45410c8007023e43fc08e90cf016e44ac24481f91f8603ec0b08025005e4e5c3a181492d964fbc96b94d701fe40820fcc1ad007203ec0a9c1612cfd02de003802502f602dc8e781532d0a598c7e181f9091310348e541f9823e43fc08e90cf02024084049803901d20124091812104323b0c76393bb0e62474c38f816302ca470c8e884d909aa1a5c35d8c4482a7054c8e8841b239a108c8eb8007023a433c01796ab03f2058cb5142f58d921b5496e41f982a6474420d91cd23960f3c01f842323ae100c05b91cf000e04748678219022a54b48ea84f924f5054e20180b7239e001c08e90cf0092047c87f8219005e05940a991cd239600fc0fc84ef23aa54ac38793970392072c81091c925520b4412380992cda46720fcc03f023a433c0b28049043204540a587490e9a4d643fe96dd2d6a47520a9c007016e473c8e583cf023a433c2788165022a595448096a0816f001c0bd811d219e0454012801d005e534c08791d1011a472c0b28403084210648eb91cd09e20f3cb2a87490fa65baa003c219022a00a4012801d210200ec05b91d702a60bd48e8841709fe049487f848903f205d400391cf021e02348e5841909864734026941f2c7e10fc0d796ac800f0bd48e890812d5207e424484ff024a43fc05b91d705ea474420b8153210200ec10c8029005e001c0d78fc32d76070421f90212396011c38d87c32dbd001e0fc8489016e475c17a91d1082e054c8408219022a00a4b1f8137000e002c39e872b0f8e472cb53960d07b907e624484ff024a43fc05b91d705ea474420b81532102086489581ab25da473c2c491cb098607e2976d08109fe049487f912b0356122405b91d705ea474420b8153043204548e584c32c7e013402392e1ad2e4732244c2f523a24204b5492e1239a03a427f80b723ae0bd48e8841702a6420408a8025003a122404692ed02ea44ac07d80ed0a62473c81084eb08ea4752244c4ff29da4b848e684ff024a43fc05b91d705ea474420b8153210200a401791cb079e53fc7e184890f9a5ba4b75d6ab07dd5ba617a91d109fe4b848e684eb23aa11d481080ed2dab071489554ff81d653fc81087390f9a11d41f584eb23a953b68e780fb01e244ac0e09020a5c30bd48e890812d5213fc09290ff02a6420408a92e1026e2494976912b03821064a7652e1a39613fc09290ff05ea474484096e922564b84b6a56e98e821ff427f952b23aa03a417a91d102a605d4b428419239e160c9d556e7a6b24eb63fc85328a6304dc9d68530adc71f5c03756d1869a470ab55c5c10b865aaa27fd0cf09fe47348e582f523a213c405b91d7082e054c84084c3079e5b448c085a707c21f0c3fa8530adbf0f942d285a7045a4602b6ec0f10392408227fd0cf09fe012405b91d705ea474420b8153210200ec10c80290e921d349ac87fd01d254ac8ea84ef2dba473c238902101d63f0cb6680caadbb105cb5ac5830a6554ae236847d29db473c078902089ff433c02480b723ae0bd48e8841702a6420401d8219022a00bc0a5814909de4754236847d239e4084078870f272e036416882472d690bd60a980b723ae420401d8219022a00bc018952b22560bd48e6841b29da473c07d841509fe4bb486780490e1e4e5c3a1814b0292139c20086572dba091c16880d901ce4082b6ed3ef0d92176227fc0b723ae53b48e784152a5644ac07d82f5239a106c2918153210200ec10c84ff219e04940bc90ff2d0a037cb69d021008e509ea3594d689ff03ec01d8219022a3b1476080490e1e4d64b1f87430e7a04d435296d30296052425286b709fe0c8ca1356d381f6161c02493a6a9db0bd48e684712a56054c05b91d722564084076804700524204b6e821929da56be20891caa9db00ec9ad42f582a602dc8eb908100760864ad791cf083e0bd4867812502f243fcb4280e9020a5474a76902085eb00a4840952b225656bc8e796dd083e054c08a8025003a00bc7618ec72da603a407982f501da02347e18149204206143a291c30e7604d419d9181259a08a41569660ada754ac89595af239e00a484096d32dbb06c47e191d32db3042cb1755af9d863b1cad790cf2daf1b343609548ab5f013405b91d70816420401d8153043254ac89580fb0e1e1d0ca8e8731005e212c27c91d52da606ac87f81d503ae40848e480d905a2091cad756d3809a086405b91d70816054c840803b2a564d6c89556b5a33a4fbc2e8c3550ba154ae0a980b723ae420401d821929a6473cb5a91cd2a564754a96c1bf039254b487f56b78e624eeaa95d6b5239a54ac86780b723ae534c8e7841502a6420427c91cb079e0fac3eb874d10955ad6a9590cf009202dc8eb94d3239e10540c181530432009400e841b2cc602347e180e9020254bc810939701224eeaa95c18300623b0c7638129024e5ad48e6841b2a555ad605b91d729a6473c0a990812d63049487f803b04320704a96d02101e25474a76c73129ad534e20f96d6a58b3b0c76386d38d925ad20a9d08102d2470c0b396b0816f420401292c5016e059c0b5912b0da6474205bc0b702a64604840952d29da086408a94d2aa5b02dc0a991812102086408a81370e7e1eaca9691d10dba470caa9c33b06cd54b60a980b70d96148c36c9081230200a4012801d005e470c19d8a9126961382962c6cb21023b0c76392c502be) (ReplayFast.packedGroup 6 0x4540ed81590382475489581ab23a605449ac963f0eca12fc0fa85850a8647420a8d12b000e020c01480fb01e605448e742f5816e433c09290ff01320cdc076912b0386472417182f501b6005c39b4337816e433c09290ff009a088c08e908100760864a1342f5866e0bd41f54337816e433c09290ff0132013408e9081007604543e7870905eb0f3c8e54223816e433c08e90811d863b1c0b5816923a21b4c8e140b79d863b1c05b815f02c6059484091c305ea474205bc4d923a21b0436391c3000e13648e88147043204547618ec7016e09b413986d127de460496e908106760d8ca9887a2816f02dc2738007011600c48eb83370ba2099c8c085db016e139c26c91d10d8e475c19b80070062022c2e882670d92019c19f90ff230210042e091c3010608640148ec31d8e1794414873b0ed213f496e90810676594c11181af05324adc7e146c9a3ae56bc0038031011602dc27383370ba2099c8c0803d080217048eb804904321c7440585e50bb7169c8e543378d8e470c05b84e7000e022c04384d923a2086408a8ec31d8e0cdc1339181067e13f496e90810676150c25f83d787ae04e227ec007010e051c36444f781f659d219fcec31d8e1b340964337816e473427e84f723ae1b1c8e181471d8a3b047618ec7233a4fbc2ed85c3067e047c09690810d321a9c5f98c8f19320cdc37ac7230de90cfe8eb919d0b861b1c003814727de021c19f86c98cfe1a043548145025d0cfe87f80b709f213f427b86c72386139c003808b010e13648e881470052009400e802f1d8a3b047618ec725ba42042a1934b025e0c846438ab117e606ac19f858f0e2a20da363c4d90db647422e8d677080104b6096951289b302dc02480070432045427884ef239a4754a95846d239e104c26c90ff023e420401d93590e920524363826b0ba24672363d1c3016e13bc8ea84f1239a11b48e7841304320124a9584d921fe047c840803b26b21d2408a8149069a075c8e444d9816e13bc8ea84f1239a001c23691cf082611f4810952b0092051c10c811529ae1cc43a3871f029200f48c0827104ce4fba0e5c6412afd02de05b91c302c613648958219022a052c3a587ab0d8e072c8e4834d06c91b1e08a80b72386058c00384d92256052c3a487330e961eac3bd86c72042051c10c8e4d21021b2487f81bd23920d341b0833b2302099c8ce955105c6003c06d46c9828e136489586c703121b22726c11f0d930ed40f546c7816e470c0b184d92256086408a81c7029647243a5834d0f560d920a8d62f1f8502de26c912b2566001c135919d04e24604100827923ae02dc10c835502a21d2c3bd95332aa24b820a8c11502a102de26c912b000e04548e780b700d6057c0b19081238609ac8ce86c725660d540a846c7800e09e48eb82712302020c01487450f86472c2d396af07ca12fcb0b40b7816e472a0fcc2ad0c5102de0fc80490432045405b96208913005c10f41f9822a07e484084d92256052c3a687fd000e5b748ea8489010e474c0a295cf097e47442c1852c83f3012410c8e4d03f203c481080f71f86019c726876d0fa613648958007022a052c3a587ab038e47248e991cb0d8e467413596d124f51b1e003808300524adc14c8ec31d8e1b248c082730d8e475c23f966b23991b260038083043200a410092ed043e470c2d386c8a673001c04180291d863b1c95b86c723a54bb619d94cd05324ada93dc007043209ac13391c323020cec1b146c984f2475a26cc0490432058426c90ff023e420401d86c9239e03ec244951e9c9b1d2442546c989b243fc08f9081025604b408a960902c21d243e9803b009208647618ec70d92408407693592396103c208872ba3a21b148eb46c988e247348e584050e55136608a96090e921f4c726902109b2473c364806723961cae23a968d23a91b2626c91cf0092058408a96090e9239348108219239600fc9ac84052b2513660248161022a58243a4821901f607e68e580b7807e10349ac400784320454003811d219e012405b912b02c207e48e784d9204203b439591d109fe042c7e180390d92473493d96090e925b249ac527b89ce311426a91d28d9302dc8958007023e43fc39591d102fe1b2426c9021023a433c091812100623b0c7638e4d09ce4ce2395c0b72256136481080ed000e04748678161023e43fc0248219239600fc20794268d9302dc89584d9204203b40fc91cf000e047486781610092086408a8419083e47348e891cb2caa592c3a444d983f2473c08284d91f865b34b4744d9800e07e48e784ff23a2472c08e90cf016e44ac0b0811f21fe012410c811501e606b426c81f52c961d24b2a96c7239913fe012801d02fe107c04644d9a39600fc003811d219e02dc8958161009208643b187650e3e592c20191d102fe5a120fcc4ff000e122405b912b01f604748678161023e43fc02482190e1e4e5c0fc94d7204107e6003811d219e02dc89581610092122407d82190e1e13648e6811f21fe07e47e18025003a03fc36491d102fe1b5620d808c8d93045410c8007023a433c05b912b0912058402480fb0e1e13648e68743029613bcb7244d98f9a13648eb8489005e5aac8e583cf07d9136600381210246122405b912b01f6047486781610092086408a8ec31d8e13fc387874309b24734b2a954489ff00fc8e544d9883a)) (q (ReplayFast.packedGroup 6 0x104162567f8c6218b46844461885a1182b3ac0bb0c7e0a8a066c109019959ae84f8fdd03624532b33c28f0715565eacb88010719599624687e70cc5153e253854eacc704cc84f454f884e153ab2cd671019532669cb8c98acab042406856538c1a186c22d56518c9e1982b25c5e92c771ae42ec562f8d4e17a42de5621a26a42240d59100905f20bc2f243fd80aa0ff401a561b82160b82b06c5e11b2555deabb8558ab9b014402781e8a947528c62655cb8c660a8aae3c0e703cd56e62df95a904514d4632d9350ab5f0a3cacac3a9071d508e85484a90aee508c43555938142033aab7c65905f655bc2ec55878bbe1982ac2c6350d3616ba21ec55b0aba12ec21e8034aaff12e421d8558aaf3191423155778d2218a2ab5c2830ca61b9cb0d556784fe4f9aa07c427281d553e183827f2af20a8aaa4c02b050e55aa051c0cf0146561a40cc62d0bc22064a96554584fe0c1c94693e72a7f1e144325435a86a4c3aa99d47f26d62132a96c5e126c91fee0b887fa95af148c56b552582165492a95c6a72acd54562cf9514802b012400a52ab8b024aaa9fac6eb27e9502e355940aa6bf1a549af51cb8c5e472aa8fc6410b7d02fe0b380bea83f1014a0f549d8b3e5272002c04d0009544e0b4953ea7f301549fc5285884e4a1293dc6b124f554460b096508ce75734ae5415580f605522ffc5ff0ce5473619391ccaa1b1934aca54ff82d2594a19fc455067d53de07894d6a9db03c49dd54d9882259aaa6ac1652ca9534e0789666a99b03aca7b423b84b208ea219c25d2a9d0b3e21982cea99709b4b655491886e5962939c60f24e5519e0d6963aa89305f40a0542781d653d2a02c26f29954fbe07894d8a6f303f4a6a4b478c5e2d1a99cc6a728914bb63179490a5d71aaca0248518d5a2142425c15f10952116356884485e309a41784a7d94fe29f2970c09f2cc94b560bd9500a59b080c97552c5808a4b52959c65b01ce0c0a93dc3992b0a4bfa8e6c28107320dca8e5d4352b29470e0d8908ca33b4db443286f0a1ff063c2a650cf9a4218bc68f5021a6e60de2763cd290e093b162fb85fd29e1393664e8ce7072e2f9a6c8c27526f114be13782288a5714ac035852e9933104c07e870e9847042c0684c118d5616f25f9c4eb0b062fccae3852c97e713ac1f54015802a00140018749029920a60458089048e00bc0ad474b8b02146217bc29105ee02a2395c613090d1b4e32d84848da305c438f46c982120b82363c61d0c4e122a2edc10b08aa53f22e7c0a129fa4adc98b81a889ff05fc27f81408b83183430e82c68b531e4c3b245a58d761482056c2771b2102ae05680ab0c5114d608784a08a63080ca8644fd90d2069401a44eda636198a26cd47f064651b2233c0ed2b710c069cb8743277600340a442f98602187417c43d78b2e192c419434990d61ebca33433f8dd2115c050855f2ce105460a8845a866f089410742f590c24ef42d842e5820e0b8605092b6859f0314111c28b015d0866141885282a3191495b845c81b71a1c33f83c70dbd02de0af9510800f3b0c76380b7219e001cb6b91d0800f02dc867811d21020bd4b548151044602dc867811d2102086408a8007239a013427591d501b658fcb6796b92255036e05b90cf023a420409290ff03565b52003c223016e433c08e90810076049487f8219000e5b4c11180b7219e0474840811508e211f48e791d50b06036c09b87410ffa14d206dc0b7219e0474840812521fe06ac0e0912a800f02dc86794ed0062001c045815109ce5a647e180b7219e54ac8ea84e909da10042e08657044604748408219022a00a40178ec31d8e119c238902101b6475c1678337259a04dc314873d055a205411785a50bc90b3e0a880b7219e54ac8ea84ed09d2036c076912b000e088c08e9081043204548c082cf04d6470c19d83d6859f001c1e3827a81b700c405b90cf024a43fc04c8057000e022c0a884e708021704111811d210200ec10c81151d8a3b047618ec704da09cc13c85cf233a46048e1954904020cec34c81390e721cf48e593970ee61c1c3b680db047a0f44b2782e505c20d242d4957682a3088c05b90cf023a420401d80070116086408a8151239a0bd419f91d704da09cc13c82cf233a46048e191d100960cec26c81390e7a1d049ac87fd2a5614b48ea8583239e474ca938fc308e203ac81044d9867e475c16791d1016e433c08e96a921010cfe8e580b7219e056419f91d1016e433c08e9081098600c4003808b02a247342008657067e47442ef82f5044602dc867811d210204547618ec72cf614c4aa485d9066e1aa4135918118220cec8e1433f8bbe05448e680b7219e04748408007011600c47618ec7258a14348e184012cf6195caa485d90d4e099c8e591810b4e0cec61142f585ea56bc8eb42f5859e5b148e842cf816e5b820a8c0b7219e049c0948ec31d8e0544204840b0e55054611180b7219e0474840812521fe001c0148151233a099c13691d705ea06ac0d7912b23a63f0c16796b1239d0bd605b90cf023a4204111800702a24674133918104d6470c09290ff2ca602dc867811d21020864111873f0f56001c0a8919d04d6470c13395532301054602682f502a2408219bc0b7219e0474840812521fe06bc99c8fc282a3088c05b90cf023a420401d812521fe001c043808b0432) (q (ReplayFast.packedGroup 6 0x180ca6e44c5894a1312906d20d2315131629284c4a8e70d6c1f39472ae1b1abcb8657c98c9a1c0a3c3c5e10f0d5f1e1f39724af8b1ac4baf57c3873a472abe0c4370ac1153e0c4854eaf7f18bc37b57b988621582b4fc85b0de14bce22f856c8a9f153c979942090cf1954141839b10ce5262a53c04d00965c929dcc03b007e133294fc3f90a414a161f382332e493b1e2bb8ec7108133962408ce388361002670c6bb0dbd334e31d866f0cca4ee499d4cc9a626529c38093330cde5da265fc4212d3d32c621b979a8c7f18fc05d9284994f15d462bc6af26012ffe352929e933b338c6698ce5133a32fc357857519c218bcbdc4bad8d5e51124cec99b133a160462b8cb10956338c6708ce519a61ac435d85390a36145c1fc97bf194e21546649293148a2ffcaee884f039e2164106820b24ea4acc9a38bac97ff2ffc9fd57bf8b0232c46718ce119ca334c62b86b10c5e4ff466485732f734c04435871125f22ffe34f8bfe9963266c4ce8cb119924a4caee8437252a315c2c08ce30ada3394bdc8bad26a25ebcbdec4532f770a349b057b9a68e21ac388947117fd32c66588cd319ca315c3588ce324d715cc93557b78306023420d97b5883e120abd9c4ab0a72146abd8c02b005e06a2bd7c0e70b0210dc52283f924f9548e3a387772a455eb615b86c8af571a5c0968555035152ee0bd92ba97e7169c62140cf819e0344ac99655297600a4040813f2c411d46040813e8e1710245f941938e161d440c9535d851e4d72bd4d585276e4f4abd3c4ad29215e969d49466addf1044b7757a38c825ac2ac8c5732b21055603981548c6f1a8431b57258d5a5c92978c6a125e159fe317967ead8f15fcb6354a18c725282aecc2072bb1136634f84d8aee70c54bb957a182ce58fa9ebd3d722f15e7e104824eaf3b15b4a48579b81ce49f2407c80f0b155e669b593c8af2f192c32f5795872e2e52386c80b0e194f2619393c8a973045ca5c579385060dcabb0c6bd2ec1345e68b85731a3d5e466bf85731ad915463d793310aa15e3e35595c0af1b039c0f0578b895a53aabc4cd8f29d612b42b65787892218c43315785895a5ddabc1c64d0cbd5e063188b48a6c31ba49b0577f8ae65222bbec3992395584e0b29612aef70c1c5ef549f831e0dd22a8d49f0aa15de6bb88b70ab171604ac55777831253aabbac0f926b55dce14282c6aee3039c1d383150cb65252bb7cb0d2e822baabb6d36d10e61ed499984a90aee1c14300c6010aa15dae619818f153d5da62b9933aaecf039c17e5741874e5d02bb0c3ff0a410ad614082b4aebf0c9c1cc8ec525f25d7cbb042b58c9a49ea153c2a7056a18a210cc65504315d96320932b08b556261449588aec709fc1839674aec33b14a1a575f90b2180c52192feaebb290c426575b8e224f4abaccec5286a180c3d65751804a5d423d6c7ad06e55d5e2cb8d7caeab2f74a998c3caea72cec9468bfcaea301cc0a0427584ea4b5aba7c081063d1bd62ca86f4ae9b0fe41ea574b80a2013c0f057498082118a1a1c34310bd5d1e2189348ae8b564c9495743850249eaba0c58101ce5cfaa42c85f10b221249a79484904320849b2573f8cb652941ff927d0d8e120c21682ff2e7b1084a94419789661584b9e8196aadf0a34ab7573d886215b2b9dc2f904da505ab9cc17702b5472e32691caae6f58440a1833307112a06136824c9003068c2be8801150134a64208d2921515c3e37286fd10da5c3c435481b8c5a0c1ca50881b27cd5cd605096baae670c941a25731843652843cdc79b06895cbe14f9080ae5b086c8375615ac2a06d2a78c39b0caa0a0ca78572b81ce196c9a897298c4e0bfaae3c57f2b8d5c9e30e82caae4b19442e45723ac22427a9c0d3810de15c8619296f4ae3f0a0c1bc571d864a51b4a3f571b8c5a20c2ab5c5972ad55c5e0d197169b1f10dc6c7571995960f6c57c57178afa065ab8ad2750ef95c4e2b69294a6530ffc35e8657284949de32a94348ecf4ca493b432f81ce0be2196c32f065a1c1c3b3821cae2308dc2e4570f90924cc4a4245ff8dc617fab86c57724d55c2e32a930eae1319343179434ae0f2bfc9e98af88cef039c0f445ff8bfe19dc424936d10da55ea2ffc6070bfd5c163269434a33b46744265703812203ac06041a5834e069499156a3885a117aa01d403029502ae05596a2ae030ff4a1256ff808a16fab7ec6f10f3b1e7443256fb853e4472b7cc61f0d2d359e193869d1acd5bde20b96e6adeb1a7437096f3894a5a622aec4370ab9359e2528d66891f123c9d3556f848a55bab78c64108bd5bbe2d383deaddb1a9cadc55618cfe5582b75c1af1f655ba6099895eadcb068c1c556e18d72175ab6fc6810d121b7ab6ec5df2a11359e35b8d66adab06ac26456d380a601542ee56d1884e1122b67c23710695b36aa38a7cad9700ec01f84ca8fbf1f7c3e283dead33165cb4c56c9a5ba050a9e5c03100664f2ab63c43726a15b1605d8fdcad731fac41b56b589661a5ab58c0332b715abe0c48378a6c3196c9b04f2d835a3cb2b56c0a10351451e8a381b1213157ee9a78a432bf55aae0148140ad53111485948439086198ab51c12d035152bea5781b4ad43474cb2a8fdcaad355a432f51038356440ab4cc6b3109151ce0a3852085d31e243f382e90cc208cca3956978c26189c166568d808a) (ReplayFast.packedGroup 6 0x2dee9e28bf886bf0d7c1df8b7aa6fb167c2d1826904954a9695280530c2e18841d4937d254b1a4cc214b7b96f6185c31083a725495dde02185a30b42029c08f8034a93f18bc31a8d8a96f72dec1af9865172a0c8c544839117662fac2ce8be10c6a1a6c34892f910b2290ca4f83752eee2f4ac32d86506be2dec2ce8b9530ba0eac74a58658b3a168c117586385021eb2c2fc1d9025d61765f0821b16415fc62cf85a32c6709b4125435f96f65fc41af8ef8ac4f1d7c0f9435f86be0e9c5ca435f8b3e168c1af8eaf074e093a1afd8551dba0d7c2ce85a306a2386cc2e9627010e05cc1169632b0bb615476e859d0b3e168c2d0811d2c6657e41168f230116170c78281590801589e0e781c303b238fc7338dd501da4aa49cb875f03e604fcb1358599c2238c42e18e20aecf185c3109766afe3167c5bd8be5074e3be2beec21b1d1d5e4e2a393349d6714e4a624b7b8b3e168c168824f1d665e4c2cf899d074a167c2ce8d870d26168ca4d8c4916f608bcbf85793af26167c2d182d1049e3ace11b8eb281ab026406a875eaf270c9c2cf859d1b0e364cbee97929d673acc1d58eaeb0ab61241d8985d30aa61641cb985f1d656156c2a8693077618841d883870b3a167c66f899d30c31784674585fb0ba1a4c1dd862107620e1c30b83c530920bec2cf985930b63be2c2ed8550b3a167c64a8c9b0bc2327ac2dc39730ad6166c2a8617078a1884c2483b105f6614ac2bc99d046e2ecac2ac3bb0db23c8ac29c59d0b3e2f945f485e117c16146adf8e30b09f35dc2f08d80b09b39cc72e85c31d0d0bd631a869b05ea4f4ac25c411082e3d02c24c59f0b4656dac23cf3b0b4e3a62c22cdbb1b82130c6d15843b07e56ba527c987149e08dc49355f7abee3792c20d60b1d0d60fe0cd819f264560aec158ed0a9cb362ca728c4caf2b5e54602583d83ae0e32a0cc59d0b3e1084a0c53cfa79e378e0d881ad1bc508ae2ce85a3045560ee6d48e5f053e3962124c26d049160e671b8e3b053e369a9e7d3cf1bc960de7498ec3053e36d2746c25d04c23a32c1ac59f0b42143420058339d16169c75a560bac163962c18d6311ccd5836b068d8caa270ceca8952f78fce4bdac17c64f0c962f92c16c0e3090d0d061928340b05737b42618ecab05316742cf9507810a541ac13c69b26395e962b88d64856316742d182b1045709bc1155619ac323dc2b23ce872c8e397aa72c21b16fd1ee67378dbb1c8a03cc0b397a487430494a7242eb8a1a1202173c16d25d20d9407680f90f460b9c17587b905060e82c12c33b231d5ba6b7488baa947528c697481b84fe206a51fca3f11e5608e6278b15026634c2c10c0f302ce06c40f9537b883e4dea412d363104a5c9294cc58121711cae306872a947f01ec03c8043008a01fc45d895f147e4a644ed581f8c8617a42dd434386864be2b4ac60d2d29169625985a4901f203c9988711267619a49fd581d8e221bcac0dc41b083e1202c0cd35130165e6a21ed57f148a10f2c09d4710f3a0d12b45c0452d155ebebd785750aee3562bd7cd410ae634da323d64b0c8d4a1632182252a9132a602880550a4126964d2856f19520e94c094ca9934a068c2b78ca92b365664942929313d14a162b781a32b3656642ba8a1899530e944d24c5987b650ba4d2c56f19d2339c66a8575198232a44d28c58995352643798cb30c764ff465449a5896610dc9499147133a26944d0886110b2209c93a9341268e0e545d79285051a5ebac0bc315059151ce3568237268e0e74437886d104e1e7ca399724b02b592c32185e90a6216eac09cce914b62964acc58118b020792ba4c35104791b5602a86d4aabf189c30a9748a7ab10b4ba647d9aabe1f6297fc4b3086e451a90ed21d213e130c91642ed90d61ebc436879910de1e049de863905020c94351821b29424bfc15083412fae0d142d8841104c64f52173c2ed0c060b9ac07c28107365db632a86ee8e0b0e646b3455183623f5a1bdc57709525db42a8837b10d6180c38248438c62193c18388432ce94e4e9c9952cac2b58541bc580da6822094428580b88321002b7cc6e92df215822ffc4a50d5e17fac04c6ad0e0950ee253943ab00f10e4071848aae371654b8d53358b2a18d499a93d2b00b2164379444d821659e2223c44d0bf6111ac01c63b2da16006bec88588c6f50849db8636afff4ef4a5054efa6da219437946ef8dde5ffc33594eeafff4c3c33286eea50b5e6c94292b2affb0e64a8657fb8d6255ea3dac63d05021ed4431818f25f219ac1bc537f831e4dfabfcc78110c21bcabfbc27304555fd61988293071d5fce1df9308afe3086c74a4601a4ea4d3c25485770c0242a2bf7c64d285510ee21d83d4975b12a42bb8bacafdb1a940998344afd70e941e557e98c7651fabf3c0a10069532631a94c8ad6b1ba4b5a57e3afc64be2bf2c1e5014e07a2affc49f2bfd5f8e9b58378afc324040a457dfaeb620f2beed36b27a55f6e10897a8aec30a7c18652f1afb64bc2a98c62708b5451e32b83ff2ec207342454fd9a28e3f62964d5310f464b22bedd3b728415f6693a9346a37308dc8dc5345873a4d12bebc2a501ea0a82beac0fd01ee0a8abe9c431148a4c7aa1ed34f28795f462139422af9f063c2b99324af9b1e2c38146f78c6a1bdaa5ec52529795f2e8e9902d05b246baa6ec7030e02))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2427885c307e10ebe07e80fb075b3b2c1e18e6e830b3ad447b8e1f02be1e5401d804b0e8a3aa438d86850d261a2c2cf867d030a3d04b0193f91e760eb4a8b41859d6a23dc70f815f0f2a00ec02587451d521c6c09886910cfa06141d784e70a86549c27143af822e057c0a683ad86aa3c941d683af1d953aa670f859f0b42100c7358d970dba3d242058f3b0802139c4254d9788061a14349868b0b3e19f47a084092c06365a735ce6b1e790ebe07c83af1cdd39ae20996290dba3d024c0c65d0eed23de75a83c51d960954025803b0db23d243b989810e3603e447b498182ce23de1e38e6e8f2b09643bbc6d91e910fa6273859f0b4213bc27c8f4119c63cea11ec04b04b21c6a11ccdf526fa3ad42cf823929d208dc74b833b153508e611c816d1c3508e611c823d1c3d08e602882390086047499183e90eee095c025879511ee26046eb80ed1c370f247374981813e07046dd80f31cdd23de0288043023a4c8c047825700962604bbb809f01c207047228dbb11ee39bc0d6935a93033c94119804b0c2e18846eb8303130223dca35479580a216742d181d90386073c6eb93f11cde391407694051c350fa63bb82390086095c025861f0c4216742d183510696387c7928051023a4c8c1f481d9039e02bc7378dd71c8a50140b687951c374aa4b15946a8eef095c2ce859f08061ddc70f8351260a1ddc70f806b00ce3d24b14840b1e7611c46eb8b7b81b2548c398479581da07646eb4239a9d208e41a583b31e491dde2ce859f08061dcc9828f488ee7100cc25840b0b8f60d479d42399bea05a412b8e9704020cec11c87730f460d821f4c3510696387c0e18f24847b08f41a8825706c9032604f80c8847b0d443d187430ee61cd4009814880d3375c07580b1008e167c2d1801300d21e540e781bd1c3e39bc08b81611bea5a4c3988777047a3ad412782d10b8d08f601c8b7b0e8e1a14349868b0b3e19f412b8351047a1c7c0a7840309ce0fa46cbd3f91e751e5608a8e450232046c6fa8e1f008601449f8473584ae0d4411c45c79bae03aca7a87350f2a167c2d1824b25624df41288e972ec23b2a034c6170c4201a4181937d05fd01a66eb8f250b8e024407589810e621ddc009859f0b46093c75a80691c3e046c08b83551c8a37d411c825716f74b1c77140699bae3c942e3809101d626049cb875f0e621ddc08a80b100a201a472293f10232010c6fa406980a23c940e881b91e8a39bc1158069008660846fa40698b3e168c1278eb500265774034834b1dc629361dd8efe80d308e45cd80690ae607da2e3c59f0b460b4417185c69303167c2d180d72cda0b442e3c24f1d690d7e351869f16ed0b9e07680f91b9d0b7e2ce859f00fe17d216ac1ab26b508ae2cf85a305ce2934115898104965fc403e92a505bd08ae52682e705aa08ac1af839530aa185c310869304660d541a583030b8e385c0e6838e949b0b9c115835f072a615430b8621149a08cc1a582fb077e3b72526c2d506da61541af822b13024df430b82e70c420e5417f8393072a0f2c76e81c1069a386a4c0c2e706be0e5430b86211b2e0bea173c5a30b3a0b54117822b06be167c12789811d160b9c1b6839730ba5e524c0c5a30b3a0b54117822b06be61541a58e8f16f6167c527822b06be0e54310869330b608dc1c78a4d307d0b9e2cf85a3049e167416a822f04560d7c1ca98550c421a4c7558e8b069a384402882e7071e56fcc1f8de90676257a173d7951302086c5a042d584560d7c1ca98550d26167c2d1949b2ee2093c1738bb330ae3aac1a68e1105aa365e1df8eae85cf16741af822b072a1a4ca4d97711302167c1cb8beb1b2e0b9c1828be9305e609a173c35f04565dc4c2a83971b2e167c2d1824f05ce57e4310860f058e61541af822b0b3e168cbb8824f072e365c17383950d26526c5f5859d130218d45f286b50c2e187c1e093d317ba218441387e70dae2fa4c1793270cbe17141aa834b091a0f9c70b848503b63d726cbd77130a5260666f839717c10b7e1af839505be08acc2a859d0b3e30144ce8cdf30c226025bdd85d17292616027805306050b7e30b86210b3e4ac4a7482fa85ab3aa46cb822b06be1a1434886930b3a19f41cb82d505be0b746758cdf1b9a07340ed8e392df23aecbc98cce93033bd4af7834d30a1208e1aa8e168b8f2d042ce8cdf30aa168c11797dd18090b9e77a834b1d7908ae64f82e70b3e326c1158ba50ca6167464a8ca10c6a0c142f097df0cc108ae1738315166e08ac1df859d16f63252173cc9f19420b9c2cf8c9b130226142ce8c9530aa1a1433e85e11dea3b6413088232562171c9e286b3078231ec74386df0a7203e495c8c6d07b23d22411c2e71db20d7c1ca86170c420bec75e82d71749171e2cf8c9b0c96167464a85e10466171cbad882285cf32842ef97db0b3a325434d86350c2e0d7c1ca86212fe20bec5d285df07824f4c43093bd0f121f9cac285ad0b3e326c32997f10bbe26044c2835f30aa327c330865f04b60b5c2068eab05ce39721afc59f06be326c2ce8c95193e17847358f3707563c8a735c59f06be326c64f864b0b3a32542f08c8d1942260c4c386d72ba64bdcbed83b3079202b47948e6aafb75f6c9e252f78c6a0eac1e093d31cd63ca497b8860a78b167464a86210c1e4f12bedc59d2fb632529e2c2c7166e) (ReplayFast.packedGroup 6 0x36ec07596b70fee14aa11ccf41029a3cec2758d430b3a34f431a869b0b3e34fc97c8861277a16b42f08d40829b167c2d0980a81872d5405d8cf280d300246fa86850d221a4c33e80688027004c79e8f45001237d434286910d2619f42c18f4100d35a1cb7c8184802700246fa814d1cde3cf434286910186391496a811f2d0e12fc7a08413002608e470f851b2c26278c3c9977700d236ea11cc0091bea010c30b861f00a20e8424340c3801237d479e8f4500861a1434886930cfa0624b7c81851e8208e406187f3272e1d0c1698e1f00a2047411e9323013e023ca768dd685a7046c1f4814a847b010c028811d03824fc211cc0091bea05940ded5bf1c3d061626a8568829b00246fa814d02c205bc70f96451e8105367a28f3d01f600246fa81f70ebe1d8c3a187f701863d04a7980091bea045408e8e1f07d25822061cf3d1e8a00246fa84130a660fa4009811d1c3d004e7a280091bea010c30b861f07d2387c028982d264500260c28ee302d2030c00482391d9608f46dd8041029a06f4737961f01f202847a185db1e7a004c7a2858705a63c940fb95db0ec64c8c3d3812506c20d3470f4013818600240de961f047a36ec7378f430bb608e476580f9030a3b8c0a681690aa6074470f8117002604e425f856885a708e476581bd1cde03e40c28ee301860024b0f8169039e075c0fb8e1f1e8a1d7c08b83e90e8658220dec3b5047a36ec02082390262185c34886210d26167c2d185a105a6014c0de824f05fe027c0e094ce85a708e476581851dc60ed4792823d1b76053475a976705ae0d2c5c1423d818600240d888f6837b185c310859f0b4606f40dd82ff049d08e60618009047236ec0d88e1a84730f2406180090f72587a10ec04b008e1dda061c1851dc6098412e8ecb017b53a474b4009817a061477181690012387c08b80c31b76053409a83af002505360c28ee30b3a168c19d8e971dfe0af411740c38012387c08b8049017a3cf40c28ee302d200ec6cd859d0b4603dc009813506763a5ca7492e52bf208bc7658eb51e9258a414c83510cba030c648830f193a110416d82d32669004e08b80491e7a061477181690076167c2d087390e7a1d0c9ac84032c52101c79d840109ce05341a897f11d69002605e8f3d030a3b8c0b48131007601442e3873f0f521cf41d680091bae011c38d8769047a3a5c19d94ff026a391408a8013043a1e4c6dd829f1d9608e41b147938b46168402097e6847b02f479e83ad0b8e00246eb818529d23b2c0238ee302d200ec2ce85a325ca57e41178eb51e920a64af84009817a3cf41d6873f0e7a171c02881851dc605a401d859d0b461e4c76580091d2e01141d08e4525ca57e41178eff1d6a3d2414c82bd047a36ec393809280131cfc39e87931d9602f479e83ad0b8e01440c28ee302d200ec19d94ff026a3914004801307421c6c02087691b760a7c10e4793830a3b8ca748e9729fe0734722473f817a0ebc39f47779bae3ad43b9c26905e64cda39fc03b017a3cf42e381851dc605a49ac804b1d6a0614771859d25ca3a5c19d88828b8f100c20984070b8e3d0205ec7931c8a04640c28ee302d21dcc09a873f0f561e540c287771dc5024e04980f501791dce3c98e45030a3b8c3ca8169026200ec34286910d261a2c2ce85a30cfa0cec74b8eff008a53a4afc881d045e4b9415e8ecb1e920a6475a8dbb01ea012cb1c87290e3e54743b98f3b08e24fda3c9c79311ef39bc1e08efe8f270614771816902621e4c07c80f301da3b2c6dd8dd729d20104bd6804f08ea0e84b248f451c3e0fa4a5c4793830a3b8c0b4879303e51e562ce859f04a209947a484210be91e4e0c28ee30ec61d943c987471d2e061477194e91d9609840b4803b0b3a168cafc822f25ca3d2414c8eb52a3a0c3479d82d908e2375a3bbc16906cd1d1e3b187a7062305a412e9552830b1e5476583c71cde059c0c287470ec60c443bb474781f207ca188c7951d96098c1e38e6f01f2059c4c0803b0e8e1c7c3b98ea8830b061418881b11b76176c7a147b9af5a3bfa0c2cd971cde06143938e450f7236ec0d788f707863b2a47bc0f511ee58e26cbce450f7236ec0c2872728ce23dc7358efe8f7339144c083111db23b9c74b8d970f72097ca0c8f489b2f0c440338d970dba3d243b9840b1d523cec3a4873308e2535c6eb4d97821601047a0984b1b2e10247a481771e7609e49614981809626023dcceff0f7239ae1db8eca8f7339bc0b38e45007603e438f87310f72375c95482d91303612475a47b9807639bc0b380f90e3e1d8cb0f831108ea3d140fa85850db63d02188c13100761a4434985a30b423cf473598491d6a012c1d787951d9609541e38e6f02ce3b74792831105b2375c02789810f72010404f985f00691ee64c083c730923ad43ca8ecb04aa012c735803b1b7623dc3dc49818f2a3b2cc248eb50076012c1d78255078e39bc0b38f3d1cd63b74792831105b2074c6eb43119e7a260473583109dbb095402582d713020c4276cc3b91dfd23de2ce85a305320a7ca738e968f2b0edc77f43af9e7a0eb607e80f101ee3b2c6eb8dbb01923bfa0c2d8490e8a00ec75a804b11ee387c0af87951d521c6c0c283af1e79061675a88f71c3e057c3ca803b00961d14754871b1db206146dd80f501e60eb276cc7cf083e10642108f411e76)) (q (ReplayFast.packedGroup 6 0xf3c70a82b10306107c03386850d2211d42908ed70a8613e425f83eb2cba1f3c05c873b1da602dc26a8dec86f70f2415842e78012169cc1995e306a2383a158c19501ea03ac04d8dc91cbe11d4238809b061e1dccc268e871ce6382c34286910b3a167c741852109f2351ca74960a832b06546de809b1b520ac41738d9e8563026c6d48471074106566d282b11b46045c1bd84f900120f3c0ca437b813636a46e1837b0392367a1bdc09b1b520b9e07782e68563369404d8da901d2187c307817b0562139c2788dc106f6367c0788dbf083e150c26a846309410dee04d8da906f60e866df80fd05cf0f246d742b1856236fc07e8daf01360f246d442b1813636a400483cf1b4a018c03382b11b3e03bc6d7830f1b8a0b9c6e181bf1b4e046c0a587490fa60fbc2e18a4c85cf0f9c30b861f0ade122a158c009079e369416d8da70477046c0ca409b80ce002407980ed05ce026cb128d9f061e1dcc6e28dad08e236f41e785c3047636941588da702360dec1f789012c110dee2388dbd09f211d46e142b1801211c46de83cf05b611d46d18dc309f2581c425423b81e6026c1739625061e37140768d9f0ee636b42388dbd0b860ac402783a104750ac6004859d0b3e011451785a71b5508ee079809b05ce03b46cf87731b5a58941878dc508e236f42e180090c421a4c2ce859f1b6a0ac46d585a703b236e41c7899d0a8a323a10ec0190fae536204dc2e701f6026c3bb80c91e11064603380651016179204dc00901da026c0c88dd9079e0b9c1878de10b461674a028dcb0b4e010403380e90c2e187c245821d00a208ec20f966f02f212fc04683e104d21f046e687cd29b108ee04d82e701da08ec1db8dd484770b9c1878734843b03b46ec800905ce0c3c6f085a70d0a1a442ce8dc7043a107c6ee851d09e234f40f88ae4843b03b46e3800905ce0c3c6f085a70b3a167c10e8ddd2c0613c46a385c326fa373210ec0ed1b8e00242d382e700ca03a42ce859f26fa3734a6c85c30faa28c43bd8d9129f237420cac06300ce1ee20c8c0ed01361064a938dde8137026c2ed804f075a010404f9323022a0ebc7144135b08e170cc19409d8d620c9c1bd409b9b2e013c020809f264604541738773061e168c2ce940500ae018c0338065001200fc2c9847508e2336c0c88f531c623af472b8ea71b3a0f3c10e81d90402381c79b81ab04561be437d823b026a1ce439e87cd0e9e1c1c3b683eb013a026c95a964f09e615dc41885ab032a0dbc392423b8b461674a0295ef076e3c8a0c8c5a305ce1674a028d9708e206443b980090c421a4c2cf8e391c6e382472394d9040207642e187d5071e390c4ce877b04560e6c11d4191813e365c5cf81d903212e7eb6c8e288323039c2d182e70b3a5014187809f009e010499181151b2e11d42388cdb0d2619f434286912df21dcc0f6862103ca0e3c115821d032237dc75b8e99308e06ac6af876d0e7a53fc5cf4d5fac9e0cec5cfcf05076e3b920c8c04f0082027c991811505ce1dcc2d1859d280a015c0338009079e06446f4983303562e7c39c87cd29be0faa5cfc7730b461674a028e8b29fe3aac1db8eae832300241e7859f0b8653644ce87cf03223a541cd8399173d0646004803f0b3a167c10085a70e1206446af4cdb8d2619f434286912df20b9c3b98057001200fc310859d0b3e3aec7528e531c5a3d447ba8201079e169c2e194d91abe1f3c0ec8709071e064466d430f88420c3a6cbc09f009e010499181152db20eba3dcd64102950ebe0a3806300ce002423a8471075e3d3c0a583cf2c810b9e07c80fb05ce1ee4767809f2db23b4a69fc59d0b46094412d822d1d4132460798925296623da526d37d1b59260638d872711ef06b4b5248238356202608c963e843b014410e47f78b3a167c2fa45a98b520c323dcc0f901e636ba3cac04d00963ada3c9c16d1dd51dde07d8dda8e7f3aac4118ee08e6b19f434286de8da318842ce860f0b4608bc2bc82ca8b8f1a44349812f2f5a399a13cc27925ad15e62d185a1009e027c01a86910d2607040dd812e8a8b0e64115452b88121b42220c4a509950fa61a6969c875f3db47a784f91c510eb602881250f250d8e30b861f09090c3e2ce859f26090b4e30b84868027013ca404009802615fc004423d89aa15b211cc4550ad9087608e932280d35aac95b400980d22934342867d0dbe00246fa81851e8506f60b183510e6a0d943bc87a8817b076c28e4069aba660a436b86d91e823b8c0b881bd1e7a104c11c8ecb079239bc79e80fb043a08f4034825d017908e679e801304c203f411c8dd7047a01a4026847d1e7508f6afc962a84733cf407e82610c2e187c069804700d258acb45848480d300246fa92e92fe201a475a41bd82e2574caf48013001237d4021859d0b3e108423680ad0f2a17d479d8ecb08ea09b4139804d0812375c75a962b01de4ba4034c3510379004e7a18f45001237d40098069023e5a1c7a085852b5639ba034c6930cfa1a1434896f9001237d40c280131e8a3d042c288f680273d1400980691e820b4c0048df50d0a1a44349867d04721514b7c85db1b760b6c11e8dd685b7013cbbb42d389ce13ac0a68f3a847b3d14b4988090af108e603486910d0a3d1400985690472145c2388dd7195200246fa80430a360474991808f09ce12fc7a0856b08aa) (q (ReplayFast.packedGroup 6 0x1ac4021964d008a4a3434f886128565d7c8e587e7072a272c16f8c110dee36ec4cc42df8ee6193403e85df05be197c330848d060a26824e5c01f0c2a0a3cb76899893431dcc00f89a12dda4d8437b49a18ade007c306861305f6532c240499b877a1dcc03d8079008a01f403f896b13a21a9cb1789d913aa16f42df92af0c5e19342ef860d0c2a190c46a8939251a1a7c43091cb0fce0e549b443bd933626841de93d312fd0ef61de93d314410ef63b9807b003a010cb26815b1432272c43588710e2a4f4c35483bd1a8e28121dec0432c9a27bc99884a90a9622d40c4818f13520a3c1d493090716039c1de81e093971dcc021964d139628662ba93d313dd272e3b986b12602272c4e9ca53251a25524e7c69b27f5272ebb888ea9343266c9e989d893371dcc42c927513361b464b586b10da24c044ea46d1939e15bc3688575139610dc25992930346451c4c689d307324d024cdc7731b5e1ac46d580432c9a216493a807900fe266c32686fd0ade36e49fe8b9e93371dcc358885924ea21843c089e9143215d49b886fd1342180c984830527ce2552010c77300f601e4010807d00fe4abc200899b0ade32c46dccdb913c215cc4ef499b8ee61ac49b8870126c60e544cd828f256536f64c98dbb895a55f26dcc5750aee27da6d7c0432c9a216493a8daf0ee5351e2568d47278136ae021964d10b249d43b98dab1b5f25b44bc8dad994e25c26d5c859148649d43b986b11b560e64193957a9b5736acbb888cc9b571dcc35886a900865934431871510be16543718a4d11ae231419186a31092128c25484e111b223742e185231a8e162a6d2c2850c8a605a6cfc0bb02663e726cec04300823e74b5490ac9b371934be84d978af64bfc949494f9492239c4a7821b2f51357e2c081e69a8f1234b634983892256323b9c7731306010c35484ad09c6158c647c07900fe2e7e25096c6930728244c18b9f191e272266dc42d08c5323e3b98045039628f42ca80432c9a27cc35b84a90dca297c31a84d912bd2e7e3b98a09008659344f98a2727fe4ccc431895f2fd2297a572c59527312b4e31586350c5e5bfc5194a4d872216a251fc04300824f42407c491101d28c631d940e945f010c33c868709c5201e403854a939b4194b7590f68ee71dcc45d47b98d4e517a3b9c95f13b604cc02080450ee623cc1429817144e296403c804300fe190c3228a3d1392128424883db21551dce14c89db12be04cc3b98a2714b201e4021804100fe2724250849101763e6a3b9c01f00fa1dcc51f87778c825bb23b9d7f307251db67ca9061035a415239fc16d21211c962ef85bd13a11bee31e98628df30e9c2b79741255e4acc313955f09424d4237bc9e50aee27ea2e1c5c311ad1b464e68573139d171e4de85731375170e479857511b916ae4af8575128516a618a968c8a8b0f3c037941f0fae12fca8183ea8913169c24496ee89af09b420e950489a316a40fb443383360cccad743b7886653eca7f43a182c2567a1bdc4d109ae1a5a064c37b157a2b14064899d289a15bc1d040c98d322a3456486a915761a9c5618ac7158a032432686f710c2209c9de86350cfa19ec35686ed0bc24c9ca50931d14ce0b5cb6643a1958e2b243538ac30d522aec37b885924ea4d34551437b95922b045628ca710d61c4435486a7158e2aec37b8ac285631ac4551421d8676428a064c6e315720f6c31b92f127f6177c2f0885f133a1f2ca528abd0d5e129422083390de902e62b697b90ad1015e04d80571c1602e471180fd0792385205cc0b90d0a1a44349867d0192176c22a856b0afe5be2064ce2900af02e4064805718461154970821d0561015e064805701720104348867d07420edc20f81830a8a138c1bd92f50af3009409f437b874219f4348854509c612fc02b83b70306032429c814d06f6045409f437b86f6032402b806300ce03a400486210c1e167c36b83c1076a15e4163965f079e4ac421f83dd0f821d0c0a496350e7d164e1a8969c8af33d4c79383e91dc9151602b83b70306032420f83a10d0a1a442a183c9056211c40e48520876f0dec06486850cfa0edc18786de876f015c1d0867d0d22136c1db80b90562183c31082c70082585c36843b78782015a1d0c0c901721a442ed845529d615aa1bdc3c700ad0ac676980ef1bbd08ee02085788193032410ec3c900ad06560c78bfa8193032402b80b9008215e40ca40c980ae02e406496170c1e187c07495ab0052032c22d92b709aa0f041e486850c42183c33e82c72bf21b7a064c0570172032400983c3032b58dc6e780f11d9d03267738057017203a4310802907720f0c42e40578172026c064809b056238cc08d80b9032a026c71980b90b3a168c0098dc901de026472f9405061e39649be823b0012026c73983cf1d0e015c01f8e5d04020872158c09b01720dec1588e7686f702e404d80f101fa372472f801305b6171a158c5db1cfd08ee23681e2832b00a4b6c8e7e819339dc07880fd1b92397c0648e66802701042d185a1002502e60ca80f505620e84b01814d06f63b3470a80f51da213c400483cf01d6373c05c82db047638ea05cc0f500121a4433e84e130562b4c05c965c86f70dec1d043af9d7a0d4477a43a187420652158c19505620e8607b809b1cee03d41e48ece856300241bd819501ea03ac6e784711d9a) (ReplayFast.packedGroup 6 0x49d443087e70c5e193400b803707a2177c32f84910b8e4d3404b43d18772005c01084bf006e15943b997bf10b249d465383d126c60f5c4ef945d136d0f5e03c807f09421604a529263092227021e8c0170ee601ec03c807d00fe0ce637c8db8806f1dcc1dc80212f7e21843f3862f0c9a005c25f8041085a0e9c0738037091a198c18295c9053b15a42314037885a1dcc1dc80212f7e216493a93510ade16049a6829c802f323c21883b900421a743b9803725f6216493a801705361ac4bfe9301067204cc49885ab07a10ce6450888d194e4d2444c429b910e04cc495409792e212444b44037802e2684010401d87b6236200bc02107721a743b98017003a5f144bc401d812e1c4c14d8037003a086c3b980170c9a5d0c495429d9b5a25b204bc017077200840208045012e0a14c0b862b0c8a0a7419c89e90dee22bc4e18955094a316219cc3b90f72008434e87730dc64bec42f885924ea5ff4495897312da0c942529699067225da14ec04500820a14c0b86450c26008425f84b30af615b42ac4097802e00841dc869d0ee623ac97d885924ea5ff44644017853a025c475829d0e26025c466828f00420ee434e877300821934317803725f6005c468886108621f9c1eb845f091a197c9b085a700110f5e1dc80210d3a0a7497d885f0f961c4c04b8037002e0f5c2ef85a70bc2110447394a511ad0f5e30683b900421a743b9829d25f6217c3e588610fce209c04b803711a210c400b862f0c9a23341d1828f13364c74229830511ba0beca5e823311ae21442bd944f129d025e0208045050a16a41c898170c8a00dc4c5401787721bdc31787730e261ba4010869d097e0b44021804125f6218442f8859104e1f9c3e580171b463e742b68431012e0f5c7d097830d96123431b8465292623821ebc04100861bdc6d180450bbe19747cd84530b76551c470409787721bdc31787730c9a010c02080451f22198418a85df11c2025635385bc802f49d432686e30f4a1984331841504be03dc04a80c10e521dac3e287d1043e12242f28017040213349b194432e49025612f800f012a025c10f83d7105e1dc23d2c25b01ea0c343c8878f0ed61c9c10f800f01811bde37b86a714650a76389829d12aa086c01b85c39466270c3538636853b0a6438980370536007410d829d0772008434e92fb10be1f2c01b8393126a250c21894bd07a34d2449e429d8e2600dc14d801d043601ec03c807d00fe220449881a30b850a6e021804107820f24b978f94806f008425f807900fe10fc2b684a11b39007638987730772193431e80210d3a1b8c0218041006e007497d90991f2a41846f88861053e0a7407988270fce42044cc8831078a104412f83d1211a0f7c0b68a18803b1c4c0218041077e007414d829d1f2100763b983b900421a7497d88610fce1e0438983bf13a60eec1d5864d0c7a0a643718043008220c42128a3f1f323e5c7c582a31f260f4412d816d003a1e943e183df2dde1034bc1401d80f6010c020801d06ca0d347c495a7072528fe3b983b900421a7497d88610fce209c1df83bb0c7a010c01b829f210a41fc82e899907a209740b680f308225bbc50cc7c90f86202c38d94a70bc9274e02180411b420a7c6f54713804212fc03d8043008a01fc38989d30afa150c83a88990a4a22824e9c043008a274a389c043008a41dc38990530aa6274e83783a700fa01ec00e83c1077e196c07394172e7e272e0ad81e88e27010c02280411f1a06b483783c120b50ee64e58a19034628644e98a39139629344778021116a256c10d8713138e10c402183a3008a04cc83880411f1a5cb403d801d20a625fcad381ad2092416c1a683b920d928664e58a4d11de256c4e98a390436008425f8043008a22d4099856920ed274e3538637138e272c52688ef12b6008425f8043008222d409980bb0ada3e724e5c9a912fe294c3b98399139623bc3b997fd0ee621ac3d791cc939700840218041008a0a1418a87b9147222d4164895b026619144e383db074e429231bc0452a3d0ce63b9864d050a4f4c43087e70c6a0104022833912d2191416483050cc61234b514339a7a6217c3e580210d4216543b986e307b618dc97885df294a25b435784a508820ce442449a192aa04cc457499b80822344475845d091a5e0a4ccc64d0cc1264e35286e30d620c8c39184c106891ee602287b891b34a349db92808b87010c0208a3f21ea418402180411e590ef65198c5713c900861de899b00421aa4021964d0ee601144b9897f12da30440e585df12d225e4569864d1b5a21bc3f3865f092225c216fc3052611008603d80431336593435483bd0ee601e4022807d00fe008451c8c110b7e177c2f48a530c1a18543158643255e193447782b513520e8c17d8305132500863b986b113361aa41de82df0dee00844708a4d1332252434f975e80431dcc32686a9008659340228c11039616fc2f4864311ae2344be888d9095a00842e188dd10e2124438a93c08def011451985bf0c8623aa16fc99b077a0b7c37b886b008659340228021146617a460846f78e22274a16fc99b077a0b7c37b49938cc220ec93a80208def1dcc326863d0d5201ec03c804500fa01fcba189491822072c2f485bf0bbe4abc30686150dee197c330830505f60e8c4c5849113251bdec0e883c85bf1dcc326863d0532)))) (q (q (ReplayFast.packedGroup 6 0x41ac00f83c1278e445a03fc07b003e294c1de865500860c1418388ef2d1a0e4445a89a907360a0c19283db0dfe1994357879713de16a41a2407b802e01e4020804500fa01ec182831f077e5a5c00f8a53077a195402087b9144228e403f862d1076198c2468491138e025e322845e80f7007c52983bd0caa1b8c021804100f60c1c477968d07560f041c8895b116a26a41cd828307b621349ee86af0d5a1ecc9b687b913de29244398a392c9a5f24b8d85690ade109498f84b3228d01ee2a7801f14a60ef432a8a21012e01fc41d807b14721a9c02296ff0b7a18acac3407f803e170c1de407b8c5a2764510807b00fe19842ef85e10b4e2924a5289ef0a8614948ee4097803e294c1de865500860104b2686a913de329c43787e70b8e28e431680970cc6123424889c708ba158c45a8a05035e34a22e3c04518225bfc2ef862b133116a6b26813313b1153e00f8a53077a01042d4854f077e0f144ad833b1f9d153e00f80410a9e0c1c477968d07220eec1d589a912b60e6c19d8fd08a9f01047e1801f00820eac2a78fc48b875f644bf45a9803e294c1de804300823e5400f804300820efc1d58f911f2e0c1c1cd88ef072226a22a7c39d12fd0f6e19294f0877b007c00b8920812f18b402186610b4e4212010c0452a11007e00f83bd012e0f6c01080170a9e23fcbbe88f88a9f007c2e343db8d321a7434d863713a1007e04b829b0a9e007c32083da86730e7419c454f877a0084317864d002e230446488d50d620e7434e943487b70ef400b807b00f201f403f83db121223e45c788f510f6245c19181330436604a1edc3bd00420f6ca47885924ea4d1c495954512e50f6e49c954513a1007e1de8017003e242446a89390d3e153a00fc021002e01ec03c801f00fa01fc34e92fb10b249d41ed854f11f223d443d83230266604c10d96ed122d153e01092fb10b249d443087810c9a01149a3827f060e24ac98e93e70bbe16ec4b943db802e16a4460429b8082011414483912b49025e1de86f7012e0f6c1ca839d12d625a414d88c91a964a9c2a7896e85375084430878105351566a9f976287b715642e1869f077a0084317804525f61bb48e5885912ee25ac93a962f262225cc33783db285e221a2acc3bd004226cc2ac8968812f005c04b89108def0ef401080170b8e241448488ff2842216493a86f88b8f0ef401086f7131a259c34e97c28b870ef4010892b1272156634e91ca812f0ef4010864d002e170c2ac80210c9a0ef42e180970b8e005c01088ff0df35ff447c45c7804219341de85c3012e171c03c807f09421bdc498856d111a04cc6ce46f780421b4631783b987360ee22e3c3bd0da1170e317804510de21ac3f387112f7e26cc24893fb139e197c34c8724812f0ef40108017194e025c482890b11f21ac442a97131219025e01083bd0c9a4d1c3178041008a25a44b58097284221843f38663060a0c1c46485ab87220b121dec0170b56171c42c9275077a1566482934712d10ef62e3885924ea005c1de85c312210ef61de85630dee171c42c92750042005c2ac890d0ae64c0237bc5c710b249d40108ca7268e25b4021964c8b8f16ac010804525f64f4c34f8935039625222d5c5c70042175c6538017008659342d545d78c5e53022e3c0210c9a010cb2689e12fa227dc2e3886b0e225fa44a145c793c21abc00b891100424c441cd8dbc8b874d1c4b843bd877a010c26e852300421aa4b2684e3095a36e42e18c5713c2203c4ef45c390e24c4c38a955913ed0ef602183bd137a1aa4b2684e3136e12b44dd95910d3e24d21dec043077a15bc9fe964d1b710ef6354804108ba123402281cb004218bc021964d077a5e0c2ef85c2877b20f441d871124ea4f4c1de45c38086138c256964d0042010422e842d08c619143068045039628bc26e85c30b8e1a6c2f086f70bae11b48cb45c780f2005c03e831f008a245c47083072305170e03c8021002e01f418f80410b86171c48b88e1060e3f2a2e3c02100821a6c2f085a70dee3fac23685d68b87008402185c30d3617842d386f70bae11b42e390ae8def284c4f3959113f9171e03c801700fa0c7c8ef86db053e47fc19d88c48b8700843268a0d13ca27ec47086af0e5916ae485934712d900864aa869f00424fec42c9275002e246c9a389788b534d1c4644559802e010c357964d121512263578575285500860108043008a27544e18955039628cc31a855909121abcb2689e88ab3005c48d839d12f1122634f801724ee246a1dcc2832ed90ce634f94348537005c47c827f00fa007c12380430082221c14d80bb2cea0b5c7c74021804225e201bc39b1099008600b891b268e21ac388942127a6170a00bc037002e237419c8041008a369200bc0170ee61ac401b8970802f0ee42448339087e00843b980170b86165446c821b251a217c42c8799132625e200bc489006e005c4fb83b90ee61934010869d0c7a50ac946885f006e005c37184a71b7225c4191974128ee284a244c03712850ce61dc80210ee60ce424494790ab115961918ae48ab3122419c83b9004251744b44489802e25bc1dc8021002e0ce434e87730d6227fc220d30107af1e2c97d4339802e008425f877300f601e403e807f0aca0ce201bc0370ee60ee400b802113fe49ac358897887a3185422f40378ee60ee401097bf10b2) (ReplayFast.packedGroup 6 0x1294b5c94bc8bfb0c941938928884b00e401d81b50eae1d4c3ae8799148621944c49497105624a21b8c039007a00ec50f88b3134e25641928371036a10943ac87570bfa4ef43cc85b1068a28dc34c86a512fe275c501856312f10dc60c48371031e27b4ac08a0286e30c9437385970d660dc4501927113ae207c352898c884b00e401d961486e31b9c01c803b031e25fc25481b50eb620da17ac597007200f401f803b05ea287c45989a711da1b9c1408a510c9618cc152877f0efa1e0c3e588330eb610940da8189031e280c938931f13ae27b429284c685eb0bd443b88cb11e20dc4328927b118d23a631794c1194d0dc601c803b0bfa1bcc42c886324ea1d6c478934106e206d217ac03f001200f4474827d0c060a0413f899111fa26b4356872d05ea263c4cb864126c123a631e8039007a25da225c039007a00fc31d86f310c21f743c0844b0c120a9446d844711d11e76472803d00760e4c4a6879d132618ec379886110be1f743cc84471315264e4d3895914ba1ab41ed9771123d262e4cf895313131a7c4c5479d943e25044c8869f2fd21e744c5494d938a24cc4a68988931b1294b5c496586462592223c039007e111a4bac69d12ea50b497d4973807a00ec4b9498b807a00ecb9944478922111a2d8c03d007e1a8c2d849818cea0de2472c8e5148d25fe3358669007200ec0c781b52bf61d4a4bcc039007e00ec0e58fe9215a0af4adc802b005e1d4495e4975894e5b2a4b9c7cb0f325b2c33a8344923318d49e993b71231253634f8325302523964728a40923300f401f869b0b61239647289bf0c5e00e401f86f310c21f7422384911421239648c88e51339246648c8861129a4bea48cc94d277a10b4317803f001200f42d88a2d0c82236448c8a4b2f8625d24a6c69f12992396520862f29de29043178039007a25cc48c977111ca0a044bbd7f9054925ce9e4897492e3058c1a692c8812703d412a93a90125005e00b937a92df005c952496d802e60fa36ac0170da910f600b843c92d7005cbe94969802e5eda4b3c0172e01257e00b976492b7005cacc4955802e565a4a7c0171489200600b880087fb005c1fe44fd802e13f24a4c0171b2102b600b80ac9287005caee493d802e515249cc0172a5524d600b92aa9263005ca68492b802e4fd2491c01727e50c6600b83189243005c97a491b802e4dd248bc01724d9244600b9342921b005c995490b802e4d2a484c017264521a600b8868920b005c96548ff802e4b4247cc017258500d600b8034811b005c04648f7a7b6152a423c5950d460c8c42348f5af9a4bea479c017083e4dba477c16302910cb601e832c9193193c46448eb8dca50ea1d0c11b074114ae026852a837b095c0de48e78dc24cd2470c6af1d8d23762b98cc88deb1a6c37a48c1918200223b8c5810ee12366375935c8fef10843fb48d7885a57fa45dc6a5117523562ba944a88731014b6040af887202ba14dc41b053523462bf8cb0896b12d4ba648cd896a4f52196c32506592326319954e89b31b8426c46f58dc21bd2462c6e52909173e08385ce918304c456b48bb864a52d245ac6a5296922be34f919c91431ba4abb4899807e507a446c5732889221e00b842304ee4e3243dc2612bc11c4e15986c8888b111438948518e221ebc192947f0bfa0dca41ed80127f520be00b84b126964cac0628462903f1a94a5f480f895614e426f45a580aa01442d24809af7e1e2c65347d384020eda16ac03b01f20b523e8c017248d1d1e00b8cbe86f70deca624733807226021f5c16903621d1c96f40118e661f4c9dd801107d51ee62d384c3182d1ece1e7840507c11e9601c80eb0e1d1e5e61180cb057659c23c2c4ab0d764efa3b9c0e70cb60ea4a0d4771802e196c35e83ff0bba5e6cc03824526864fcc0ac852089bf1aa426f4725883e54a2389c0f311ed1be601d80391f15069600b81a52d691bde12b83510c730d94b4d814e8c6f0b7416c91b48b8f409480e82d72065170618a949505f24b342e042a18c6609fc18382a08b87349c10d86a30c720c9414085c329425cc440b881f14861e141bc82a5035e2b7a2e1cd270c7234c44ee947f06830a04192821b0d4618e4430885f10b24ef43c0879914864a0415097d7054a0d041a28379082209840d78169101116ae0168031035116a60b281632409133600b86890d2a32a4ba6803481cb05940a540af8522039405744c7899a19a4263454f8ba210042e58486877b03c406c429b8a1a542c018840080fb0d34b164045a47e3f942229238808309f41644021a0320b64893401f860e559a00bc01f002e248c01089af0506297c03e832514b218bc34f88bb144e51fc42f88590f96290c1bc8189031e2824bc5929313b627ccb7494bc8043007c52c8a5f0c5e01f434f80171246193c0208a27004223cc14d89c927f612442764021803e297c31780171246193c946954510c228f43f386630cc212442ef80211391010600f801712460c1418388f3008201142d5421d8c5e02561cb953280ff0cec88b407d803e257a03dc21d23ed01e68418fc5036244b2021c5df0129007e00f895b003e01e400b807d00860c7c3dc8a390d46294c316807f00f60ef432a8041008a25fc358934707b621bc4d493bd0fce0e4414d85b10cc63ee422289c6808701fc03d8045230201040228fb70086)) (q (ReplayFast.packedGroup 6 0x15cc57049d58dae13820c3c157030d274e0ab88f893a35dc453b443b835210ec01a48d992de23623a3c90d262d06060c0810f0e8d272614289c78b3a190c31449c585021bba4e1ca4324ea0c9c1cc97fa938318f4c0749bfa8f64d1a29bc4ab0a6e13824dec2ad0453081411445b18236104c2d849bb84ca00ec0b4951c936f05ac0b7817120bd1f7e0b79394892b10343ef84949367045cb0449af8306150a4d6c6e12e3926a640f942d28e1269e2b2889e9343021cba744bd8b3a16fcb76802f040e12f214bc2970c511f9665387e52979267e2928ca70aea4a3a4c8c991106d266e5ad91cd1aa5250632d8940932f063c1bc93731081264e1ce96ce93231fac40f498f8266086c83b48dfa2ae429c0d5910a91b7236c46f498d954a2b441cc8ab893170e5c55b48eda7f223b42004989a32a0cec901493b92fa24ea4c2c325064e2fe249dc93b16c12606571857715dd25fe5e285771799210e13f8491108525f64be85730aea2d4a4becb690ae22d7a4bcc6b10d5a1abc63a463f892218fa4bbc6b114c9254e192895292eb0e5c1cd8c6691bf237c5a04973998a15c4667418783f6061a4b2c1030119038614080e092b31aecadf85812f650a5e106829700520cd24aac28324f5254e1918c54929b0c8c358970e928f014c136808c9283039ca0b487b82da21ea49fc207045d24ee2bb8b54926f24dc2b98575183d24de6158577184124ce61e8c350ae230a22a8c551228924be1ce8a7c92533f7c85081b1229d247e90f90a1098648ba48ccaf7157e0e64555491587322a2a487c5a7113d241e042808b063d240e35d97b28b8730745a885c3196d23f630a860d1309237e58c839d1659236e46d88de91ef23dc66c8c8d072e2f7247bc8f717560e7462a48f787360e645ce48f1831e34a2403c5710952201a476c03100660cd2189c4050625006e00d96850351239604580870a85179e2d384110bcd238e62e83231809237e59b83971641236e1cd8399162d234e3d79331031e43fc2a586091301233e2fd86690a91232e0d189549187124494b489f91862cf41d2889e918f1a7cbe248c396f2227c59983a7163a0a0c32a927a915b462c8f6833b212d15462a89096914f18242a4489f913e2dda228c4270c621244228854c913f2dac5bc8b330d62227c5b1857316ea1934996489f96ea2c9c5998b7911c60d7c1eb97c516ae200459e437785060e6c1bb485b8b22216c37948958afe256a1a4c3492ff9224e2f094a090eb0fec1ea48338666066c1c446538ca65c423d1d0a1067646423ced097211a0d2c83c479b833e00d23c1c1a3122d1dc604494608ed718c424897968eb318ecab993fe87af0f5c6534755a87a21623a9c32515c91396328864d17c50cde1438336801f03bc3c8878d0ed64e5c272800f01ad1c3ebca8399073a2e122fec1192a2517760b2840909e214ca2d8c1650a664ec407244518b2206b4b68444b8c26186c22896712d75111e2ce86a70d2d10be0db857328711096332866f11ed0dc62b981b70e021c0c99994a886af190c2dd43478076059c07c870e860709545bd42f5823613bc0a542a5873652da0dbc57310e206dc380427d8d720d741b5836906ae08cc2ee85d906060bec08188f8836f15cc4388703054a15cc43881b72f9235e435c86492da61abc358827c854b15cc43897c90caa1ac45d0427d8ee231da0dbc6513011066606f81fd03d103869ff818f204101860fe81fb0119017e183965080bb10bc1ea405b827e00bc11440058c821bac3149317052a5e8c01a4003a7da48d2000c8e5007a00ec17a83910002287c459895911da000c4be8323000a28dc2d886a30f35001652886b514ba23b401c803d0076001448f83a300b621bc43587dd0eaa111c0da89c503121904bfa96ec80b721d49808ca70ae627b44008a02800b0a84bec877c800718cc5284001807a00ec48c80010c7a230c34f88c70646604a000c005115a285c000875d10ca51fc4a9400192a600ec01c81b506da000c000805d00be00f434f947f10be1e641a283470cea19c419183650f461d3c0cc888d14ad001601c803d00761bcc43088630f021d6c225805b000a237c4538947054206d434f9813122a062419095ae80b71bcc431875b10c21e0401c803d0076233c4998893054a0a8434f9813036a09f402d8902800b018437988630eb621843c0885f0c8200142ef93eb01c221fc44a869f12e503869f586a70c8216e4bd187cb007200fc01d81b5031203840db869d12ea132c4b986750ea506de01e88d30542241a070d5b307460a3cbfa838f045214bc199807505f2038401a4061807200f401d894111b6227c34f928d10c2217c43187810f321d6c15282a1068a06d413e890f00b70c840c49594800b192c01f8009007a1bcc430885f10b2218c3c088270fce1e643f792750eb6197c0028877054210b446c8a7e800b00e401d81b70b0e16249b1895d0006016c02e806100be00f401d869f30260d1c33a867106460d942e287a30f5200143a181490a010bd6472803d00761e7417a864506e21094497869f0bfa51fc42f879912ca0d122fec62f133d1096472879d05ea19141b8842510fe1a7cb7e8988884b23943ce82f50c8a0dc401e803b084a06240c785fd0ea61d5e34f98128ea71b842cb803b128224fc218931f24e224ec49b86b30d3a) (q (ReplayFast.packedGroup 6 0x364621695789b0f1c7c3c8830d05ae0b748034d4783623fb25bcc0c5018e0542599cb3324ca43b49008b7919b70d349744cc982da4b9a166c60f0c420b3265fc2a9057618a2658c60f0c420b2a647d12b0cba452262cc61328d12f8e3069726971f242c5c74a27a2de2f8c8874a05940a289a15fc1792a950aae15582be98a705fca044be3835642ca5d4c0a12ce52e7e0d88f86973b5a440f44b9b8b2a165c6c34205840a08ba5c7c6ab09c5205e1998034858324fcb41844683f30b040fc45ad8d4616b4bae8816970b4c2c13d4b7b806a242c1ea4b798822102c9254a4982ce05b45244b7782ce05b48474a37946e41825bac1792d212dae49083ca96c705a4b1f407fa0ba01fc8944b578c5e18ccbc04b51aef6227a5a0c62f2b1a556a59ec16d26ad2c9e01d803f00723e62528d6bd2a1e294207bc0f7164d289e513904702c6417a58cd5c516312cce026804921d12cb6128824d13fd294e52b8a5281ef03e407b4b2781ee03f407a8fb0964300ec01e80391f192c76932858724d128fec20983b113d28f651e8a3e96332c648fc90e506a246ca58ccb1921a60d2c8654b19869a0d548d14b17869a0d548d24ad98c2a54c256bc0990e712b4e0978908954b16849e54a5fab665e3c9724a418092290252ec20b006929160248a4493ef03e44fb4937926e27da502c1671409296612d8261223124de07e893694af098c12d8261149a4622529ca4d149524fe49f822f14a3168c34b45938236164a526c2512b8627fa525c25d04ca4612524d07f0cba425209dc25d067604ea523c03d0b4e104456c47a58f4a4e5ca134a45809a012c8644a418096011c8004a3fa30e097c9054a3d84ba09948cc4a2f809228ba51cc05304d2023251bd13b0676446a519c5870b12479a4f7c9ef0a3928be0238ffe945b00ecb11473f936e1cfa513c16902ce057c85f4a21881a0f824b2c04f12c903de07b80f301f63f1a07bcfad01ee44c250fc91124f926ce4d9900901d63eb2509ca13143e03dc0788f78943f3ec40759010942703cc07d80ed1f0528160b68161209527de9f79379204526ce07980ed1ef925ce66d84a086cf1964b69413b82d204ec1b340a9852202a417e4971a9160c3249bc0ef2021243e0b381f290470a7c487474581de03d47bc473d87a6138a39dc1772d211ce69dd93972c4d16de0b0816f209d009e013808c89f70b5c16e8ff689eb042c25043e58dbe150429c815a87bb046c4b842eb8c86061635385b682731bac31186e913ee061473c8e85140a3a042b4856b097e135421f8de71ce210341758e0d02be045c1ee84f50ae6212c3a2873b0f8604dc09c83e50a721a8c4b98d5526a2063c192863517960a0cbf144f587ba27dc0c28e791d022814374856909aa379c1758e0d1ce210342b5843f097e188c37584f510961d143e183e50a7234e465c93510c6a0ee45e144f59c1a1ba473483bb0756398c736834d19050f760c289f705d638343748e851d0215ac311861108be1864375867b09ce15d42b884f509f625cc6b8848711ae027c73492bd0b7e35944c286f485d727dc0c28e851cf23a0450286e91ce215ac311861108be186433d82eb0aea15c4240848711ae027c4fd8e690dae56a495e8e891aca169c72d42eb87ba27dc0c28e851cf23a0450286e90ad239c42b5843f097e188c30c86eb05d615ccb2e8e750a1a25cc243818f039a38d2175c9f7030a39e450286e90c46186439c82eb1a751ce64fb81851cf23a0450286e90ad239c42b5843f097e188c30c86eb2cba39d42868cb9090e4d440ec8bc3073639b21eec9f7030a39e45028e850dd2188c30c87c707ba0bac57043dd8dd227dc0c28e850f8e39e450286230c3215cc1758aec830b1ba40c2816707ba16142c38a211eae15a42b584bf087e3cfc39e8e4b03560464492953b0e723d343a187c7136638942868ae10ae62bb23e3c5750ae22bda39ec3dd0b0e28842c28f570dd215ac311861108be06144fb86eb014206a40928e250db63ba450f8f0b07563cac0f489e501fe0cec95e8e9c87bb061437486230c223d7c2c48f6b1ede15a42b58f4708be3d7c206843f097e03ec37486eb126e1b5c36d8f771de609940058e55024a5ab2005c167124a208c39e800b0f8e0f7249bce2f022e3d7c25f80fb126e395471786230c32121c0e98a131e6924de0b381ab2c7a24920c2c6e9126e3d7c70285891ed606147b749378dd216142c38a211eae06146fd4933926e24ca510c5871eb5287e13286d71ec52866341867b0dbd284e36d8ef30dae0fa47bb4a11ab42236a4fbc6230c32121c9a881c1038e06ec5088a13078e0f044fb8ede94271ba43758c8318ba0f049c48ab6942328441e08f1e942328441e08efa94231ba437585731422314c1ce8ba894230e641cd8b9a941b188c30c84869413183c30f845e940b3a142c18e7c819b0acc0664a038096011c80349ff93fe280c1318255234d280e4ff919b04b2471a4ffc25704ca09848d049fd84064b8a3d9d5210f6527ee0bc86d493ef3bec1a68e1c88471b54211943293e7114c3b849ef83a2145a1f8c4f129aa24041f849ed85e627a6134824693cf2fec614839b171127960af834d00fa5a6c1b049e1a8ea00d24efc9a52f5d277635e851c93b732241ce8bd893b30e94ad6476da1ea1db2181c2d906051bde0b186f693af) (ReplayFast.packedGroup 6 0xabcb304013809a011c81b400f8a7253141ab85452d1e004c22d83570a8a03fc027853d0a76023436b86cd0d7616041e0800f07560794282850d02b210b49a8944f0902186434b930b04f60af449f820712bd004e1ab841f09ea113c25a810b0b020f0400783ab06165d2c0f28477013e0564009803503fe027c97092bd053238147008e811ca23bbc7518e21076d205e07c80fb23c51d3e0268dca8a8b0f042a246118c32188c24543578a7253141ab450f8c22188c231448f8b02120c28681ea88d7046c1f443578782003c31b85450b020eac0f2850f0a0a14340ac86d701ce038c06f94a50d9a2cb41ab845d01ee38ec6d08eb714921d7c3b180011d2a1d3c235836d2fea29fc96d824f26b62cf424782d7237511ae4c688f709222c748599259137648021abc04f1212107c235965f12e61844322869707aa0d5a2a2c00f07560c2a281c6b115150c2e0f0850903cd029e16e80ef01b2005e9d2830c801f14e4366800f0dae1b0494a81d3039a06ec6de8a05014e013c00b96191b420c2c0d487a50722140c9708ddd01ee3a0c75b8b331c8a398c3b195b304c6197401c8e951d124802185c115102d005e0e9853d0a7607340dd8dbd140a029c0ea804f09ce005c08282510942039c23b847108d6529421f852100021a3434884b7124638ac0d4829307225984320830b13664f746e48a711b7245747d9916922c603d42a24a7181f2351c6d2804d0816151400a834d23f90c2e7418a7f06160c1c5388e4522f52cce07b8a05164229346d08eb71d061d8c7228e950cba2cca007c3c1001e14e46de400fa52a003c1d58a53a76a3aa2169c61f05a529365268a529d5316042414ea78dd65232007c3ab1d56160420f95cd03d24ed436681570a1e141436b94a51d4e128427a808301d2003c3d2c6eb1d51003e4a0824d0dae2cb40f481250d9a171c75a81a9300e183430c818514a23aec9ee87a5001e5bec7d94ebb80023adc8328fb3202a44fc8bd9169284e05a4a8e87309d6f243c0f9816d21253ad63af8763272e03648138ffd208a26ec81b4eab8756160420f95cd03d24ed436681570a1e141436b94a51d4e12840418941165a093427a87451b922cf2754c38112da1a5a59ed135238a47648cf834b16793a9e092849f085a0234245927d0c32185c34b838126163a76b41827a9d2f1d7c48747a5a7ba37244d98b9f1a8e098c02382dd081603649cb83471f3a424c0b687a49c8b482c879924904c23912104d54d04121742744c0f91d163a2274ad2492a3a48ea745c34d06964332741d135238a3f2c8ec90d11d0603cc7224e8984c22cf2742c2d91f793a0e4ff95b3149539f621696530901205e40b812c9cf310b40a84e7596e60c1c5ee46d38cb65ca43694e71882a17925bbc0ed01f240922d7d5690b5d25f649d897d16e529265248b7694b3296488b825d2251351e6a390b09cdf4e1ca6f97a51aed39b69889319133133962d0859f0c3e185c6724e6b9a0e33ec2bb8cf29c7738ec8874e639fde19747fa4e5da2fa44dc32e91709cb7059c09b4e21835639424ebcaff0c5e38824c0d5b503c51f1e4c08b010f8e2bb24c0c9810f8e275a72cd09f229a06ac8834e57a3aa48dc32e922a9cab05b40b090d4801f419480a913f223a0b74130833b001e0c32729d113217206ac8bc4e4b9fe6444c0d691789c8f03b40798f7e9c8b0d3459e4dd7ab66375c1174e43ad060cd410682c69c77440432e91149c731b24b354e378d5e0f6a71ac053041627826eecdc9136619746ee8da09c573814b0d48179c563dcc79883e91ddd123e249848e86af0e4cbfa8816844f089c1ab4a5d80aa59dc1fd8a5c9c63043cb2f4e2f8c9a25e4716d55d0cc538963168633113d009eb41833504f6009a710cb0115062bfc1dc8ac097af20cc09f4a7194e2227a5b6cbd7060e2db270fc02b0412217270ed2a728a60e2a70dc11f0351385649095b09c1f12b42b04e0d844a16fa6e6d82513c926ce6e6917a8e8b1d144d94b6d913e17845b64bd797ae17845ea4e09833e0cc401a4ad3818a2b4c7024e078412091a702c645055e18a26fdd5252ce2514c1438b7a8e8b03e43a24df78c8a0b2a6fac64513ef0a1c164493793ee24da6f6c271286137ae0d590a29bd31a7c9ec41bda26a431480a9123227e0b640de4de784c24d6a6e3c921072536b61399430939b024439c46379b5a27322e3c6370b8e371c8ec4de38eda514caa14de18b2a13626efd16f1bbb42cc0d88fee9bb710b4a00448f891e2b2a6e8d12b1ba242026ebc0330ba129c62f08a709bab058c1814dd183623f0a6e7d14d1fba06b48834dcda17606c47fa4dc99b9244d26d5cdab22a1372e02490ea973f2e7c7fe4dc99f9606c4844445b8c1e187c22d4c8f991e45424f0c90d16f5246ead6883313c10f461c4891b07a20e2a6e3c2e3233d37162a9856a95a71a4c3488ad29b870a1c4344dbf80ee01cc2a1430386a20c0a6dec17f2a0136e60268049218536be4ff8a450e3d295e12385d094a7294c52b917f04be471a6d6cfa920ae06b47ce47a980ae581400493591132369c3d48f271d323b94710833b2a2136ae7f081b12145369e0048df71bde05b444c4b63a2ba39845b18de49b474f3c6d48de31b4606ac6d3427784ee25926d2cfa5036241426d0d17b226a19748b746378c6e171a6cecf6906c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291e0048a4711323a62696c6210d2625b49904d1797d64e446754ceda11606c47e64ca99b4a4312631d03d23ca480c8de830321dd268e4d196451c952fd606289e0973f2e7c80a4b4d9f8241f40d89122946b341c05d8b729347268c8338fb5035e43e24fbd1e5237a0b5c92049a5934a0b5c16e8f7a934b3a147c044fb89f641ec16c8ff892eb2eec4ba8cac9347268c82c81ad1f3d268e0d881ab1f55263e6458d7b137e2f6a4bdc3a503c90fae8cb9179241242e41f58ff292df0cd4b4189f692af43dc89f9065223a1f4c891491d8816104492648f58c7a22ea471d75319ad233e31e809491770a04bf1457b8af644d407a8fb28af703e40798fca8a0f002420884051ea5131e6738c4b07b62f9a189cd7f16de33544e08bd8834b187c4a1931e8083002401f80571c5201240b1811b2805003e0079295001e0c4c02086210d2619f435d83ab071e06942a985a4801f010400783130a720efc2b48ed30c421a4c2cf85a312de0e94127838f1e5e3ae44b682d7123913061938c8886270c4c94a85390ada0c4c2bd80410626168c2d085a512d50c4e29c80410b3a003c29183131a3e35fc6b98d590d3a18d425392f910be1f2c2648d1f15fa04cc61c431387260a640208539001e0efc2b494c51da637fc69f83131eda00242ce859f045635e435684c08627002401f85090a0e015c71496051e9e057c18944c19a2e131c2b997910982358461883250de9203679a86968eaf013c02a848280830efc02046ff8de6233c37845e78d3e30522d3ccd717b6086464544cd8bd20baa263ccd51c0a33a224bd48f27a6227a0f7d287054906d62668bda803b29dc5508ad1003a2c2206ec095156d010629c800f0a461b3436b83ab0dfe010406e8391298a06d46358c19169a4a3442c9275268e4c245de41b58722526442f8799036a07bc61c8c8906465fb410885bd295907bea4c885924ea0e4435d81ef0ada5c5c24b8c63195231fa24bc6b1268e49ac9848bce83df526442f87cb0d3a07bc5fa897b0266200426484a718fd07be358926b12ae526442f87cb0d3a04cc19184c90eae128c108940d1d4e56044718b65131e35820dace0915f9037602086ff07821b5c3668539001e148c1c994c501ba15b4676869d2932217c3e58799277206d40f78cd5143630e4192813311765fb4263908920ca42ec12e80f902da179a0f7c69d2932217c3e593b910b24d3c3cc84972f9e07bc94a8c3083df0c9409988bb2fda131c84490652176084412e80f903de169ca2f8a350bcd125ea4c88630e2a26944068c010b0e04cc94c41b58d3a2b14be28ab281bb010437f8539001e377402086ff001e526442c80dd19aa270c64440dd80821bfc007949910b2148c29c83bb0d9a1b5c21f81b5092e270c433934f2f9e0e4c1d586bb18fe2e8406e96b4892f1a74a4c885f0f964ee44318715134626944068c0103de07c409984c7081a293424b41b58dfe003ca4c885900822b144e18ab280831bfc36b86cd0a72003c2918d2f1c421a74a4c885f10b2218c3e5879914861d6c0208391294631342648675281a53943ab4041962633a46ce8ce9162634bc1c994a3189a19140da83252fda02c41bc821100811bfe1d58539001e365437f94c51b72312a37fc00f0dae14e46968b111b2a0eac36683bb298a312c37f81330ada23d485346ff801e339c29c8d2d1622365435d85230726531462583250d4a04cc6e596b50dfe0376ac0819d01b91bfe6738be70c46195414194f10dfe19bc9c24ced99da32cc31d83b92ee22ef2710c5390ada003c2918d951a5e343434e863b25f2217c3e592951ade129ca5184c892af255c4008c309c1322c455988010d6249ac5794db99a5a2c440998a55100236e24d2ccb319aa526443187150b1e2694702c5731995377660c8cb30d3e5f146354dcb9a5a2c440998db98ad25e4494c4d9d831e560c6b7480d901a26942c54ca98ae65172599c2110b750d0643083412ffd20366658cd50ae62ccc654880d0cd21994a1e4ca9ad3e2cca59ecccb073231fa599c5730b1523d667383991939188e673839b17cd025e21680968157188c05544ed8c5e13b4aab400f877e003a103d143224e0d2c8ad400f801e081c47a86850d22168c2d085390ad25b0c654894e963b0414b2f4a71879e10141f74a4b8b0e07d24ddc1970ad1081e36b8206931b4b8417081ea930b212c008874892cf097c13289ff25ca45fa3dbc7613041081e1e082068d1f046cb044207801e14e42b685690d9a081c36d83ab0d761ba4949812d09663a9cb5a857b0b4a4a4c259853d0d7614ec34780df039a009c290820b07f225aa347d3b50905037621886e90a7a14ec347953701ba009a347d5c505f10a5e3478296899b360c66b8c3b0f6e35ea103c6bb001e14e42b484b311ea5b0c36686e9025a3a9cb5a856d0862114c29d952703421334106820712bf0b241c948f5801e14e4471d2930ad11cfe07681f48e67193447a4619833638222dbc1670e7d15164c288e285eb05bc17a405f8c66017a129c25329f10b4e6ce82d2896b0984525444f82ce16da225c6230895089e2f98226886b10d425a42e98c9e0ba21f4c0f30e650d0e34f834284031af44b341bda24606f4100911c876f38047108e8086af04641f4430b933a178466e400f8776003a07fc1e92b9a049401a409fa5c2) (ReplayFast.packedGroup 6 0x306c2928c26879b0134023900e83b30d3447740d981f603b481c40d59e2a000e06a800303b203642ae891713b20e940cf819b122213744bd95b503d21d44b9b819f074a3b1c0cd89d9079a4d7c4f0838708e22b621e6d5b50f8e39ac1e696c512f90f3625f83cd074a526c96392bb0d0216a43b89377245a48a438592228ea31d4495b8b7929f913763e384dd112e598c499497b81025a440cc49178f0607622aec91712f61f1cada8e5883bf242c26d41d981aa000c0ef80d90aba19cc3e38e591302039c4c2922d220e063c6998d5d09de0e6c86f81d92429077e0ef80d91266000c0ef80d90ce64e7c0c483250d3e26b447a897c935b000c0ef80d90ce60c949cf81892ee22614141837926da2194a3f862f131f5ebc6c0498592fe2f724abcaff16022b8c577970d15a924760508e1a92034a349ce48979a22348c2bb8d148f2f04cc61041df81aa000c6d29611246648b4789921d1a4232bc6888d23219e305434f86af09d226b206cd23301ab000c06c890101aa4d4c1d2879725c2076c0ef8dcf16022a0c1ce8aac8f2f0784ada8e59112d035606a92e11b9e2c0456081db01ce1e5c0ef490181b2000c64b890103b65dc447b81de9203036400180d5a20e48b48a6902d02de03b406a81f6860302746c140d983aa000c0e881d712022764916914d21be40b490a830102de03b41aa834d03ee46bc8f9875f04d64e5c06c82469203075c916914d205a48540b780ed03ee1d7c9cb88f701b30b4406c4301a45a45340b7914d21be40b4076830103ed225e916914d02de453481680ed112d16c65b98b3107322cea0efc47503be11f491f910b2486439c91d84f10b61225e883902d15ae4532429d7d11a091e5e1cd8a82813b356c6a18cd71916063c04e473995fe2b8c5608aad15fa2bbc57c84a90d5e0c9c62b85950d36507221cc6572c9635d21f8c3a72f190c0e3218e0c85fb2c045378ac115fa0ad455642d596e20a04125ccd71b0635fc645864d10a507e66688bd5043232120f9cb01155a285454189bf15f507766c18d7f1af6263c2f08d74837b275c57e41258d3e0c94bf1401d8216049461140159b963eba001cd9d1ac2000c0ed81f308d211cc00a801d087e07e43ed8e591e323af408881bc803b07cc1e2800303b611b40ee846908e6004c088848d060a15bc00a87711d0a54a4b3c87db0116100cb6f9561143239641c4949d0f2e2c9c0ad802f04960b5418192b30c2a4b047318e2f003a2c5216ac299054e255c51e85b71d6907e6ada84dc83e7000c0ee83cb03f207cc0bb86cf0d86552a0fcc015000607741e595b502ee076c23680130d9e1b0c36c954b1daa3dcc7408e511ece3804131841702de0b52072cecb207d000e00a800301ca0ecc0f240e5802a07e407241f39d0207cc7ad41f98766000a0deccbf024b514ca8d40039b3a005400180e583c211d46b040039ac2077c00a846d0006373c1d88124800711cc234846d074e077c00a81bd093a0ec4072812503f2000a072d0f722ea4314704916922c6046c21c890101c9000e78c951b1e322ddc72c85a9028a050c0438115024604847038e5505fa2474911922d21be000c1f841f982161aa439c41258b52049487b9175227e405489a8e0922d2098407794d7112e14ac39841bd88e611a423683a703be00541d8810b019600a40158c230b521dc427a96790116286412381f9037a04fc72c81248e73115c26d868d096237ea1d0c0fb074107ce2c48f66824b2ddc0f9875f272e1d0c092873929ae0034888910d29aa42f2092d005207e400c81b811b29a90056751801503a234fc09281cd03a23adc4c295b52cd526163e3917924ce410c0b780f31399049609280a12c36392c0d482890dd627640e781cd2a360e1c07f869508de017200ac0151b391d4608f80a12c3606a41d2949b26be584200acd611d4626143a881d503ae11b49638ecf07963b3401592150b52364429791f3245a453491190df1c8e463c1a6840909e2097400a4ecd823e3b32767d2c707961dc474295008ea3047c05087511d9b3b34b084751823e1d44a7e4ecd83ae06a44ec935f13c20e1c2368ad8930b36746b081d508da2612765d03b0b124052763c9d9106600d275ecfdd299a40b24c2d09f205a48b48a6922321be03b420484f113093aeead9822925653ade7f98ff10b0a3eca75ad35b01e603b47c34eab87364bba742c6a9015a558a19fc33f256d398e7428e629d53127c75440dd81ba2a82754c49d0fa13a8e2bf8d9c9d331b0c3678e430d2d3a56533839914c93a2635786b115513a165598ac507322c4a741c62f0c6629d2731cd79160a2c44a648b129cab1b2c35f86969c97042ca7e4e4592f21bf2180c3010ebd38be7128e2e9c771c3c5fc4e219a6214946aa4c178d3a1a6c34f8c168607241ca9442fda3d6482c8e09045060643ca00ec01d15bd091612282fc994b075c1e54b618d5e1ac46384b4596de2d845aa8d9b16891d9e6638cbb194a19cc66a8caf0c9a1abc3b34e09a18a45a427891748ea71b9c3a94e058c9a34a26eed5072cf1372e14f911a9b7349c40eb93fc9b4b1aa4a1b45a99caa16a48624d9da45a45342c292329ac348b48a68589245134fe6b08d3f0b0a161c92f4d61a2ea45e42c1916e9a7f498c2c492668bff1a8419385fe8c03180442c46738ce63362400c3a91001)) (q (ReplayFast.packedGroup 6 0x573425685930dd2552c0f24001800e1b041e586cd2b9a23940008569008a36f40a8898f0f8e58646d0972b102e29240fb89850eca0c240bc97e506de0e4417084658baa37221b7c8f703523cc40964309811a1b5420184831cfa0734b47874f164e3724184935882a34824931926923d242e48bc84150cba00ec50d887a808b239400381e503ce1f6c4fd80450f8e038c73c968f0c6d0116904926323d2497492a8e5322f205b413084f680035b1c00386cd0d820dbc6de95cd12b623dc5ba81e9000202240a8856d2d1e4f740228aca82a3001cb6395cd128606840ce895b02a211943824151886e06840a84465886e1ba4bd5940d08ca29744764465864223dc0c484810cae077460b862f2aae50a442c8cd917565f6462a4001800e0f2c36686c106de2dd40f480d31b7a2814b6395cd12b623dc21b89430342062437488e5011a1b54201981b0c1a195c0c2824d165a07cc0ee8a450e0a00043b195571cfa119442c88632f5602c4521875b064206cc1ba95e119a22eac62a878713390b5616a955710b2290c1ba8379050216c23b1ca050ada5a3c21e874f164e03dc6d081f70ec636bc38f820314790dbe00395cd0dd207940bc8356819719c41b78325286a30f2003c3c7000d02969fe94fd0196029470745938d26250cb7c4499afd230e2003c3b5000d0c4e81791f521c2475439c91b0825f2bf46a08d8119aa20146ac407b9afe33545ec8c3925da54ca003c3c90626107c0878535085a26bc003807b261204bc0dd819b033e17442c9846f267a060c36a80550dd61aa41e086d70d8256b49f5890b006a24fc24c86968b27107c29a842d031226bc9fe848b0c92164a369c98f130a25f44998e6f1036007c511878110c224022c9c3c12b5a27844f18a2b1a5227e2097c6eb083e26bc35481832b3634b409781eb2a96056c34486b900620e3c67186c6825f5fd464b841f021e14d44d781c101c611c497089e112160ccc097838f09aa18544b9407b8626107c0878535085a001c4d793fd030601ec0dd85ab0b261b4a39cc0ef1ba91b4e20f8535135e4ff40c483c10dae4fac47b9217049723dc33989851cde0a0c125869b270117564c78985060e25f22c9c32f24fa606412186d4890f4b84157951a80f70c4c20f8183021e001cacd808d0a6a10b44d786a907821b0403d81eb090e17442c98f1f2a95174630b814d0915164e9fe86730dae4fac737898f0c5a261432785930d821aa4aa5459385064e8447383b91c82151c6ae4487865e49f4121829a80f70c4c36086d70782107c29a89af0382039c238847700f50c4e36b831287bb33546ac92a117b10f4e1ce88e086270f0418983d3000e060c419815b07920f721e9c3c1000e1d5c18988332b5a24449a888950f8e1bac67281fd03da0f2436086cd0b2606240dd819f090625a4243803507a60fec30686972616061413d8e6f03ba225c9e98be310c602c4a2845938eae20ccad6891126a207f40c1891b192e0e2c1c486150c3a606c24089af011a23bc24cc3fb17090c4e1e0831288db1b446ad4313800e1d5c0fe83c90d821b3423681bb12d2239418980ab8906106c67285ab0ba2338c2ea84870c2602aa189c1bb2d8e56f49fe88f70c1a195cb9a8185243247249088be314461974189446d8d9a1b041e480070eae33940fe818308da14fc0468251093207ac506954a8933070407388f72432472490891ed21ae105432e80fd0092058c50b849888db0f24003875703fa23944b480e70e0a23dc90c91c90cba48421eed21723ea395c870834d19110dee3cb8d1086af552c0ad85a30c3e00a443441af847e0be2057c1a1033a10ea003c6d70ade06fc1e083dd083e26bc087846d0a6a02bc23981c9038a0f2400340afa4e220cc4eb8912800f1b04354800700f75b849f586a9083e01ec0f988f70da63bec77c91051fae1a5c1bd81af099e427a03dc8f71df63be42c9979f2a49001e9f5927105f226b4bb880af05fe014c96286250c420a3448589e10e721a5c090800721f601ec8829097035e3f5a03dc07b0b620a7c1ab473d8dd259f2242c91116f50f760c186d703fa0f040df81c90ade1b04366857f07ba20cc1c58389052a38745eb861d0c4e275c242841b14ba26bc1e8856b0e790f762bf86d7079207f41e081bf038a15bc1ee8a190ad211aa50cc53f0306275c046846b0ad64fac47b8a189447613c6be4a19a392164c90c921104ce19749068d728da723dc985859287bb1b343608183079207f40e482f90cb61b4c17f841b0daa189412188ec86af3e547e78fa706ae3e8a03dd10923ee475c871919300f60f722c9d10523da435c90c8593235111ae91a9215220e47cc23590de942b1a6c6ab49d793f228944f18a1d1456259e38c8c56896b12d44b3918904b6471a382cd811a8235fc68f8c890e0a335239cd3e50e722c024e6cd5d031e336239ec73d19c527261c78392935b5dc432d945305fd186e37486130c3610c4b2c49958cfa1a44270496784c6259a4c0d13f20ca0cec88e44bd84621a9c32084bc807300ec01c8f9492f719f434884da928b5a2c2e844bdad6212f248bc9c9050a577a489d54107160a544f048efa7c6375a44bc231045e24fc04580332cf51d468ea902f05b246c2385c04b008e407a2d4ca23128a265445789128abb18bca4140cd819a0acc015852e89bb) (q (ReplayFast.packedGroup 6 0x350c6388bc51842164e1ce869f239510e62a786e30d5e13dc6bf8d5b19162f6c61d8b7109520e74191827f060e1c0c948886d046608dc57284391af5153e32694b089ef1abc27b886b0e2213ec61c928d16dd13eeaad932d185513de62b89db0e051266aab84991a0512f6000856f06ee12f41ca83a706020fac66a8cc712ce32ea25ec00106ee11942b78007090e0f741f58cc71976259c66b43eb87ba0fac0c78d5b0da22f32243d74b0d5215041f8865b0256039c17f86c10c4a1884aa5445798ae18bc435871128fe2a5a1f5c3dd07d6115a232c377031211946a08d811ab22104999887110c635fc6c08d410d5e00042b786fd08f317dc379446580020ddc0c4856f08ca35146c18d5d0c5e12a42a5933310c651fc61e4465800215bc1bb818908ae06241f544578c9a34cc6a1862f0ffd0fae357864d1a521bf42eb8d5a86ef15fc000436f854a4a1c75542b98f4647d2149d70b250e0dda125c8e5049501eebc587c6800300041d986d700f50826aab885924ea05046a28cd9191a359c6914141a62254343578c70825f18bc0cd86f30cd619c442c927526222f749d18cd88247153c241407b80020e941d38395000e01ec15c8c4511ca0a4c104817f028213fc09194eb01720fac09787c71cad08260de876d1cb215b4382820908aa323c0d58deb2102197484d42b980f600041d283a7072a5e2c149836f09aa0ae21f5c301246619cc4c2898f0506193c31786ef139a441a15cc1bd07ba0c04919862f05710dbe149807b2f1614fc00083a5074e0e54003836e87074b843b6436f837a0f743b68e590602549c3178e57057324cc339953313090a4e1d58000849731142a186d52f690826382815181560824317866b0ce25c142a2407b831200041d283a702a2568c03d420981561c14317819a8157169c6c1407b8156107c00083ab0d9a1b040e783a5074e001c03d8dbf188a2394b2f82090ad25ec42d58a57057108260e9842d0ba21ba40ce81a1041237446d5966b08a65eac38281852b8a390cb3b8b6c84131ba422a84572afe10f410482b880f700041d280ab083e0eac36686c103a60e9c003854100f616ac1258dd12cd624a42b585d518b22f8c162848b11ae14c44a2424b9c9611545d484e280f7107c0e98395000e1ba421b819d034236e4bd385d109ea5eac6e88dab2d06571416285bd2cee2db403d40ab80021b3436081d3074a120c055841b0dd256f432b88ec83e7066c31a862f1ae5066e379885924ea290c1ba8cd919aa543462a40018dae000206fcb9d03cd000600080072b9a037c20f9529085a066c0bc854102fe07a433b847108ee26841df81f31a5a4c5a0f9c8f706dd066e06f841f000254a408880072b9a23cc2a18a3904de4ff40f9824b03ca5f940f4819b08e227841498331041d092e00395cd1a5a1bacb6b815a83e7573418c892111ee0bf40f981e52fca26340d4811f1b8e15420f9d69102b656d4014824a81bf1b6c06f41999df6552a06fcce50002001cae680df0dd6256c0cc81790a8205fc0f281e90cee15a40cd89a10722526cad6868913da2444b3b81f32cd6255a0f9c569197e0aec159847f0b7607cc15cd0df213e488c15c92328333037c3758001000e06640f281e7192e056c07389070252049c1c795150c3a189c14d84808333001cae680df12b600045ba819b0cee06641c188e50daa0c7c1c8949b2b5a1a5430c891107a90e0e29f892114720234364826f077e1b04b3b8c1103e6568c369892881bf3394000800701be05e42a0817f03d219dc47b89a1077e06f41b78efb0aa211e423f8cbe81bf339400080072b9a037c0f281e702b656d408180e701c604a447b824b0a7e02e479896d68497248417e92b71b8e1db206fc001000e57345ba81e90cee066447b824b11ca540418f86d501be0dbe0de921721ae425c90782b989f20dea06fd7ad057206f4b5180de849714fc51c808d04a209bc1df9211228a46a486b918b243247b420a80fb009600f49c7412b8a8214fc18c40018dae1b6c00040dfad1e15b49ee404583ce1cec0f44001800e000404080df03325a440f34001800e1b041e586cd2b9a000420f965f008a04ac0f281e702f211c423b80e701c6150c04696e127d6056cada81f303ba00bc127827b04224af46d189a32a96263c4c28e6f0dd618bcbd485e111ee19cca998c368257001c1e586cd0d820004b2f8045085a57345ba97e503d219dc23884772dc204ac47284ff0ad2092c3758d2d07220e0cb308e2b097a190436983ea849723dc797836e8257001c5ba97e52b9a4fac0f9812b0dd634b41c88ea718a638ac36984cf27ad04ae0c481a92ce623dc125812b1e662032022c41f000e5734374895b27fa239427f854302f20794bf281e90cee06244a18477090e23dc022855527ba05465808a83155a0864560404588e2250c0ce86e929221a5cb349661041a10ea000c0070d821b340008541008a05440f28ce52e56552c37588f709ed0f7657e8d411b02263c1ee4151808a000400386c107961b34672972b16ea5f9427d86eb07223a9c62982e1099e054423287c689f723dc0d4812d09ef3cac79a8ec91e7219744c740af8d5e4cb2022c0010a82001cae6853f011a1b0436686e912b612b42c98697008a06740d096c72d0609ec10580af14ba093a186c30d061313ec0d889a4808b) (ReplayFast.packedGroup 6 0x2bc14480010ad606d42a78b61033235046a18c71184205445e241b58c8a0c542e082cb0376138495f83ca8333153c6948d5b1ab230ac63e8bcd02a318bc19c414189be59f403981fb000502be6a58044813b063c4cb86031a510116022809d074e360c6c0862f19b20e54baa409d808a0e5404e8cd51976335c32686af015e4c3a04ec045072a02746bf8d430d5e4c4443587af074e2f6c9e48c8a813b01141d38140808b011404e8cd91b0636043178c8d064e15fc4e6819b05aa5dc447b40cb8bbe26fa04ec0450ade027466a8cbb19ae315c057c86b0e22556c5fe409d813a07e46bf409d813a2d842b7864d0bae1bf204ecc8b073215fc04e404582a202bc06580450369032e0a880af019601161b480e712820f0c022415182a2350c6c18d7f19ae322c35b864d064e5d0ca788b712ee22f6a0a8c0af019605446a28cd91b0232346be86b7064e165c1048d232ee206644e682d484131b8434e84a528da52620a8c15119aa07e664497c50d3e30e20a8c0af02a2032a0ccc0e727fa5e2c46896c7033a1dc420c8535139505460a8812f25f6217c0cc8cbb195e2ff44ce89532de9066609797c518e22fc4643972118d1054632680012ee20e4c0a88cbb18e25d0c5aa4151aee219343178b610dc2054462a8bfd133a238c34f895310c2217c8e5942b28ee209c27484f323e20d2c2e44151aee21934aab885924ea290c4e190a917e22cc463e832505025abcbc5414196c2050466a84bd17b105062a78b6111ee175c98740cb91ee032c31781412eaa33620a0c62f16c2153c0a0943510d61a7c3d78bfd171a4f245f8412f8d3a179a057c0af025e039c1e38044825f000422b812f1b0235fc66a8c891ae61a6cbe2412f8002115c0578151025e350c6c18cd7191634846ba83990bfd04be0008457033204bc6a28cd91a4632346bb84a50d6e0c9c37a412f825e32ecbe28c7083331a7434d8d1c825f19345b0862f0d720d9c97d812f285621842ef85770fce50ccab0956f07f6066433997c518f906664a797c082a3000422b80af0d721aa436f85df03f205440cc8d4483f3360c66b8c8b0c9a5d0cbbc419980021ae435486df0bbe115c057859f0dc2054466c8c8d1aee0c9c35b85950d364f4c42f8849094612a42708d5d2b6a1ba496e95ab0ced0546317812f0d36334464289c3300904be326862f25f621843f389990cbe0c14246972a819735fc66a8bd907ba322438293c927fa4db44328498815f0fac47b8465015e05441048d8319ae032c5ed40af815e11941b588f70d72167c354812f078e0eec0cc81e4825f23dc0c4812f015502be05787050412360c66b8bdb1916153c4aa40d18172156a057c00108ae07e40c488f70d721aa436f85df2f160f7419680af06022734712848701a219ca0fcc8f7015607e466c8d811aee3234317869b064e5f8c1418bdc83f32d842a781f90c6a0fc21f5cd411a86351465d86d11789032e32786af29e20f6c3358c3b0c5e032a068c3eb07724e7a057c3dd065a193c0688cd919ae331c33980ae865b2f6c5ee8985090d034606889cd031e11b2068c2830c9e0a640688a291b0635dc6ae862f0d36239cbd4931d2fc610a4215832c81a31abc06844659b0233545ec8e37187111761fd894e88af1ae43539574865b096c19643f18d3650d21c1c1e503ce56d41c142bf9a8e45a215bc1e108ea0792068d2a307b624ca003c3a70ced000600380010ade2c045718aff08ae2bf2003c0d11a8a001c2918d23094a360c34e8d812f7e217c3e584c9026630f204bc6b7064e2122003c0970d5215040688d830456351423280010ade001c6c082b716e615fc6ae82bf07e218dc360837687e310e42548b730c5e28ac05883f1085a24e46bb93d310c221643c0934f114e0a8a21cc305261239d21f8c0b116e61b84683965527b2109c984866711922f7215fcd831aba12a421c42b788ca325c04b80d11a8a11940008007056e364400080d11a8a360c2b78d070afe35749ec869f18790ade29f85411b0615bc22e80b11b0214fc2b78d0709ea0adc09882bf1aba2734a579366856f396451382b72c4215fc32e89cd0dae445204bc46501a2025c5b984cf0d52360c1158d45000215bc1f892711aba12a421c86eb09824fac0e586412b5250c436244c19a8a323435b84a916e618f46bb859509b230f221ccd5d19b22734a1c87b4812f119464b80d11b061194000843907e214fc2a08d45145615bc93889cd1aba025c254849f0a960234999822710c64f4c6bb443981a2360c29f85411a8a1194000856f087211765159271018e27346ae808d0952089c2a58d772666218c9e9443980020fc62bf856a86ef1bac62942bf8abe12b435485410d821cf427140d188720ddc0688465000e15a46df8c970dd60e9469694c50c6e1b0436692e1057d03461bb84390ad200044728c4508ca15bc00384c101a20fc40bf84ff00d211721f8c00708ca15a462286371cb24b841d583bf11be26b447b40d18ad21d9c06883eb0c6e1f6c1f844c18a465dc41ee854f09820fac37e86af1975082647b820883df0e6c0f7884c898321ac388886d0f96555c6a18d21187612945ff42bf857e078225ec4c129e1121e1ee84870cca1abc3998cbb07362f12243c3dd0a9e18bc9968a15285510e623280010ade001c25e83a5192e15fc24384391a82)))) (q (q (ReplayFast.packedGroup 6 0x1b9c27145a78dc2555c34f88591486169c35b8c5d2e3e2e922d3c84915ca181c1bc8cde83cb15fcae684370dd25dc4bc4856103ce191425c80e307d60a1c96781e48aef527c379430199d6313c69886e7064a0c021fac3f5189e3074b7a8c4887eb1f2c40f8cb71a4e34ac359875283cb15fc0f380e32b9a10dc2b084b907d61a1c34a867f03ca1ba41ab808702f209341fa83372ba10c063528990825f00046a58577074a5dc464b949b072256b42c983a529364c2c34a868906421a0464b819f03120e44ad686eb04560c048d78a4f0b4e04bc0a08c53171d04be64b8189025e608ca51955710b24d3cafa8c290266344a2d3cbd31ad608dc64145938d12195cb69942507f618622bbc0011a960a24375822b0ad215acaa38645267a4b3c1d28c9729360e444198189033e0c8423a83008abf313c37a8c428ab71a8c6c64475a9361a5434483912b5a1bac32286a92a3e4fac36b86d909c2502cad5807307962784159846f2d450c069f2847506021fb46ca8c4d1aa6327c35984a909e50c061808d551a922f2c6a78c7b0ab6555a180c4a909ea15c42a588032666218caab8301189d11d66b88d651ade2f4c6b58c8308ea156e2f088208ab300ac3bb454fa27e440c849454da12644fc0d88fd489ff3f3c8e1913a86fb18dc1be93dc89f72d9c5ae97d1169113de05d8d0089eb1acc35b8c9a89e7527c6f08d8a89d30e949848773077e0c5c93c941089c71adc2b244959a7612545e144df8aca363226cc9a71651132e94697e916951266431928d28fe18bc5bf949b193e0c8435b849889835fa49468b42897b0844b6e449990c61a7ca3f85f9106d12569a38c6e890f51c4a638b248527177c1494475a8e2555c618446d8542007c10881cb1b1911963bb8bde8873196417f41df89c2579c0ef4339ad1e53f404080de854733fc6808c09176e318431786af06710a36319830704fe0a8a122c28d048910cec11909e88574e2c68b43f5a9d6079425d97392ac10fc632b83f50bda5b82120c6b90bde0904b3b43eb929e21a2121c2430bde58ea1eec6570d720ba20bbc1772a950f0e43383db18310deeab68cdc81a7034c0a381ea86cf489491084ef21b10c065728d8c85fb4f245e9429d98660f6c5e84293a7d635920dec9c31d8a60120ccc645105d064e97c8859269e063c2a6854b0c1219d4bf140c3885610a40c9407b8cae58ea022c39b052500060008aff16022b8c3578a970d3e06640228c9714de18f403d87c72fde2bf203dc00115fa000457f8a970332011464b8a6f0c7a1a7c5808ae30d5e5fbc03d80c2808b000402282fc8333000457f8a9716022b8c0c4829d03462bbc0cc8a6f0c024a320ccc00115c60a740d18aef037a06243228b01033234a214ec18900022bfc54b869f15820c9402288f514dd06f60008aff152e1a7c5718acb037a068c3e393d915dd06f60008aff159618ec0c48a970d3e2b041928045117629ba022c0012ee206f2000c0011b060d9c5b9863d060235140228c3d06f6357425483c3053a36021e1c607191a0ea635b84d8853b10b46c18b730c7a51fc43087810872572c9f3947d016235dc108864103960a721bdcc3d1b06068c9388d23291e04cc42f87991a46129434f86e1191a1adc19196f5068a2b946be82112c5e35da1b3c001187a0c043228045051200046a286eb1a96357464686b70952360c6c0862f09b24b3cbab4301800201146a28d07060235742b58367074a360c5b98a351a0e360431886f310c2216421c87dd0f024d3c15196a130064d9c13f83bf091a15bcb958bdc86cf360c2548d810c620e446468c3d0d6e3c4c26c430183465e2216ac69f1461082632a932c83f30e940dac57f02a106662a780af885a2362021c6a5026637c44244001800201140578d411a863444610819916aa2d84061856900862f1421983672612050c67996551b3d010eaad88610fce1e04aa282a100be34f41088042833302bc000837b008a352c2b4812f992e0e44b9140af8d5e0004022836d033202bc50e8d7f1a3e277c5b7812f0c7a5c34a448d59072a2252057c001008a06640da864d0d5e07e4057836718764e7c6ad94e31a42322c352894c83f300040228199036a193435781f9087e0b5461d939f1ab6538c5b88d2117b61a940999423287a18cc183827f08521df43f1883b0cc64f9c26597d5092906d635780c3074a289444a4199aee201146a586af192e06240cc40c38c9a04bc317942b286a15bc1ca815080032d840da8001008a08246a08d4318e2308434f91cb073a2f141b393090ad6030c1804209836a08246bf8d5918721a7c5d64209800206d41048b61008a1934057864d07522d843718367191630ec9cf8d5b0dfa12a443588471aea1aac1b4c1cb27d616ccad48eba86cf193431783670dfa1e2c27d43678c9a15bc499893b120210b4984886126a20c14b3240af808a15ac5a280af19f602ec196d30906030c141df96a084132d84371854f03f2082416a8c8b18762f6c6ad8b71268e0e7418384a90c6621ac73688470bbe4fac6ba42d58a9e13dc2bb893312fe164c63e42099afe5ebc9968d5883f3153c3578b45015e356c6ac8bcd19f6156424c41b59b7601120a8c1a32b36256a057c577265a214a000c0450dd600041d2839129361a243498695028201141d2949b0d2a1a0464b81890722) (ReplayFast.packedGroup 6 0x5e2c25184bb1a26050c45a8043069e31ea001c00311a215fc000812f0726039c1d396c70832110c9fe822b0cb61ba400e84370a8a048cb0881e5303200ccabf84532dda170c5cd84a5049a0fd442f849683cb5b1c46880551d5215fc9fe83fb03ca5ef44a7412391a201541d380e70afe10dc37485612b8e07ac33f868703f60d5a001c0010afe048c9fe812f04560aac105821d09421a9c12080030d7e5032120c6a707d5000e2bf82410d4e4ff4b08812f07260c0414b966b0006311417042978c821a9c0ce857f025e1ba42aa82c10b7d090635386d92819082e2bf93fd2c2206840ce812f07261ba411580010cae1ae417e88d705c207942aa820b088e5714b2541e58d72195cb6983f129220794b35420b800215fc9fe812f0b86149435c83f10cae58440ce8393086e1ba4115855504161a5c72a949d0d9a375c918921b213a46340998bf284171ae432b96d307e20cd410582970482176422980610dae5382155c0010afe048c9fe812f072610dc374822b0ac2363c33f86872d920aac10e84a1059e0e0c1f5c5f128190e0e1c988ed06021db4970845509050c064d780610be61b7a167c3c707620e0a155c6870cae0fc4b6988d70fa2378c0f2c6870cfe26bc03085ef0dbd048e00097892b2606740c4857f025e0e4c11582ab08020b3c0f284ad02461afc36086a707d610f418044438ee214d406f443d83760f2c4d092bb09c10fae35f86c10d4e074c180d3e30e5613843b8813e824712b4353819d0afe04bc21b86e9109e2a9416083350416048c29f830082471a9c47683eb087a06ec29a8122887b0f2c4d0952901be120413b860d0b710fae35381d3039e0ecc18996950b721b5c1b3824b89d613e486e41e58d4e0004bc4857f025e15b4bce9611213e1a1cb3594a303f606ec0f2824b060317c436f42cf8d4e5e242bf83c70db64b1c6ce856d0aaa1382155c0012f12564c0d0819d0afe04bc1c984370dd208ac32b86b905fa0aac4278297059e0cd2155c3f12f120aac2b6961108ae26bcb3542fd8d72195c1e386db0db21b3c6ce96e114ba5eaa167c20b0c8d04be1d28150812b04bc04a9771059e33146aa8c291a762f2c6a982830c5e0c9434f818f2fc50b3e000812f012a5dc416742eb8d3e064a167c54505fa0c04317955710b24d3c52182eb059e063c25485710a92301419bcc5d0c0a0ea2180cce91ade2fa464f93c9031e15c494542fd99d635c40c78ceb1a2e201c6b842eba69e290cafa82cf999e0bf4641428797d62f4c3ac8bba844f0ecc0e981cf07560ec481690df23e6474c39c91ae83cb0f041da8535242a48a42488974812b04bc0f28cc518525dc45e58d551aa618bc04a8c7a83cb04bc0f240e381c60b3a0f2d7710002079414384b9044d09366988d93094a1acc18042278afe08ac21e93fd0942089c126821d066e1a9c0ce855507d60cd4175421d9362298452d8963124e08744c3443d833a06242bf822b0802089c942824d066a110c2b6843d149e46ba200c5450b7610046758beb1b26328468b8d8d27260dd225cd7710d72195cb69843b033a06242bf84370dd208acc0a82ab095a1aa44279683066a552410585d90db21b5c2d984e103a604fc3b8872a855715140c4856d2c225e7478b8f130b76427c251967f3046305c379885f1092169c35b8bf8850f15fc21b97890ac25e2c33f84a30d0e12ec25c8143050e0aac2bb83eb844a547a155c57f086e158425c86451b1e0aac3b683c9076a0b2cacd828b07d50aae21b8455018a1d5c43442878c8a15fc21b86e90cae4b3cb69828b050e0faa0f2c57f2ee200041d583c12b9a0794155843b0afe4ff411584a1044e09342798337a92210f434a833689e71a9c0ce855505d65a0ca2f44a18aee16ec2528cb71a6230745e0821d18d910ee32281a1033a15fc37492cf050e10f44a7855507f610ea155c3bf07560f040f2857f07765dc411585c90ba20aac19cc643033a0ce44b78443895a0bae3748e5505d50aae256819d031200041df86e9055608ac19a85bb0802093c72a8beb1b26328468b960d23710aae14381890afe10dc374822b0002151419c85bb2cfe128410882c90c1a0aac105840119d6313c5f58d931942345c6c6960d1a1e55ac11b85ad08863ef2200c5bb2cfe13d42a286f310c2217c42c88270fce13cc52186690802156ca14971f12ea2f942f0876a8ab72ecc4ce8c5d046e4c9a250d67f0a8a16c4250855b189d16ee6ca949f0b7516c6b3f84a117d6364c65088191b191286379885914861004bd485e1133a5c7c5f2440199be5c7c5f042ab850e00cc155820f049a022c041840109421202279c5450abe16c46ca84f3193d1746bb883ab07760f040f285c90afe57342b6979d087a19fc2518303000215de5cd854509ea0fd4180885f0aed17260c4857f2b9a10dc374822b0002195c155981f0b925e9ca48843d2c22128c14388a10a8a0ce431593dd0b76345caab885f0b6238ea2e4c6b90cae06740c484370dd208ac2aa856d109e0cd42d9c3210d521ae4115820b050e176431485df0dae18ac27095bf027e1dc42dd85c90b661ec442f83750de6345a2ddcce91b2a31345f48095193d16ce19085bb0b6219a42e485d1194216cc68745d1a8525f8c4ba860309222d022e4cc5d0b6632b22ddcc0f17f216ce2488b188b63169c6758ca11b1a)) (q (ReplayFast.packedGroup 6 0x32741ce832d17cd0a1e5a394710d3e2184ac884890f0233f45b286030caa59d416f8bce8147000432680a311d230ccbe88c0c81470004653886b0e224cc443687cb10de1f9c3c08b570c9a0e94357856b0dc651c440f84fb0526028c9848773060a56cc4cc97870bbe33fc63284a9108e304468440a38c9a028c14397d1242a2ee41ce8c648527538c68c976919dd0a1e32680a32fa22ee46328307073a0efc8ec40a385465d8c5e8409586da010c000856b00060254bb883a5192e526c0c483310b26093c4bc824d043a30944ef80a2843b08744998c1f10264c02126cc791a9a4d145e4421d8d3e51c422088590ae6050693a8494812b1bac02180010ad6000cbb883a5192e526c1c881890d121a4c34a83310b26093c27280951a522e2c5f79345185d02562ba86af012a028c6b68be707a63272051d27f0d3e33f45e7883d18fd02562ba856b194e3814151886b10e212443888715133e556c2c58d190a460502021c003012a15fc00097890312068cac9821d008607943268b5701462c8c6138bfb13ce27120f2cb5b178e35444e08cc081472d5c0518b5d19ee210c5e440a38d3e1304430878101460c941dc97e305022c6a051cb3919465d8c5d340438086028c0678c4a8147329c437878111d22ca460697631725010e2ba86af0086028c653971503c908762bf80e7074e2344b638419088507961c981e507b63f7c58f80bb177107966558b3f2ec62ec204ac00300025e240d19771012a07946138215984a082e5fd86d117110796bc481a303121abc2ba80cf1726300c9cd836e819f1abc4748c01008a2e4204ac0032f12068cbb88189012a033c6618bc9043231e2067c003012a5dc434f947110b2290c0f29771019e5e220f5cbc7006e33020f2c9c3006e2e62067c1a319462e9c41e8c50816b08cc03d409580025e240c481a32ee2010c35785750146329c4388715034206742bf8095016a124465583db177102d69198591245607b4b6c8771027e24a2051cce717ce0c941b7409580025e240c481a32ee2010c2ba8ca710de21b443588710fce1f2c3d78715103e0254192842b06e902563269789034615fc6558cb5092255c4bc385910b160c140f685230d52177c0d189ab12860eac1dd83390dbe1ae418540438aea1abc34f947107ae216493a8a430dfa180c32a945b175d000e04a80010006010c05a80a31aaa30a469d89f516be354c946886110b21e043f38a43019e2f2c0d68cc5064a4dfa0d6c3a7085a4d4c984877328220c5c34a861910ea49e2051c1ad014607946028c4f04162caa0f2c0a303d607946748b7f04171ed40c793332be907ae6758b81064a0a040c7837926e657d20f2c0a30ae212a434f862f28fe064c42c934f066e20e2051cccf1ae22da461a8a0b1ade0c94140869f0c5e4a343d6886110be0e543f387cb103e346c0518bd301ce196c1a08d650eee072c28f8eba835b4f941d289d9041612a40d683a513b2082c25493e503ca07ac6278963298e21649a795f503120e2448d8bf90d020c84bd186b70abd07ae1d289d9041620cc9f2821514c208740f5935326121dcca08819f062e186493c83fb1c6908762b49737086508560f2863309520e9424c93330fd620e4afa881f0c0a06241d4935303d631b2105c8331ae22da461a8d6f251a218442f93bd0fce1f2c40f8d1b0eee028c6b28bd32942224c9a987732822177c6b5819f0d12297471a40b5872602d46aa8c2916be354c94688610f021f9c06797f31795033eaa282a100be12f46a440b5819e0e4c1d2800127ca12a405a81ad9b2a31345bf863d09324ccc41c86050752327a05ac3932fe600049f28393019e07943198571074a082c627896112ba2e54183864f298e13b4430885910c6124c3c087e7269e1c5414682a10cc220e4afa80b5035a097c21481890316163cbfa85290eee54bc62182150e0d082e00093e50726033c0f2857109520e940f5856904162fac6988e21103e1fa43f187cb0f024d3c408828d003e57d405881ad1b1a1634320848d08c1082e946849910c21fac3c087e7103e2f04aa282a100be12f469341eb83ca12a41d281eb17d611b43bf877d269e57d40c497f519421ddc35b84de83d7079431984a9074a126499988392bea18140c483a92fea2e943bb95451929079625483a517022cac3178499266620e430283a9166d033e1c980011ae22da461a8d3b1ade4a34430885f0fce1f2c40f8d1b01465fcc5e940a3aa8a0a4c02f4043812a0004001856b03d6033c05181e50ae2010c1058c0f1a1a343c6568b5705d5082e2b884a927fe4ccc31f8ce90f6a3652021c043165507966b78d0104161244091cfdd184648a2051c56b1e264f941d280a31fba082c25481231696303c6868d0f0c660792105c4f716d1033e0008095000607ac067839283d735546148d3b16be354c67c862f099602ec24888610fba5b42067d7f3074a000c0008095019d07961d48c66819f0794254856b27ca0efc1e0828702462d2c6078d0d1a1e0c1c24c80cf226a3f2c99981ad2be9048e2b884a902461d6462741e597a62da46b788431a01048e02193ff0c7e4ccc24c8d9480872e046f48b4a80670b746e4401d8d724b3c1bf893d0d2d000e04a84370afe04bc1c98003198a35546148b5f1aa61b9c19282812ab61a7c31e885f0df65f8c3cc81890ac2) (q (ReplayFast.packedGroup 6 0xc05180010aea1abc00e809d01c612a4a1e88590176312c52a8045012a339a071c001013a00742ba86af140230c46b68b650d3e18f4a44804516790276000801d0c9a329c4358711013a038c70288f1031204cc4748c0282674c241df9352813b0004653886b0e2221b43e5864d003a0e9c35786e32ab6207c04e84a911e2062c65a86a902660da466e418b874e10b4067c8d911fa011204ec86b0f5e2d9c503818b008b4c241df81ac803b15d4357801d008a12a4a1e8859013a02ec625409d8d5e15d4254943d10b21b8ca3884c717ce0e9432a86fd1a5221b40c497f5193a1ddc2b28d88808b2f3c6b68b650caa4a0a00ec6af003a033c04e88e918062e4cbb58044813b329c435871110de1f9c3c0864d0aea1abcaad809d11e22cfc5d8805f003e0dea00ecca710d61c44437864d074a00740718e052846062430485fb2fea1ddc474882716522e4c5fb8c41060e0e74a9683dd188d038e2438c32803b0e94653886b0e2221b43e5886f0fce1e0432686af0dc6556c40f801d13b21ddc712818d095238140c48389036e0c84572846514762d441468663016212341e8401d994e21b43e5881f10d61c44aad886f0fce1e0432685750d5e1b8c0c684a91c0a508c0c486090bf65fd40718777036e00745d1856508c900763c48781031e007400f8c93132636120dbc4d91669007635486eb0039063e3c4864d0dc6183430a838f06421a24b878ae506be2d44649839d05d25b3c6c240e3977e2d3c02f801f0542177c0718d24831b2d9c5e88d1900be007c2ef93eb1ac503869f595651bb500762cf86570d725b4c00e40a3800603040219771000215d435780e10146131c0db8c3104122e42051c00101c2028c4748c0318665dac70240a38002329c435871110de209c436864d2ee2038406786af0dc6556c05184a911e206345d8899d18b654b41bd9364831b4ce466e81338aca316a070d7710c8a15d435786eb05120e441d28c97259e20cc0c4819f09ca1bf4435871101c234a461894711ad9038635785750dd6191414492cf09ca1bf4435871110de209c216949b0d264b4c1c889d91c0a03845f78c33171630bca9697bf185a11d460940e19c0a1abc2ba86fd10d61c4443687cb10de209c40f955b01c22f446b48c81140e03ae11b97c713c103866948d188183010c00180c101c215fc09780eb164630945fd82b517d903ae2bf812f01d62d746618d5102470ad463c40eb8afe04bc1c9947110c221643c088270fce290c07588d12d8e0f9c02a8419091a3aa40918cc1133631da091c3a70cb619342768305065e0f2c11980612e4a090c5ac899d056a31d2075c69f0afe04bc0f2862f02460ee4075412396722e9caa2805f054212f465e40e384225422070c0c10086000cbb88d4b01c219142bf86e9085a309c5e489f119860f6c9f0843b259e038c6e140e1aee2352c10a8d4b2ee251c442c8a4303d61a7c0708ba701d75f145cc40e18c5e51c442c92751a960ee49a38c508183038400180430afe00042ba812f07263c749fe80cf0cb615fc46b96c7067e234402a8ea9091a0e9c073812f072615d49fe843f205e47d47ef969301d6024439787270182048c0c681331896267c60d418d88a648ca099c5752f764d84b7682052322086c19e833b1b121f946924123ad8e123446880550aea1abc2bf88e9250618f4919885b0ca2114c0f687ed2f761174ae340e18002000c2bf804327fa352cbb880cf819e1abc07084c717262efc09986a50fc903864748b9113522ef2067c6af0aea195437e88710e2a21b43e580cf01c2306c60184dd094a4a8ca78858f0cd65b52070c6af0aea195437e886b0e2223a41e194991965033e35785750caa1bf4435871110da1f2c1ed881f28e232d205dc479265902765e881ef19990256192809c8087010c00180010ad60254067818f01c25dc41c9818d2aae218442c88630fba4d3c38a821316a633c424880bb0245063e69b8d5119ea330461297af031e0b52070c0e1183e309c60389e711b903860708d391792330c2b9930281c3556c430885910c61f749a78a430e2a0384109c5732f9e114465140e1978600dc65c40cf812a010c0008003019e084c14382171ada2df46858ce7064a038210bc5750d5e2d1c34f9591167a5222109cca710d64cc410988e918664ffc6064213994e21ac38887af266219342ba947109f6062c9ff88d31955062e66691cd1901033ebb8818b042606dc0678c01031e30c2109cd6d0c46201467341b78aea1abca38869f10b2564493a8bcf054a332a0c5c8e9194e21ac998864d0d5e028c47893ff1955028e14e8ccc812b010c001836d012a028c0c58b5b1a6e354467a8c2513be4a34989886119a61e0437e86030caa59d416f8bc6831700043268b57031a062c4998b23183e301c6699282831b2d5c3268d3916ba33dc2b98427017618fc24884490cde1f620c5c64d0982218442c87e724ea062c98483052f0e33c42b9934d18bd062e260885924ea4d3c43087e70f02193437181b7168633c45da89b5137215cc996932504fe0c1caa2805f05424d8c336818b031a20c42768217042639c4214870c836f218c38a8859269e21843c087dd036e15cc22841b796a65d8c5e140a3812a010c0008003014606dc143cc3118961d6460541b78ad60a1c6b68b7d1a164ffc05d9333036e) (ReplayFast.packedGroup 6 0x11c04a84e70d9626cc20b8b270e3e5b9c39894271d6d03de0e68300802f4f7407f8b9f011e0b7400b40e584c20d2caa882d70ef21eea06cd61b07225ab40ac84b70d76003cb004013840a000c00980e501b23964adf83b3302103660728013040a000c1d980d92b4638e418d853d0a76259452940d981ca081400180d92cd603aeadf81a92c21036600983b3078a0394102800302121b2405082a905760acc18d831501d60364b08891d0d5227640ef40d98d7603ac4f7818711f21b7c83986bb01d627bc33d867d2cae0362075c695096e063206cc05909ce1a04365833d070e28f4b5697b1022a056412383171482437cb0487490e9a4d643fe81f10a660362072c3bf00270814001801301ca59acadf8dcf258e5844652890281cb03ac001895901c903ae00186bb01ca160409940e58006003c00982050006139c6e48ddf0c6e03dc1dd83ab0a9a01649ee8261012a104c0728d3f0b1207540e886f9145e336c65440e59bbe025420980590c6e03dc09693b30fe60bf48328743039a212c6544013840a000c07580131cb23acc0018205002603ac72c95bf01ca06a62c0890281cb050cba8802f00521aec49a40138006003c1d583bb01d6081400180132b7e6042009ca272c42153c07e88df00264b8414c82bd254e160413080591a7e23dc16884d1130225c2009c8df2c42153c1308a2701fa016427381e703c2144c009834f0352039416e81d70b1242dc0d5911083af41948ba83bd007632620d4c05905fa21ec9d9803b216d03ae102800309ce028435d833f067206a436d83cb074a075c0e781d32d5a45345028937022a437cb0487430ebe07dc09c80ea83530cfc00186bb040a139c19c83572d5a009408a81590352075449b914d089e437cb0487430ebe35840fb435780060cfc35d80a1074a27641ab949b0d2a27bc02a893486af0cfc4ec80030d760284170807112690cfe1028003001e1aec050833f2d5a5ec40128934867f000c1c8959305c2160419f434f8826101c92d433faca6235a19ec6cb052d0bf602c8937227e41948b7913522ea4054130803b08260bf219cd2c72fd6247219bc50b27990cb61d995cd12410c5e8628981227e41944f291568617078c180c4710a310b8e86391372282449439c9016855707a40f381592d590a5e155829724c21044927420f83ce573410780ff12460f5428a82e285fb011cb7342eb87fa093a171d5cd041e24d216bc2d706960e7a16fc2df22da103c8af42df882610348b042ab88260aaa16ad495259a0be2167c30909a101662db89b700b1082e10590c0858311c429042058426000c35d85690956062c10241a9814206a2152d039247a029c8f042a3855654d202cc2c12279004649b86bb09ce26dc16780110a22395422384b5054a011c02c93b32021004635d84e70a2e0a8c33f95610a664ecca2f826d0b9a17d43fc916700224042167c9370d76139c209812d0ff21f8424d82cf0a22111c26b8413096a5b9c02393b32012197480c42cf882624dc16793b314b10b3e20996e727660f32160c16902da418a10ecf85043a404a155c40d082a494a152d6e72dee103c92842a38812103c925429d8a624b349834297881e105c928420984124742149c2632ded06de0db914a83535ec4498815903510a360d88fba850f453c48f922f2456395c42b424d8a7a14ec04642438bd2061210ec1b11ff5085610a906102d6452a10bc04b008e406a10ac16f02ce4272109c581000506b68f790db239e06b4814420ba09a06c47d14209a3e24374815873923590816b26856883d7080c70f41e5abda0514a6295e52d9106de84e81b11fb506b639c91aa832b47ccc12909e806759ac1be8b9f077e00ca0c9c585244d063e805914505c644820c6c0a1070e06a20c5d5bf2b9e146a0aad13d212206c47e9414188261c82099c145028653140aa412d882614ca091c5850b064522075d7b103523c54012812d0d9a24c2071d21d2f962e1a067c56921be46bc37b91f2818348bc27890e0817705d4aa540a3883214d204ec5751186329a00bc01701ad025685b917503623fc2022d22b0b12453a021c4a90ae2231200ec0bb09521d52001c0430006030400e8095013a2d6c4f58c251aa25ebc69b869f0c7a1c640c98cc118ee4d1c0228bc6813b007400180430182000404a864d013a033c2b980e30c5e1ffc051819481c72d740918cc2819f19345a98cb92e8631ba04ec043085a0e9406780030c9a007402180c10002025404e80e31646309c39686b117d9038e00180010086030400e80950c9a02742b980e316ba2f24319830704fe31e4358839d252239b411982370bbe01ec6a640e38006000402180c1003a0254326809d0ae618bc38c87ff269a06245cc83a52fea025459795450eee31ca04ecb53183e34e45e1955b0d3e551418388611a6a4c743c086410bbe2ccc1504095aee2000404a8c251aa22f1cbd78d3728e2195438c8859265a0dc45218425072a07ac0c492a6812b5dc404e80950416309a04ac09d00025dc404a857301c62f249818cc281c702740009771012a028e2b9862f0e321a7c9a6819318a102760009771012a15cc32686450dd60a241c883a5192e4b3c1c389d9106606240cf89791c8a4c2c10e886f049a27c45e48c791a9a209c0758568812b307c69c955b0282216200ec0c10086))))) (q (q (q (ReplayFast.packedGroup 6 0x281404a820a8037004400a83b3002e000c009857d09661aec0c58551125216941e281a3030e145c00d841d015a0c6447b81b70b0a033a00dc003002612cc35d857d0a3607340c58015078a061c00b80111252155c6d586df0d521a9c2b6801b0c8a0cb424e845e8037016400184e7262a06dc7ec84170036391c2c293b2803728dc83087b92235005600b80130346067400880030afa12cc35d85a50316069400a86cd0db61b5c29c96b5079615b40e995c52d0609ec126849f0225005600180130afa24a46e885a5034a1aec0d1819d09661ba428d81cd039e15441e5959d2d06571416282f911b623dc0db85850029005e00980030afa12cc35d818b002e59342b640178006004c25986bb0afa003c28d81cd0a2e0eacae681a50776068c1c98299077e06840ce80110dd210fc9fe864512de005c2238e5500364b946fa82ea8037004400180130afa12cc35d818b164e1d1402c84e713fe00ec00d80a7061a0c243c8878d0f1e1e9c9cb872700423f9c03c90312e063f8a03cc585082e1c2c38f4021964e016447d94150042055404f834b06c900862c28417081e495a00dc9ff0e8a006c03c9133225e44e482e911f2252105c261834b0ff5006e5018b2700b2008403f871b282a006c39389a52e064032010c20720d245948bb802109862e5a053cced0b0a421c0d88fc8813f0874a138fbe80ff105c208916080771d1400184e711ee01e47f385a905260b3c8aa40118026000c008810700764c7c30f861a8077004400980030afa12cc374819d03465cd40dc82e508b20f241e086bb0b4a146c29081a50d9a390c19b40118006004c2be84b30d761694008968f25c256040e981cd0a3614ec29e86db001e2daa008c013000615f42d281a50d760044366800f2d6a232c03f931f2b02078c309861b2e8a056401d407f8006004c2be85a50022003c465819d034a1aec36696b50a7614f436d807f2b8a073c1ca81890642549c29c86d70ada0e9c1d984591c865a0c2de81ad0626027c2c3900b218244ac89087392275027e05592ed033501fe0d08e150795004600980030afa4a6c001801309661aec2be818b2c9a004201dc1091c850046001801309661aec2be851b0342055c28b85a50ada004404f95b080231164001801309661aec2be851b039e176c0d18557034206240ab81590a2e16940d2818b0dd224dc00886d91caa0f2c02c83212b8a5a0c1c9803b05f213cc14c80c70b9623e412880b101b20a9403f8585240642d48f289f7014d01fe17c807f22a5036617c80e500fe45642c19154816323dc0f981dc802310fc001801309661aec2be851b02b216940d286e901b2004474c83ca802310fc06c818500061aec009857d0966146c2d281a501621ba41dd803b057a0abcb6f9073041e12d4b638010814f26244b8401180061aec36f86990532004c2be84b30a3616940d286e901c6004407282a50b0a49048f280a7207903962c3858914664104053924480235b7c02c893711ee00442d482a32479038e0d9875d10ca1bc405580e301de03948a99011014e44c2072c58301c903be8ac8e5d1c9903968aa91330cba3932071d17322ee160c8be40d9852e24dc001801309661aec2be851b02b216940d286e909ce0e4c1e58287042a5674ae282f9019e064c47b93b32425033e8a2914b2292160c47b409f87e6248203fd073126e016416f8a0300361c7403f91290f561c3c1b0403b855e0b0c314401b9406361a009c01b0026000c4ac96168037084c04f82050006203c00981fb03fa0f1c1da801b0076039436b846a8077004c1da801b2b360f241e381fd013e000c35d8159038202f401d853b0d9a1b5c247824d2a16141429a8611085a122c30b86972b8a3a7201dc003013e004c1da801b0382566c102880f07920f1c0fe81fb0d7600ec24185172d2a036c2108973011a251c4d6827301b100ee001809f00260ed400d81c12b36081440783c9078e07f40fd83ff07e6023412880cf08de00ecb4589472e76036684f91f3304a038a01dd09f23a64854816922d246a441c01d816b008e03bc16e92a9082e51aa067c0130006027c0e0820507920f1c27380d8817b566c48d838b07f21b1a00dc2050006203c00983b5078e07f40fd809f09ce06e4072853b0dae529407b801b04a2033c90a92b1017903de00184e713b213a412780ce81d700d4491929e81cb000c35d84e70e9600cc1f986df128e033a06cd1f323a60984919921d213e474c816922d245200ec0b580fd008e160c0a040bda13e47cc6e690de813f0f0400940338cf219fc28d4017850a0b5416440138006004c00b80331d6656fc2c0830a8067005c10280031cb2003c0098205002e000c01986371cb24b8416184710d760edc05e8691013d02f605e85168067081400b8e5900060eac6af4017800603ac00185810006081400b80132cd6586c35d9771086a00cc1d297b12652093c1134033ac36573401996ad0556056425b82c080671864a4d4017800603ac001800f002603641d583bb077e08142738dc90a9a4f7402c82610af6025465481d1039a00ccbd885ab07260a6400b4095869a18e2019c19f07021bac1b6800f012a0efc2bd8dc907761534130805907564f7435d84e72b9a03dc4b681e9173e00cc07f87a52b76248c0ff80e5169a0a7459082bf081214ac95696b681ff) (ReplayFast.packedGroup 6 0x1f1c7a8408f9b7e03dc2b440878106002401f8dc503a25b0c21f84bf0f5101a61df80688107059c04340698106068430b80690016010400786210b3e08ac1d5809304a2099c17d84e519ca167c2d0800b001e338c3ca822b001258a42918003007e15bc72288710e2a023c00081db0b1e28149ad40938d0a1a44345859d0cfa2942041c0830016003c67281d505a5020e34980410c420044005800f0006187c3488083097e024c2b087c71de23a9409d8e028127188430782c90c2e187c345808f009e5a3c0ed8ad2811f0b4c005408782da37ba041c6210c1e0b2430b861f0d221a2c6df856d01722b4c0ed82d280d31b5c00540418db6002e020800b02461cd4001861f0c1e01a44bd95012ea2021caea87f708be06ca034c04102461cd400581410246010400582db023e1cd42ef81130006187c2ce860f2c1e117c5098dc50ada3d7425f8165159603bc04740418016048c39a86210c1e010403495f9012657f43fb8421061e020cb4489728127048c03487352bf259242ef80030c42183c049848d061e04cc16389950b3a167c54c8a9b15222a7453186a130566114712864b053e16ba049c00b00823d742a989950ad101a6020800b0246044c39a80090b3a183c2cf80692bfa1fdc210808304a237744b9843f075a015cb01814d1e9e3d9406c8dfe80d32654b61856d0ad23d7422a812c8083048c39a8003008257e4b248a968083048c39a85df00060efc4ca8113001200fc2ce816515f2228c56a82112bee0f6407f809b274d002e00181230e6a002c04987f704da09cc020860f010610844b9808712f601a4091873501261fdc139800b000600247b28eed1d4237fc261813a808325ec14c8eed1c9e01047508eb90fb61f4c6ff4093801625ec00181b68017048c39a800302a6002c3fb830f026609b413980928017054cc18812302aa002a0b2caf92f522bfa0aac735060a177c001859d0b3e2be457d8afd0c5a192c33097df15fd054e09187350c421a4c30795f902a60c3c09982c90021054e1df800a81df09746d8408f8006228c4528193011e2422005c16b0342002c09187352bf203fc0aa859f0b4256fc0a98e7b1c1601240b284bf01de139c27896bf1ce5059633e86850d1607920a9d5bf02d6000c004803f02a6388c2c48e2682ab002c004803f0246044c00188a326b21fe42cf87350b4256fc0aa8e7b03365b9c27396be82ab002401f93a68017048c089873500060024310859d0c1e167c4ca800b2bf259240aa87f7061e04cc1288ddd058e10fc0c68a6315322a44441983907b20fa4c224155b062062a005c1230e6a1884307800b0fee0c3c09982730592188434980108017265430f860f25e6048c4ca87350b3a168c2b6843f077e05540018123031a026c0b580ff001605920c6c9952bee575a005c0ff02d6000c0048df91c92069c00584c31dd653fca9e831082cb048c0898003001200fc0c688a3274d048e091817d2576059409183b12b7e0ada049c009007e3c3c71f818f1b6a3a4c7618eaf081e0a7c0258092839f0b34c1b8a6e82cb05941dd8e66836f116c0d9d5fd0349059636c83bb013605acb188164834f3a7c2c48e9a82cb000c2ce859f15f2228c57d8165097e002401f8f0f031e3c8c2f1938282cb57b4091c6d90d0a1a44345859d0cfa0eec09181b302ca0f147614165859a1b640d4412382ca048c0d341b384e229420d4c0090b3a36d474988231e45069e00181a70db23d946ff88c11ee103d604d8e5f01ea36a20d3c99502ca08e42b6843f077600247338f0f1be638fc6da84c319210636001818d001105961e28164834b00242ce971915a905960b581a10db261241dd95f33062283c0b241a1813639dc07e8e5e833739ec70585dd1ce5064e0b58003001200fc38d93830e4e3d54b538dc0831f399c0b78f0e831b39ec6f293af1c65062e0048e671e1e37ccb0e8e3e82cb05940018009007e4d649d387f91cf657dc9d540ff81fe3a3412d8e8e8227044c3c98e7a830b01340238dd882d70024206840f1ea905966fe964282ab0af4bfb4143ad7e0d8a0a0c7f7010e4aea077c009007e52ac0b780ee8083015c004859f0b423d947278ea11dda38a4207825d2a32046c3a4804129aa139cb5f8f4e82671154226412d8c42183c18787f72bd209cc07b895e8247042c3108ee707760f14b44411382e205bc73040ff9d1a3afa07bc61f0b4616840d384fc81df059470540e58096012470840e381c639840b18e0a81c705840b68e1681b3130c44c40cf855a271c97240b1921600ea055c645093e5a8a053c569132a550a04fc229261a08c204ac3ff13b901fe06d926e80f31e6c48d4059b07a0e1a022c4ab0832145c33c853680771aac2704017802e062a01cc5d30491009e0a28143010208d2010cb171d16435200dc6bb2b7e240c0994017895604ca00ac4ab0a39004e9138123008900461d589c88007004c00192950006004c9498011079200441e381fd03f606e400981a3033a000c2be84b30dd21aec2d2851b0a420694366853b0dae0cdcae280268023005400b80130346067400880030afa12cc27383b3078a1aec2d2818b034a154400d86cd0a7614f436b96b5063236ac27f8265004207346d584ff04ca00e42a896832b8a3f6420882170076391c95c834b051a1e7201dca37031e1c3c5c1402189fe)) (q (ReplayFast.packedGroup 6 0x81c4444073917e15bc45285730aea22742d2889a80e322fc458864d0c5e01cc038807500ee2224358820b074a566c440856f0d3e50aa105c889112222fc103c8c71109062e31e83b90315081635a865283ff1b5ca5241f7af321bc20f9c3ff290d07c635b804283db06145398ab3153a2b144678b1081a70c9c1cb82830e2e1e8417780d306b5079e35296f283cb543c0aa41e388d227cc23980d883c30474a2441378f6604da0efc73729ad07761a8816129b5075e0018184839f000c58941b78842251a0d9c27f060e0ba20d4c6b12efd003e0078ce0834f58ccadb86de834b111c35385bd2b8237b4b6f41a180062b520c6c5250319066e0c4978883270e743589276831f1aec35484ab019d063699987150fe257d42c7858b07424d520c5ca8914fe29e453d80c123962a120c2ca85151229f453c8a8725f6216493a97fd14f505de0608a8913162b22060c09315460e6c53d409f86ce092c06040098012027a05dc009017505ae004817682cb00241bb4155801239520a9c0092a95053600487468153002405441438012112a002c0090009050600482a68277002499e41358012551a099c00905ed04b600485ce82470024b304113801259f207fc0092d0103de004965681eb0024b6b40ef80124b62072c0090d89038e004884e81b3002431440cf80121a5a05cc62f2f0502ae1cc8ab4814f29dc9468aa0814b0f3c1f7409b8c5e18ec5664093873224ba047c66525f5021e40a93ac80f356b403c40838d021a2400b93de80d31e2caad4057a61e4d043588ab080ab031c0554045883e0112013c089004d014e35784f480a31964122404fa626334c980404b8cb209f2020c6a907c9009e0458422804b09742fe4023876a0e1a005c111083e2522004c027001200940058071004601dc310860f07820f24041897304222172013c00b009e0b4c0134025804e002c02a8053004a0144004859d0b3e54e436d86d707822074b24894b12a224b409a83af30b1009e0058009078e57a439a400b80ae00240138041083e002c310859d0b460f2471895271bee08bc00580410012009c20f9527079218847188df70dae06a47614027804e002c02087350fee09cc1368009061e04cc24681ed0006167cbb381cf0456012c2728569132a25643e392971c890106020805780163c52020c00907920104ae7800b008208ac00483b50dae1b6c291861f0c1e015c22f823b05a5015e00481ed0006185c30f868b0b3a167c2d1856d0ad6024cb269649045e245c9398cb109ca0294000856f28b23912020c02700821cd47ac8f6508b625ec0048003034a160c02b8f6c808300241e48009004e1cd400586170c3e1884345860f076a60a4020845f0096029c02b95f90c42183c16395bf1319015e2cf85a1039216040a1404b8d22250ca7540418ad615b44a1978a804f0f1c004400b8782002603480270082002c36b8009009601cc2bc404b80a601442ce94e92c9224b44a582e71e450026005808702fe009c004872511e610fc128802729d2002c36b8041298a56fc071804a8013021cadf802700824df407294e900161b5c9e180e300ae01a47338003001200fcb14935a810f010401394e900d259241828003045616742cf8a9915362a7caf58a9d0ca2609a041c0030c2e18842ce859f27d222a445c8889115621f434d88191161012e02b80090b3e168425f85391132338c7a99605148d009e05c800b2b9e026c013845500d2188430782cb00161b5c2d1859d045e399c00480410cfa293407a843f0006167c2d096490106012c25f964d1132338caf58f52809701042d180690c42183c04d802708aa0b2c2ce822f2c9219f400586d7149a03d400180090b3a036454c83d91521009e04d843f00d2002c001859d0b3e168c2d0867d0342282401384bf09aa5934671808f00821b5c52680d92c9208bc40e8a5f17ea1e5408a8b632f42369a013c09b141201a400580030c2e187c345859d0b3e168c33e80410dae2934013822f019e573c0258b1116162c141e58c170c6a0e54376822a8097002c36b962900d2068400196471d5e012c0434027808219f400586d7149a58a430780690342026c31082c7004e592406c4027804e282206cc003001200fcaf588831dea3324743409b813602e60348f148137002c034809b083e16742d180b9045e549c65840b980161b5c33e86db0ada1354526859f0b42593467184bf0136002c36d80692c921b5c2838003001200fcb2f8b1d01d206147338cc9010628b46f7409b801608f400586d7034201a436d80030b3a167c2d185a10cfa29342b6964d19c6026c11682670f2a58a47338087801200fc043409b80161b5c36d806900065924049ca8f153a2a5caf584911ec1023e0048405081a3d2a034c0690b3e1684005800f19c6000c004803f1cfe3d3c04d804d080a1b6c36b8eed1ee209940b6935a80d301a4ae7800a80d30efc034408781064d6a034c00b0dae167c2d08069001e338c20f848d0006185c30f8087011e15bc3e380932aaa158c472408f8a46000c115859d011e167c9b18b0315f62b9c586858b0d5e1a6ca20408f90d621c438887150b165c1a043c59f0b42002c034800f19c61b5c283841f0082000c00486170c3e1884349859d0c1e12d41d59527059203d40088a3f0726020c0439555087e023c25f85631132) (q (ReplayFast.packedGroup 6 0x46c17a84f10e0e3c6c781809908fa374a01ec03d097e011c78684c32c2e37c2023c7c90ef601343e287290f7a00fc00c8e190092018c0238f07014a03a40868101020e01bc7608dd31b66057c12d94d31d5a3a4414c95b2814b011c78381830f921dec02687c10f9a00fc2cc859700d6021e1f68f0280d71ef43e480191c32012403185970b2a106c36a825100de03c407e8dd31d8209dc0c88f20808f060c3e4877b009a00f425f87c10f9a202c00c8e190b2e1654087841f00ee26bc12884e70bca29c47908f030302251c023404d803238642cb840f081a10442028f0d1e0e3c847818183021e06dc0c08047ad163ab476d82531d2100f63de87410032386401e8df1000602da01ec7c10e8600fc00c8e190092018c2cd859902f600f408a811f0e0e38f404c8dd30202011c0e3814b02923c6c77b84f9069a0d542778f031db63ab4786826b0da900f601e8f0d2a723c4a01ec03f0f8200f40238f1a807b1f043a180191c3213bc01e404780323864024859b0b3206fc0e48e3d1ba6046c07a403d8032386403183c7076a3b6c0a7834d1ded006601e80191be20474ad54019807a06e471e81751dfa00fc2cd8599023207046e9804701321c1c38487c10e5e0884786806b097e00640b694f71e0d006677e8599007e00f40dc8e3d023207046e980470b36026438387c104423c3400c87d70b2e139c2868a711e0500f677e803f0b36166473280b31be200f478d81db03a2374c71e804701da026408c81ab0e0e3a5a01ec04d007a39946cc85851e1a05e4043404d816637c401e8e651dfa16642cb859509ce056409b8f1b0b0e16147838f0d2a163c0c0268405014a1f3c3e687c307be10fc39286d71d823c841318346826f02cc6f88e651dfa018c2ca850903a2144c7868e3d1e06130c08c81ab026d02ce77e85990b2e1654ada84e701663c6c28485131e1a3c0c20780a50f9e1f0c1f084bf0fb502ce01e8e650b0a3c34b228f12807b058471e80b31be256d401e84e7039a3c0a059cefd01663c342078063098605c43e187f502df14b4273800082c33bf40598f0d081e39940b08df1098605c4a90892482c33bf40598f0d081e018c2cb95b509ce00f47818239014900f6ada8e6502c203e407d8ec11e0e106401e4161ab6a139c77e80b31e1a103c1138e648167399477e803f00c605e405995b52d2237c471e81ab02de3c6c0ed8dd3008e03b404c816082df05e405996911c7a3994ada8df10356056c0938129022a3bf46cc816f1e060a6c20d951482df018c2cc85970b2a101409b84bf02da3c1c2da816e8167399477e803f0b32165c2ca84e70a1a3c0c0268405014a1f3c3e687c30ebe0f7c1f084bf039a38f405987db1be1073677e84050b2e02943df8e6500c607342338dd2816710fc031859b0b3204640d587090e7e07d40598dd32d1e36ca11cc7cd0fe614ca0d8c169121d03d604c8706810f03d40ad403d89ce04440318173047202b403b8edb1e4209441378e91007a3c3420b808703bd05a60d881ab1b6638f42ed8f1282c3166c2cc815b022a1c1c3af81f4807b00f42cb859502c205a40c887d4844f1f6c00184bf0fbd0886207817083c3166c2ca833b0441077e2cb859504ca105c2f241718b32165426183e082df03ec525416d883e150a0b4c50d1e060134031816108165b8a0b1c0fb01f23c1c7608269045505862cc859709ce1434781840b07dd057e12a82591d82089c790406b8b3216541f083e31442100c21f85351e0d018e0318e6502c238640b38df1023a05b476d816f1e1a01ac2cc85970b2a56d40f0950b09ce12fc781965b1df9018e03181b91c32057ca5d8df080c7018c03585991c7a0f1c76d817102d2058c7868df11c3256d40e084e70a1a374c0ef8f02802f2bfc54b869f002e2b0458097c51559005e000829d002e4a54577401796022bfc1498a6f152e4a3442f8aad06461b8400b81a10d3a129ca3b8afb15fa1ac4b84974101250a7600b85692e8e15b200bd64d053a2bfc1498a6f0d762a5c946885924ea2ab457e80170ade4d34580429d95fe0a4c53786bb09562a5c946885924ea1bac0c7833106421aa41428539155a2bf4317880f052e04c400d94130a3a0d0c2b786df29963a2cbe48b00852f56fc407429395fe2bf45808a970d3e2ab48e597710125023e430886f011e4c02057c641015d0a36a528b0c850f2bb45498abd15d6231c5544071906601c2034ca9315d601a4554934d2ffa15bc3e3812f15790a162588333019d09fe0018ada84fb000c57940d9885a45ac06c41ff83fe562a13cc66f0a91030e061854884eb092c109427180061f1a126c569242901e6193837280e301c403c400b80e2002a0c0c071030102c603880b0849701c412640eb80e203aa124c071119501860388060825701c4095424780e21212122c071127108f60388782847701c4400423980e209d211ac07117e9035603880d4846301c45c7422d80e2287a0a6c071029900160388004833301c40cc422b80e223ca113c071110d08760388278842f01c44b5421580e22522056c0710159084e0388934841f01c4495420b80e2248a103c0710631068e038890c811b01c496b403580e200d203bc08d00e3000c03840758c9a38b2039d28f0df901c645c88bf116219343178071031201cc03a889103461ffc44e4075917e) (ReplayFast.packedGroup 6 0x11454984a9009e1abca1e885927a615ac0578a9881032a840338a95002e15cc0228a9309521abca1e88590caa508c854842710de2a3c4138a9f27a62a6499c93eb1536177c9b28a8a80d72a840338a95002e15cc0228a930952013c357943d10b202045478a9f0ad24f4c54c933927d62a6c03580090bbe5dc4c068185046e2a2a040c067152a005c5508045152612a42b9933b266621c49b88a8a808b1604022406fa6720022022c06f009e019c0228a9b03fe12ac2b4404595422a2c3588159028e005c0338a950ae6013c9b1886f10da209c3cf804507ce145442280810bbe2a34193839906b20d740208568808b2a840338a95002e15cc9b1886d0f3e2a2c3588147009e0114193839906b61e1411b8567030a10b4bcd40459542019c54a80170ae64d8c435933110da1e7c54581572b7e051c027887f11062a34042979b01ce4c243b9842d090604442b38045147102163588573030a024c11b835b0cea0cac19480c3085d02069b1886f104e209410282330ee60612037c067009e240c2b4404f953e2a840338a95153a005c2b9864d0c5e013c547808f0fce01bc34e869b1522038454c406f80ce2a54550857300dd019e54f8a9d0c5e5304033407daee20612033c0171542329c5498d971536019c9a0406f8a061102036c431048a15049754067872a06d4033406b80ce1bac354806b1526063c35d853906622a2c0d38773012501ae54e88e9002d019e48a8a8c804b463c84f91f3004a441a032d1b723b60b6481a40638dce025a02dc3990691004633f801080b31bac1424027810a009a026c5810179011e0a08916800b068c002403f8a7e150403b4021830a024c1cb8ac88033008400c402b8d061a3428d4019a36a0084873835123f5004634384ab01fd00360d196f080134fac00c86ab00121a344ea4009807e020400c800d0ac6190435595a927d6072c21682290eee36b4ad980090056192432d92b7063e59342a096a30076078c0918003094606141388047031200443a8403f803200342b186410d5656a49f581cb085a00f4b5192e1137a5e8c3bb8dad001200ac324865b2d6656c4b2696bf04e2120c00086d9007e133c072403f800659340e595b327d636b4355803b09461a1c0a980470312004402c803f041206b42c4912a808f011c42c80491c8a21ac998854b15ea29b49468a948093029c58a4047a69e49d42a58e4515ed00fe0c281ed060e3a0c53a8a770772299a01ec421093e01da00cc00d09aa158c32086ab2b524fac0e5843f0032108424f8455011a01dc0ae817302f61ddcad9803d0dd6384c1c997b11e2239a476f8eb11e0239046db8257081e0fa201ec1cb27d636b42698154807346fc82090f123ce1ce490340198396190435595a92d46016c0408559256d0036320842d08c64cbc08592b700565bb2005cefd0016003478685950b32103c01c83e0801b002c2cc8595007a3c1c20f80191cca00341ef843f0a69003601e8f07083e00647328183021e01dc128800d1be21044202804d1e423c0c3ba81812d161da476d81e11d21006600c86db1db5006678985990b2a002c0248db3007e10fc1ef84051e0600f4783800d1be2006470c811700c500fe079803d1e0e006470c800d1be2045c01f8047080a3c0c031c4711ba602fc3db4049807a3c1c20f9526808f05a400c8e190092018c6f387251d8100e601c83de807b16642ca800b081a0f7c51080399e2610fc25f856c801b1b5c79085950b32002c20883e1097e5312005c7c90f821f0c3bd93970ec200f4732800b080601b4033840f081a10447868f071e4206c46f8800d020a042c6e996931b65003600c8e190b36165c0bf821d128e3b6cba48eac801700f473287c10e861f243b780191c32003478680471be205fc01c80e901f203ec0b180a11d823c1c7568e3d0016077476d4039807e1ef40068f0d00323864024806300de019401c8ec080cb006470c804900c61ef401f806f04a2003478680471be205fc1158f07001a3c340238df102fe00f473287c50e521f043e6803f00ca3c0c03581091b66111471e96871e2501962cc859707d9011e01f87bd007a39940068f0d0f861d843e087430f9a006470c804900c6166c2cc8597022e1c1c032806f008e00e46e98ec1012236cc084807d1db6085420d808680fb006470c825d04ae01f47488ead13fa3bda032c03d1cca1f243b7806501f203cc07d8ec11b663c1c0058edb1e26078422a80cd1d21011e00c8e190092018c03780391d82011c77b81d31c7a06ac48740478206006470c962d022e07641aa8edb1d5a0bcc47f85311e42097c748403984c2098c76d86dd1e41003601e8e650f7a1d0400c8e19001a37c408b84c30006396a006c597003238643e087cd014a3c0c01f87bd007a39940238e3d0e864e5c3e4880b0ede01240318099010205f476d81df1e420284037825d04ae09847488ead1d82080c2e9803905e20b441798ef71ba6076400680d6814b13c453840a18b36165403280f901e63b046d982e10e260a6410f8e90813300fc3e0803d1cca011c71e87c30fea026425f80a51b663c4c0508e6500c65b64b6d8f06814b00fc3e0803d1cca011c04c84bf0f861fd403180a51e3616140b740a5807a00fc73287c1008e38f49cb81d52d26374a04cd5011c79011e3a180191c3201242cd85990d1e)))) (q (q (ReplayFast.packedGroup 6 0x19c535401180420f041da858112060044001803704990046013801103fa092c01283c10046099c01580290c8a5dcc017402b847e00ba014c581076a07f4010898d00221b3448180250d760f1c1e081fb0052085c2b4850f01fe065402d40298042160435d802d006203aa013c0210b021aec1da83c100e256b4419802d01d5008e00886cd03fa092c36b8581004a0f1c1da83c1079209ec013802300e256b4bd1822e804f0f241da832f005d00462c086bb078e0ed41e08021079207ec0fe851b005600cc28c86950022036c47c968b041e09b4001805b115a0cbc0bb402580060f1c1da83c1079207f401b856b0b0210d40388025242a1604b958176804b59e4b2f808080430f0401281c103860f2401082f900ae06e4001804d02ed00960fd815b000607040e183c900420be402b83c1106605da010c3c10042009c02b81c3037207141e481fb03fa00941278029005f000c0bb4029871620cc30e82950402056a012c53103d65fd41628a108043009c0e081c503f607f40108a810ba606dc2414021804e14c402b81c3037207140fd81fd00520144127802f2fea000cadf815b008200844dd802480a31ae4a52815b04e2049c09480e301a100a6482946510520fdc29d807e804f070c0e081c5079207ec0fe802700ee08fc1338029008f056432d822d05fe143428a8291042500a60e181c10b8206e4b338057038a0f240fd815b005204a4b598003008e5684a758270804f070c0e085c1079206e40e281fb078e016cadf8051004e09c40ad812929d5009e0458941087218940134051ab660ae2023ce9514ed009eae4865900a21af41fb8047004e082c28b40578006015c1e383c10386070403240418d761e14020826d11f1019602d95bf00ca22b42e0853080cb016cadf95b31159015e00b83c1038607040dc81c507920be40c28065012a1f1c99f804d030a025c2b984e500ae2afc5788aab10e61ab411b80d2812f4f945648b1516262bdc5878ab7050618bc32785970d6a08dc87e80d30a8e182a04ac1b90dd200dca75867f0d0e02ea048c003155d0236341818f01a9021e2c08784810b1ab4446406b90be21b4a1f40618fc61f2c93a885f287d016e0018044808f0a44054813305fd008e02381070512008c02d9689078e0ed4a2b86952dbe01ac13985f100c1016e1da838a80470a24011805b008e325c1988333020e0a241c2973503765a240a685c1259a021202dc0470666041c1448143074a5b9464b8003037615a4b44812d0b8214e4966818504e21d42023c249008e0a246fb856a808f016c162958925ca31645f186eb076a530c02381bb010b171c0eb40818d765584051851680d709cc37581e480b75fac1449589058a57641d88386806f4a4c0c4857d008a04bc01b8395074e061402d869f115e2b2455191cb1589016e58a8ac704322ad201bc1890afa04bc01b8b11162a2b1c02d8ab4806f06242be8045025e1a7c01b8ac9156e2c4c0fb862f030a049414089d0806f011434f857d025e1ba401b93fd031e240c04d8127066a571497c820d10b249d403583b925660612035caa3158a01aca864037808a1a7c2be812f0d7612cc3748037032e231c0ce80c9019e0cd4ae2820d158a472c035d2b3018100de2be8197031204bc0358003154615f40978003008a0c94a4c8859148600dc1ba8379030a0a04bb88e9480d7000c0228aa7118e07e455d406794ee01240338573002d019e037889f14ea1a6c53989770881012e58a8b09156e2b2434d832711750126024801d2f4d012657b8af3003a005c0258ca700922b8414b8902809729b457a886b0e224a3402240498ade2bcc9a68aaa803b158c024801d15ed012603380450d3e1b9400e8017009221649a7804b15da12a441c86052b1e2ada025c01d0096019c0228a770092217c3cc869f0dd6063c19083310eee2c2410d834502625932025c04b00cf007458a404b803a29dc037801d1612007425f93d3117a2b241a08044803b007403380170096020403792ed00d6227a040c06f002e012c033801d0c7a01ac2b986b10101020e34f80448103011434f8441160901ae2b986b10d364f4c5d681a908822164049927526c61fb4ba08ae8803b019c358804b003a158c55f8a6d0dd601ac2b787c70a72020c0c7406b8ac64a0c3268af280cf158c55580170ae6012c0378aaf15661a6c22086ad1d122ac425585392c9a56fc04a404b803a2b1c040828f14ea158c57a801700d60dc4436879f10de4ef437586a916220e8c0228ab50d620c8c0338aeb031e14e41988777160e528444985df161a012c670408194ea158c57a801700d60dc443781850caa020457594230bf62ad43c48085161a1ae432b81b316210216b678b108103007453a806b158e158c57a801706e221bc41393bd0dd610fc25f84e7031e2ad419880450eee2c1c94094a10bbe5974102828c80d700745638a75002e158c57a85730dd62c4455a86b101264d34437886d008a4ef4191806700d2063c1988777160e224cbb740678dc612a457280af160d013e0498ab4803b005c2b1801d15ea29d4027837110d61ebc8e68ab4809f02ac00ec01d07320c9c35881bc803b005c1b68563155615cc532818b298e007442c828724ea5d049b18ab0803b1abc00e404580ce013c2b48081030a2a7c0358a8d1542019c54a80170ae6) (q (ReplayFast.packedGroup 6 0x2354357806500c251040358167098a4a743f7840d25fa14041e78117004a526442c92750e024d8c1a997e107d9009603586e1004a212442c80508037006c01a801d8afa04bc00e401b80062ba400181cf0032526442c927500364d1c559401b8006073c00c80092932216493a8af306e2010c0048019039e1a742538085001b5d046bc40098006005a002c42d000a006c0e593eb04e6190499c824100de08940048541007602c434684b10516031406c800d0096067c013400980ee00f406396a2800b006c0e593eb04e6190435584bf001256fc99c802b00de089402a803f043a01dc0ae817b027a00b4b5182b3055a08d401382250c8210fc375800501ee11ec9588271126e0b8c01c885718c500b603781cb27d609cc02a800900ee04f4112801b0d5600b4013800508de067c123402d80de072c9f5827300aa00fc03d8455001201dc09e8225085a006c016804b88de11dc1118246805b04ec013400980364fac0e58641011210842f596a3001204fc95d8121057a0ab41c680268037007437584ab0d561aecb26818f0226006c02c95bf066220fc23d8004803b0064001805b00262acc4638b128033000c58840158032017400a8021095600b400e86a90a72136a016c01500420f1400c83c9002e1aa429c803719c215acb9e8072802b00641d983c900e2012c01688cd0ad61aa40268539052e4ddc00a402d80c60064016812b030900b600c805d076656b403888330096018c01683c505a2268401186cd0d820594118931500cd018e025805d0792018a033c045027e0652031c02301a901761e2801907660f2418d831d0d5200fc03195ad00e220cc025949b095e1a24b6f806701aa15ac0a6805d11f211ec23f84e102e607a2033c02d04e9018e00c831b063a00fc35483c5004212ac35d8ce10b02021c4e9851a80330f1400c404b876606d200cc3b3003215a401b81b5004100661d9804b004220cc11e806300ea00841d995ad02b627a400c806680c7012c0108063008a0eccad683150a5e065203ac04b004208f41d995ad079227a403380d502f20062033caa715522ad4555970d156d018e1d997368097005c0258075030e019c137806280eb160400d406780960f2403380738b0234fa033c1870d76044405680772ac210642c08516809714f4031826f0456012a031c045028a0652025c5810a7614f435d83b30792294c09c896501de09bc0ca804480872e845f48003012500d60018ae88053004401040278006008614380212ee206140138b15162618bc06e8012804f011401a8ab500262c44bfe886d064e1abc01086e7004e061410c8189008600a457a927115ba12940f38753161a2c1c32b98148053004c0138185006a2ad458897fd10da1abc2548753160e005c0148add267201269f580cb1619010e0098035156a009c0c282191622066c02440358d5e00840098045064a1a7c0409758804f5dc4010c0130042009c58a8073162100ce02f96cf106a177c05a8b0c804f009c010804b002600cca0388591486217c1408017156e019c19386b700f220ac01a804303362462025c0130042009c019863d0502501c42c8a4310be005c5848595156e012c19386b700c601e40c48043094653ac48c4033a80e216493a80172f8a329c55940278042005c009802700ea1a6c01940758026008458a8027160e2c4400b8ca7116622dc1768044804f009c58a8b1100260084039c2b51569009e33580130042005c34e80730aea009c4748ab280e7004c0108281002e2b7ca63803510b22b449a78a4327fe0de4bc28af68043005c53a8a7310f221dc53b88090c9a18bc65386af0aea008443784910fce027403980750cbe14a4293808a80672c24019809080cb1a7403084c880a3199ca374049959e366c57a4013802e2b245628ac700922b0c032899d0d5a004c55f808d10aa0142009c64d158e18bc04180c900562ae404782870a721aec0098a8d0bbe1a7c03f408f958e1244326862f111e222c2ba809d011e01cc03a87e70a52149c05c808b84c65dd2032c0491586193406493390d7217a455c94a509220a1c2ba86af2fa201cc55f852300250126563869b01162afc024899d1b2e0f5c143404981162afc3748ac7010601942f08051009204d40c289bf154502365638abf158a022c56186410486267435680450d3e015a045cac70ae61a6c158844081072aec0418287158e1a741eb8ac481070ac455d8ac724d600dc55f4081aee205da03fc98327f501ee35583030332136a036c85110d653749b5928880a74cc438886fe806b2c54589862f00da4be443088270fce4ce458993eb0bbe2c54320862f161e192c32f848d2d46002406280c70d560c0c587864b03964fac13985df048200fc03b80b1027a08d401a83e7119a17140298aec80db020c58a4067962a2b7c34e84a5156e018c2ca8b09064e5bd4587962f0bd201ec26695b280cb17843b5931b139d015e2b9844080a3000c55c401380261b7a023c1af008d013634486c10119004e1dd857f06d60f1c1d886e90d861b3c36d800302a2005c01b816b01be0a1c0098471013d01060018a64806715d40134031a9420242010c02114d100be576806915d100ae2b1806c8053329c43884a90d5e19342b986a5129a0632013c399239a4a1c41640258dc649d4a318722804715ac00e85688043) (ReplayFast.packedGroup 4 0x21bc3c087e7002a0614004801f0542017cbc38b070422177ca848ace802b001cbf980152611006e53a8185009e00cc55a4013808a556c42c927510be1a7c00c8323268e2c3c2cb86b511d6004c56f4019956e2ac435680568027216493a8861104e4d1c587820507ce021a006c0450d3e005c1eb8068800f000c02d8007072601f400982d102ee21349b6886510e60004aad8b152a1a2ad2003c003002a005c00c80030026008402d8007162a2ad41cc803715ea15cc0069216800f000c009800700b6231c00c801b155615cc03692330102008a00dc0370041001e02d801900062adc014869f002600840fb818501ce5d041d38941008e001a00cc0030b020082006c3a7156a061435881ee801306141838a74800b00c40204001800200740048019000a0684697857318d6014c435934726c600345de40058002000c5898003008a14e400280030956009c00c4005803a00642fb85fb0c7618d400d8025000a15cca38805310b221ac9a782790df9009e34f8017003a00642b992f910b249d49b1958b1af100060e78001006a007400c95910d3e016a002c0091a5e34340028d8a804b00240128c18803b002413f801d1b7609f200ec027003a09f2012cc0b000a30fa00dc0190c6a15740028d7280130064004869d039e006c25285250aea))) (q (ReplayFast.packedGroup 3 0x1c6a58005802a061402280092ab6216493a800f268e21849de869f002e329c03480371556001400c400f802a061432780450012556c43087e70f0229dcaa2830700be0a8458485df0422542400b978715a10016a5281f30bbe0012004c007162a005c004801b001e2ad49a6857304762bd2007c00914ea011443793bd001e2c1ca5088930bbe0a32007c86f0fce006c0038b15002e003c2ef9571015e2b3a007c6a7000e006c00486bb0dd6003ca23869500221b6c0d240118746338429e853b040e00441e5400f8776003a00dcb15030a007443787890fce006a00ed3471569002658a80170c9a29d40228aeb194e) (q (ReplayFast.packedGroup 2 0x7c46a58af680170114004869f0c5e0014003801707220b446a589d92652004c57b8193155500260028007002e0e4400582d105121bac0228b15156a0c8c9a386b110da002457a89d911d62b740078aeb0d764ca42558b0d0b0251ca007d34710d64cc443686e309524ffc2718acf160e191496780488013) (ReplayFast.packedGroup 1 0x18001000e0614bb88004800f0114004955b0d3e00140038017001600340178ab70646)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35711 : (runProg 6 (evenMask 217) (s35711,get4 s35711 0) p35711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h64 h78 h79 h90 h91 h96 h98 h103 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s35711 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z6904,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4636 u120 120),(R Z7719 u46 46),(R u1 Z814 1)⟩,⟨Z1815,(R (R Z5336 u90 90) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z6156 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z3986 u78 78) u90 90),(R Z7108 u30 30),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z4776 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2024 103),(R (R Z5486 u91 91) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2934 121),(R Z6336 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4199,(R Z7339 u46 46),(R u68 Z365 68)⟩,⟨Z1180,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1180,Z1180⟩,⟨Z2212,(R Z5686 u127 127),Z2212,Z2212⟩,⟨(R Z3234 u64 64),(R (R Z6540 u30 30) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4365 u91 91) u127 127),(R Z7502 u30 30),(R u68 Z589 68)⟩,⟨Z1479,(R (R Z5192 u126 126) u127 127),Z1479,Z1479⟩,⟨(R u103 (R u79 Z2445 79) 103),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3531,Z6722,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3784,(R Z6972 u30 30),(R u65 Z23 65)⟩,⟨Z888,(R (R Z4666 u112 112) u126 126),(R Z7749 u30 30),Z888⟩,⟨(R u68 Z1863 68),(R (R Z5383 u90 90) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z6206,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4022 u78 78) u112 112),(R Z7134 u30 30),(R u65 Z206 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z4798 u78 78) u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R (R Z5508 u91 91) u126 126) u127 127),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2954 57),(R Z6386 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4246 u126 126),(R Z7413 u30 30),(R u65 Z421 65)⟩,⟨Z1235,(R Z5072 u127 127),Z1235,Z1235⟩,⟨Z2241,(R (R Z5772 u112 112) u126 126),Z2241,Z2241⟩,⟨Z3355,(R Z6561 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z640 79),(R Z4406 u120 120),Z7576,(R u79 Z640 79)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5218 u91 91) u120 120),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5957,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,Z6746,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,Z7028,(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R Z4693 u120 120),Z7784,Z947⟩,⟨Z1928,(R (R Z5406 u90 90) u126 126),Z1928,Z1928⟩,⟨(R u117 Z2785 117),(R Z6256 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,Z4122,(R Z7192 u30 30),Z251⟩,⟨Z1121,(R (R Z4819 u78 78) u112 112),Z1121,Z1121⟩,⟨Z2145,(R Z5555 u120 120),Z2145,Z2145⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6453 u30 30),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4285 u90 90) u112 112),Z7441,(R Z490 u90 90)⟩,⟨(R Z1310 u30 30),(R Z5114 u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2284 124),(R (R Z5798 u112 112) u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3420,(R Z6610 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z736 79),Z4494,(R Z7628 u46 46),(R u79 Z736 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5276 u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2613,Z6010,Z2613,Z2613⟩,⟨Z3632,(R Z6814 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3877,(R Z7072 u30 30),(R u4 Z151 4)⟩,⟨(R u4 Z987 4),(R (R Z4732 u126 126) u127 127),Z7835,(R u4 Z987 4)⟩,⟨Z1974,(R Z5446 u91 91),Z1974,Z1974⟩,⟨(R Z2881 u64 64),Z6306,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z321 79),Z4166,(R Z7254 u30 30),(R u79 Z321 79)⟩,⟨Z1141,(R Z4868 u78 78),Z1141,Z1141⟩,⟨(R Z2186 u98 98),(R Z5577 u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6498,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4311 u90 90) u127 127),(R Z7463 u98 98),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),(R Z5165 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2347,(R Z5824 u120 120),Z2347,Z2347⟩,⟨Z3470,Z6666,Z3470,Z3470⟩⟩,⟨⟨(R u79 Z752 79),(R Z4594 u112 112),Z7673,(R u79 Z752 79)⟩,⟨Z1736,(R Z5302 u127 127),Z1736,Z1736⟩,⟨Z2667,Z6094,Z2667,Z2667⟩,⟨Z3692,(R Z6846 u30 30),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,Z6934,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R Z4646 u127 127),(R Z7727 u46 46),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R Z5355 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6170,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3992 u78 78) u91 91),(R Z7114 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R (R Z4783 u78 78) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2028 103),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2938 121),Z6344,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4214,(R Z7360 u30 30),(R u68 Z372 68)⟩,⟨Z1189,(R (R Z4893 u78 78) u127 127),Z1189,Z1189⟩,⟨Z2222,(R Z5696 u126 126),Z2222,Z2222⟩,⟨Z3319,(R Z6546 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4373,Z7520,Z599⟩,⟨Z1496,(R Z5199 u90 90),Z1496,Z1496⟩,⟨Z2472,(R (R Z5858 u120 120) u126 126),Z2472,Z2472⟩,⟨Z3540,Z6731,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z6995 u30 30),(R u65 Z28 65)⟩,⟨(R Z911 u90 90),(R (R Z4671 u112 112) u127 127),(R (R Z7755 u30 30) u46 46),(R Z911 u90 90)⟩,⟨(R u53 Z1888 53),(R (R Z5389 u90 90) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),(R Z6218 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4028 u78 78),Z7143,(R u65 Z214 65)⟩,⟨Z1105,(R (R Z4804 u78 78) u91 91),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z5528 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6402,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4253 u90 90) u91 91),Z7423,(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R (R Z5086 u90 90) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2249,(R Z5779 u120 120),Z2249,Z2249⟩,⟨Z3375,Z6578,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u78 78),(R Z4414 u126 126),(R Z7588 u30 30),(R Z650 u78 78)⟩,⟨(R u79 Z1593 79),Z5227,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2579,Z5970,Z2579,Z2579⟩,⟨Z3585,(R Z6775 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,Z7039,(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,(R Z4702 u126 126),(R Z7792 u46 46),Z966⟩,⟨(R Z1948 u46 46),(R (R Z5411 u90 90) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z6270,Z2806,Z2806⟩⟩,⟨⟨(R Z275 u78 78),(R Z4130 u91 91),Z7220,(R Z275 u78 78)⟩,⟨Z1125,(R (R Z4825 u78 78) u127 127),Z1125,Z1125⟩,⟨(R Z2159 u46 46),Z5561,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3088 124),Z6460,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4290 u90 90),(R Z7447 u30 30),(R Z514 u15 15)⟩,⟨Z1343,(R Z5136 u126 126),Z1343,Z1343⟩,⟨(R Z2316 u46 46),(R Z5806 u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,(R Z6622 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z740 79),(R Z4510 u127 127),(R Z7643 u30 30),(R u79 Z740 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5283 u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2639,Z6042,Z2639,Z2639⟩,⟨Z3639,Z6824,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,Z7080,(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R Z4756 u78 78),(R Z7849 u46 46),(R u68 Z1002 68)⟩,⟨(R u103 Z2005 103),(R (R Z5466 u91 91) u112 112),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2917 57),(R Z6312 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4173 u120 120),Z7272,Z334⟩,⟨Z1151,(R (R Z4872 u78 78) u120 120),Z1151,Z1151⟩,⟨Z2190,(R (R Z5583 u120 120) u127 127),Z2190,Z2190⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6512,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4322 u91 91),(R Z7470 u46 46),(R u4 Z560 4)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5171 u127 127),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R Z5830 u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3489,Z6678,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z756 79),(R Z4606 u120 120),(R Z7682 u46 46),(R u79 Z756 79)⟩,⟨Z1773,(R (R Z5309 u120 120) u127 127),Z1773,Z1773⟩,⟨(R u124 Z2694 124),Z6118,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3712,(R (R Z6859 u46 46) u98 98),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z6940,(R u1 Z14 1)⟩,⟨Z864,(R Z4653 u112 112),(R Z7735 u30 30),Z864⟩,⟨(R u4 Z1834 4),(R Z5373 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z6182,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3996 u78 78),Z7123,(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R (R Z4789 u78 78) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2044,(R (R Z5495 u91 91) u120 120),Z2044,Z2044⟩,⟨(R u121 Z2942 121),(R Z6361 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4226 u112 112),(R Z7388 u46 46),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2230,(R Z5754 u112 112),Z2230,Z2230⟩,⟨Z3331,(R Z6552 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z619,(R Z4393 u112 112),(R Z7528 u30 30),Z619⟩,⟨(R u96 Z1528 96),(R (R Z5204 u90 90) u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5865 u120 120) u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3547,Z6736,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7004,(R u65 Z32 65)⟩,⟨(R Z916 u90 90),Z4676,(R Z7761 u30 30),(R Z916 u90 90)⟩,⟨(R u117 Z1905 117),(R (R Z5393 u90 90) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),Z6226,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R (R Z4036 u78 78) u120 120),(R Z7154 u46 46),Z228⟩,⟨Z1113,(R (R Z4808 u78 78) u91 91),Z1113,Z1113⟩,⟨(R u121 Z2119 121),Z5546,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3012 57),(R Z6412 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,(R Z4258 u90 90),Z7428,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5095 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u60 60),(R (R Z5788 u126 126) u127 127),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3385,(R Z6588 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z663,(R Z4420 u127 127),(R Z7594 u30 30),Z663⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5233 u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2585,Z5986,Z2585,Z2585⟩,⟨Z3593,Z6787,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R Z7049 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R (R Z4713 u120 120) u126 126),(R Z7806 u98 98),Z970⟩,⟨Z1959,(R Z5422 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z6280 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4142,(R Z7234 u46 46),(R Z280 u78 78)⟩,⟨Z1129,(R (R Z4848 u78 78) u127 127),Z1129,Z1129⟩,⟨Z2166,(R Z5566 u112 112),Z2166,Z2166⟩,⟨(R u124 Z3092 124),Z6474,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4296 u90 90),(R Z7451 u30 30),(R Z519 u15 15)⟩,⟨Z1349,(R Z5156 u127 127),Z1349,Z1349⟩,⟨Z2321,(R (R Z5812 u120 120) u126 126),Z2321,Z2321⟩,⟨Z3446,Z6642,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z744 79),Z4566,(R Z7647 u30 30),(R u79 Z744 79)⟩,⟨(R u1 Z1666 1),(R Z5290 u126 126),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z6058,Z2648,Z2648⟩,⟨Z3645,Z6830,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,Z7086,(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4763 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),(R (R Z5474 u91 91) u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2922 57),(R Z6320 u98 98),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4185 u127 127),Z7284,(R u4 Z341 4)⟩,⟨Z1160,(R Z4878 u78 78),Z1160,Z1160⟩,⟨Z2198,Z5672,Z2198,Z2198⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6522,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4342 u91 91) u112 112),Z7476,(R u4 Z566 4)⟩,⟨Z1461,(R (R Z5176 u112 112) u126 126),Z1461,Z1461⟩,⟨Z2402,(R (R Z5837 u126 126) u127 127),Z2402,Z2402⟩,⟨Z3496,(R Z6694 u46 46),Z3496,Z3496⟩⟩,⟨⟨Z773,(R Z4616 u126 126),(R Z7692 u30 30),Z773⟩,⟨(R Z1790 u39 39),(R (R (R Z5320 u90 90) u91 91) u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2706 124),(R Z6129 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3722,(R Z6874 u46 46),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z6944,(R u1 Z18 1)⟩,⟨Z879,(R (R Z4658 u112 112) u120 120),(R Z7739 u30 30),Z879⟩,⟨(R u68 Z1851 68),(R (R Z5378 u90 90) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R Z6193 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4014 u78 78),(R (R Z7129 u30 30) u98 98),(R u1 Z186 1)⟩,⟨Z1076,(R (R Z4793 u78 78) u90 90),Z1076,Z1076⟩,⟨(R Z2055 u39 39),(R (R Z5501 u91 91) u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2946,Z6374,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),Z4233,Z7400,(R u1 Z392 1)⟩,⟨(R u96 Z1216 96),Z5059,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2237,(R Z5766 u126 126),Z2237,Z2237⟩,⟨Z3341,(R (R Z6556 u30 30) u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z625 u15 15),Z4398,(R Z7562 u46 46),(R Z625 u15 15)⟩,⟨Z1566,(R Z5213 u91 91),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5914 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3566,(R Z6740 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,Z7022,(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R Z4686 u126 126),(R (R Z7772 u46 46) u98 98),Z938⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2760 53),Z6242,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z243,(R (R Z4044 u78 78) u126 126),(R Z7167 u46 46),Z243⟩,⟨Z1117,(R Z4814 u78 78),Z1117,Z1117⟩,⟨(R u121 Z2126 121),Z5551,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6434 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z464,(R Z4274 u90 90),Z7432,Z464⟩,⟨Z1296,Z5106,Z1296,Z1296⟩,⟨(R u124 Z2271 124),(R Z5794 u126 126),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3412,Z6596,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z732 79),Z4479,Z7603,(R u79 Z732 79)⟩,⟨(R u96 Z1644 96),(R Z5256 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2608,Z5994,Z2608,Z2608⟩,⟨Z3606,(R Z6796 u30 30),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3873,Z7065,(R u4 Z147 4)⟩,⟨(R u4 Z980 4),(R (R Z4718 u120 120) u127 127),(R Z7819 u46 46),(R u4 Z980 4)⟩,⟨Z1970,(R (R Z5427 u91 91) u120 120),Z1970,Z1970⟩,⟨(R u117 Z2845 117),Z6294,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4158,(R Z7250 u30 30),(R (R Z306 u15 15) u39 39)⟩,⟨Z1135,(R Z4863 u78 78),Z1135,Z1135⟩,⟨Z2181,(R (R Z5571 u112 112) u127 127),Z2181,Z2181⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6486,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4305 u90 90) u126 126),Z7458,(R u79 Z532 79)⟩,⟨Z1364,Z5160,Z1364,Z1364⟩,⟨Z2342,(R (R Z5819 u112 112) u120 120),Z2342,Z2342⟩,⟨Z3455,(R Z6658 u46 46),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),(R Z4582 u126 126),(R Z7656 u46 46),(R u79 Z748 79)⟩,⟨Z1726,(R (R Z5294 u112 112) u120 120),Z1726,Z1726⟩,⟨Z2661,Z6074,Z2661,Z2661⟩,⟨Z3671,(R (R Z6840 u30 30) u98 98),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3979 u78 78),(R Z7097 u30 30),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R (R Z4768 u78 78) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2016 103),(R (R Z5479 u91 91) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2930 121),Z6328,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4194 u91 91),Z7304,(R u4 Z351 4)⟩,⟨Z1176,(R (R Z4883 u78 78) u112 112),Z1176,Z1176⟩,⟨Z2207,(R Z5679 u127 127),Z2207,Z2207⟩,⟨Z3230,(R Z6534 u30 30),Z3230,Z3230⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4354 u91 91) u120 120),(R Z7483 u46 46),(R u68 Z581 68)⟩,⟨(R Z1472 u30 30),(R Z5182 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z5843 u112 112) u120 120),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3503,Z6716,Z3503,Z3503⟩⟩,⟨⟨(R Z784 u32 32),(R Z4624 u112 112),Z7699,(R Z784 u32 32)⟩,⟨(R u103 Z1802 103),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2722 53),Z6146,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3729,Z6892,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z6913 u46 46),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4641 u126 126),Z7720,(R u65 Z840 65)⟩,⟨Z1818,(R (R Z5338 u90 90) u126 126),Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z6158,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z3987 u78 78) u90 90),Z7109,(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R (R Z4777 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2025 103),(R (R Z5487 u91 91) u127 127),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2935 121),Z6338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4205,(R Z7349 u46 46),(R u68 Z366 68)⟩,⟨Z1181,(R Z4889 u78 78),Z1181,Z1181⟩,⟨Z2217,(R (R Z5689 u112 112) u120 120),Z2217,Z2217⟩,⟨(R Z3235 u64 64),(R Z6541 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4366 u91 91) u127 127),(R Z7508 u46 46),(R u68 Z590 68)⟩,⟨Z1481,(R (R Z5193 u90 90) u91 91),Z1481,Z1481⟩,⟨Z2459,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2459,Z2459⟩,⟨Z3533,Z6725,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,Z6976,(R u65 Z24 65)⟩,⟨Z890,(R (R Z4667 u112 112) u126 126),(R (R Z7750 u30 30) u46 46),Z890⟩,⟨(R u68 Z1864 68),(R Z5384 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),Z6210,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4023 u78 78) u112 112),(R Z7135 u30 30),(R u65 Z207 65)⟩,⟨(R Z1100 u30 30),(R (R Z4799 u78 78) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,Z5523,Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z6388 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4250 u127 127),(R Z7419 u46 46),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5079 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z5773 u112 112) u127 127),Z2242,Z2242⟩,⟨Z3357,(R Z6562 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z641 79),(R Z4407 u120 120),Z7582,(R u79 Z641 79)⟩,⟨(R u96 Z1581 96),(R (R Z5220 u91 91) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3581,(R Z6754 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3832,(R Z7031 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R Z4694 u120 120),(R Z7787 u46 46),Z950⟩,⟨Z1931,(R (R Z5407 u90 90) u127 127),Z1931,Z1931⟩,⟨(R u117 Z2786 117),Z6258,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z254,(R Z4125 u90 90),Z7195,Z254⟩,⟨Z1122,(R Z4820 u78 78),Z1122,Z1122⟩,⟨Z2151,(R Z5557 u126 126),Z2151,Z2151⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6454 u30 30),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4286 u90 90) u112 112),Z7442,(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1311 u30 30),Z5129,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2290 u112 112),(R (R Z5800 u112 112) u126 126),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3422,(R (R Z6614 u46 46) u98 98),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z737 79),(R Z4498 u120 120),(R Z7633 u30 30),(R u79 Z737 79)⟩,⟨(R u96 Z1649 96),Z5277,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2623,Z6018,Z2623,Z2623⟩,⟨Z3633,(R Z6819 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,Z7077,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R (R Z4752 u78 78) u90 90),(R Z7837 u46 46),(R u4 Z989 4)⟩,⟨(R Z1975 u98 98),(R (R Z5450 u91 91) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2883 u64 64),Z6308,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4168,(R Z7255 u30 30),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1146,(R (R Z4869 u78 78) u112 112),Z1146,Z1146⟩,⟨(R Z2187 u98 98),(R Z5579 u126 126),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6502 u98 98),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4312 u90 90) u127 127),(R (R Z7464 u46 46) u98 98),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),Z5166,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2379,(R Z5826 u126 126),Z2379,Z2379⟩,⟨Z3471,Z6668,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z753 79),(R Z4596 u112 112),(R Z7674 u46 46),(R u79 Z753 79)⟩,⟨Z1737,(R Z5303 u120 120),Z1737,Z1737⟩,⟨Z2670,Z6106,Z2670,Z2670⟩,⟨Z3707,Z6851,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R Z6936 u30 30),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4647 u127 127),(R Z7728 u46 46),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R (R Z5359 u90 90) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6174,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3993 u78 78),Z7115,(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2029 103),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2939 121),Z6350,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4218,(R Z7366 u46 46),(R u68 Z373 68)⟩,⟨Z1192,(R (R Z4894 u78 78) u120 120),Z1192,Z1192⟩,⟨Z2223,(R (R Z5703 u120 120) u126 126),Z2223,Z2223⟩,⟨Z3323,(R Z6548 u30 30),Z3323,Z3323⟩⟩,⟨⟨Z606,Z4374,(R Z7522 u30 30),Z606⟩,⟨Z1497,(R Z5200 u90 90),Z1497,Z1497⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5859 u120 120) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3543,Z6733,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,(R Z6996 u30 30),(R u65 Z29 65)⟩,⟨Z913,(R (R Z4672 u112 112) u127 127),(R Z7756 u30 30),Z913⟩,⟨(R u53 Z1891 53),(R (R Z5390 u90 90) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,(R Z6220 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),(R Z4032 u78 78),(R Z7146 u98 98),(R u65 Z218 65)⟩,⟨Z1107,(R (R Z4805 u78 78) u91 91),Z1107,Z1107⟩,⟨(R u121 Z2112 121),(R Z5530 u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2980 121),Z6406,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4254 u90 90) u91 91),(R Z7424 u30 30),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),(R (R Z5087 u90 90) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2263 u60 60),(R Z5782 u127 127),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3376,Z6580,Z3376,Z3376⟩⟩,⟨⟨Z653,(R Z4416 u126 126),(R Z7591 u30 30),Z653⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5228 u112 112),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2580,Z5974,Z2580,Z2580⟩,⟨Z3586,Z6776,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,Z7042,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R Z4705 u127 127),(R Z7797 u98 98),(R Z967 u91 91)⟩,⟨(R Z1949 u46 46),(R (R (R Z5413 u90 90) u120 120) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),Z6272,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4133,Z7221,(R Z276 u78 78)⟩,⟨Z1126,(R (R Z4842 u78 78) u112 112),Z1126,Z1126⟩,⟨(R Z2161 u46 46),(R Z5562 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6462 u98 98),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4292 u90 90),(R Z7448 u30 30),(R Z515 u15 15)⟩,⟨Z1346,(R Z5137 u127 127),Z1346,Z1346⟩,⟨(R Z2318 u46 46),(R Z5807 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z6630,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z741 79),Z4554,(R (R Z7644 u30 30) u98 98),(R u79 Z741 79)⟩,⟨(R u96 Z1653 96),(R Z5284 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2645,Z6046,Z2645,Z2645⟩,⟨Z3641,(R Z6825 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,Z7083,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R Z4758 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2007 103),(R (R Z5469 u91 91) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2918 57),Z6314,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4174 u120 120),(R Z7274 u46 46),(R u4 Z335 4)⟩,⟨Z1152,(R (R Z4874 u78 78) u126 126),Z1152,Z1152⟩,⟨Z2194,(R (R Z5586 u126 126) u127 127),Z2194,Z2194⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6514,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4330 u91 91),Z7472,(R u4 Z561 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5172 u112 112),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z5831 u127 127),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3491,Z6680,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),(R Z4608 u120 120),(R Z7683 u46 46),(R u79 Z757 79)⟩,⟨(R Z1787 u39 39),(R (R Z5312 u126 126) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2695,Z6121,Z2695,Z2695⟩,⟨Z3713,(R Z6860 u98 98),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z6941,(R u1 Z15 1)⟩,⟨Z869,(R Z4654 u112 112),(R Z7736 u30 30),Z869⟩,⟨(R u4 Z1836 4),(R Z5374 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6184,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4001 u78 78),(R Z7124 u46 46),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R (R Z4790 u78 78) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,(R (R Z5497 u91 91) u126 126),Z2047,Z2047⟩,⟨(R u121 Z2943 121),(R Z6362 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z384,(R Z4227 u112 112),(R Z7392 u46 46),Z384⟩,⟨(R Z1208 u32 32),(R (R (R Z4900 u78 78) u120 120) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2233,(R Z5760 u127 127),Z2233,Z2233⟩,⟨Z3333,(R (R Z6553 u30 30) u46 46),Z3333,Z3333⟩⟩,⟨⟨(R Z620 u15 15),(R Z4394 u112 112),(R Z7529 u30 30),(R Z620 u15 15)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R Z5206 u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2507,(R (R Z5868 u126 126) u127 127),Z2507,Z2507⟩,⟨Z3548,Z6737,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7005 u46 46),(R u65 Z33 65)⟩,⟨Z917,(R Z4678 u120 120),(R (R Z7763 u30 30) u46 46),Z917⟩,⟨(R u117 Z1907 117),(R (R Z5395 u90 90) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z6234,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z232,(R (R Z4041 u78 78) u126 126),(R Z7159 u46 46),Z232⟩,⟨Z1114,(R (R (R Z4809 u78 78) u91 91) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R Z5547 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3013 57),Z6414,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z459,(R Z4265 u90 90),Z7429,Z459⟩,⟨(R u121 Z1280 121),(R Z5096 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u60 60),(R Z5789 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3386,Z6590,Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4474,Z7599,(R (R Z676 u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5234 u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2599,(R Z5989 u30 30),Z2599,Z2599⟩,⟨Z3594,(R Z6789 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,Z7054,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4714 u120 120) u126 126),(R Z7810 u98 98),(R u4 Z973 4)⟩,⟨Z1964,(R Z5423 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2819 53),Z6282,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,Z4149,Z7242,Z281⟩,⟨Z1130,(R Z4859 u78 78),Z1130,Z1130⟩,⟨Z2169,(R Z5567 u112 112),Z2169,Z2169⟩,⟨(R u124 Z3093 124),(R Z6478 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4297 u90 90) u120 120),Z7455,(R u79 Z520 79)⟩,⟨Z1353,Z5157,Z1353,Z1353⟩,⟨Z2325,(R (R Z5813 u120 120) u127 127),Z2325,Z2325⟩,⟨Z3451,Z6646,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),Z4570,(R (R Z7648 u30 30) u46 46),(R u79 Z745 79)⟩,⟨(R u65 Z1700 65),(R Z5291 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6061 u30 30),Z2649,Z2649⟩,⟨Z3647,Z6834,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R Z7087 u98 98),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R (R Z4764 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2011 103),(R Z5475 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2927 57),Z6322,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4186 u127 127),(R Z7288 u46 46),(R u4 Z345 4)⟩,⟨Z1161,(R (R Z4879 u78 78) u120 120),Z1161,Z1161⟩,⟨Z2200,(R Z5673 u112 112),Z2200,Z2200⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6524,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4346 u91 91),Z7477,(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),(R (R Z5177 u112 112) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,(R (R Z5839 u112 112) u120 120),Z2404,Z2404⟩,⟨Z3498,(R Z6696 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4618 u127 127),(R (R Z7693 u30 30) u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u103 Z1796 103),(R (R Z5322 u90 90) u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2707 124),(R Z6130 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3725,(R Z6878 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z6961 u30 30),(R u65 Z20 65)⟩,⟨Z882,(R (R Z4659 u112 112) u120 120),(R (R Z7743 u30 30) u98 98),Z882⟩,⟨(R u68 Z1853 68),(R (R Z5380 u90 90) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R Z6194 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4016 u78 78),(R Z7131 u30 30),(R u1 Z192 1)⟩,⟨Z1077,(R (R Z4794 u78 78) u90 90),Z1077,Z1077⟩,⟨Z2056,(R (R Z5502 u91 91) u127 127),Z2056,Z2056⟩,⟨(R u57 Z2951 57),Z6378,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4238 u120 120),(R Z7401 u30 30),(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),Z5064,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2238,(R Z5767 u127 127),Z2238,Z2238⟩,⟨Z3351,(R Z6557 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z637 79),Z4402,Z7567,(R u79 Z637 79)⟩,⟨Z1568,(R Z5214 u91 91),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5923 u98 98),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3568,Z6742,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R Z7023 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R Z4688 u126 126),(R Z7778 u46 46),Z940⟩,⟨(R u117 Z1914 117),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z6246,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z248,(R (R Z4046 u78 78) u127 127),(R Z7168 u46 46),Z248⟩,⟨Z1118,(R Z4816 u78 78),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z5552 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6438,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z466,(R Z4277 u90 90),(R Z7434 u30 30),Z466⟩,⟨Z1302,(R Z5108 u112 112),Z1302,Z1302⟩,⟨(R u124 Z2276 124),(R Z5795 u127 127),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3413,(R Z6602 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z733 79),Z4482,(R Z7619 u46 46),(R u79 Z733 79)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5257 u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2609 u98 98),(R Z5998 u98 98),(R Z2609 u98 98),(R Z2609 u98 98)⟩,⟨Z3610,(R Z6808 u30 30),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3874,Z7068,(R u4 Z148 4)⟩,⟨(R u4 Z982 4),(R (R Z4720 u120 120) u127 127),(R Z7823 u46 46),(R u4 Z982 4)⟩,⟨(R Z1971 u98 98),(R (R Z5429 u91 91) u126 126),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6296,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4161 u112 112),(R Z7251 u30 30),(R (R Z307 u15 15) u39 39)⟩,⟨Z1136,(R (R Z4864 u78 78) u120 120),Z1136,Z1136⟩,⟨(R Z2183 u98 98),Z5572,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z6493 u30 30),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4306 u90 90) u126 126),Z7459,(R Z543 u91 91)⟩,⟨Z1367,(R Z5161 u120 120),Z1367,Z1367⟩,⟨Z2344,(R (R Z5821 u112 112) u126 126),Z2344,Z2344⟩,⟨Z3456,(R Z6660 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R Z4586 u127 127),Z7657,(R u79 Z749 79)⟩,⟨Z1729,(R (R Z5296 u112 112) u126 126),Z1729,Z1729⟩,⟨Z2663,Z6078,Z2663,Z2663⟩,⟨Z3674,(R Z6843 u30 30),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3982 u78 78),Z7098,(R u68 Z165 68)⟩,⟨Z1018,(R (R Z4769 u78 78) u91 91),Z1018,Z1018⟩,⟨(R u103 Z2020 103),(R (R Z5480 u91 91) u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u121 Z2931 121),Z6330,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4195 u91 91),(R Z7310 u30 30),(R u4 Z352 4)⟩,⟨Z1177,(R (R Z4884 u78 78) u112 112),Z1177,Z1177⟩,⟨Z2208,(R Z5680 u112 112),Z2208,Z2208⟩,⟨Z3231,(R Z6536 u30 30),Z3231,Z3231⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4356 u91 91) u120 120),(R Z7484 u46 46),(R u68 Z583 68)⟩,⟨Z1473,(R Z5186 u127 127),Z1473,Z1473⟩,⟨(R u103 Z2438 103),(R (R Z5845 u112 112) u126 126),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3505,Z6718,Z3505,Z3505⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4626,(R Z7701 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u103 Z1803 103),(R Z5331 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2724 53),Z6148,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3730,Z6896,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z6928 u46 46),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4642 u126 126),(R Z7723 u46 46),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R (R Z5339 u90 90) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6160,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z3988 u78 78) u90 90),(R Z7110 u98 98),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R (R Z4780 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2026 103),(R (R Z5488 u91 91) u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2936 121),Z6340,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4206,(R Z7353 u30 30),(R u68 Z367 68)⟩,⟨Z1182,(R (R Z4890 u78 78) u120 120),Z1182,Z1182⟩,⟨Z2219,(R (R Z5691 u112 112) u126 126),Z2219,Z2219⟩,⟨Z3237,(R Z6542 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4367 u91 91) u127 127),Z7510,(R u68 Z592 68)⟩,⟨Z1485,(R Z5194 u90 90),Z1485,Z1485⟩,⟨Z2461,(R Z5855 u126 126),Z2461,Z2461⟩,⟨Z3534,Z6726,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R Z6978 u46 46),(R u65 Z25 65)⟩,⟨Z897,(R (R Z4668 u112 112) u126 126),(R Z7751 u30 30),Z897⟩,⟨Z1871,(R (R Z5386 u90 90) u120 120),Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6212,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4024 u78 78) u112 112),(R Z7137 u98 98),(R u65 Z208 65)⟩,⟨(R Z1101 u30 30),(R (R Z4801 u78 78) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5525 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),Z6390,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4251 u127 127),Z7420,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5080 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z5777 u126 126),Z2243,Z2243⟩,⟨Z3359,(R Z6570 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z644,(R Z4408 u120 120),(R Z7584 u46 46),Z644⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5221 u91 91) u127 127),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2560,Z5962,Z2560,Z2560⟩,⟨Z3582,(R Z6760 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R Z7032 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R Z4696 u120 120),Z7788,Z956⟩,⟨Z1937,(R (R Z5408 u90 90) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R Z6262 u98 98),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z264,(R Z4126 u90 90),(R Z7198 u46 46),Z264⟩,⟨Z1123,(R (R Z4822 u78 78) u120 120),Z1123,Z1123⟩,⟨(R Z2157 u46 46),(R Z5558 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3086 124),(R Z6455 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4287 u90 90) u112 112),(R Z7444 u30 30),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1313 u30 30),(R Z5131 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2295,(R (R Z5801 u112 112) u127 127),Z2295,Z2295⟩,⟨Z3424,(R Z6618 u98 98),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z738 79),(R Z4505 u126 126),(R Z7639 u46 46),(R u79 Z738 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5278 u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2634,Z6022,Z2634,Z2634⟩,⟨Z3635,Z6820,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,(R Z7078 u46 46),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R (R Z4753 u78 78) u91 91),(R Z7838 u46 46),(R u4 Z990 4)⟩,⟨(R Z1976 u98 98),(R (R Z5452 u91 91) u126 126),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2914 57),(R Z6309 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u103 Z323 103),Z4169,Z7259,(R u103 Z323 103)⟩,⟨Z1148,(R Z4870 u78 78),Z1148,Z1148⟩,⟨(R Z2188 u98 98),(R Z5580 u127 127),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6506,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4313 u91 91),(R Z7466 u98 98),(R u4 Z555 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5168 u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R Z2395 u112 112) u126 126),(R Z5827 u127 127),(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩,⟨Z3472,(R Z6674 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z754 79),Z4598,Z7675,(R u79 Z754 79)⟩,⟨Z1738,(R Z5306 u127 127),Z1738,Z1738⟩,⟨(R Z2690 u60 60),Z6110,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3708,(R Z6852 u46 46),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z6937,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4650 u112 112),(R (R Z7733 u30 30) u98 98),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),(R (R Z5361 u90 90) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6176,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3994 u78 78),(R Z7118 u30 30),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R (R Z4785 u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R (R (R Z5493 u91 91) u112 112) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z6354,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4222,(R Z7379 u46 46),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R (R Z4896 u78 78) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,(R (R Z5704 u120 120) u127 127),Z2224,Z2224⟩,⟨Z3325,(R Z6549 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z608,Z4382,(R Z7526 u30 30),Z608⟩,⟨Z1498,(R (R Z5201 u90 90) u112 112),Z1498,Z1498⟩,⟨(R Z2476 u46 46),(R (R Z5862 u126 126) u127 127),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3545,Z6734,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,(R (R Z6997 u30 30) u46 46),(R u65 Z30 65)⟩,⟨(R Z914 u90 90),Z4673,(R (R Z7759 u30 30) u46 46),(R Z914 u90 90)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5391 u90 90),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2754 53),Z6222,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4033 u78 78) u120 120),(R (R Z7148 u46 46) u98 98),(R u65 Z219 65)⟩,⟨Z1108,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R Z5531 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3010 57),(R Z6409 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4256 u90 90) u91 91),Z7425,(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5088 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2264,(R (R Z5784 u120 120) u126 126),Z2264,Z2264⟩,⟨Z3382,Z6582,Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4417 u127 127),(R Z7592 u30 30),Z654⟩,⟨(R u96 Z1637 96),Z5230,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2581,Z5978,Z2581,Z2581⟩,⟨Z3589,Z6781,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R Z7043 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),(R Z4706 u127 127),(R (R Z7799 u46 46) u98 98),(R Z968 u91 91)⟩,⟨(R Z1950 u46 46),(R (R (R Z5414 u90 90) u120 120) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2808 53),Z6274,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z277,Z4134,(R Z7223 u46 46),Z277⟩,⟨Z1127,(R (R Z4845 u78 78) u120 120),Z1127,Z1127⟩,⟨(R Z2162 u46 46),(R Z5564 u126 126),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6466,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z517,(R Z4293 u90 90),(R (R Z7449 u30 30) u46 46),Z517⟩,⟨Z1347,(R Z5153 u120 120),Z1347,Z1347⟩,⟨(R Z2319 u46 46),(R Z5809 u126 126),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,Z6632,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z742 79),Z4558,(R Z7645 u30 30),(R u79 Z742 79)⟩,⟨Z1659,(R Z5285 u112 112),Z1659,Z1659⟩,⟨Z2646,Z6050,Z2646,Z2646⟩,⟨Z3642,Z6826,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,Z7084,(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R Z4760 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2008 103),(R (R Z5472 u91 91) u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2920 57),Z6316,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4181 u126 126),(R Z7279 u46 46),(R u4 Z339 4)⟩,⟨Z1154,(R (R Z4875 u78 78) u127 127),Z1154,Z1154⟩,⟨Z2195,(R Z5668 u120 120),Z2195,Z2195⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6518 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4334 u91 91),Z7474,(R u4 Z563 4)⟩,⟨Z1447,(R Z5173 u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R Z5833 u120 120) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3493,(R Z6690 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z758,(R Z4613 u126 126),(R Z7688 u30 30),Z758⟩,⟨(R Z1788 u39 39),(R (R Z5318 u90 90) u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2700 124),Z6122,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3716,(R Z6865 u46 46),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z6942 u46 46),(R u1 Z16 1)⟩,⟨Z871,(R Z4655 u112 112),(R (R Z7737 u30 30) u46 46),Z871⟩,⟨(R u4 Z1837 4),(R (R Z5375 u90 90) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z6186,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4009 u78 78),Z7126,(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R (R Z4791 u78 78) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u39 39),(R (R Z5498 u91 91) u127 127),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2944 121),Z6366,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,Z4229,(R Z7393 u46 46),Z387⟩,⟨(R u96 Z1210 96),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2235,(R Z5761 u112 112),Z2235,Z2235⟩,⟨Z3337,(R (R Z6554 u30 30) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R Z622 u15 15),(R Z4395 u112 112),Z7554,(R Z622 u15 15)⟩,⟨Z1553,(R (R Z5207 u90 90) u127 127),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,(R Z6738 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7006,(R u65 Z34 65)⟩,⟨Z926,(R Z4679 u120 120),(R (R Z7764 u30 30) u46 46),Z926⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5396 u90 90) u127 127),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2758 53),Z6236,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z236,(R (R Z4042 u78 78) u126 126),Z7160,Z236⟩,⟨Z1115,(R (R (R Z4811 u78 78) u91 91) u126 126),Z1115,Z1115⟩,⟨(R u121 Z2123 121),(R Z5549 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3014 57),(R Z6418 u98 98),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z461,(R Z4266 u90 90),(R Z7430 u46 46),Z461⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5100 u91 91) u126 126),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2268 u60 60),Z5790,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3388,Z6592,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4477,(R Z7601 u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5249,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2601,(R Z5990 u30 30),Z2601,Z2601⟩,⟨Z3595,Z6790,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R Z7058 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4716 u120 120) u126 126),(R (R Z7812 u46 46) u98 98),(R u4 Z976 4)⟩,⟨Z1965,(R (R Z5424 u91 91) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z6284,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4150,(R Z7244 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨Z1131,(R (R Z4861 u78 78) u112 112),Z1131,Z1131⟩,⟨Z2175,(R (R Z5568 u112 112) u120 120),Z2175,Z2175⟩,⟨(R u124 Z3094 124),(R Z6480 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z523,(R (R Z4298 u90 90) u120 120),Z7456,Z523⟩,⟨Z1358,(R Z5158 u112 112),Z1358,Z1358⟩,⟨Z2328,(R (R Z5816 u126 126) u127 127),Z2328,Z2328⟩,⟨Z3452,Z6654,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),(R Z4574 u120 120),(R Z7649 u30 30),(R u79 Z746 79)⟩,⟨(R Z1706 u98 98),(R Z5292 u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2658,(R Z6062 u30 30),Z2658,Z2658⟩,⟨Z3649,(R Z6835 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3966 u126 126),Z7090,(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R (R Z4766 u78 78) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2012 103),(R Z5476 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2928 57),Z6324,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4190 u90 90),(R Z7297 u30 30),(R u4 Z346 4)⟩,⟨Z1172,(R (R Z4881 u78 78) u126 126),Z1172,Z1172⟩,⟨Z2202,(R Z5676 u120 120),Z2202,Z2202⟩,⟨(R (R Z3183 u30 30) u46 46),Z6526,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4349 u91 91),(R Z7479 u46 46),(R u68 Z577 68)⟩,⟨(R Z1470 u30 30),(R Z5179 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,(R (R Z5841 u112 112) u126 126),Z2407,Z2407⟩,⟨Z3500,Z6702,Z3500,Z3500⟩⟩,⟨⟨(R Z780 u15 15),(R Z4620 u127 127),(R Z7694 u30 30),(R Z780 u15 15)⟩,⟨(R u103 Z1797 103),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2715 u120 120),(R Z6138 u98 98),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3726,(R Z6879 u46 46),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R Z6967 u46 46),(R u65 Z21 65)⟩,⟨Z885,(R (R Z4660 u112 112) u120 120),(R (R (R Z7744 u30 30) u46 46) u98 98),Z885⟩,⟨(R u68 Z1854 68),(R (R Z5381 u90 90) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z6196 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4020 u78 78),(R Z7132 u30 30),(R u1 Z193 1)⟩,⟨Z1082,(R (R (R Z4795 u78 78) u90 90) u120 120),Z1082,Z1082⟩,⟨(R u103 Z2057 103),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2952 57),Z6380,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u120 120),(R Z7407 u46 46),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),Z5067,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2239,(R Z5768 u112 112),Z2239,Z2239⟩,⟨Z3352,(R Z6558 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z638 79),Z4404,(R Z7568 u30 30),(R u79 Z638 79)⟩,⟨Z1571,(R (R Z5215 u91 91) u112 112),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5947,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,(R Z6744 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,Z7024,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R Z4690 u127 127),Z7782,Z941⟩,⟨(R u117 Z1917 117),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),(R Z6253 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z249,(R (R Z4047 u78 78) u127 127),(R Z7184 u46 46),Z249⟩,⟨Z1119,(R Z4817 u78 78),Z1119,Z1119⟩,⟨Z2131,Z5553,Z2131,Z2131⟩,⟨(R u121 Z3039 121),Z6442,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z470,(R Z4278 u90 90),Z7439,Z470⟩,⟨Z1303,Z5109,Z1303,Z1303⟩,⟨(R u124 Z2278 124),(R Z5796 u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3417,(R Z6606 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z734 79),(R Z4486 u112 112),Z7620,(R u79 Z734 79)⟩,⟨(R u96 Z1646 96),(R Z5273 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2610 u98 98),Z6002,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3613,Z6809,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,Z7070,(R u4 Z149 4)⟩,⟨(R u4 Z984 4),(R (R Z4729 u126 126) u127 127),(R Z7827 u46 46),(R u4 Z984 4)⟩,⟨(R Z1972 u98 98),(R (R Z5430 u91 91) u127 127),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2878,Z6298,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z315 79),(R Z4162 u112 112),(R Z7252 u30 30),(R u79 Z315 79)⟩,⟨Z1137,(R (R Z4866 u78 78) u126 126),Z1137,Z1137⟩,⟨(R Z2184 u98 98),(R Z5575 u126 126),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u124 Z3098 124),(R Z6494 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z546,(R (R Z4309 u90 90) u127 127),(R Z7461 u98 98),Z546⟩,⟨Z1394,(R Z5163 u126 126),Z1394,Z1394⟩,⟨Z2345,(R (R Z5822 u112 112) u127 127),Z2345,Z2345⟩,⟨Z3458,Z6662,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),(R Z4587 u127 127),(R Z7662 u98 98),(R u79 Z750 79)⟩,⟨Z1734,(R (R Z5297 u112 112) u127 127),Z1734,Z1734⟩,⟨Z2665,Z6082,Z2665,Z2665⟩,⟨Z3675,(R (R Z6844 u30 30) u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3984 u78 78),(R Z7103 u46 46),(R u68 Z166 68)⟩,⟨Z1023,(R Z4770 u78 78),Z1023,Z1023⟩,⟨(R u103 Z2021 103),(R (R Z5481 u91 91) u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2932 121),Z6332,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4197,Z7323,(R u4 Z353 4)⟩,⟨Z1178,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1178,Z1178⟩,⟨Z2209,(R Z5683 u120 120),Z2209,Z2209⟩,⟨(R Z3232 u64 64),(R (R Z6537 u30 30) u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4361 u91 91) u126 126),Z7486,(R u68 Z586 68)⟩,⟨Z1476,(R (R Z5188 u120 120) u126 126),Z1476,Z1476⟩,⟨(R u79 Z2440 79),(R (R Z5846 u112 112) u127 127),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3527,Z6719,Z3527,Z3527⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4630,(R (R Z7708 u46 46) u98 98),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1805,(R (R Z5333 u90 90) u112 112),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6150,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R Z6897 u46 46),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z6933,(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R Z4644 u126 126),Z7724,(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R Z5354 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6162,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3990 u78 78) u91 91),Z7113,(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R (R Z4782 u78 78) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2027 103),(R (R Z5489 u91 91) u112 112),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2937 121),Z6342,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4213,(R (R Z7358 u30 30) u46 46),(R u68 Z371 68)⟩,⟨Z1186,(R (R Z4892 u78 78) u126 126),Z1186,Z1186⟩,⟨Z2220,(R (R Z5692 u112 112) u127 127),Z2220,Z2220⟩,⟨Z3317,(R Z6545 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z595,(R (R Z4368 u91 91) u127 127),(R Z7518 u46 46),Z595⟩,⟨Z1495,(R Z5198 u90 90),Z1495,Z1495⟩,⟨Z2463,(R Z5856 u127 127),Z2463,Z2463⟩,⟨Z3539,(R Z6727 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R Z6988 u46 46),(R u65 Z26 65)⟩,⟨Z903,(R (R Z4670 u112 112) u127 127),(R Z7754 u30 30),Z903⟩,⟨(R u53 Z1879 53),(R (R Z5388 u90 90) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z6214,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4025 u78 78),(R Z7141 u46 46),(R u65 Z212 65)⟩,⟨Z1103,(R (R Z4803 u78 78) u91 91),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z5527,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6394,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4252 u127 127),Z7421,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5082 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R Z5778 u127 127),Z2247,Z2247⟩,⟨Z3373,Z6574,Z3373,Z3373⟩⟩,⟨⟨Z645,(R Z4413 u126 126),Z7586,Z645⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5226,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2576,Z5966,Z2576,Z2576⟩,⟨Z3583,(R Z6769 u30 30),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,Z7038,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),(R Z4701 u126 126),(R Z7791 u46 46),(R Z964 u91 91)⟩,⟨(R Z1946 u46 46),(R (R Z5410 u90 90) u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2805 u120 120) u126 126),Z6266,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z270,(R Z4129 u91 91),Z7199,Z270⟩,⟨Z1124,(R (R Z4824 u78 78) u126 126),Z1124,Z1124⟩,⟨(R Z2158 u46 46),(R Z5559 u112 112),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3087 124),(R Z6456 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z493,(R Z4289 u90 90),(R (R Z7445 u30 30) u98 98),Z493⟩,⟨(R Z1314 u30 30),(R Z5134 u120 120),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2310,Z5802,Z2310,Z2310⟩,⟨Z3425,(R Z6620 u98 98),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z739 79),(R Z4506 u126 126),Z7641,(R u79 Z739 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5281 u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2635,Z6034,Z2635,Z2635⟩,⟨Z3637,Z6823,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,Z7079,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R Z4754 u78 78),(R Z7843 u46 46),(R u68 Z999 68)⟩,⟨(R u103 Z2004 103),(R (R Z5453 u91 91) u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2916 57),(R Z6310 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4170,(R Z7261 u46 46),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1150,(R Z4871 u78 78),Z1150,Z1150⟩,⟨Z2189,(R (R Z5582 u120 120) u126 126),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6510,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4314 u91 91),Z7468,(R u4 Z557 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5170 u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z5828 u120 120),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3488,(R Z6676 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z755 79),Z4602,Z7679,(R u79 Z755 79)⟩,⟨Z1765,(R (R Z5308 u120 120) u126 126),Z1765,Z1765⟩,⟨(R Z2692 u60 60),Z6112,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3710,Z6854,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z6939,(R u1 Z13 1)⟩,⟨Z859,(R Z4651 u112 112),(R Z7734 u30 30),Z859⟩,⟨(R u4 Z1833 4),(R (R Z5362 u90 90) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z6178,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,(R Z3995 u78 78),Z7122,Z175⟩,⟨(R u117 Z1064 117),(R (R Z4787 u78 78) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2042,(R Z5494 u91 91),Z2042,Z2042⟩,⟨(R u121 Z2941 121),Z6358,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4225 u112 112),(R Z7384 u46 46),(R u68 Z378 68)⟩,⟨Z1205,(R (R Z4897 u78 78) u127 127),Z1205,Z1205⟩,⟨Z2225,(R (R Z5707 u126 126) u127 127),Z2225,Z2225⟩,⟨Z3327,(R Z6550 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z609,Z4389,(R (R Z7527 u30 30) u46 46),Z609⟩,⟨Z1499,(R Z5202 u90 90),Z1499,Z1499⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5864 u120 120) u126 126),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3546,Z6735,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z6998 u30 30),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z4674,(R Z7760 u30 30),(R Z915 u90 90)⟩,⟨(R u117 Z1903 117),(R Z5392 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),Z6224,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,(R (R Z4034 u78 78) u120 120),(R Z7149 u98 98),Z225⟩,⟨Z1110,(R (R Z4807 u78 78) u91 91),Z1110,Z1110⟩,⟨(R u121 Z2117 121),(R Z5544 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3011 57),(R Z6410 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,(R Z4257 u90 90),(R Z7426 u98 98),Z436⟩,⟨(R u57 Z1254 57),(R Z5093 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2265 u60 60),(R (R Z5785 u120 120) u127 127),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3384,(R Z6586 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4418 u127 127),(R (R Z7593 u30 30) u46 46),Z657⟩,⟨(R u96 Z1638 96),(R Z5231 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2582,Z5982,Z2582,Z2582⟩,⟨Z3591,(R Z6783 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,Z7048,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),(R Z4708 u127 127),(R Z7803 u98 98),(R Z969 u91 91)⟩,⟨Z1954,(R (R (R Z5417 u90 90) u126 126) u127 127),Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z6278 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4141,(R Z7228 u30 30),(R Z279 u78 78)⟩,⟨Z1128,(R (R Z4847 u78 78) u126 126),Z1128,Z1128⟩,⟨Z2163,(R Z5565 u127 127),Z2163,Z2163⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6470,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4294 u90 90),(R Z7450 u30 30),(R Z518 u15 15)⟩,⟨Z1348,(R Z5155 u126 126),Z1348,Z1348⟩,⟨(R Z2320 u46 46),(R Z5810 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,(R Z6638 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z743 79),(R Z4562 u112 112),(R Z7646 u30 30),(R u79 Z743 79)⟩,⟨(R u1 Z1663 1),(R Z5288 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6054,Z2647,Z2647⟩,⟨Z3644,(R Z6829 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R Z7085 u30 30),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4761 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),(R Z5473 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2921 57),(R Z6318 u98 98),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4182 u126 126),Z7280,(R u4 Z340 4)⟩,⟨Z1155,(R (R Z4876 u78 78) u112 112),Z1155,Z1155⟩,⟨Z2196,(R Z5670 u126 126),Z2196,Z2196⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6520 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4338 u91 91),(R Z7475 u46 46),(R u4 Z564 4)⟩,⟨Z1459,(R (R Z5174 u112 112) u120 120),Z1459,Z1459⟩,⟨Z2401,(R (R Z5834 u120 120) u127 127),Z2401,Z2401⟩,⟨Z3495,(R Z6692 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z771,(R Z4614 u126 126),(R Z7691 u30 30),Z771⟩,⟨Z1789,(R (R Z5319 u90 90) u91 91),Z1789,Z1789⟩,⟨(R u124 Z2701 124),Z6126,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3719,(R Z6870 u46 46),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z6943,(R u1 Z17 1)⟩,⟨Z875,(R (R Z4657 u112 112) u120 120),(R Z7738 u30 30),Z875⟩,⟨(R u4 Z1838 4),(R Z5376 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z6190,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4013 u78 78),(R Z7128 u30 30),(R u1 Z182 1)⟩,⟨Z1070,(R (R (R Z4792 u78 78) u90 90) u112 112),Z1070,Z1070⟩,⟨(R Z2053 u39 39),(R (R Z5499 u91 91) u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2945 121),(R Z6370 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4230,Z7399,(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),(R Z5058 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2236,(R Z5764 u120 120),Z2236,Z2236⟩,⟨Z3339,(R (R Z6555 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R Z623 u15 15),Z4397,(R Z7561 u46 46),(R Z623 u15 15)⟩,⟨Z1564,(R Z5212 u91 91),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5903,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3563,Z6739,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3809,(R Z7018 u46 46),Z35⟩,⟨Z935,(R Z4685 u126 126),(R Z7766 u30 30),Z935⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5398 u90 90) u112 112),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2759 53),Z6238,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z242,(R (R Z4043 u78 78) u126 126),(R Z7163 u46 46),Z242⟩,⟨Z1116,(R (R (R Z4812 u78 78) u91 91) u127 127),Z1116,Z1116⟩,⟨(R u121 Z2125 121),(R Z5550 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3015 57),Z6422,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z462,(R Z4273 u90 90),Z7431,Z462⟩,⟨Z1291,(R (R Z5101 u91 91) u127 127),Z1291,Z1291⟩,⟨Z2270,(R Z5792 u120 120),Z2270,Z2270⟩,⟨Z3390,Z6594,Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4478,Z7602,(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1643 96),Z5250,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2607 u98 98),(R Z5992 u30 30),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3596,Z6794,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,(R Z7064 u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R (R Z4717 u120 120) u127 127),(R Z7815 u98 98),(R u4 Z978 4)⟩,⟨Z1966,(R Z5426 u91 91),Z1966,Z1966⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6286,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4154,(R Z7248 u30 30),(R Z304 u39 39)⟩,⟨Z1134,(R Z4862 u78 78),Z1134,Z1134⟩,⟨Z2178,(R (R Z5570 u112 112) u126 126),Z2178,Z2178⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6482,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4300 u90 90) u120 120),(R Z7457 u46 46),(R u79 Z526 79)⟩,⟨Z1363,Z5159,Z1363,Z1363⟩,⟨Z2330,(R Z5817 u112 112),Z2330,Z2330⟩,⟨Z3454,Z6656,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),(R Z4581 u126 126),(R Z7650 u30 30),(R u79 Z747 79)⟩,⟨Z1723,(R Z5293 u112 112),Z1723,Z1723⟩,⟨Z2660,(R Z6070 u98 98),Z2660,Z2660⟩,⟨Z3651,(R Z6839 u30 30),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3977 u78 78),(R Z7091 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R (R Z4767 u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2013 103),(R (R Z5477 u91 91) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2929 57),Z6326,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4193 u91 91),(R Z7303 u46 46),(R u4 Z347 4)⟩,⟨Z1174,(R (R Z4882 u78 78) u127 127),Z1174,Z1174⟩,⟨Z2204,(R Z5678 u126 126),Z2204,Z2204⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6533 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4350 u91 91),Z7481,(R u68 Z580 68)⟩,⟨(R Z1471 u30 30),(R Z5181 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,(R (R Z5842 u112 112) u127 127),Z2413,Z2413⟩,⟨Z3501,Z6704,Z3501,Z3501⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4622 u112 112),(R Z7695 u30 30),(R (R Z783 u15 15) u32 32)⟩,⟨Z1799,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6142,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3727,Z6888,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,Z6968,(R u65 Z22 65)⟩,⟨Z887,(R (R Z4665 u112 112) u126 126),(R (R Z7745 u30 30) u98 98),Z887⟩,⟨(R u68 Z1862 68),(R Z5382 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z6202 u98 98),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4021 u78 78) u112 112),(R (R Z7133 u30 30) u46 46),(R u65 Z202 65)⟩,⟨Z1088,(R (R (R Z4797 u78 78) u90 90) u126 126),Z1088,Z1088⟩,⟨(R u103 Z2060 103),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2953 57),Z6382,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4245 u126 126),Z7411,(R u65 Z418 65)⟩,⟨(R Z1231 u120 120),(R Z5071 u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2240,(R (R Z5770 u112 112) u120 120),Z2240,Z2240⟩,⟨Z3353,(R Z6560 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z639 79),(R Z4405 u120 120),(R Z7574 u46 46),(R u79 Z639 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5217 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5954,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z6745,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R Z7027 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z944,(R Z4692 u127 127),(R Z7783 u46 46),Z944⟩,⟨Z1924,(R (R Z5404 u90 90) u120 120),Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z6254 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z250,(R (R Z4048 u78 78) u127 127),Z7191,Z250⟩,⟨Z1120,(R Z4818 u78 78),Z1120,Z1120⟩,⟨Z2136,Z5554,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6450,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4281 u90 90),(R Z7440 u46 46),(R (R Z487 u78 78) u90 90)⟩,⟨Z1304,(R Z5113 u126 126),Z1304,Z1304⟩,⟨(R u124 Z2282 124),(R Z5797 u112 112),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3418,(R Z6608 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z735 79),Z4493,Z7624,(R u79 Z735 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5275 u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2611 u98 98),Z6006,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3620,Z6813,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3876,Z7071,(R u4 Z150 4)⟩,⟨(R u4 Z986 4),(R (R Z4730 u126 126) u127 127),(R Z7833 u46 46),(R u4 Z986 4)⟩,⟨(R Z1973 u98 98),(R Z5445 u91 91),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2880 u64 64),Z6302,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4165,(R (R Z7253 u30 30) u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1138,(R (R Z4867 u78 78) u127 127),Z1138,Z1138⟩,⟨Z2185,(R Z5576 u127 127),Z2185,Z2185⟩,⟨(R u124 Z3102 124),(R Z6496 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4310 u90 90) u127 127),(R Z7462 u98 98),(R u4 Z548 4)⟩,⟨Z1397,(R Z5164 u127 127),Z1397,Z1397⟩,⟨Z2346,Z5823,Z2346,Z2346⟩,⟨Z3469,Z6664,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z751 79),Z4590,(R Z7664 u98 98),(R u79 Z751 79)⟩,⟨Z1735,(R Z5301 u126 126),Z1735,Z1735⟩,⟨Z2666,(R Z6086 u46 46),Z2666,Z2666⟩,⟨Z3691,(R Z6845 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3985 u78 78) u90 90),Z7107,(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R Z4775 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2022 103),(R (R Z5484 u91 91) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2933 121),(R Z6334 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4198,(R Z7333 u30 30),(R u68 Z361 68)⟩,⟨Z1179,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1179,Z1179⟩,⟨Z2210,(R Z5685 u126 126),Z2210,Z2210⟩,⟨(R Z3233 u64 64),(R (R Z6538 u30 30) u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4362 u91 91) u126 126),Z7501,(R u68 Z587 68)⟩,⟨Z1478,(R (R Z5189 u120 120) u127 127),Z1478,Z1478⟩,⟨(R u103 (R u79 Z2442 79) 103),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3530,(R Z6721 u30 30),Z3530,Z3530⟩⟩,⟨⟨Z811,(R Z4634 u120 120),(R Z7709 u98 98),Z811⟩,⟨(R u103 Z1808 103),(R Z5335 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2726 53),(R Z6154 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,Z6902,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35711 ok35711)

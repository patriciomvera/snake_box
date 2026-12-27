import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s39687 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178773) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 112156226453509) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969377509408) (lf 9298194940028278063156) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1153042465383121056) (lf 7010555462912068419604) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 1006739467) (lf 3473729) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 1144046255808168048) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107553867) (lf 9298239990318203011150) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 8117360113933724549152) (lf 1941675) (lf 1941675))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703057) (lf 131948912263196) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 17181925564) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107209818288) (lf 140750106263600) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627467) (lf 138547391594524) (lf 12550627467) (lf 12550627467)) (node (lf 16577257623) (lf 6862999539014284247086) (lf 16577257623) (lf 16577257623)) (node (lf 8120901705) (lf 8191210129628363997196) (lf 8120901705) (lf 8120901705)) (node (lf 1711436586065690716) (lf 1153043563148984382) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1597579) (lf 3522845) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1144026463994478599) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758931139) (lf 8855364999165921312826) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 1153030366190682132) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42333143965709) (lf 3440975) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812916909) (lf 927836086473162780) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625501773) (lf 9298240003512342544486) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175177933) (lf 7674701306558673305632) (lf 16175177933) (lf 16175177933))) (node (node (lf 29139004465171) (lf 3539321) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 7527055302971760164908) (lf 3557187619) (lf 3557187619)) (node (lf 132505178595533) (lf 846758103201513484) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056403) (lf 1153040263674527792) (lf 2056403) (lf 2056403))) (node (node (lf 10805797015) (lf 1144008871808172037) (lf 10805797015) (lf 10805797015)) (node (lf 16711622825) (lf 9150503890549486485550) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 846764700405596174) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 115457101795695841518534718))) (node (node (node (lf 319495) (lf 3244331) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 126450683035653) (lf 11879653543) (lf 11879653543)) (node (lf 127007486173379) (lf 9298276008120105762874) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757367775272) (lf 140750106050582) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9961448974183116652550) (lf 3342681) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637904994319) (lf 1144009971319816220) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 936826794463068174) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 6789194542823244169252) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 3539327) (lf 2214797335) (lf 2214797335)) (node (lf 64324987297813) (lf 8486340038001930223660) (lf 64324987297813) (lf 64324987297813)) (node (lf 679955) (lf 7010483400919983849484) (lf 679955) (lf 679955)) (node (lf 17114783975) (lf 1153042463234687032) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819030159) (lf 1135002772535476270) (lf 12819030159) (lf 12819030159)) (node (lf 9224227823600260169882) (lf 9371981913024715604014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 8117423154432903200782) (lf 69825364451407) (lf 69825364451407)) (lf 17249050873))) (node (node (node (lf 1187975) (lf 3227961) (lf 1187975) (lf 1187975)) (node (lf 3959775267) (lf 139646433181703) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 9150666036628746534988) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 140750106083354) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214731789) (lf 3408231) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 1135009369000722460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 990888681689284656) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 1153022670817132582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416458905) (lf 113254932381703) (lf 12416458905) (lf 12416458905)) (node (lf 846777897163571348) (lf 9371873825534146887724) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120960776290452) (lf 7305703363693911605260) (lf 120960776290452) (lf 120960776290452)) (node (lf 1153058410315186392) (lf 999917877149286488) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1335331) (lf 1144013270325116980) (lf 1335331) (lf 1335331)) (node (lf 1564859) (lf 8486421107193269551156) (lf 1564859) (lf 1564859)) (node (lf 17248805025) (lf 846761402273316884) (lf 17248805025) (lf 17248805025)) (lf 3211529)))) (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 1035940071326973957) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 9372026952319524274228) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15906709701) (lf 1153018271562596372) (lf 15906709701) (lf 15906709701))) (node (node (lf 10403029131) (lf 3178821) (lf 10403029131) (lf 10403029131)) (node (lf 11068532859376786292748) (lf 1144050653250650117) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13758980291) (lf 9372081009808703979598) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 846777895753285664) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 1080990361923141660) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125297806) (lf 140754334236734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958563) (lf 8191210149419573297200) (lf 958563) (lf 958563))) (node (node (lf 51129505521691) (lf 139646903238684) (lf 51129505521691) (lf 51129505521691)) (node (lf 1107986675349635222) (lf 9297969756748374245422) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2040025) (lf 8191246158425383026700) (lf 2040025) (lf 2040025)) (node (lf 139104127525053) (lf 1153035867104346182) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 113258758094926) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 1035930175722438714) (lf 1646789) (lf 1646789)) (node (lf 1108016365787996326) (lf 8560280123490093989908) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 1116987273641295900) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468941) (lf 9372081023002843512934) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941677) (lf 8560145022098342395936) (lf 1941677) (lf 1941677))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11289668610479358230546) (lf 8855220876281263800364) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 14027448465) (lf 8191020978444014092300) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 1153043562209460272) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805764239) (lf 837765192095219717) (lf 10805764239) (lf 10805764239)) (node (lf 11585104751532957909034) (lf 8486430111093989425198) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133398229021) (lf 7674584203072756809742) (lf 51133398229021) (lf 51133398229021)) (lf 141304358887615))) (node (node (node (lf 1368199) (lf 3506477) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 131950321729626) (lf 12416524453) (lf 12416524453)) (node (lf 1035941177416278150) (lf 8486430127586663841868) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257833) (lf 1153042460952985622) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961593105863866925062) (lf 3473755) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91276186993368266130636814) (lf 98962086723612) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 103364160151574) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 1153018272636338212) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 95666437472284) (lf 3825410069) (lf 3825410069)) (node (lf 11363716797751741415444) (lf 9371783753541599313964) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728659) (lf 8560009903114404757516) (lf 1728659) (lf 1728659)) (node (lf 66527500640313) (lf 936853188714823742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 855771900466610318) (lf 1144009971319816199) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 139100905971885) (lf 9298276001523035996206) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827023) (lf 1153029266276384782) (lf 1827023) (lf 1827023)) (lf 3162371))) (node (node (node (lf 1187973) (lf 3359035) (lf 1187973) (lf 1187973)) (node (lf 11611234467) (lf 1117019159478976517) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 9372062994310682837068) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8191345245313766752282) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3539303) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 1035940071326973980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 103366441852984) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 1153043561538371622) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 6040027143) (lf 1269787) (lf 1269787)) (node (lf 12819308723) (lf 1135001672419590188) (lf 12819308723) (lf 12819308723)) (node (lf 6376071251) (lf 8191147079233580695564) (lf 6376071251) (lf 6376071251)) (node (lf 1153058409375531192) (lf 1044957171957956702) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3422871587) (lf 918836583665713159) (lf 3422871587) (lf 3422871587)) (node (lf 17114325179) (lf 927840485325258804) (lf 17114325179) (lf 17114325179)) (node (lf 17248788689) (lf 6789122476433113088020) (lf 17248788689) (lf 17248788689)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1117004865827602437) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 918836584605384762) (lf 14161600707) (lf 14161600707)) (node (lf 15839592612) (lf 8560117993903508357140) (lf 15839592612) (lf 15839592612))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511147) (lf 1144052852273938437) (lf 103915728511147) (lf 103915728511147)) (node (lf 927853687049044106) (lf 1144040757645852762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389533805) (lf 8191183119025716002848) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3473779) (lf 12013707411) (lf 12013707411)) (node (lf 797232803100295312) (lf 1117024657037197340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 5903597691702104670220) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 8117450194722365145136) (lf 974931) (lf 974931))) (node (node (lf 18143888187405) (lf 783720902222528556) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639449) (lf 837765194242801710) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 8560280119092047478796) (lf 16711885001) (lf 16711885001)) (node (lf 1139548160517701820) (lf 8191345275000580702288) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 565253) (lf 3227941) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 1080977169192976462) (lf 7046766631) (lf 7046766631)) (node (lf 56630151028807) (lf 1144016568389943354) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 6789122477532624715798) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552868493) (lf 3342673) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 837765192095219740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 9372081032898448162936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 8560181050895361425440) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 3506557) (lf 12147957909) (lf 12147957909)) (node (lf 1532083) (lf 6862999537914772619308) (lf 1532083) (lf 1532083)) (node (lf 16174948557) (lf 5903651734897633214476) (lf 16174948557) (lf 16174948557)) (node (lf 8121147495) (lf 140750106329144) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966595727) (lf 95663551791109) (lf 14966595727) (lf 14966595727)) (node (lf 105016045559987) (lf 9371873826633658515502) (lf 105016045559987) (lf 105016045559987)) (node (lf 1567320846287601692) (lf 6789194530728616263694) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 9445881521099197104318))) (node (node (node (lf 598023) (lf 3522863) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 136347495645191) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 9371873843126332932172) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 8117288053041151606810) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697611) (lf 3195229) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122137102) (lf 1135006070465789980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 103365099675684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 7674728330355460833316) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 98965106622492) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995749) (lf 9150503889449974857772) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832787653) (lf 7969732107153134878732) (lf 14832787653) (lf 14832787653)) (node (lf 141303956300009) (lf 891820490975920196) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 999903581619536014) (lf 98965106933812) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 138551150149804) (lf 7600896326860307644468) (lf 138551150149804) (lf 138551150149804)) (node (lf 14967087313) (lf 1153042460416114702) (lf 14967087313) (lf 14967087313)) (lf 3260675))) (node (node (node (lf 1253521) (lf 3506491) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 1117024657909678192) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 1117005965339344974) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 6494001599448057430048) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 3359083) (lf 11879456911) (lf 11879456911)) (node (lf 3288719405) (lf 1144026463994478620) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 108864268427334) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363505) (lf 7969822198936891752496) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50029725442059) (lf 126452897726492) (lf 50029725442059) (lf 50029725442059)) (node (lf 16577454265) (lf 9298194935630231552044) (lf 16577454265) (lf 16577454265)) (node (lf 5973270551) (lf 8117396131735627300876) (lf 5973270551) (lf 5973270551)) (node (lf 1007675) (lf 1153030369009254462) (lf 1007675) (lf 1007675))) (node (node (lf 801734203301724323) (lf 1116994970222804999) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 17114325167) (lf 9298086853637220974644) (lf 17114325167) (lf 17114325167)) (node (lf 14564335777) (lf 7969714097152671875092) (lf 14564335777) (lf 14564335777)) (lf 3260685)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 1135019265209892940) (lf 11745435815) (lf 11745435815)) (node (lf 11953832472922519257092) (lf 9298077849736501100602) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 8117423157731438084116) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 783720896249823260) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 1135043453861691482) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 990895282852692000) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026295952) (lf 1144050653250650140) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12396576851988690042896) (lf 5682263784414951669772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 1153030368069730352) (lf 679987) (lf 679987))) (node (node (lf 10478164982626875818004) (lf 1080958477495304236) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11511308765289616048152) (lf 9371783754641110941742) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909840411) (lf 7674512145478718750734) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 1153043565162250332) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 1144027563506122757) (lf 3825606697) (lf 3825606697)) (node (lf 6912860231) (lf 9371981919621785370682) (lf 6912860231) (lf 6912860231)) (node (lf 66527500754985) (lf 1153018271696814102) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828891447050372) (lf 3490135) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189349415) (lf 1035923578652311580) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 103363489062924) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1153040262600785952) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253527) (lf 3408255) (lf 1253527) (lf 1253527)) (node (lf 12550824083) (lf 9371756731943835041836) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 8191048000041778364428) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974951) (lf 8191210153817619808312) (lf 974951) (lf 974951))) (node (node (lf 14966546583) (lf 1035923578652311557) (lf 14966546583) (lf 14966546583)) (node (lf 9224227824150620029098) (lf 1135002771931217966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 1153018271159943182) (lf 16980353229) (lf 16980353229)) (lf 141304358969585))) (node (node (node (lf 598033) (lf 3424565) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 138546787336199) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 1135019264605634636) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 8191147086930162090010) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140973581) (lf 3277151) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221927) (lf 102260621656092) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139655) (lf 103365904982064) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 8191147093527231856678) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 112155286536199) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447573) (lf 8486430109994477797420) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836757) (lf 6789194529629104635916) (lf 14832836757) (lf 14832836757)) (node (lf 141303956185305) (lf 999907981544636486) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214830097) (lf 1116991671687872517) (lf 2214830097) (lf 2214830097)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 17248805081) (lf 7969669061156398088212) (lf 17248805081) (lf 17248805081)) (lf 3514795))) (node (node (node (lf 1646745) (lf 3350935) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 1135039056553410672) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 9150621001731984375886) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 7010555469509138186272) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 3539307) (lf 14026940557) (lf 14026940557)) (node (lf 7583703087) (lf 1117005965339246620) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967695) (lf 122058407960670) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 1153022671488221232) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404368996933625331722) (lf 136348368306204) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819259543) (lf 9372026947921477763116) (lf 12819259543) (lf 12819259543)) (node (lf 12618104419557378146326) (lf 999902480765272076) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2072701) (lf 1153040264614051902) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552483) (lf 1144016568860000314) (lf 95119098552483) (lf 95119098552483)) (node (lf 3825606689) (lf 1116991671688183860) (lf 3825606689) (lf 3825606689)) (node (lf 999920078052524192) (lf 1153009475469443092) (lf 999920078052524192) (lf 999920078052524192)) (lf 3244303))))) (node (node (node (node (node (lf 155659) (lf 3195157) (lf 155659) (lf 155659)) (node (lf 11611218085) (lf 112159112249420) (lf 11611218085) (lf 11611218085)) (node (lf 175925618933792) (lf 9371981916323250487348) (lf 175925618933792) (lf 175925618933792)) (node (lf 843875) (lf 7674638249566820237332) (lf 843875) (lf 843875))) (node (node (lf 1812045835) (lf 3522881) (lf 1812045835) (lf 1812045835)) (node (lf 11068262641749675245580) (lf 1135043453861691397) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107521091) (lf 9372026966613175435342) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 8191147090228696973344) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 136347495645212) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092566125297862) (lf 936853182742134846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464106941382832) (lf 7674701315354766327856) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102264984453258) (lf 138546786828295) (lf 102264984453258) (lf 102264984453258)) (node (lf 855785096216887446) (lf 7600869301964008489006) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901657) (lf 1153025967607234572) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050675347548) (lf 1153049060707205182) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 113255738097669) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 9150512904345811009594) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 8117504222524730900500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 94564040146972) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 9372026979807314968678) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 7969849211738563002400) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 7600842279266732589100) (lf 3557187603) (lf 3557187603)) (node (lf 114912858316945) (lf 7010429357724455305228) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 8191345257408394657840) (lf 1728691) (lf 1728691))) (node (node (lf 10805797007) (lf 1144008872278605868) (lf 10805797007) (lf 10805797007)) (node (lf 16711622809) (lf 9298077843139431333934) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 7305631307199385174030) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304358953199))) (node (node (node (lf 581639) (lf 3375405) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 126452763508826) (lf 12416524455) (lf 12416524455)) (node (lf 927851487757353094) (lf 9372062984415078187066) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13282196226605859799080) (lf 1153025968278323222) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 9961593089371192508422) (lf 3359067) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637770743847) (lf 837768490630152220) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301325) (lf 140754333843470) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 846773497975144484) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 9059926021) (lf 3825410071) (lf 3825410071)) (node (lf 11363716797751741530148) (lf 8855274919476792344620) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6107586627) (lf 7674566187574735667212) (lf 6107586627) (lf 6107586627)) (node (lf 2089207) (lf 1153043562746331192) (lf 2089207) (lf 2089207))) (node (node (lf 14966513807) (lf 1135002772669693998) (lf 14966513807) (lf 14966513807)) (node (lf 103916399665325) (lf 9150666020136072118318) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523604047) (lf 8191210130727875624974) (lf 8523604047) (lf 8523604047)) (lf 17249050865))) (node (node (node (lf 1253511) (lf 3277113) (lf 1253511) (lf 1253511)) (node (lf 3959775243) (lf 139647037456474) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 9298239989218691383372) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 8191210137324945391642) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3424615) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1144016568389681180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534031) (lf 999895880944042032) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577312605488510992464) (lf 140750106181670) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563942553) (lf 113258757996572) (lf 14563942553) (lf 14563942553)) (node (lf 828761849185206420) (lf 1035922479141044268) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118761350267028) (lf 7674638245168773726220) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153058410315186360) (lf 140751985410136) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2617548835) (lf 1144013269854748679) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 8855355988668131672116) (lf 17114325179) (lf 17114325179)) (node (lf 14832836817) (lf 8117261028144852451348) (lf 14832836817) (lf 14832836817)) (lf 3227913)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 9372062981116543303732) (lf 13356277955) (lf 13356277955)) (node (lf 15906709669) (lf 846777894947979284) (lf 15906709669) (lf 15906709669))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 1144050653720461432) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 1080990361923141722) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 7674674284960909033504) (lf 1663147) (lf 1663147))) (node (node (lf 5570256915) (lf 3359091) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849681) (lf 1117019159478976540) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781650092566125265038) (lf 990906273875329104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 8560145030894435418160) (lf 958547) (lf 958547))) (node (node (lf 15944730714125) (lf 139646432673799) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974287171734) (lf 9371756733043346669614) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777817) (lf 8117504218126684389388) (lf 1777817) (lf 1777817)) (node (lf 1153060609606910172) (lf 1153042464174211142) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 106501) (lf 3326241) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 1035941170838618117) (lf 2751782949) (lf 2751782949)) (node (lf 1679557) (lf 1080966172667232314) (lf 1679557) (lf 1679557)) (node (lf 1108013067185733798) (lf 1153042460818767892) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1135001672419213340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 9298276037806919712880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 1153025968949411872) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182836931263069331460) (lf 3416479) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1482931) (lf 9150368781461153497132) (lf 1482931) (lf 1482931)) (node (lf 132505178595473) (lf 8559955859918876213260) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 1153049059767681072) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819112087) (lf 837765192095219719) (lf 12819112087) (lf 12819112087)) (node (lf 11585104751532957909018) (lf 8855364992568851546158) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718605853) (lf 7674593210272011567118) (lf 68725718605853) (lf 68725718605853)) (lf 9445881521099734106334))) (node (node (node (lf 1630343) (lf 3522861) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 131950455947354) (lf 15637749925) (lf 15637749925)) (node (lf 1035941177349128326) (lf 8855365009061525962828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 6493974574551758274586) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745239183) (lf 3490139) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 1035926877187244060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 103364428587034) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 140750106165284) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893717) (lf 95666571690012) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447603) (lf 7600977387255553949740) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836819) (lf 1153009474932572172) (lf 14832836819) (lf 14832836819)) (node (lf 13872496543863466164312) (lf 990896384243367998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 999887088542466190) (lf 918833288956182580) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 103916332548268) (lf 9372062977818008420398) (lf 103916332548268) (lf 103916332548268)) (node (lf 2089183) (lf 1153030365788028942) (lf 2089183) (lf 2089183)) (lf 3187075))) (node (node (node (lf 1253509) (lf 3391803) (lf 1253509) (lf 1253509)) (node (lf 12550774955) (lf 1135033558256893957) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 9372081008709192351820) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1153042461221421082) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3211625) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 1080976068271767580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 936849884207251512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 846777896827027504) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 32437539397651) (lf 9060433948) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416606359) (lf 1144008871808548908) (lf 12416606359) (lf 12416606359)) (node (lf 5973368903) (lf 1153018271025725452) (lf 5973368903) (lf 5973368903)) (node (lf 1024123) (lf 140752388063326) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 102263641817146) (lf 11208532131) (lf 11208532131)) (node (lf 1564847) (lf 8486430114392524308532) (lf 1564847) (lf 1564847)) (node (lf 14832771233) (lf 846764700808249364) (lf 14832771233) (lf 14832771233)) (lf 3178765)))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1117004866700378188) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161633475) (lf 8486421110491804434490) (lf 14161633475) (lf 14161633475)) (node (lf 15570862244) (lf 990895282047385620) (lf 15570862244) (lf 15570862244))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 1144052852743716988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1117024657037197402) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 1153022670414479392) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328744) (lf 1135039055815114780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843434569) (lf 7674485122781442850828) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 1153029268558086192) (lf 974899) (lf 974899))) (node (node (lf 51129505521685) (lf 94567060422700) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639541) (lf 8855274920576303972398) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 1153042460281896972) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 1153043564356943952) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3309861) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 1135020364117164037) (lf 3288670245) (lf 3288670245)) (node (lf 6912811079) (lf 8855473085556978401338) (lf 6912811079) (lf 6912811079)) (node (lf 62129454243913) (lf 7010483406417541988374) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 774698310208405636) (lf 3359063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 918829986595848220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 16845865059) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 1153030366995988512) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 3539325) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466531) (lf 7600869300864496861228) (lf 1466531) (lf 1466531)) (node (lf 14027432081) (lf 6493947545257412608012) (lf 14027432081) (lf 14027432081)) (node (lf 991351) (lf 7674701319752812838968) (lf 991351) (lf 991351))) (node (node (lf 14966841505) (lf 95666437832750) (lf 14966841505) (lf 14966841505)) (node (lf 105016045559963) (lf 1035923578652672046) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810637) (lf 7674638246268285353998) (lf 1810637) (lf 1810637)) (lf 9408965512754617893054))) (node (node (node (lf 204805) (lf 3227955) (lf 204805) (lf 204805)) (node (lf 1400875) (lf 136348502523994) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1035940071327088716) (lf 5973286983) (lf 5973286983)) (node (lf 16712081641) (lf 8191075029336124031002) (lf 16712081641) (lf 16712081641))) (node (node (lf 13892968591) (lf 3244381) (lf 13892968591) (lf 13892968591)) (node (lf 97318524510351) (lf 1144013269854748700) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 936838889090973732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1153042461892509732) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 102263641554972) (lf 10268893333) (lf 10268893333)) (node (lf 103915996995733) (lf 9298077842039919706156) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832787605) (lf 1153011673955860492) (lf 14832787605) (lf 14832787605)) (node (lf 141303956299961) (lf 990899682778251332) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 999903581216882830) (lf 1035926877187244037) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1564735) (lf 837768492777685044) (lf 1564735) (lf 1564735)) (node (lf 17248805085) (lf 1153043559927758862) (lf 17248805085) (lf 17248805085)) (lf 3293443))) (node (node (node (lf 1384593) (lf 3522875) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 1117024658043895920) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 1135020364117262414) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 7674593220167616217120) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 3391851) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688749) (lf 113255738097692) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945543) (lf 114361826566224) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419347153) (lf 8117396151526836600880) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 50031738724379) (lf 131948911755269) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416508055) (lf 9371981911925203976236) (lf 12416508055) (lf 12416508055)) (node (lf 6375923735) (lf 1153022669072302092) (lf 6375923735) (lf 6375923735)) (node (lf 2072827) (lf 8191291221909447508030) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1116994971229945914) (lf 1351717) (lf 1351717)) (node (lf 4228325425) (lf 9371873829932193398836) (lf 4228325425) (lf 4228325425)) (node (lf 17248755873) (lf 8117288049742616723476) (lf 17248755873) (lf 17248755873)) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1135019265344110668) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459205866317692932) (lf 9371864826031473524794) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118798886) (lf 8191210134026410508308) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 810742494416699420) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688525) (lf 1144050653250650202) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 999902482107449376) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 1080961228892078224) (lf 1144052852273938460) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12396716465226540187664) (lf 5903624713299868942348) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 8117504237917893689392) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164982626875817996) (lf 1116987273641295877) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12416622761) (lf 7600977388355065577518) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 1153002877996924942) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 14093884496544902529086))) (node (node (node (lf 1105927) (lf 3260711) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 1144027563976278094) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 9150666026733141884986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 891816090379272214) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891648401540) (lf 3211609) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349391) (lf 1080959575597105180) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 138001326899212) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 8191345248612301635616) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237139) (lf 3441023) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 6493974566855176880140) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 8560145035292481929272) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819062927) (lf 1080959577006932014) (lf 12819062927) (lf 12819062927)) (node (lf 9224227824150620029082) (lf 1144009971320176686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1153022669206519822) (lf 1826911) (lf 1826911)) (lf 17249067257))) (node (node (node (lf 335897) (lf 3473717) (lf 335897) (lf 335897)) (node (lf 3020251147) (lf 138547525812314) (lf 3020251147) (lf 3020251147)) (node (lf 5973352521) (lf 1144026463994593356) (lf 5973352521) (lf 5973352521)) (node (lf 16712016041) (lf 1153018271965249562) (lf 16712016041) (lf 16712016041))) (node (node (lf 2214731791) (lf 3318163) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 1035930175722176540) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139599) (lf 855780692867924016) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974385) (lf 8560081975002093977638) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 112159246352412) (lf 10805780629) (lf 10805780629)) (node (lf 101716973625493) (lf 8855364991469339918380) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 846773496364531724) (lf 14564237461) (lf 14564237461)) (node (lf 141303956185273) (lf 140750777450566) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1297054836503805968) (lf 1116991672560844852) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705583) (lf 9371783757939645825076) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967054497) (lf 5903651739295679725588) (lf 14967054497) (lf 14967054497)) (lf 3547567))) (node (node (node (lf 1646761) (lf 3375425) (lf 1646761) (lf 1646761)) (node (lf 26941055131661) (lf 1144046255204073477) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996995) (lf 9298194954321929224270) (lf 5167996995) (lf 5167996995)) (node (lf 1958125) (lf 7305703374689027883040) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 7583703085) (lf 1135020364117164060) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 127555966140515) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107210014928) (lf 855787295105073200) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404369013426366930962) (lf 136347495137287) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12013854871) (lf 9298276000423524368428) (lf 12013854871) (lf 12013854871)) (node (lf 12618104422856315682838) (lf 140750105968652) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 14020088513050675347548) (lf 8191345265104976052286) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413499043) (lf 1144016568389681159) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926021652528) (lf 1135006070466101300) (lf 175926021652528) (lf 175926021652528)) (node (lf 1153043565163249824) (lf 6494001592850987663380) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3260687))))) (node (node (node (node (node (lf 286731) (lf 3227925) (lf 286731) (lf 286731)) (node (lf 12148088997) (lf 112156226453511) (lf 12148088997) (lf 12148088997)) (node (lf 1597507) (lf 9150666023434607001652) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 8117360107336654782484) (lf 811075) (lf 811075))) (node (node (lf 1812062219) (lf 3547567) (lf 1812062219) (lf 1812062219)) (node (lf 11068532859376786292772) (lf 1135043454465704056) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107521035) (lf 9298276019115222040654) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 8560081971703559094304) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 138546787336220) (lf 97318524526737) (lf 97318524526737)) (node (lf 8191291231262545068174) (lf 999903577525436478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818463007429755056) (lf 7969849220534656024624) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 18143888236565) (lf 138547525812252) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974287270054) (lf 810743596478529582) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1549304248486395928) (lf 8117450174931155845132) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141304224653501) (lf 8191291225207982391364) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 113258623877198) (lf 15503581351) (lf 15503581351)) (node (lf 13758963909) (lf 9298086856935755857978) (lf 13758963909) (lf 13758963909)) (node (lf 135805189808295) (lf 1153035863748902932) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 3490127) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 1035922479140667420) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 9298276032309361573990) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072813) (lf 8117423164328507850784) (lf 2072813) (lf 2072813))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 783720899202629676) (lf 3959840803) (lf 3959840803)) (node (lf 14027448521) (lf 7674512144379207122956) (lf 14027448521) (lf 14027448521)) (node (lf 137455463973042) (lf 1153042462697816112) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 12819112091) (lf 1144008872412823596) (lf 12819112091) (lf 12819112091)) (node (lf 1116994424494424216) (lf 9371864819434403758126) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1810525) (lf 7674566188674247294990) (lf 1810525) (lf 1810525)) (lf 141304358953183))) (node (node (node (lf 1171591) (lf 3391789) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 126450683035655) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 9372080998813587701818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145191) (lf 8117459187627968741398) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 918833285130780700) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 103364025933844) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 7674638258362913259556) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 94560953008133) (lf 5972893719) (lf 5972893719)) (node (lf 11363716797751741530132) (lf 9150422824656682041388) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6107586579) (lf 8117288045344570212364) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 882809993186279486) (lf 2023655) (lf 2023655))) (node (node (lf 14966841495) (lf 1144009971319816197) (lf 14966841495) (lf 14966841495)) (node (lf 139100906021045) (lf 9298239972726016966702) (lf 139100906021045) (lf 139100906021045)) (node (lf 1576329145188302926) (lf 1153025967741452302) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 17249018097))) (node (node (node (lf 1384583) (lf 3309881) (lf 1384583) (lf 1384583)) (node (lf 90067113590792198824411146) (lf 1080990361923141637) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270279) (lf 9372026965513663807564) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1153025968546758682) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3457383) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 927853678659469340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 140749300326448) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 8191210143922015158310) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14564139161) (lf 6040027141) (lf 14564139161) (lf 14564139161)) (node (lf 846776247694688404) (lf 1080958476085837868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 120960373522580) (lf 7969786150348663422988) (lf 120960373522580) (lf 120960373522580)) (node (lf 1153058410315055288) (lf 999920076172542044) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2885984291) (lf 1144013270459334708) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 9298077846437966217268) (lf 12819325103) (lf 12819325103)) (node (lf 17248788697) (lf 8191048004439824875540) (lf 17248788697) (lf 17248788697)) (lf 3260681)))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 1080976068271767557) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 9372080995515052818484) (lf 13624713411) (lf 13624713411)) (node (lf 15637979301) (lf 7010591491709087449108) (lf 15637979301) (lf 15637979301))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786243596) (lf 1144050653250650119) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198019) (lf 1117019159478976602) (lf 13893198019) (lf 13893198019)) (node (lf 1126030764565676202) (lf 7969822190140798730272) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 1135033558256893980) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092016033906830) (lf 140751447810128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958515) (lf 1153025970023153712) (lf 958515) (lf 958515))) (node (node (lf 51129237069845) (lf 139647037456412) (lf 51129237069845) (lf 51129237069845)) (node (lf 1107989973884518550) (lf 7527109347266800336942) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711885001) (lf 8191291194421656813580) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606910140) (lf 1153043563685855302) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 172037) (lf 3178789) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 1035941172919189582) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1116994970223067194) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 1153043560330412052) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017453136398098436) (lf 3260753) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 1144008871808172060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 9372063014101892137072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484269) (lf 8191237162221244547104) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268876947) (lf 3441021) (lf 10268876947) (lf 10268876947)) (node (lf 12550840499) (lf 9297942734051098345516) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 1153002877862707212) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 936852088934760504) (lf 2023543) (lf 2023543))) (node (node (lf 14966595735) (lf 918829990421299246) (lf 14966595735) (lf 14966595735)) (node (lf 11585104751532957843482) (lf 9150512897748741242926) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718491165) (lf 8191102044336818536462) (lf 68725718491165) (lf 68725718491165)) (lf 9445881521099734106302))) (node (node (node (lf 204807) (lf 3359023) (lf 204807) (lf 204807)) (node (lf 12416589993) (lf 136347495645189) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 9150512914241415659596) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 6789122479731647971354) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892722831) (lf 3539291) (lf 13892722831) (lf 13892722831)) (node (lf 91277957880799342247591950) (lf 1080962874132037660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8117504253868195217548) (lf 792721501991600160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 7674701308757696561188) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825475609) (lf 98959536390149) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740197) (lf 918828888023990316) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564352197) (lf 7305649320498383061004) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466164280) (lf 999903583498125374) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 999903581619568790) (lf 927840488210939956) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 138551150198964) (lf 9372080992216517935150) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587343) (lf 1153035863346249742) (lf 17114587343) (lf 17114587343)) (lf 3195139))) (node (node (node (lf 1384581) (lf 3440955) (lf 1384581) (lf 1384581)) (node (lf 11611234443) (lf 1135033558861054054) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1035941170838716494) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1153043560733065242) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3309929) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 1117004865827602460) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 104466221916222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 7305739412282139934768) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50029725442067) (lf 126450682527749) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819308711) (lf 8855473077860397006892) (lf 12819308711) (lf 12819308711)) (node (lf 6376071239) (lf 846777894411108364) (lf 6376071239) (lf 6376071239)) (node (lf 1040507) (lf 140753059151976) (lf 1040507) (lf 1040507))) (node (node (lf 11476967587) (lf 1080966174076698682) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 8855364995867386429492) (lf 17114325167) (lf 17114325167)) (node (lf 17248788641) (lf 7010483405318030360596) (lf 17248788641) (lf 17248788641)) (lf 3195149)))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1117004865827602439) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 945866985711370435) (lf 8855355991966666555450) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15839297700) (lf 999902481302142996) (lf 15839297700) (lf 15839297700))) (node (node (lf 11476885643) (lf 3162439) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 1144052852273938439) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140427) (lf 1135039055815114842) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194605) (lf 855787294031331360) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 1144046255204073500) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843434513) (lf 8117206980551277395980) (lf 62127843434513) (lf 62127843434513)) (node (lf 811091) (lf 8117459201921619902512) (lf 811091) (lf 811091))) (node (node (lf 51129505521677) (lf 1035922479140667397) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639529) (lf 9150422825756193669166) (lf 8120639529) (lf 8120639529)) (node (lf 52233044189211) (lf 1153043559793541132) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826975096895) (lf 1153042465382170712) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1220741) (lf 3162407) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 1135020364721520718) (lf 3825541157) (lf 3825541157)) (node (lf 5302181955) (lf 9150620990736868098106) (lf 5302181955) (lf 5302181955)) (node (lf 62129454243881) (lf 7969714098252183502870) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 927837185984806940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 792710506875322380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751535) (lf 8117504229121800667168) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 810742496966901804) (lf 1466515) (lf 1466515)) (node (lf 16174948553) (lf 846761401736445964) (lf 16174948553) (lf 16174948553)) (node (lf 8523800679) (lf 7969849224932702535736) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111055) (lf 95663551791111) (lf 10403111055) (lf 10403111055)) (node (lf 103916399648923) (lf 1080959575597465646) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 8191147080333092323342) (lf 2072797) (lf 2072797)) (lf 141304359002361))) (node (node (node (lf 204817) (lf 3375413) (lf 204817) (lf 204817)) (node (lf 3154485291) (lf 138546787336197) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 1080976068271882316) (lf 5436416069) (lf 5436416069)) (node (lf 16175145161) (lf 7010555466210603302938) (lf 16175145161) (lf 16175145161))) (node (node (lf 7600842263877932630150) (lf 3277149) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 918836583665713180) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 103365233893414) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 1153043561404153892) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 112155286536197) (lf 10805780631) (lf 10805780631)) (node (lf 99517816152213) (lf 9371864818334892130348) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 7674593209172499939340) (lf 14161584277) (lf 14161584277)) (node (lf 136905775456441) (lf 140750643232836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 1035926879268028468) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 8486340042399976734772) (lf 4228341807) (lf 4228341807)) (node (lf 14967087265) (lf 1153049057485979662) (lf 14967087265) (lf 14967087265)) (lf 3326211))) (node (node (node (lf 1646737) (lf 3244351) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 1135039055815114757) (lf 12550758563) (lf 12550758563)) (node (lf 8560262142083443769540) (lf 1144027563506221134) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 6789194540624220913696) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 3457387) (lf 10805715085) (lf 10805715085)) (node (lf 3288719401) (lf 1035941170838618140) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 118759873077336) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 8191183127821809025072) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738707987) (lf 131950455947292) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577405095) (lf 9150666019036560490540) (lf 16577405095) (lf 16577405095)) (node (lf 12618104422856315781190) (lf 855787292689154060) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2089211) (lf 1153035866567475262) (lf 2089211) (lf 2089211))) (node (node (lf 10773096719422698307588) (lf 1135009369605242938) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4228325409) (lf 1035926877187555380) (lf 4228325409) (lf 4228325409)) (node (lf 17248690337) (lf 8191075026037589147668) (lf 17248690337) (lf 17248690337)) (lf 3162383)))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 1144026463994478597) (lf 15503532199) (lf 15503532199)) (node (lf 1459208065542299652) (lf 927843783860142138) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 108203214782563297027211302) (lf 1153025968144105492) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42333143932939) (lf 3490125) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577765) (lf 837764092583575580) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 1144052852273938522) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974509) (lf 1044938478381236256) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 6641611587432091074604) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 6493920523659648335884) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023635) (lf 1153035865627951152) (lf 2023635) (lf 2023635))) (node (node (lf 10478164980977407000588) (lf 1116987273641295879) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416622745) (lf 918829987535618094) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 1153003977508569102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14093884496544902398014))) (node (node (node (lf 122887) (lf 3309863) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 1144027563506122759) (lf 7046897705) (lf 7046897705)) (node (lf 127007083520195) (lf 9298239979323086733370) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642281) (lf 972880883672088598) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3227993) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 1116988373152940060) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 855760901658624012) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 8560280130087163756576) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 7600896322462261133356) (lf 31339638579221) (lf 31339638579221)) (node (lf 745555) (lf 6789122472035066576908) (lf 745555) (lf 745555)) (node (lf 16712130791) (lf 1153025970560024632) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966546575) (lf 1116988373152940039) (lf 14966546575) (lf 14966546575)) (node (lf 9224227824150619963546) (lf 8855473078959908634670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 1044938477173276686) (lf 6376087631) (lf 6376087631)) (lf 17249067249))) (node (node (node (lf 598057) (lf 3522869) (lf 598057) (lf 598057)) (node (lf 3154468899) (lf 139646433181701) (lf 3154468899) (lf 3154468899)) (node (lf 7047094345) (lf 9298194953222417596492) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 8117396139432208695322) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473615) (lf 3514795) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 1080966172666970140) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784583) (lf 936845486160740400) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856716849) (lf 1153018272770555942) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393365) (lf 113254932381701) (lf 12416393365) (lf 12416393365)) (node (lf 103915996881045) (lf 9150512896649229615148) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 7010555458514021908492) (lf 14832672917) (lf 14832672917)) (node (lf 141303956054201) (lf 1044949475376562256) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319065) (lf 1135006071070359604) (lf 1319065) (lf 1319065)) (node (lf 1432213954964701230) (lf 7600977391653600460852) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 17248805073) (lf 6493947549655459119124) (lf 17248805073) (lf 17248805073)) (lf 3383707))) (node (node (node (lf 7379454317793767374980) (lf 3408193) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 1144046255673950320) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 9371981930616901648462) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 7674638256163890004000) (lf 2056429) (lf 2056429))) (node (node (lf 14027071633) (lf 3375473) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 1144027563506122780) (lf 62125695672337) (lf 62125695672337)) (node (lf 113813078204559) (lf 17181409379) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464107210014896) (lf 990895283926433840) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404369013426366930954) (lf 136348502523932) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819161239) (lf 9372062976718496792620) (lf 12819161239) (lf 12819161239)) (node (lf 12618104422855913029654) (lf 7674701295563557027852) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1711436586065756268) (lf 1153042463637340222) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11611185315) (lf 1144016568994218042) (lf 11611185315) (lf 11611185315)) (node (lf 175926021652512) (lf 1144013269855060020) (lf 175926021652512) (lf 175926021652512)) (node (lf 1153043565163184288) (lf 6789194534027151147028) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3293455))))) (node (node (node (node (node (lf 548875) (lf 3277077) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 112159246467148) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 9298239976024551850036) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 8191147083631627206676) (lf 811043) (lf 811043))) (node (node (lf 9597722763) (lf 3391811) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 1135043453861691399) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893214411) (lf 9372062995410194464846) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 1153018272367902752) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 139646433181724) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781587041621250719886) (lf 1130525565012131902) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 8117423173124600873008) (lf 974965) (lf 974965))) (node (node (lf 18143888236557) (lf 139646432673797) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974287270038) (lf 8855247898978539700270) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777865) (lf 8191237151226128269324) (lf 1777865) (lf 1777865)) (node (lf 141304224522429) (lf 8191345268403510935620) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597603) (lf 3244321) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 113255738097671) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963909) (lf 9371873833230728282170) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365787996358) (lf 8191345242015231868948) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 1080958476085461020) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 9372063008604333998182) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941709) (lf 8191210140623480274976) (lf 1941709) (lf 1941709))) (node (node (lf 10182728842672787832836) (lf 3375485) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 8486285994806401679404) (lf 3959840787) (lf 3959840787)) (node (lf 16174948559) (lf 8117234002149041668108) (lf 16174948559) (lf 16174948559)) (node (lf 8389599349) (lf 8560289146082511536176) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966595739) (lf 810743599364210734) (lf 14966595739) (lf 14966595739)) (node (lf 1531963) (lf 927837186790375470) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 1153009475066789902) (lf 68725718605901) (lf 68725718605901)) (lf 141304358953151))) (node (node (node (lf 1237127) (lf 3457325) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 131948912263173) (lf 11879653541) (lf 11879653541)) (node (lf 1035937878814244998) (lf 927853679464792140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016103) (lf 1153035863883120662) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961593105863934074886) (lf 3440987) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637770711055) (lf 927840484519739420) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 936830092997951508) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 8560081973902582349860) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 94567060045852) (lf 2214797333) (lf 2214797333)) (node (lf 11363716796102272647188) (lf 9297996777246626889772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728707) (lf 8191075021639542636556) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 891817192441036862) (lf 2039929) (lf 2039929))) (node (node (lf 14966841487) (lf 1144009971790233646) (lf 14966841487) (lf 14966841487)) (node (lf 139100906021037) (lf 9372026949020989390894) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587343) (lf 7674728318260832927758) (lf 17114587343) (lf 17114587343)) (lf 1157564759124410608))) (node (node (node (lf 1646727) (lf 3326265) (lf 1646727) (lf 1646727)) (node (lf 11745468587) (lf 1080990363332509798) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 9298276018015710412876) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 8117450182627737239578) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 3506535) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 112156226453532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 140754334122032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225344864161882050265136) (lf 1153025969352065062) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7969822190145161576596) (lf 8926216220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 1116987273641672748) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960776175764) (lf 8117360102938608271372) (lf 120960776175764) (lf 120960776175764)) (node (lf 1121531562716496056) (lf 140752253845596) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3422855203) (lf 918836583665713157) (lf 3422855203) (lf 3422855203)) (node (lf 140200551866543) (lf 9371864822732938641460) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832836769) (lf 6493974571253223391252) (lf 14832836769) (lf 14832836769)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 1080976069681348684) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 7600977394952135344186) (lf 13624729795) (lf 13624729795)) (node (lf 15839592644) (lf 8117396136133673811988) (lf 15839592644) (lf 15839592644))) (node (node (lf 10403045515) (lf 3260741) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 1144050653854679160) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 1135033558256894042) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 8117396142730743578656) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1144040757645852700) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 999920070199853148) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7674728336952530599984) (lf 974947) (lf 974947))) (node (node (lf 51129237069837) (lf 783720902088310828) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 7600896323561772761134) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 8191345237617185357836) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606779068) (lf 1153040265822011472) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 1035941170838618119) (lf 3825541159) (lf 3825541159)) (node (lf 5302198343) (lf 1135009369000984634) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 6493974572352735019030) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 3293521) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 810743593928343580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 9372081028500401651824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 8191246169420499304480) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147925139) (lf 3473789) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 9371729710346070769708) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 6051207673089068548108) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523817079) (lf 1044938479991849016) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819112079) (lf 927837189676056622) (lf 12819112079) (lf 12819112079)) (node (lf 11585104749883086422042) (lf 9298086850338686091310) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1567303803656044572) (lf 1153012773601722382) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 9445881521099733975230))) (node (node (node (lf 335879) (lf 3457327) (lf 335879) (lf 335879)) (node (lf 15637815465) (lf 136348368306266) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 9298086866831360507980) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 846764701210902554) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3178845) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 1116991671687872540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 103364831240224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 8191210142822503530532) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 98964972404764) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740181) (lf 8855355984270085161004) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352149) (lf 7674584201973245181964) (lf 14564352149) (lf 14564352149)) (node (lf 13872496543863466033208) (lf 140750240579646) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999903581619568782) (lf 98962086723589) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 138551150198956) (lf 7527109350565335220276) (lf 138551150198956) (lf 138551150198956)) (node (lf 14967087321) (lf 1153040261392826382) (lf 14967087321) (lf 14967087321)) (lf 3227907))) (node (node (node (lf 1646725) (lf 3473723) (lf 1646725) (lf 1646725)) (node (lf 11745452195) (lf 1144040757645852677) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 1080977167783510094) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 846766900636844064) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 3342697) (lf 10805715087) (lf 10805715087)) (node (lf 26941189365801) (lf 1135019264605519900) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609573945547) (lf 107764756799556) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419363537) (lf 7674674293757002055728) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 32437539397643) (lf 126450682527751) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819308695) (lf 9150620983040286703660) (lf 12819308695) (lf 12819308695)) (node (lf 6376071191) (lf 7674674273965792755724) (lf 6376071191) (lf 6376071191)) (node (lf 1007707) (lf 8191246185913173721150) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1116994970222804997) (lf 11476983971) (lf 11476983971)) (node (lf 2089151) (lf 9150512901047276126260) (lf 2089151) (lf 2089151)) (node (lf 17248755921) (lf 7674566191972782178324) (lf 17248755921) (lf 17248755921)) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 1135019264605519877) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 9150503897146556252218) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 140750106034196) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3342663) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 1144052852877934716) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 1144046255204073562) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 936852087324147744) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 1135043453861691420) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418129) (lf 1152999579327774732) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 8191246178216592326704) (lf 811059) (lf 811059))) (node (node (lf 51129237020685) (lf 1035922481221517356) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639513) (lf 9297996778346138517550) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 6493920524759159963662) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826438225983) (lf 8560289170271767347292) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1351813) (lf 3211559) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 1135020364855738446) (lf 7046766629) (lf 7046766629)) (node (lf 6912794691) (lf 9298194943326812946490) (lf 6912794691) (lf 6912794691)) (node (lf 66527500755017) (lf 1153009475603660822) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 95663551791132) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 792710508485935116) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 8191327234213792120864) (lf 7584211023) (lf 7584211023))) (node (node (lf 1252013892092182534) (lf 3383707) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12550824099) (lf 8855247897879028072492) (lf 12550824099) (lf 12550824099)) (node (lf 16174948497) (lf 8117261023746805940236) (lf 16174948497) (lf 16174948497)) (node (lf 1040503) (lf 8117423177522647384120) (lf 1040503) (lf 1040503))) (node (node (lf 12819062935) (lf 95666572050478) (lf 12819062935) (lf 12819062935)) (node (lf 103916399583387) (lf 1116988373153300526) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 8560081961807954444302) (lf 16980353229) (lf 16980353229)) (lf 17249067261))) (node (node (node (lf 335889) (lf 3391797) (lf 335889) (lf 335889)) (node (lf 3020251171) (lf 138547391594586) (lf 3020251171) (lf 3020251171)) (node (lf 5973286981) (lf 1117004865827717196) (lf 5973286981) (lf 5973286981)) (node (lf 16175145129) (lf 8117360110635189665818) (lf 16175145129) (lf 16175145129))) (node (node (lf 1187857) (lf 3342685) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 927843783054671900) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 936839988602601510) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 6789194543922755797030) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 112159112134684) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447589) (lf 927836087278747692) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836805) (lf 8117315066942334484492) (lf 14832836805) (lf 14832836805)) (node (lf 136905775325369) (lf 972886383780364358) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214830105) (lf 1080962875541815348) (lf 2214830105) (lf 2214830105)) (node (lf 8523341883) (lf 8855274923874838855732) (lf 8523341883) (lf 8523341883)) (node (lf 14967054545) (lf 5903633724897170210836) (lf 14967054545) (lf 14967054545)) (lf 3416479))) (node (node (node (lf 1384601) (lf 3277119) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 1135039056419192944) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 8855473096552094679118) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 846773497706709024) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3506539) (lf 11879456909) (lf 11879456909)) (node (lf 3288719377) (lf 1080977167783411740) (lf 3288719377) (lf 3288719377)) (node (lf 122609573945487) (lf 120958896332892) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419314353) (lf 8560118009296671146032) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 50031738707979) (lf 136347495137285) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577405079) (lf 9298239971626505338924) (lf 16577405079) (lf 16577405079)) (node (lf 12618104422856315781142) (lf 990895281510514700) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2056379) (lf 8191327250706466537534) (lf 2056379) (lf 2056379))) (node (node (lf 10773132748219717271556) (lf 1144016568389681157) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4228259873) (lf 1080962874132348980) (lf 4228259873) (lf 4228259873)) (node (lf 1153043565163249872) (lf 8560009907512451268628) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3211535)))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 1144026464464650316) (lf 11745419427) (lf 11745419427)) (node (lf 13758931139) (lf 8486430117691059191866) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 8117450179329202356244) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 24740957921293) (lf 3408207) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 918828887084204060) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 9150666050922397696102) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 140750106132512) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 6862972516317008347180) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 6789068428839538032652) (lf 14027448525) (lf 14027448525)) (node (lf 2023603) (lf 8117540266714912718896) (lf 2023603) (lf 2023603))) (node (node (lf 10478164982626875768844) (lf 1135001673023848492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16711622837) (lf 8855355985369596788782) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 6493974567954688507918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14093884496544365527102))) (node (node (node (lf 188423) (lf 3326247) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 1144027564110495822) (lf 11342766245) (lf 11342766245)) (node (lf 127007486189767) (lf 9372026955618059157562) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960348811304) (lf 999902481436360726) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 43433863553039) (lf 3277145) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 1135002771930857500) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 103363623280654) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 1153043561135718432) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 3506559) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 837764094731173932) (lf 31339638464533) (lf 31339638464533)) (node (lf 680003) (lf 846764700271378444) (lf 680003) (lf 680003)) (node (lf 2040055) (lf 8117504242315940200504) (lf 2040055) (lf 2040055))) (node (node (lf 14966841499) (lf 1135002771930857477) (lf 14966841499) (lf 14966841499)) (node (lf 9224218816401005428890) (lf 9298194936729743179822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604059) (lf 140750105985038) (lf 8523604059) (lf 8523604059)) (lf 141304224751857))) (node (node (node (lf 79791760605869320014184452) (lf 3211577) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 139646903238746) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 9371981929517390020684) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803241) (lf 999902481704796186) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957263) (lf 3359079) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 1116994970222805020) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 936845487771353136) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 8560118003799113007142) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877013) (lf 113258623778844) (lf 14563877013) (lf 14563877013)) (node (lf 846777897163571364) (lf 9298086849239174463532) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120960776290500) (lf 7231916387398939181068) (lf 120960776290500) (lf 120960776290500)) (node (lf 136904835801273) (lf 140751448539216) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319057) (lf 1144013269854748677) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 918833286070501428) (lf 12819325103) (lf 12819325103)) (node (lf 14966988961) (lf 6789095454835348815892) (lf 14966988961) (lf 14966988961)) (lf 3178761))) (node (node (node (lf 1138699) (lf 3440961) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1144046255204073479) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 9150666037728258162766) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 7969786161343779700768) (lf 1941707) (lf 1941707))) (node (node (lf 14027202705) (lf 3408241) (lf 14027202705) (lf 14027202705)) (node (lf 7583703081) (lf 126450683035676) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 17181409403) (lf 122609439662223) (lf 122609439662223)) (node (lf 8892402629997261095088) (lf 999902483181191216) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627475) (lf 138546786828293) (lf 12550627475) (lf 12550627475)) (node (lf 16577454231) (lf 9372080991117006307372) (lf 16577454231) (lf 16577454231)) (node (lf 1777753) (lf 8117423153333391573004) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756252) (lf 8560289153779092930622) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12148056227) (lf 927853678659469317) (lf 12148056227) (lf 12148056227)) (node (lf 175926021586976) (lf 8855473082258443518004) (lf 175926021586976) (lf 175926021586976)) (node (lf 1153043564894748832) (lf 846773496901402644) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p39687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea41fd48cb8e6e16fc29e859d11962374438893f075a19c43d05119860e445e36682e6a22b050c0a88576a2270eb488585a2a2231044205855ea21f1a643c0510d86720cdc84650998eea1b5c84c510b90e6221446651098eea1d0436787aca08b1dcc82248b5923a22d2883c8dd1149441635a85bf0e6e424a881c165049a440607f807c9fff1dc40b985a91ffd43fe442887291cb241447250fd85e20b3a49ac93510d21e6e3b6879b0e260ea287dcfef124d43e637282ed05c543d633e867b21e943de33e867b0b9643d61f78f9ca09f180c82750f38e6a1aec3cc50f188721862840d001210143be19b8fd50abd43b67cd90eb849a0e92874c3131acd439e17883fea1cb121c26550e388da01f2870c823102b248c40a5035a06a017a430c399104e245443050df92721e6286ec24b0cc1219646d8864a1b714f42bb50d9827201f23eec7dd1085435e35086faa1ab411c3cc50d38d6a1e62868c6cd0e0123d647a8678a19f1b243d549298ed61cdc3ce47d78fae24a2866c0a51b1d432e28886e8a08f16ac3b7893512721f743eb8927118a411c3348780a10b09c484250c983120ffa863c169216141ae3b7847d0d2e41aa862c2710d19430e846868ca1831ddc13883e70dae1ecc38f83c0a17f034c28450bd8856132a461c76f2002230c84050a3a14622d285dc26b209140163bb827107ce1b5c1dc871f0f65230e46187990fba1c1c80250b9926e230a840c76f0b3e167433790808f3f1db43cf50b78d821e7a85ac929125621f2800c76b126a24e43ee87d7124e23148004fc18eee3f02859c277030241fe1f0907ea0931ddc1989048a1631ddc19883e1077542be2a38549005142b60668310862f093c1884313862e01cc18950ab8eee0f8c7ce50a98eee0f8c3d950a791861f7447e86e8a14b1b2c34650a3923a24ea850c48f091a00a284fd057213b1db439a86bb0f351876301861ca137121c837509987ce1eb284bc3ed0f594256122823f0c21424e7d8879891e31f744788678a1231e0c33c8927126e23c23ecc7d91195421619881690eee42127f0c6970b4e1dee2e0876d21221dec49387dd118624d47f050918b821204360876d0e0e1c2c3cc8feb0b35423e49588c4a11b122c24480289fd73fac462508b812e104c08d8028a11312c4176809b055d0b5616a8318a10f0bec372508587ca0f02841d055127542063888798a0ff1ddc19883c0a0fb1cdc2e18798a0f724bc44dc905113541e634a851108f2029425850778a1e142283ac6e520e724a449588fe8f971f2c3fa80c2a0e33e9c47e50518d2a4144372884d126e23f2837c6af203941b623e876d20d724e43eb88c5126a1f7449385a70ef61c2c2cd50698d6a419e3b6879aa0cb0bec37450638d4a1842830ceab1c3a06446c1505f81a6417613883e505cd416e13882e6a0b31aa480e5057a07224d2428c7dd124e1df23edc7db10a141363b6904ca0ab2474471505384be0b2a828c25505e60b2a479c8f30cf1413e21c861ca09b09541ec82f10f4240dc165504b8cf2232448288f4a0930f841dc4fe59fca1e82823c76f0b56166c385877e8f331db43cc50458b6a1e2a821c59b0962226644c88c2a08324d444cc937113140fe0b283a4a07b097c17c82caa077230c81cc937124d213e482884ea06f213c482893ca06b23ec3f24117866a1c9408b8386a067102c22240b380660a7c0595031900605f6492882482f705f4001817aa05f044c0888724a05b0cb41dc502b86560e1a814c03506560cd40994fa18e8a3e82813c03502ba01f2812c04b081e121c22150238092099c134822689f713ec2078442a03f407c8108449088e13cc20584caa043118423184caa03f13ec7cf501d8eee09ac346501b8da2121c34650198092090c03e5017821e04ca80ac10f02ba04ca809c04b08ce01f2806c033201940463ba87410e49403e1529008a01b043c1ad8132a0171abc1565009806602ca417c925105d22564918894a00f14b403e5005924e1e0a801c76b10d221c43ee87d9124e232c800c59d0b3e1c2c33487829fff0ebc38c85a09ffb1dcc352878c9ff711c403e4ff99fea1e0c7fbc9270fba21a448583a90cea1c6a7fac6650cd61c6c1d4890f123a21b27f9cfc50cee12ca7f8c6d90a193fbe49b88689fdb06d41c64feb8fae24e27a2cf451aea127c7a44fc58d363f127f4c207055d3f9e3b683db0d86097c3cf8fe59f960eb27f1c32d06c93f863b686c109021e64388859a9fbf09641d64fdd92820ffc441c7db11053f6e23587609fb30cc43924fd78f0219ac1d44fd5884200a27e9c2071fa310ac30a4fcf8e561a643be4fcd8eee0cc41dc4fc78eda3f32435c76d1f8e1f744938fbf10d61f5c49c8fcd8f3a1e7c38386630ef93efe1d5870d1f7d3f2e49c8fc9925621aa7e3c76d10d224d41d587130f393f16052828a9f870c7c1d44fc1866209c41dc4fbf875a19ac3be4fbd88da19827ddc76d118623143ee87d7124e24e43bd86630f313ee6317874c9f6f1fd449188a69f6b1db43ce89390fae231423e869b1f661c542cd4fb38eda1b0c12a879b1f6319e449c88f3925623ca7d7c7270d2e1df27d6c72907261d3a7d5c2f10d860f641fd879b1f5321ec7d3c93712693e963ec893e9f4702940cd4fa18da608943164f9f881e112a7cec7430f653e6e03880770635) (ReplayFast.packedGroup 6 0x93c330501f8e761b543d54fff916a15d27fcc25511d9141634185049feb102c2234fdf91e623827ebc33921dd3f0e3b891129f7f1db48824fab8ede410a7d2c76b1ff124de3b58fd6925714d489c492588fa3ffa465c7711195248e17990508ccf199c7fa491d8ed63efa48dc76d1f55245639c90f092271b0c82649118d2241b2485c04b203d24163018fa492071dd484b48fb8326464a47cc7711f8523de301914091eb093489348ef8eda40e246fc7711fbd23763b5910e875b1dc41d64125805a049230cc6030c3107d601781f483ef00bc0fb44198062106220dc031083502ae01580aa814f00ac05340a9805602a2056c02b015904de01f8136825300b409440c1807a0302062c03d0189032601e80c8818f00f4063421180820842109c0410425083e020820e842b010410a412b805a04aa20ec0310839049e01681268877010c21d479d8eda1e7230dc6030c3510264958408908b24ac42247e9926e1fa2459c93711bd22b649b88b28fa323ec3e8488f91f6223a41dc8fb10751fc647d87f08ff723ec3fd488d91f622b2194c91506511f3e48a87ce910b24544464839922a20e2407c915101d201648a880490bb221442e484b910a212a410c885104122e646e88b8913b237444e481f91ba207a476c90511e9236e482890291af247448d4859923a216243cc87911ad224e43c889291a321e447748c190f22302458c8791161225e43c88969117236c476483d91b620f2419c8db10651f3649287cc910f24944684853924a222a40bc925102d1f2649187c8906b248c41a471b92261c6a420c9110e351fa6485871a8cf323e433c47e791ee19e2204c88708110ca6429832884cb2104132405f8fd2017a3f0c7e700bd1f7e3f0805e8fab1f7c02f400b8faa002a3e8c7d100151f4e3e9800a8f9f1f3c00547cd8f9a002a7f2c3db0d861db40b9825f1fc9231649c892b118a168a85bc76d216d0ea63b883a887571dc41d543af8ee20eba3c1c76b0f051e063b587809f5f1dac7d747a18eda1e822cfc76f0b3d168e3b785a28b371dbc2cd459d8ede16722d0c76f0b41468602591a0a3031a8c8c0517f8eea45fa8a9c77522a54636290918ca3071a848c1511984ce4462867c775219d02ce07b80b2a067012c819505f8db2417a83ec6c120f940b63bb902c89f7012c27d5015806a405280bc035202d40360ae900ca34f022480742278092089a223c04b088d112e025844a888b012c22244438096110a224c04b08913e7e0258f9e8f5f1dd43d747ad8eea1eb23d8c7750f611eae3ba87aa8f671dd43d94f9d8eea3e721e0c77707811e3e3b9878e817300cc05c40b5806602d2099c0350265035602280d4816f00cc05b40bb806602ea104c03704110ee63bb83b887771ddc1dd43bd8eee0ef21dfc777077d3f3e3b58fce8f231dcc3c8478d8ee61e323c5c7730f1546763b5919ca3331dac8cc51458d3a45128b2c6a322c91f263e4800a8127024c34651a5a34a0be417d8b2ca34b2f141788b76a347111c20887249177052c01888ba9f4b1aec30d48a58eda1b0427587a11f4a22928d0c40f0889467e1129172a33b1dbc3b88c2ea337194c3b051998ede1db464e5181861e4602773cdc5057e3b9a8c5c3a323153f6e7ed860ea32f1b0c35d8bbea32b44f43004e199afe38640c88ea4a27b164489e5193830a064469b51918b2617fa8c7c5510e49463636584870a11462e1d0807ca31346240c981951a51462671381911b1d461e6a08ded032e3a928c2c601034e17da8c1c6cb0a421c022c6c58d0ec14606365852b0e01459e39f83a302720e1a439c873110a459a428c76b10a145ee2d28868926b1dac49a4869806a00e48bd47dd8fba21a23bec76b0ef945fe39d9152a1331cec84c517d87ae3d3a423c905108d45ee2c48566a2f31b2c37e51778d96149c28551759f520ff23bfc76b0efd3f0e12f8fc2a2e7192c39e914e85230a44346517184160bb4165516f8d96149c380516d8c961b1c37e50398a7a16fc2ce49358efa40e449a48a3920a228a727c5bf0f3134d669a8d3f0316393a69ac185032234d2428c85110d1427e3b5909f0ef945ae01c9144a2d30c7c1a15167928242728b2c033006e0c1c13382aea2930bc48a451638d0a1c028b0c77104be0ea4167884f10dd457e1e682b2a2bb00d401b915b8656456a426c9371099456e1cf83628fdb1fb402f51598d9a455e13883df05d54556034806d0621454e36487aca2a31a14157514f8d8e18a28a6cfef10f5452e36585270df5452612a82ca91c716243b048a191c62474450514786620e128a2c6530c1d450e2c485628f9700f43e540c3807a030a8a0c6bb0c311f8e48a87e300bd20ae45881db10f220aa45fc51b117e017a89fc15700f9202e491880aa27b164c03e513b91ca2322893c161224d2436495890d0e3544c60ed9131101d22ee89d81271176200e4928802a277115c2c247eda2561f820bec17d0fd944e62c99134a26f011c024838c921f2474487871aa26b14dc03e48579256215a45ec915117944ce41187f592461fd2898c915104d44be2df85c318e544b6454912b924a1fb2894c163224f03ec03e512581fa01f2891c5890ec9448602f81f5105e1f8242dc8e510b5447e2d984d0917f1f8c48a88aa8fcb017c3f288fb117e1612418c91510614476079807ca237)) (q (ReplayFast.packedGroup 6 0x2afc352935515761f0c822535592222afc9a8c6a526a241129a9c6b507ae4aea9a8c70d0e0e1edc3e08ac1157a1ad43948aaf0b6a1e441e283c915622a649a7c3d704b24ada488c911156d4d3621c907d0b8624f49a5c8a309cd24463938abd12222aec3e2869d0ca6238c8a58ac11fc22ad2488c727157a16243958aaf12222b043dd924692231c1c35a85bf12214d263ec89310f014d1e8a683faa68b1dd43a192d2920f2274483534384b20ea29a0c25915314cfe31782ed0dc94cf62159144a67718bc89c53398e8a1c92988c7b7208947de391931123ee0efa99bc51f21c93f4e3578fd2a66b107c20a533388561a9c30a835d0ac94cc61ae8566a65f1a4499585a50b5616b43be87270e562e145ce842b0d4e185401b81ff136e2edc2c4855f0ace1524996c131211a4c8290ec42b0d4e4874592532b8d221e02994c2070d520ab2956d2ad12754c9e2158ab2a64b3e9c833491192221e62991c84b12114c8635384cb09a6183c07c865b0cb201f298fc71d0ecd4c7639f839f20554c6e7d38798a63341c43cc531788561592915c6a9245549de2238443204a49da3abc75f0eae0dcc3145315890e1b6497a53138da60b8a26ac1050251133633d8683099d132626a867f099912f626484bd0d1920ae074882b0a314c4619b8275077d4bce2278407024e4bcc20c530f83fa4c363548610a61700ac07287d4a6131a0434584d0a60f064409353058eb60e92285c107030a049a282c5050a154c0e36787b2a6031d0c1f787aea4cf01dc93352ff826e002410752fd863209341278768a5f7119c22452f98e3a158297bc67b0d06134297ac6af24814bce4498808a5e321ec1fe5121805e18cc89052ef906a083a976c75f0cc11f2e04287caa5671a4495952eb8d224ba6395877ca5cf0cac95752e58e861edc3d752e38e8a1b4c1128628a5c3100c37292df91b6220296ec6ad0f214b6e25c84c50d190e2e11a802f007e050c81a438387161c7c1c152d98a9a1c9296bc4f501a9046608c8724a5ab041409352d386561c921aac35502654b461bb836b0e494b3e1bd8724a59b49a409352cb820e062c09352c98ff62362963c089016920b641a882ca58b020406180a9258744ac3fb52c1866a00a2062c08101894a6694c87f8a57f05e440a87ea8f373e9c7f7879aa57b21f443d8fc91f4e1e6a95dc771257223b4437893d0f354ae63878717256f419c95acfcb07514ace83a8782a563428493b52af8e7e0e12871c03921c54ab646b874ca55716fc8ff52a9a15e158a953c66320cd4a9638983a8a547042409b52a181ba036c73e529f82ba0d641d2529d810a030a94dc0e901be367a94cc80f026d4a5e3a2862ca52b16fc7f248af911622ba949c1e304254a4641987e0a51f1f844458642a51b1cc4393874d123e246447287d70c32198c3be528b8b6617e2944c735213a420c47b528784be0b3a7fac4611fe94a1646b893aa50710b42be51c5863a4712940d0570f0149fe1989264a4fb415c3bf527b824a49e6401880ca4ef1b44346527581da02ea939c6c30f4149c61e2832d0f1a1a041df526f86620e1a936c7270efd49ae19883e324aa495a934c7f1100d499e0388318a4cb0f7c13883c0a4c711f42595261a172206a92fc72f0f39497635683c70f19496e112838ca4b31a5c3c052578e860f8c3d652558d0a0f02929c25f1f8549461e2878ca49f07cc1a4524d8d5a1e32923c73f248d48ee397923aa4971b0c3cf49038e861b5c48152498e62243a923c39f0ec9491613382b0a487099c173524184ce1a32914c6972451238e39d88e2a47f120436284eca47b4284346523b8f06415c3ce52398e5648d291bc73b0f5d48d634c8782977b1b0c5de523382e6232a918c72b0f0548be20b84b2a45b1a6414250f18d2e43c2840c72b1f764202915c2070c2148a634c8b4ea44f0cb41dd5225a0021e727fcc6c51ff1488e13b83bca44318bc314521f890211f4625521d840e185290dc72b0efd486646b874ea42f1fa449352158fc61fe2909c62f0c21484620f855e9d6f17d42f78eb6a41f0a9c346520d840e482e3548614a4130f143c852078db21a32902c8d710d9480e13583b8a4030cb439251ff8e5e1c9c8f551fd8fae1e0a8fdc26b205947e613a91f784ee42ba8fac08b201147ce3239138a3e31d0436787aaa3df05a41e051ed8d321df28f5cfbb0b3619a4337878320ae1e628f4cfa70b3619bc3cc51e78afe10b42ba51e58c5e10b431351e38afe1d2a8f0d0570ef9477e3698626a3bb102c22146518b2219443b051dba05e0d3c09951d98fb224fc87951d7a11e166a8eac4191126017a75cc6a50f153ace45989169c6f3ae475985711c6d3f6e32c8fda884f1a9c213860ea3a7243449c51d18d4a183a8e7c7d71231473623c904ca397147c8e4c5b30bed471e29485fea38b09ac1df51c384a219828e0c5b50ac146fe2ba88b5118d46f60ae8132a37709c41dc51b9a1e2167a8dbc31f075546d68178132a36716cc30051b18f9a1fda8d7c51f090e46b635385b3217946ae35390bca353147c2438502a3271cec3d551418d2e1e0a89cc6a70856183a893d03b0efd444e3529044a21f1c9c882c6970b4e4244878d03b0f0543be45188c8a12f1aac2dc878aa12314f42d3906d88fa166a828c5c70f5541363b5825f2121410e240859aa073) (q (ReplayFast.packedGroup 6 0x36bc66191a300f6119c4dec6132736219e354860e80a30434099404f808236bc0218dcb19860144027815702b24e746dd8dcf0c421d246ea404f80a2013c0208daf0086372c0238cc306fa0e041bd8373022e468c3928dbb0c42188c10e82230a8e375422187491b9e153c1b185c9006e01f485085290a110146028804f008236bc0218dcb008e330c1be838106f637148d18225221226f2028c04f008236bc0218dcb19864e8a027c0411b5e4e840218dcb08ce37542328dcf06760134028804f0e920e6443388c10b094e8e023838106f60dcc3b1862123454e861b98dbaa73f01046d780431b9618841128dd50e9226f654683d913794e7603c844708224b3e1c092cea73707ac104539781ee40229c9c3310e8a0e1a9c7c33704ea0ee29c2c15b026542f630a824b0c1d407e0af90168ea71d4c3924fd7808e01140e941c7a70a2b047cb8abf0e6e071c80f8abb12220cc41f08ab70a7a16fc88291eb156616942988fd7078209ac13b93092012077c07681ce9faf407c55d89110b7e441455986a10e6e14f48f585a502d242f423b84870b463f5c55a53898052107c265536f8a7a168a90cd21912754c16128816126094c6e98d8916a3ef1b1c32586fa90331fec40c4fb9a37a158a54cc69f24a1071e0e385cb15811c1639f8386838f071c38285bb0b922ad455b84810a7a3ee454c91c582d244362d18fd78fb224fc83e4a998a7a3e5c55f87370eda24443cc937d19fa24ec34c890f238a2a627dccf97157e1cdc488910515663e5c55f901f1576244429885b31f722a6434c937c9f73407c55d86a108563f444a4c2a50991071e39b87050b76407c55d89111292252c3cc893b1272235c84787d71f2e17243e285d30bb22afc55a8ab7157a4414240853d23da2acc2d18a9902d2071c9b78aaf07263ee489c41c784d647dc1de83bf038e3f5c88680af01311c1680f8abb27121ef43828ac0a7131c1456083e90b9a442455a86bd15711c1636085c915691c0e382867b0e054e1680f93711575495e35085310df524563018914a03f2adc92b901f270a2b0436a85bd156940ee81d85a0a4af407c2dd9256a03f407c38e938515824e5c9ce89272172407c391853b270a2b044a4894b0902168c0b491f927254c9e3c1903b2085495e80f871d270a42a4560501f9f2e2afc55b93851582244480f8ab9264e441455993892676495a9c4d38515821adc55a85c707c64e3a993c6cf0e8216ec8545257a70a2b0480f8ab90d9e495c80f8ab912222adc7cb8abf220a2acc9c48ab5273616cc34885d9273a24bc46d93270abd4e767cb8abf0d2224443be539ba70a2b049bbc74126ed4e269c28ac1203e2ae43678f97157e2444243906f15324dfe8f69073210d407e7cb8abf203e2af49c28ac10b964e6c9c486310d66180c9bf8914a7374e143a18ac0a7331e0c8e7874aa72f2ad49cac6d50b8e42a2828c6d50f76414280fd38515821eec80f539387c60f0280fcab7203e3e5c55f869112221df49c28ac10e7614f43bb92010e764e4c2d285890eca158480a926aa727249c85c859d02d249aa9c8c7431fb13a2e73e8ea107e63a2a9c7c6b10d661ecc3a08ab8a71b22cc493538b925e236c3715389956a1b548545385956e3e5c55f869112224e143be538788561a9c99b53858d6a249c9c1cfa71c9f1cdc72753818e7e3f62993c6e30a224c9a9bfc69112224dec470537da3c21e629bdc7d70ef94de635585b90f214dde1f193029fb31ddc7ec5375a1fe250483353738b7e2ada9b8c6c90f7a495a9b7c91107864db68f68a98a6d73e5c55f5369a0ce19c41d44f979f2e2ada9b3c74d26cb235c480536385f60a129a0c39322d13e5e352935f268218bc9968abd22261edc56087c315763e5c55886a526ca0cc43b9863115721d1439283d326c62a6417d86950c2207cc35a872f12221e1c1e28aaf07264d9c43e88ff123224e420186e90e9e1e640ea850f0afe16ec2fc53678a760cc48478845050a094c33b83c102d216fc2d15365a2261f0c55d936315320bec9968abd0f6e2b047cb8ab10d4a1ad439790671282220c2da8791078a0fec1c98aaea6c73e5c55893618d4a4d829a0d32d157a444c3db8ac10f862aec7cb8ab10d4a1ad49a0908715324d861e3935ea10f1a5484353418e5e23f47d38e4e9f2f1a9488987b715824cb455e872f0f862aec35a83d720ce24e47e4893b11ae24f446d89111f2e18bc3a68393155e4d849a0935f8b6a1e429a0d35f07924d029b0d1130f862aec3db8ac10d6a19a423e86e515660bec2db8a9907921e427cbd1130f6e2b049968abd0e5e1f0c55d86b507ae419c49c8fc926c219dc240847d156a2acc28f85b70f220ea41d6831f0b32165c2e48aaf1f223e5c1e486e106263c8a9b0d1130f6e2b049968abd0e5e1f0c55d86b507ae419c49c8fc91276216448885b50f224d7c12c8a9907922abc1c9831f068607cc308535f87ae4d4c1d48695063e2a641e48aaea6bb1a7c822535b8c8a1b1c37d535991e2210a9aad28520cd4d461c9831f121a24643a651c783be471a80fc5bb0b7e16f4560901f15694cb63e09112922325244a5891115661a9c9a88abf0e4e1cac55e8aaf0b1216cc215855f0c2a159c2a481ff26594d469aa935115754d564888ab326aa2afc9abc7c3212d4d564888ab30e4e4cf455e49119222) (ReplayFast.packedGroup 6 0x61c1ff54bb8e5e1c9c43e887b0fae3e9c953877ca973110428154538d72514aa5bc22303e152d60fd81f0a96707542fc50078a66401aa58d2ad0c491eb63dd873b0f5943e636992e3044a18bc87c5495924e19c4a4a54af84d63f32a56c2670d461a32a55cfa125c652a62338442a94f1b0c17c8fdd0f3d46e623e85a723715296179825526b20a229b3d3670dc94f1e00f8269278d47868f09066a26b14d489a54a3a5d243ec47c5343863e4d0a890c63522413ec63b68fb0a797051c9e553f3889e4fca409c14310254f1603293c4a79b051c9e651a38096468a7d5c47d1f5551a606c9468a8af1a44a2b54538d22514a964c085259150e63979438a7f303849fc534d8d824d328eec46923b94ae633692b892471ae4491541d88be5072892c04722494f9e06f93e6a7e311849f840ab81be02aa983c147260d4b1606c92c4a5db094497651c78b92471a328c73d0ca13ade2ee8eb691c71eec47144098c0a1022a3cc46728f1517e238945ea88b0f14a22400f825e003a973c39f25cd245635e8914a6b71a749ad40c581b20312950c0df25414a6e075929aa4531a4491449058e6a241247bc73511ed2ac60e38ab0a9431f0484b535d8f864d729f1c08727c5013e01e804ea76f03b49db49bd87de26f2981c7412605527e23091dca0671184819549d8db2034c1754fb18c063ec484e549b85f2525aa4cc3e31f994d063949340a92f0f549a393dea19f1cec86754959fde0ea2a49c655084d52461e4878ca2ff0f8c8bf548f8b82167a9bac3d702e64dd41d6548d9fd61e82a45c6630cd64adaa44c45b01d61f52a43c0f90175521623184f30891520e2aa8724a90301ec03a8318a8ff00fc0a287e2a8fb01ec03a83110d9a0c6aa3dc1e303e9024607880d50122024aa3cc621088951de33f8508a8eb041c0a59473831a049aa38c1510fc551be35186fea83b0544a0e546d81ee50ea7dbc0d9010213849f38fb70a3151ae342868b0a19130e07c84c3258d51a625292c4a8cf20e41075465900e04a2a31c0f301a950be07c942e9ff7093c7fd4095812e02543465461812e1242a2fc6f92071517636584870d421a32a2dc69708fa169c255512582aa4492867c7b9219d48063bb9200a8b311e4255545785f647b4a2ad0730dd1514e17c86e4a8a31c743b25299a53a042494c42e98fea202c0618003026d0b86174868505c1513e35c82cea89b1b5436b86cf1751512e30186b311e1512632392e2a88f1a943c85445a05a510e3408790a86f50dc265544183fa07c2a1fc5711eb550f607a943b81124022a1cc72726f950de3579009099150d60bc881510014f0608293c0a86704fc96a54318d3a1842a17c4c1016d204e1cc8813026d4e769ce8640a85b110c9f784468233046c08c542b8946065ca14c08128513f463538fd0a853036405454278d4e1842a12c1e3041d508e26b929ca7574eac05454218b92110aa0fc46500f950763a48584912f118c27a8442856b225c02f42ab85561a0415a52a9904a076a007c01d002e003c01192a889f3058c27c53398046089c19a9338a83705949fd54198316503aa0bc467088d505607a80b4a82703d480452c981be13842ca80c325921712a08c0e5093e02a2a07c083015150160a39404a79f094403e481390ca204a9e0c13f279e4f02a06c67f0a19502e06c849f09c24b12a04c08101b2030a37ec6530d3a1bf21bcc37906fe1c928bfc7b922fd501e2328442a80b04149e64371810e03b405a436986e20da439254038496404a9fcd12b10a64fe2a00c5191156229c44287f50832001c06153ff8a9e4b429fec6d50f614fee12883a4a7f312940ca8419000e02a29fbc00f002e01f29fac00d002a01f21a6c34d0e494fce021840723a94fc62058ff508864fbe3688628a7db0d648de450b828e142a9f5c11b03054fa61ac90148117022c046868ca7cf138406153e5858e03029cdc23f27354ef601693bc8157020424f80aaa73f1a8c9cf53e381da402227cc03301ea01f2278c4f109f21a329f0c6d50f654f7e1ea88f8a7bb1c9c3be53db87ae09643cd53d987924b72280c69d22950b6e27e85010d190b4e16982db0d190a360138441044d0a0e141866b05194f5e41e8212a26305040849131026d4f56224844b00ea008406a53d38456078c0fb53d184a2092430853cfa4f2049a048c09105a603529e6c1932797076c818812689ff118427f91dc9ff703fc7fd53c9810a03026b6cd6d07ea35d29e3c2ad056603dc05a53c5808a01841758318a78704fc9e0c105026d4efe46d88c8a77b40d49ddc807024d4ee601b803305654ede04380d4a76b40d441481da9177061408388baa76701cc03883a4a76301e403d83a4a75f17d42f5878aa75b036481a405182a601429d5c17d03b54ea63569044a74f3fbc42a53a5803a04ca9d1c0cd0a114e8612582aea73f0c3c380539d91161f824a7c94f12a201f28a6c05f112610726eacfc90755330e18386fc824304841918344937b1b542e68f9c8eaf45341ff46258d6a1cbc833404f807e013c6ce46238cf61a04173404f808601046e58daf1baa18843118625009e1d843ab8762809f330c0208daf0086372c6ea86250c42013c9ce8dcf06f6087496c89bca73b01046d783731b7637541be8dc522124e7a6eac04f008236bc023838106f6010c6e58ff50082)))) (q (q (ReplayFast.packedGroup 6 0x1b0423c92baac5b1b247ce562b87b25872b14c6bb1f61589e05c94d104ee41fa6e0c3eb01923702b12c20503fe089ab11c3eb2c43034c170471b8eda1c6a832c69520c9587e46b94c8ac3b1b0c833561b87d65322b0cc6c3250d453e3a2914e8a0f148428395fcac2f1ad434891e0ac2b3fac821561390da584a38dd2b90e36243c87f961392764da295cc675257158460e881cd011e0352861c0490eee1a84366927f04e2087c0bf90c2a4fb1b0c1ec927d20cd431636690c4ac1f1a648f054ad8d9a52b2b06c2410621582e3ba86d72189582617c92b2ac0f0c4c780560582e63f0ab01c74307de454aae4d5c9078158061db868c924b148449255ff8c8a1bfaafec6a10a4254baafdc521090e133aafcc3ef1f3957de1e394aea4f7041409f927aabeb0254aa955f386620f8c1e39202abe326f457b55ef90962332af6c6cf0c4d49063569240abd70be4a8353658d6618c43989364abd31a9430a55e585f25792af3c3932935579635c86e8abc700e401b861487e31b5c1f887b2a14f0be435c90a6a97f07f4a5f55e183d60abaaa8c69923da0bc412a9551125d002e458800aabbf180c35e848111d957763a28384abb70fac92d55d98c8a4b8a924c6032491217642e89328a0f4f8c28355d78136066aaeac15721d5574e12a82f12a515746073823b2769573e7f795c4ab9b147c2fc55cba0fe42c4ae4c26b07a154b6a9683aeaa171724a8555c78da2189aae2c6750e2e0ea2ae1c62f2b7d570609a820b071956f631795bca98f0884a6355bf8e7e0e7c3b343bd87820ef419683d0ab7b0e3c3b355bbaada3bcaadcc45d276944b6054845d225956de22e87e29a8b062c6a255b58c5e105c307550b8a3e542aad9c27107ca0ef2ad8c32d24c956be39e8626ab5b0f94a6d55ab808200f416854278c5e509aad4c47911d9473634b86c52399485636288ec90774a740a69214905320ec41455a58d665692a5ec25905f6237ca5e94e0ab4f18bc97155a58c62560c1f986e4ab470124025862ca5df083c41d881083d307a49779488ab430beca8bc6b32a2d567e0f981f0ab3b05a42ce559b96ca0bc45da5599885a1872acbc47d0961565612a9528aadb55b4783512da25a1462ac9d537157956467fa8502ab1f07ac113558d8d6618c4398861aab170f8c8fd5589a266076a9d5c08301c2061c9d5558781ca18ec8c34ea587e60fe4752527ba4f604daac2d22b17a940c681881daab0718c4398874cab0305a4a89c3312a2555fe31894529f9b0f8c7e6521588ba4852abec6b70dc955163019544aaf705cc64d47d3907a1f4aabcc333297d55de2889458aaeb087c973557382e655aaab8c3eb1d1955be0c283fcaadb0fd4740556b87aa097c1d655698b9242faab3c8e51229559612c9529014a237c1fb819aa1b3073c0e680cb21b1558e30186bd11d94fc6013842129b14d969b290868c574e6c3a293f10c5555863a2862aaabf423c7e4955d8b42556e33b83acaa9f1adcaa7555987d60732aabc0890305555699186e8aaa704640c15551908e0a22a84cefd2a1235daaa7c5110dc55536144819b103e2122aa5c25911be0bec4378fef108e21eca70819507fd552612182e09cbb061472e55478b4219cc48755458e72243a910c84f11b60b2c372820b2441550ea72820b293955064378fef109e21ec16583fb2a7f082c1c78384a68f097c17c9347075152d641987d2865f0cbca5a53e18b8e4f82a5ac269296954f633f868b056554562439514aa7712047e15539806e00cc15555378dae0fb47ce55358a1211dc4765533892e1ba2a98c51f2a5f121c268552d8e2e23b27e0c3d11f8154ae1e19504aa53029434d8288aa4f01dc0388310aa4b11e42594e139c2635dc0c88e98aa471a6c4765521849a0c42a8fc1971d3154762068490aa3709ac19683c3077d47ee1e191faaa3312042d150cb8d6e432aa8bc6310dc9545628f8508aa270f8c1e086852155544625d84c70d19543e23e85a0aa1b022c05a550b890e42faa84c0f7017553be3559336a88754145dd4e19a8860efa6eed4ef1bba064c70c55078d721b927eac6a70c1e3f54308550587be3f02a81c3e52985461e02f88b10a3138666ee818d1c95348e70c9187032606546914ddd9bba06246f354ef9d0238140c28e569de33bc4a778b78a73b11749ce55018486089aa7fd26721d553f607c943aa9f7143c26454f9916623f292dc22526253bc617d82f1178d3a363a2925a9cff3a341f983f51cfd025e04b808909a13a3677883f71d1953de1588371248553d6023804503a153ce07f831aa9e3326c2de8c86a9df0be459754ed990616f464b54eb992216f463e54e9a17a19843074fcd9f9a539e3428f9ca9cb1cc435986310c363acc3a654e38c5e421aa70c6950511425684a8fbd8c223ef430a54df8d520a64308861508da40e29b2d3650e95537617580f10635536e2e480d3039d3f560ff8fd4a9b3185485e8208a9af239430e54d5860e417a85fc6d9217d249624386a1231a4f8c268467988fa19e447690ff119224928ebce4f0a7a16fc8eb8938a9a735ec73094d1811202e2a67d08711e223f2a66c6a30e0145c636386ff22e2453aa65c32b03f652faa64c2250e8a4b8c1c2862f071e1d32a63c6d305c64cfc31454c58c5e1b92a61c271205953060668504a97f09bc10f81f0a97b) (q (ReplayFast.packedGroup 6 0x47b485a90e6ae931afc30c565f8ee2597aba3c0dd0fbd5d1634584caae87094c83f574184460cbab9fc1350af15cf69718adaae770f5c8f05739844a13f2b9bc5c3174d5cd635a872f125e24b449388db11ae3e9c372874d07e61892b99c0eb01ca0a228f4d0b923d122ae19488aaae631b043618b8ea4970f64925572f85da4a1ab96c25511e54a963cf879d0ce24a9227ec68b09fa0baab95c2ed05cd5706ae0857cae53097c90a572784d60f0c824572581d24ed2b91c5c90a0942de2e090b6ae4304d410588b7916e15f2b8fc6b50f3d5c760b485a2a79f4f3c8a051cd8b5a4732b8dd48101fe14e2ab3d56711915c66ab590fb27b95c5e36795f8ae2b010c020861cae271a8486254bba9760ff29ccc7310d2218c49cc57118d2256349c687828eaf237c1788756ae1f10b4105861cae1b1b042e08798a91b16fca4688eeae031204b80570b87d2172c3d752ad8e5e4ab4b2d57098d6e1ae45d85705925e236ca2957038a4e3e4a881c465088d3f6e17c90ca8dfb1a7432986fd23363f6c37d91030ec55bfe07d831aa79f41ccaf24c3987260fea61bc6970b5a1e0261ac42b099242f48034c338a621322614c471279d307e2d496fe982716a48eb4b41a0e25bf256dcc3726ba30cc61a85cb0b925c1461c8c29183e24f449d87370d6a120446d88d72e062d0456d8c12986b30dc9ae8c33185230d461c87370d6a393c49e893b11b6235c5a08c1308fa475c56dc5a915b530d661b8bd58f6e4c025a0cc3726ba30cca509379186a4cec8438b4107922f54b83c3930e521d32b82c5cb0b9230e483e8c1eae07172c2e48c39183e5c0636091d6adff1a6c0528faaadfb0bec86556fb8e6e434aa53c3d9294d3e6639f8766986f3e6461b52ff8b565b527ccd6fb1f3230e43de8c330f7630d434889bd183e1c9c614853d0b7a4bfc99356fb9f3230e4b7cc5cb26015bde06990bf1fe2149422355858b7e44127ccc7371f3216942d98c2918262b6c29e85bf08fa1a5c84891ff11921f6461a889b126224fc91890d31866451432984172b0a12cc0528b409f331cdcb7b8c1f0b9230a42df9387182641ac2d390d31f3230cc3e2910f18695bde61484810d824bfc8eb56f58e5e1e62b79c2f907fd5bc6317838f263d5bbe3db9096a5ff16ac56d5285a50a393a407c80f10724bfab76c08101815bae14f946cadd30f1c96e56e788fa1a6c05284b108aa498ab72c15b202d5b8e1fb8f3cadc31a8429886fe9a7b34f40cb8de8adbf121c29084caadbb02e4a688277077d5b6e0388132a40f09c490356d983e60a0a7f9c0a50d3a19143078611082e07cc7f956d7881e1242b6ac53d0b7a410ab69c16924c9498e2d49262a6633f442159330aadf55bc1a256d191b621bab67c5bd22095afe35096bead9b04149de56cb88fa23b2b64d063273618a2b63c89b28b543163bb90c4aa3f0644a8f53f18d4e4fc2affc69d2bfd59f639b967c8c3b1cd430e55fb8d4257ea920c773248152de19994b6a5db11cc97656c5a02601f40228504ad87191489c56c1828e4ef28c4d61101e207426a3d1891d7637d40cb8d46abdb1d04af656bf8a621c0233ac8c7119a243c87f8675075d5af62908502ad77143c26846658cca4ba2b5cc043007e15e2b5bc6a52bc55ad60698ff0ad67105c31791d0ad633f24b57c25f0751432e34990caad5b18bc661c6a30d9a330ab55c0cd02015aa628791aaad4f1ad437156a598f6191464055ff8d8e57fa953c919122e1f5c7d392a6ad4744e4215862f23c6157a91ec6cb24795a8628a84e6a96b00bca5a93d2a67f1b8cada84aea65348ac99f9328ad3f05cc1d5569d8c5e51baad4c6972b515a6e34184d2acd71dc4361825f11d921b6b35886cad33235cb09566f8ee659baa69c16929a55a5e29385c90bf95856b3f85c12c2953de13394f6a9231ab4a48568b8db25a2ab4ac6d924855a4e13386cd060e0b8ab48d0ff128221c43ec853d0b7e1e84b47c66f0b455a363188914ad17034c17256898d3e1f0c8b7568796ca05cc553568582e6543e2d4950eaa8f05ccaa35683874e0f2ab40c6c117d959fe36085c10f4159f636085c30f4159ee361967a853b099c172428f851e0a74346567b8d822ebab3cc5310bf94e26353908d271159de12a82f32a5159d61358310ace7548c49e47dd8fba5382b38d48b23c159be36c9240850f09541798286acdb0ea487d8782acd721641a156698d221e0ab33c4cb08e253a2b32c24d204d535e02380450391479623c86e323ca139a45bd4d7116d598e8a09661a0ae41f2a63c26f298d597e12f964aa4a30f14816868124a159763b882592a4711e4a9142818c62186213ec27d050223b2b2dc72f21a5596647796579fd6393ab2ac6b51c9d594e04a8182aa5b096434a952caca33f2c31255c78e8a571aa0ac08928294e9e9d38346a56f0f6c361825f256d593e06986d9217e1a2c173564d817a0baab25c6c508f223c290ac48124293ffe7ff893a85631a1415856498a1e13aab23c6c32871591634e860eac871a8c15752a7a54e1e0a9b4cfa71fde4da230ec6bb0c395896b128362a42f0c7c90b92e8ac83578c03e52c186664b02b1fc3d710d558f67b18f6d0e923cc2b1dd3db108558e61c9872f123558de34d962e9e6b39fc79a435186a21c92b1ad5c511e558ce7d38842ac6300dc01a8364ac5f) (ReplayFast.packedGroup 6 0x1f42dd953714762892becd7cd00fa16eca9b8a3b14bd5f5e3df878a944b170c5124a3b8b7e16f451d57d580265bdc33f95e2a3c7478c2b157d38f821e2ab18c32b2c615f362dd9537008a012cbe697d3147e3fc41f597ceafa716eca9b97cd0b7a298abe8c049008e1c8c38e838caf9f0124022868b0d060baabe6d7cd0b8616fc51457cd8096012402285bb0db251ac1f582eaaf97438c906831b2c831a7432a9640af9305fc19c9264a99f0b5c12094cea75b00ac01e93aca74b01cc03b93a520115f0e3b9877707994f5e2a78724a5df078c02b93d6826f4bbc09b505da256200c82e526981c2142c93497c2af8f041c9e557c58fbe44acbe1505da0ba02a2be1c187281d4ef60c2810727795f0612890e2af7f128ca1457bdab124f22bddc3d715b55ee61289026ad9b04fcb6647fd907a1ff2bdbc5a715e51f2e28c87cb114d5ed635d937caf675ecc62785ab188d5ece2d485ad18e54b0e96180a6af6320640bc57af832a05040ed57ad8106038c05357ab92321d2a056c4a301595ea607481da9fbb3f7484e57a7808a012417557a58dca41ce8399770af4706fc1df57a1a7ea4022a4bc393292d5e7e1228226af3b1ce430d579b8d661adc63e57998d664dfabcbd01724fd047609d811ca60f16243e3505d80064c1a6bec6cd1af937e65878b190c622c526a5c6cd20b934b66a58df9032a34b26a5c1931a95548607d9520a23b11bc88e4d4b832e352abcac69927b95e4e3e385feaf230f4482455c9ab920eeaa3bc67b28ed5e3e1e89504ae6b1aa43238610ae5b0bc417d89baadeb2394482569f8f824112955c53d25555a4634b87270c624e2c8a0465f8cba197c03e540d8cf65032b26c51f0a093e266e684e51f114e6639393989f1b3e4c7c684df1ba559268798adaabef11e49a6559f8d825bd2aafc6cf0e82568aa0fc48123ad42b685f90aca8071a44393973527b9490636982252ece49029f0c64b2b5d4f1e34c972c9afb1a8c18391190e0202f4b244d6f806e500a6aacd551afa0db46b752c5825200240fb50fd84aa43f27d8c69907b258741788255264a24f449c88470fae0a240ca8780995b1aa40fe93c69957082cacf4c93a362030a24dc4a9093623b263fc4a309c24b12630c3f71e9d30ee025941e980b0c7cb4f4b1184165932168c33124fe06e474642c985a219c416447af8f5e2c425e1c25907b62dd6361893494e71cdcb484a718d76096434d8fb08f5f29c461d8c9302e61ebc5398cab16ea21c43ec955a96eb0f5c1d691b70756237c3388c050e321c4c5ba93d90b4a419caaf893894e70f5c0b985ab2eaa4f8449390b91fde55723d7ccad07de1eba538c3e10f5e29c45888cad192629cc63f85c117861b0c1ec8c6116ea57dc65590470f3d31865388bc307c21ebc65683d91622324c5398c7f0ede09e412a82f106263bec66d853d0e6e59f4b0a893d0b5616a490a8cab18c21a3c1e2978f08565d94a6c566785e23c32539cb112cce41fc1358b7507c217245388bc30f5e32b4649831307b229cab33c5c907c21ebc6568a7117861b0c64981692cce32acbc6c5ab2cb1599e5388bc307c21ebc65683d9192657dc5ba831314e70bc42df8f0894e349fc588816907c21ebc6568c9314e629c4b338cab2bee5e3463f978f82d20f843d78cad19261704bc787d9127e1b04727578faa32324abc6d27f02fe09c41f0905f0b92527410f821921420c6c07f90beaccf16acb3388eeaf170f14a6157898b4e4502bc3c385036e0e22bc1c5cb26051ebe2e587930e861ebc3ec893125ca32ac9f08c930b562c42b33c7d912624f863c093e10efd43be24096d521de13b29f0c72b180a1a6434b8b751fa6318264fc6710f411ebe65697831876172c3b88cad27c231fc3d793030f661edc64f867b0d061ac436b8cab0c062f0c12f83d52f0e24bcad4966718c15e1e12f8c9f0c061dc4b338c610d2e56a43be886f0e1a5abab33c5b30856599c89c5783995a4f8463f978502d25e0c3d787b71956324c97f8b10af0b172ca8957838b764f846498c7f2a3314f4a8c55558d261ae417995552a515e0684e908312095dfe12c82fb2a5159b618f872b2cd95df63178914aef71c343be504f8e72413abbcc0bd09d95dde49e907caeeb088c94b5773a6863f2cb3e55cf84b24dd2aadc3d70b7e1cdc29e81730b465a44aad54cf81e20c627d2c695299d21463b8877d125e249cae797288e2b21441d744b58e2a1c2438787171f4912b625a866909595b469ef96d12bd5565e34b85a72b2d4ad61eb8935926a5dcc38692b4aee7419c3838934ae1f5ad4b87949caee31a443be576f8d32096443889310b5605cc3c1976d8e1a0ebabb5c7d9127e233487f976987ae4a92bb3c62d0c52103ca54486d863e23e4395886caecb0cdc13a83c0ae97022c05953258d86439cba5887b0e0e4c92930c47d24c15d8e2449712aec3108c2b252618b52167c9308fa2aebf0894a4e568f9f4e42e429e85bf2d1e393a827c6bd209d5d763c292130dc947ae29e85bf0e6e47aaa47c481291d5d6e21194d8aeb316b434b9230a653236c99457578d860f643d057558e321c44385967187ae5256a459671292a1df2ba9c037006a0d8a291c52327455d46640958d18f55af624396bca01709ac1e1900aa2a71ef48a950d78d92435aba7c5cb07e15d362e39536ae97))) (q (ReplayFast.packedGroup 6 0x129c13f8341113e47f44cf49ddad9e2922162d7e72d6e29dc34b84450e561dac362806900de275c2498539139a003403580d5006600dc01c8cd31da236a46a784a5228224bc49395a92cbe0b144f683e91d9913a634984450ed61cac274877c93b700cc01c8dc7094a344a274c5110d261b1423c806900de5f9c4eb84930a722734006806b01aa1114008806d125e249c45188db0dd21b8c31789db09d23304216964b2bda0ae41138daa93b714443498035006e0b0415d82bf2c96335c6818cc719a60db419f8cea93af26f44e6c4992fce29f4b5b8a9300d6271c22292eb125e236cbf4945293971cec82849a78e864e52222c49913c226f44e6800d00d201ac06a97e713ae269c17c806d063212644f0801300de172c4e58db923e23ca427284451e31272eb5b89dd0932278401a803300721eec4ed89cb0b66478a4e5c9cd2fce275c03589a705f201a403683192d6e27743488033007201bc4e585390a223c3c6b184a5279d451e29e85a0950b1d0c1f191468f731ee4b014a3b80d65cb417c898e93671e2c35683ca932f0cc41c646798ede19e2434c3db04be581224cd6b713662a1453b8a3b05f226cc9dc886913662a1453b8a3b0d861db40358069006600e4036827904aa1a5418a8f131ad6339452b96d311fe286424c88f290d321a44cb4a57806e00e4af186130d1e5312434c9b3150a29dc51d879300d601a401a806d06321f1c17c949710d2295c2e985bf1c0d525e4d98a8514ee28ec17c83d9292e06441ff887b2a733e9c39b9068a92f26cc4c0516b89463c3a4cbc9b3150a29dc51d879300d601a403683190f8e0be48b58997277327544cf516b8066356a5bac31f256d2a165ba8a3b136645ac542872f2d6e2774baf891aa2d728ec5ba9639150b1b6c4d996b72fe22a125bac9b314762dd48b596b7133e2a14a9c86a305da4ee4b18826b13ba525c4fa516b96ea26cc527899f0d4645aa527c69f149d2dd64d9935d133e1a8c5ba916b15092dd63518a3b136600cc01b872f16ea27d413583c3055e27741ec962b05da4a161c9911a96eb1cbc51d89b300724adc18f920d13b9293e3df878c947701ac4d996b71381133e3578691006600dc01c82ab2a7a0bb426984cf0b4a143ca2a9668942701ac0348033006e01b4357826b06320aba501c3db16e926ce01b8fd10072280c4d988692e721ad401b8a130e4e5f849424a0393665ce435a85b312ae280c51d8a0b8e6e43524d9c9b32e721a4435a97eb141659a42d6896694171c9c5058a4e9367249c7d3806b2fde26ccbfac7372c555fbeb9c86b52fd55f5e135907eae7301acbf389bb0d865ce4bf58a48a7c31b1c9f04b7584be2dd2b9cd7e7006e283e7e88a0e93b71c9c39589daa2f70f6c47c5165a2361e7a545c6b50dc929b634f97d6948709c41ef925a945b1ad484349d5806e00e4905406bafea01aa4cbd15d04f20f42035c997151600e4b9c873700d624f446d80372fe2184c30a86b50c5e1a3c35486e505f6267a035c06d00d601a40378a252e722a2c879879914da1ad48cf8a76932f5ce44ea97ef0d22265c505d17b0f01265e036806b00d201bc5128a8b124e3e9c87989972df6004ca559739233e01b4035806900de289454587370f3a0f4c1eb8e5113d9265e545899722ca5bec53349d5ae7200e48ae806d00d601a40378a25151600ccbfb97f921e6275439b907d2df61cac3cc8a2d14ce57ec505910514855fe601c97392fee45745458037127a24e446d87d71f9e275435d8613228a18bc84389d6afef5124b9c4a43ae722a2c35a86bb1492467c52157f5ae7216d443457f385da417abf8c039228a29dabf7d739006e00e48a286150d522662b66c03f2d995fb639e864b0ec15f562c487c50ec14d0e1eb9342ae732a2cbf697d52e725fbc2d392aaafdf5fb4b9c87272fde5fc48f65739ad6e5f545458a570b7e14f4b9c89f52ed65a144c05739ad6e295cbea847d2fda14f454585bf002601bc93f81690b461f6449f907d2cb628d453b85c92e715fc654597ed00d601a4036806f124e3e9c512965b2fce2922bf7d6b72fda2a2c01b80390c261854bf3862f0d522664a01899eafdb5f5454596b72fce2a143d786b5149e5fae23e85a723ad5f5601b97d51fa2284abeaca8b006e00e4b6996b70c265f9c50c862f141e1c9c35a92850b4a4aac50152858e5e00d401c85670afe1d2c9428a02aebf0e3cbea4e5184e25d7a545ce511516287e50f96d3806e3f428f1c5670bde1322545d6b71ca25b4c5458a930e4e5fa452f847d0b4e5e24496892711ae42e48f157e9806e00e4bf051e39ca25b4c545872700d601a401a803900da01bc512859b0a761c448f157e7806e00e4bf2c69d0c295b4e7288a5f1ca200e401a853d10d2450c2d285b30b6a1c8c4c48a1f15265b4cbf1c7d912624962b69ce512d0a543cb6989f8afc318bc30951b98d2e46e2befc5cf0bca1eaa728ce512a6e174c4814e519ca254dabeec7230ac9394601a80390ace17644814df38e3a15926a2cdf31a8a39426f0cd211bd6061c6f0546b81a651aca4e57d586565d4abe6c08101b24b0cb764a25af9a01f451285bb2fa95f6e2f78566afab0fac01b80392faa1854112868129395f6606986d907d60b9c170868b044a5bdab9cc0d30db20fac2939177217e5ce42234a3b8b7e280a512d7d92f9a) (q (ReplayFast.packedGroup 6 0x348614fd5801a3f5286cc00d21b1401e0069006a1ef003489a50ef801a44927fdc00d1ff542be00691f8a1430034990508d801a4ac2845c00d211541760069194a0a300348c55019801a44f247ac00d11e924ae006892aa02700348504fe3801a423278dc00d215d3c4600690189e1f00348094029801a00a203ec00d00f93c2e3618d989abf357c7858f1b093e3c42785c4a522d5357e6b38d63093a357a768ced10b5a16a41788bb89da316b42d48b689d9b0ecc1e64ec5a09e420cb3e4ea583ba4642113c6d70d9e089a749c00d08de4402738c5c92ded394634b93ce99831ae46604dfb81c241726e3c0e12f5d36de2de90ee9b571d149204da98ed64f1a6ccc73729191d5e1ea87569b2f1dbcb944cb7808232da283c6cb0a0d187e288861e9acb1ddc9034d618d065d9a291c4870a4513f636c84fc9aab16a4b734d4f8e4e5c42518c13f1461026624780989a070f7c7284ceb845650924c7c73b131d337e06d93c899bb16dca774cd78d6a5c22669c0d92dd91da60ae815f0ed1331e3b8952c99831a54a524cb783c652d2283c4870a0d32d635b96a098531dacad44a938ede485253ec69526c529de752956c94cf1cbca584a5f80624fca52bc04927892926349957694770034239824f225128d6ac493e6946304140924a1f8c42468a50cc29b28d9284e74f83f51e61283e3eb8fc9063e4ba433583a887db0fb436b924293f300342158549215e423405784d293eb1cdcb3849ed878a54124f0d02927ad27762d6914093b70f14a2349d7829e05343a742db854e0a5416d406d801a012c22190a100d927561e783d1076a0d8a4e6c14f0312076a4e3c00d1851270601597c49377036cbde49af806e2c5c64c85a918cd00de01b85ad0b4e2c0a4d6c02b01ca1f824d1c02b01b21f524cfc7450e3a3fd422484650abd266603a80730cc1228639986b7087218c430c88a109cd26260068ffb0df23e6a4c0c0d30db2455a4bcc72f0e6a32324b3c02d0056346a4afc53d0b7a16ac99349578d7e5e7244fc6b711b6228c28891e48c3f11e435b84e68a5f1a5412a82f30509133e112949d2481126670b81911af5103e010802503050b161628eab07e63a4a162c3f92dc50ace07992d681a31abc13680af055d026613980d10131031e43890ff0fb224cc2d086690f0101be34e86530c2101b6221942d088e187c284406b881e505a034c00d008e44fa01cc0df09be031a01bcaed0b56315a01ac6a10d8e14bc32686fa806719ec34282b2801b003401b803921ee1852006c00d099e126403580370072271c4fc83d513aa268c17897e70c2629f431786b914ae4dfc47f870d2d61003624c800d143e0b1401a80371fc612640068989099e297c2d583c3134601ac4e395d3108e24bc92c4013908e00464978780801b0b148ae8743099e4e54006897912be259c39396cf2da6255a006c5cb002600cc162832d0e864e5403483e300d6004403693032a26089c1c681a1001900ce16280690e8601ac01a80371fc60f0c8aa8033007234ecb8585ed0be6159a009c06f00261d0c9ca8443058a01a40358035006e3f8c1e191550066227c68e8d61032648046b3854b1aca172c2b68d68913f07541628743272a01a41f1806b006a00dc7f183c322aa00440368191032a003470282271c12174c981406987c60b143a18035006e3f8c1e1915300d65cb451d8998801b0034034806b01aa0b1401a80371fc60f0c8aa889f1302064473c8d9f058e39c24c7c7bb2e1526066cb8dfb058e380244fc2c500d600d401b8fe30786263c05296d31359133e16296b7093201ac01a8033006e2a4c4e096d31432133c44f8fe30786267c4c0869b04aa0bc405295d3196a32dc421964b137a28d244fd6b713ea5adc03589c107aa0b141959753071e5adc03589c113aa267c178889f14ee1ae452b92df07f5227eb5b84990dce2a4a267c2c50072483426746e78f7a580a267c06b22a90b16bf482c4888b0fa42e58f9c858b5f9c1628037141e133c16284452d6e00dc2748fd1143113a6b8292ea899f01acbf382c513ae1114b5b89c1137626bc4d6872b0d6e4dfc4c78a13079a133a253cdb71e160b1c76d42c593ae01ac16289af2fce28c435c96b7146a1a5c222803700724bac17c892f11b65f8437242c5858a01acbf389bb0d6e1114b5b89c10e5614444ea9457131d0b16274869b04aa129c23c89cd088a5f9cb5b806b058a144453b876b1f9e24bc49995631106299c98191f107a61eec3d783932e5a0fea162c0692fce01ac03689d5062a01bc4eb84930a72003406a844500661b9c17982c504fe276c68946e78d36095403497e700d601b44ea83150d8a11e403789d7092614e422296b7006a00dc66f8e031d8a33741a088f32a4623fc49786e90efa29da253c0692fce01ac03689d5062a1b1423c806f13ae124c29c8445007216ec373889f13b613a412a82f119be3c3c66e9523125e129a274c9d52fce5adc4cc84e9133d1b9e22297e72d6e144453b872b13b9129e01b806900de5f9c4eb84930a723b1422280351c060d0466e8cdf2d6e00e425384a511e623fc3c18a772fc21b9a4edc035006600dc6928d4f1ac60cfc16082bf1aa9227e03497e700d601b44ea83150d8a11e403789d7092614e400680d5088a5adc01a8033006e00e46e38d131b5236644ed8db309d6) (ReplayFast.packedGroup 6 0xbac139826f220200a409d95709aa70f6c9394d5188fa16a42cd4d4d82e6237a66fc71907552f5612c86b505f658eca704a2f93fe135c2e094ea93ff16f44ff8cdf0b762f544de8c7a93ff16f46a887270b7657e436486b10d0a26f41f78cdf051631dc4ff8a2f05f214f46a68adb20fe05a46978af5189216ac99d92b29a9b1a441ea8d4c9aa316ec98089bd19be16f43dd8c7890a30f544284d4dae32165441d4d2f88fa5e242d3903a99bf16ecb8b4a7584be1ae417c8691244221bc49796af0e1a5dc2534c23f2b1d291eab590ff018e24cc89f4a0d8a564e8a327c21d0c9e453a4ffd44d1f391f4e02087d319d5004e34b85ad00263f124b6ccdf0ffa083a41dc4b504be1dac34886b905f21e0449789271266213c46d88ed1fde220ca2782cb2bca57acab583ff07f6037c26d823110752516179950691671dbcb6548738266008c10447a1804e105678d8414850f1a54143419f88fa475a008c8730022067c14588b30f41207635d8e4e8f4320744a285ab12da194c3d08a0c92db20744719139143a283439a86bb21aa1f144b685c113fd25ce2de90d4928b25cc99e89549167207434888b31086249c97589cf095e25124a6c1fd13f2157a4a2c945129a3f4c4aa49cf8b561e02459c28b1f4e1acc40e88b311c644e47278a1c916722cc40e862f148e273c4ec873b13961dd43178589122a27fc2d9842b073e0e8c8da8566948f1acc9c149d98b121eec39d8764939f28748d78915147112be015802f05f60a0a1aec6532455067e00888730516067c2d285b314021a5c1ae8a470f8a1e04497896d113644f4511435d8d2e00ac0188781125e249c44d8fa7095e12cc2568a2308ee143c4e58a5d0b921cd485f962b1361067e4b28589005600c4016835d14021a5c2d689cf148e1e0449789311136207c25784ad033e288c28781d50b9217e24e7c9650b5a1de4015802f005a1f147158f671b262764769435d86ba4cf4523435d8b120a2c018842b22723f448d7855f0ace1964511844914d210e44e7835d1ea129be015802f1a9a35442b88d2e94d716b449b4a698e5600bc01686b30d224bac497892d124e236c42c8fa706920e3c98f94510c5e1eec3728a5d07e6427249bc3d720ce24e47e487d70efe1c3449b4a118a2239424ecc2a506ba0f424e9c3d5268d00464398a4d12ee004450885ab0f4316cc01886a708561e847a940118b5a1a5c0158031149a0044931481d8d2e169c008881c90e70a2c4e9932d149a4d743d785b5005600bc018887313360bec34a897713b20a0c424889d24c6284435287a1288d27669ae87af10e6266c17d86b3005600bc2d482831422210cb778fa71c9e2a22439c5b50d5a5ba49ec931112ee27bc4ec8a8907ae21cc60249d3950616244e94a658a6e0c3c3814a178d461f148c0865f2295274e54189d313962a441458a3314ea295435d802b0062393c49e889b235e285c349926312fd28ce3e2896c93a728cc4e9873f0ec21eec3e28a9114ea41f449e889b095e44e450b44af805600c423c86930a2212ba520c73f233528260ee81df00f9274e3178a330516265454889b9922a420c83e49958f765be24b6c6530a012076015803108fa169c259428b94820a2c6a98a6b103a4de450485a912d920766a98a6b0516169440e89d3078a4f6456d896d132a05cc2d48a09212e1edc9ab8a6f14ca0f5caa5481d9aa629ac40e89b89457236c51649b992da0a2c2d28d5314d63ae42d48a0922721edca509357235e18bc5378a6914ca28ac1c985bd25590a2e145896c903716d49ec428b805600b4145866b0cd226e456d8173033a206c85c8fef0b421c641d749b98516354c53589b9132a1a5434d8a6526ae28224dcc28b0cd2198c4dc91d714dd26e66a995f314d52076394932d14d11e860158031005a10ac7e88d851c3e0a941ae94d9003e008cb6d900e8517354c535802b006200b4145819d103a226c9318a0926f216e42158fd11b0a387c733835d202e01c48d3428ba0f628ac14589bd14dd0a2e0b4817315b6354c535802b005e49fc858907f13720f1c12986c307b2265414587370b7e58cc3d0507b82d205cc56d907b14de49fc4dc83d90a7a1cdcb0a507badaa354c535802b0062232444d92632dde28226a9cd53132a25b434c907b1456290488ec5ab223a1e026a9cd5315b65c9c4e9896d148241ec51591578b56455690d911d924e42e4b6a4d53a0f628ac88e89b90d8a097c1ea915513a6354c384870d075221bc7e98c291411354e88e89b922aa274c915862f040e1aa41ea825f20f628ac362802b005e4574ae29157125e249c46d8c290f36514c5048a6f14ca14c43ba87bd0d921c04765974b1aa5455e8ab920ca2bb45544e9920d21fe24cc8abc77d0d2e10ac5045155805e00b439593df063e4e9a88ed11d15b641ec5158a41090225b4015802d02e616ac0ce881b104242e449985a1227f1c2c3bf511da23a54ac4e9511d805600b488e8931103e49fc0b4896d033a16ac520511d8e5644743bf513d805600c4a92507b805600c48d78a090d2e41ec52040119136004288eca410b5625b2143c02b005e0a1a83dc5a708fa1e0483d84b28fdb038c11687ed2f590036006911c8cbf003432f4c3b801a30ea61ac00d18691bf600686fca26b0034b625129801a48f2892c00d2711440600692c0a187))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec154834b8a9e4d12154c58b0266405c1e6811107d257220fdc5870db607ec15482a5076245441a596b72416153480851518bde1dd41e693b30e8642aca8983310d064b1c799d2d909950ec60fd82a51d9a07ec15282a90eea0f34799874126060ec496c920a9e671b6c84a8a8494bf0fe41fb8f328403127452f41fb8eea1b6c0fd820128364bb41a5874125b24832100c1fb0b164e2c100835722a1537635784d0a2a357e487a915084030f341d2826b21560924100538b83f6162c91590ea9a57064c0ca8d2a9d9b0cac1b141fb87de07ea100c67b055d07ee0fd854d268a3b34a8983cc83f73b34bee8df30f661a141e083cd06c607ec100822707093b3635485870db64e2cbee8df31d9a4c0ca738e6f29b93b363ba8ecd0f520ecc1b18351012a4faaa73d38b10cd5376981903929ce0aba9c5c54d0eea4e2c1da874325b14ef60cb8d3aa7174d141e64d49832e3522753cedb10013a0e74183f307f23a9a741cf0907ea3a0a5f5c2fb2b512f865f0851117d549be35a979a9dd75d840144ec39d863bac19f8dfe9e930f8c9374b1d85f60be458e4415882a00a2708c1471c213cb67a48f2c9c2305347084f3bab761b8479d4e6f8eb2437215dc27b05765f32706ce6f1bd538067068e009d431a449c592ea9ce7051c9de4da59ce6350c75096811b4946de12394dd0625437623990dc9e073c0c8db4f4987ea3d2279dc3f707f23cea781c0e71e0546de78180eb01c6350a595c3f705f60be458e8b2716562c7c39891b6adc71a04ba2542f87de0742076c0ed010e50bab6fce810dc23af2b02c0ed010e0354b02974eadb7219c9cd56d38a125b2e282848d088d36ce0738db2ad8b0b4c1895589ab1236ca706c3f907ee3832700ce0107ea37f2b5bc2a505521842ac4c0eb2b113b1e11a823d1d8d38466fe86e11c21268e0178459229903164d187f501893a26024824100f939be744833f1cdd5ace0dc8e5aad63127ca0887ef110a1072b50c6030d663e92b40c2c72f994a6e074929aace3115420d53f3808a4fcab25c0d71a22011403e56318212204a781cf0301c203a46b14f039a76039473e4d13a0263fc2688cd131e06039406f8d109e07350c06c8da49a27038407480db1a253bbe77783f51e0516be2ca85aeac0b1f1c3d387a50399580e0a68a34a5af1cfc96b52a18282361294dc0db1b9936ce950929b1b6557ce34281f0a7eb0fbc0e746ed88d24fd2375c6ed0cc61baaaf1c6910e4e5e92adbc2fb05f22c929fac0f927e956a617c8b2aa3cb0bec17c8b22a02347948088660ab1f0be45904e358da6568a172c7271a5d09ce0a38e34812709cc04982e4ab1303746d255778096118403e5571873e1f1a961d2c3281140c60a39031025555b6a4f8443286710442b2542f87e2035271ac14b027e38d26ecc141029e37624c8c2fb05f226429fad3f5285d4a660428178a4f31d0c1958384a4471a84b6f51d59fc6428277bd27928653b7e01891d49db7202c9e14ed79db63b5c11d822d1dbd3b5e76d8ed704623bda76dc22f047a08e476d4ee19dc208b477c4de1847a56da69ad223005112b604d84ac8f5b34d46f04005857e00123d5c14525311d962da87b50e761e2c3c7867b0d5a1eb43d585db0eca0e7c1f183caaaab36e426f8f1889bb3e3427084dd1b95485612f9214883f107c014434f869e4052a9ec53d237e5b52a99c2590d325dec1d444ab8d26236c44d84ab2d661b8aa96c74525a554967f1906eaa4717ec2fb950782c203f44e354ef84ce1aa434654eb84b224d25e1c69917850036022800c919f091c14c831a800f16bc46988cf110a205420c800702f107b60f68208a98b1c8c2af52c582920cfc96254b581e601140b289c6a42f1dac90b49f5863e1cac4fa4e2ba3d2249c71554b1aed6556aa52d34d0dc226e2a4bd11507fa05040a78576a91b144460f5441848a07c2a12c189030a389aa0cc1a905c14fdea609134a7e703c403e53e78d6a5a0269cd3e71b1e34a40c68d38a7cf4f9c73481971bc94f9e0c5818f1c4d4f3e023804907054f1e7eb81d3039a03bc03e46dd9192233444d884721fe12c4a9486dd198d4f16024824500f92ea635c86b70d662ea29dcc5290a4a01f2286c67f0cf60114025850c9c2b35e470a81911d354e9e9fb93f52747060c7eb53958d6a067a9c4c6810cf65e9a9b1d3f527ee060a9abc2590d3619e28d9c5312365386619683c51c314d2e3979706a68f1cfc1cf9122a64f16ac8f553218c5e5c1a96fd3b703914b5e1cf8762a583097c1ed83aca56b0c7c1d452b185da4592939c63109d148169a588c895331f0c54c51b79f5a48148db52638e66415446b92490c3215ac3a55241867205fc1dd523d83e60e3c1af52158d7223c2903c2552aa947f635a825905f60f5c9ed8bd5257623f4a9951f984b24ad28f2c24b04a20d8a8f1c4570835468eb7b919587d61a2c8c8d013043e52728c5d1e9124d45ae322964484df0894137515d87ae419c7e591b6977b1aec35a8bbca29f0d5c104513f84d2510289ec7451fe9420e34988db2a6623b283dc0e528313d4e08481789ea30bec1788b9e9da71f0475c4e67a15e41fa715c7810efe198c38390d49c3f047c2b0480f9192233487f8cc6826f0cac1af4005845a203c3fc80c10006001409b4d8581b25624669426f8da24a5c22080d307d6) (ReplayFast.packedGroup 6 0x36ce6d98e089f0f1c9c8f04f8581b6076a51ac0e9146902b607280ac9b4305fc6d042d584820b527c1c76f2bbd28363658a0c928b1a544a24f698d2647f2168c3df05a13d7611592929ea70f6499244d5827e13527a4c5472ec13cfe3a18f489e771d7ca0d4dd9828e376279bc22b28f53cce36596bc9e5f09248a74e0b8cb639da11fc23f1c153cb6349933e9dfb1ae49104eef8d363fca267c745099d3bae133915e9daf0fac86c49c181c2270276ac24f2f953b1e35996909d87365413f8ed49ac335847ba4d6d811635b275ece750292379a75dc3c927c534669e282e2858b0b1468c8f0c9d6b1ddc1da87249d3b02147a94e999dae4e6c7634e9781d24f2a6b6cd6d2011379634581f12025363e6f28f911b1e127c7c34e9187d6188a745c3d907ae2e32741ce831dea3ce41fb8e909cd339a473ec5bf0b862bca734cb070b7a2bf2733d4f10b7e170c6384e5fa0d241c45454e278c923fd26f7c051039937966f28d87093a36326f2c4a3094a3e126f1d1012bb9376e0a381269b17183415741018202378a181c305060601f2698c0470395349e74d8e5f03123d9268dcd1b1a4e394c0c68df49a4f50940c98de49a3739a471381851d7515ee39b8799214615ea47dcd2711f6346c69881971bb5346e0c7818d1a35350e7338fd89a4b34946a18dee9a4b34940c881931b1539de101930c9cdf4c643744d3f811234fa714c473207132b66568e8689bb13747c48f8c9c47385c0c98e9e9c2707f430a4e1181be03ac6dc4e0da58e072a6fbc6ad262135262d985fc869b0d3475e8d491bed038e07180e51e39126624c8e9e936726cc1e64e05ae161ec438f92549c071a443498aee9bf731ec2408c8e9bd71a44a2a97709ac7358c73e4de3a74201f2019c5cb00664c02147d30d03fa0a3a6d9c1911ad536860c08337005136460c28e609adb1abc14b868c9a333a1c1fa8ef891f723ec6938189032a34626b0c6e11f05356e33d969a81bb36ccac4400581ba0012151caef0a222bea088c13302220a8a6a2d0e102f134ae17c944e9a4f349c6a24d1d877a0f3a656ce09030a396a63fc1f1083d297e345850285af0b5c1c147b3890e46aa019c9bd00651e8e488936d157d0d9e77e8e77032a356a1a5c4870d561342002c143000904667458a5f1ddd00ce019834b27c60d9c2a785d902321e8ca1e8089021e40440c143678bb21e8c1a583670be631fa3d4cfd1195a46aa3d1c5f30bb200cc1a593e327e90d9e2f287b70bb20d2c2f780330eea0f3c1e8832d06ce1ea470983b70f4654446d047a38eea19ec34187a31e651ea63db8033079e1764a8943678f6e00cc1e785d906965344a8943518d661adc57a434d9a5638a40c88d9086971ea41a583ef06a217643d486db26060d349768e6f06cd0d363a187a906a217641b087750f6619ec308860f0a9a0d321a8c7b70bb21ea401986db079e0fa4981835106ae4bb46b042ab855638140ca81931a39358687a861086a31b6c2ec80330f6e0f3c1f493030f520cb41b18e6f0be653d43ba81ff0e860f3c19683631c060d440c08f1a8f531dd43d4815f026604443a193d6995b4e6c6b047a987de17cc2ec85890eea1ea4a0d93b3207e1d0ca9b82492c220dac595d2d90c251ea601985d90db6388c2f986db0b1217bc781857f0f6e179401983d11a4217649818fcd0f5239bca9b8e0d1bd640c49e58ec3020e2caa3d4cf030f5234846568de31bd635b470884a31bf64aa2702cd6703223812706c3671c1a2c7473b4cad995a3a72711d5370625107e7f1841f082934d69c792411a69384e1d983ce86c30cac1b04e03879e0f4419683bd25b21a043074d639ac606447014dff87ee3cda6f1cdff1bc5382e0f5822685230a841484dff94ee3cec79f4de3adbe3ad2693c8fb1bc6061c69340338bca00ca1a9c69122390aa69eb8353055137ae6ff83f91c151b5612793f28067176401986d52bf1350e6a181971d6936f608b90129a4b34940ca8e228067162401947a99e5a3a5a158c2f907aa3bea155ce81277a379a151d0172b920f32019c5d9006507ee14982a30d1900ce2f987a903f600cc96e854f02be04643ba86db056236f4b0282ab0e860d560af902f06aa4f5a6ded017011e34fc135902d0f4e480269fc10f03051ea62c385f30066153c0af811905624fcc18183ef23110ac6019854f1a7e04669a2805081db50dc05a4033806603b408c85f3056103b63ba837101da4edc3d18df309764bd2158d5f90f52073a019c1fb056200ccafc4da589463eda6d0cdf30f6500ce2f981fb0232161c2c587a90066091c9f981ce823307ec2f9811918ff31fcafc4d3f8be650ba656ce770dc23a5a63fc0890d0a1e8c3d480ed03a20454a4c8182823307ec08c82b1abf219ec1584119ae2e0462147cf1b1dd504660fd858704f21dd436d903924561aa4a7491390c22108c656824702320a3c04a951c823317bc2f985870b16592c9f990eb0db640e43db87750f461b5c3d4822702320c6403080291a4231fc03f81690302368469f8da4921b1ca448697aa9b4b3cbc6de8f5d2c063da26d0c9af162e2af45818a4715bd34fe3188adb1572579c5654c7f9b4a34fc74c8da118fe3a6a690cdeb1c26064c0ca8d209bd734fca8f8deaa0230fa40e841fb8bb207ea1d8c46508910a5614a920e8553057c8da41fb8f6e)) (q (ReplayFast.packedGroup 6 0x158e2c4873d0ac652ac7d09123004a1044a4f8fb8b04b27d45c258238b7a5462c10d12f17f623e45dc581f97f62dd45dc581d8d2658bac0dc69120d2280c49c87d7265d60662e188f8b02f1adc34885ad0a22292483c86e3082e2dacc0ac62f10cd551e49390b9125a1dac29e85ab2a8d604e29e81730b7a19d4a8c58118da62ee2c07c6af13f160363938c970b56449e89392fea5bf014496f580b96ea280c3488bf6b0132ed45d38bb70d221ad42e19438a1031cdc2d581732a2216fc84093e6b00f1b042e1937c92e71cdc3608972ae435a349c693dc9e3f1ce49739721263929d61ea8a749e2b53e4a8b45459e463c7c2b68f148a870fa43a1833121663f6489b8f1a868718c439886030ee21ca41c9831f2e0e4d44a7289190a8615147e48857075e0d0c3e9c26304c21f4ac02c8e5116a57029a8c72926a116e62dc93d8b00716f4a9d513ba2765a32c00d79b080539162b7856d1c8957eeafd8ff51e655ff619891371a8555762d591272ff9337e66f955caffb05cc2d597fd0cd2167abe5c6a72f955706ae0904eafff14ec70fce1f06895ff63be8927217205cc2d5859f0b3a19dc38c8714aff7181429f890e90770f5441d57f98b4a5d9abfbc3db1a4d5fc61e890b0afdf5d6449390b92fd35f74a874907adfa241c83c504b8902412cb6a51b98e5646e2908c54724215f9ebe483e52e264e3cbe78fe2afc324e484785a32fbb05a483f57cb88565362941c13525051f2e06f87caaf8b54041c657bd8c5e397abd7c3e10662580c39f91369f6b0f642df85a91f695eb67b18e412da315bc7b555bd91fe24247e48845110652f2a4dd49b2b7a5b4244fc693113d5eae31789b8af4f09bc8d157a5aece2b6abcdc59b0312168abc6c1f31fa15dee31795ea9a9b05cc6a652338b5248ca33ac31f0e5219d2602c17314e6301233ac7710ce954660b99518aecf1d147d092e31c6a09bc23390d9a222110a68cc53d2d0926ce1f5830721b234623c7c9b30f1d46461f58267232259babb0cdab079525267e8842b1291158e1f5873f25c63e841128e350eb64abc137942f0e46527c2b1575f8416413ab62c1730b7e5b12ba9c20b2d255d2e17c97458c62578ab9cc6910e4e1ad4bb8937d125e24b447288d72e594b061ed965125815cb631888f72e5315b43a5456380a2158ab88c691242f1cac90b551182e65e3225ec43f2b8d023605d90091f1612f4a8886a1011a132ab85c0270d3a07fc3468fd109215c26195838cae0b120446256f7896a4732b3ac2712ce95bb6393853d1a5d533631d863d230d3f0e1ea8fc2915f43fcab5464388ba190c457851ca05f1b3418394cc9b23385c6c88e9e91f30f6c81788f88f5b23ec3c387acadcf16a40cf430381a60c0a989c21b26255b7ebab96332ba55b1639b90d52d1e198c49389ce9a9b29cc6a64d1b9a3659f2181c6d90606490a850c42b21415af63ec893126555ade3eb932aa90f35eca438f66a7e70c348c493f31a6138561ec8f0a9a8f351c3c38e149a4f587468dcfcb25810aa669382a91a355a6e6d98e869c47388c7b356999cc23a7c6c881891c2e15647b3433784ea0cdc0f842d7811e03c40da82d701a95a467f5955aad035b2c85f40c5807a031276cc72525b2152c26942c185820b1c76c567f83d63c6ab25c3310e09590678d9380a86719fc34186faa1a3188c8684d619ac23c32719d1031fea50ca718ce311c5e0fcc7194df19bb209cc6f85605845e08e476e5603a70257fe1988f94abbf05747cd8e7eabbb3c6c2b04f95a15e0f0279ace772aed3c1632b96409d475f448284e7f9e6a39fc75183f91e09114e2298f948eab1d5439255a98d021a1437f4125829604926d1c043007a368a630cc611e01206674e8819253907e60fc81f0a58702049614f659e3648440144e9bad1e245a6bccf651d3606546bc5133a2664a72709c6a91c25521e0ca8e9e90bb0d1c42e877c9f2b117c7584f8b81f2521c8fa92da9c933e5472485711f15562629e910d890244320f6d39b03da5272a8fd5ff1fe953c638e855ea9df4b8c8d154e78d221a5455554998db253ba3a8c7510e4951ee07c92c6a8ab18c456d542f844a0e0aa12c2e910453b6e76d8822a4771c9c91d531b8e5e4c6c3a65219acf61cbc90c8798a8371ad4b2b85a2a7eb58ac5c853bd8d221ad48fc53a18d3247e29c5cfc90fae54ca9b6c71d0ec14cfe32f8760a64b120498cc8c52cfd4bb6a8d81bf23f54a4e1f58f4e9d9f1ca418f83d70e351bce70d8f39067e3b3a377c6ef0de549565e483db1881429635190a4a44319fc341870081a3034420f520fa7c602e4a43808d0a1145d659f80a5182136567168d9503223afa057c0af083d37fe1ec91752c5529de53b8dff1d1d482e1f58382a4031cbc1eb831f2d323eb20b2c16521d51bce379868c9bff29dc6ff95ba9e873e041f98f429a33099c66186cd1a31133635084cca3fb01140258504a3a7088c0144a71a3120f42185c47d14e10c26184830b00f94626186830f00f9457e1e48b42a2a34f8c8a7c1d10766072a870c76d0e6a474c87950d98d9a032c92150a387aa5aba266c4cd0e0141d621694c0a07f0f5c1ec8b92a05f3f2c6a9502d8d2241d499550119f3659bc9334ff38be207427f8c69128aa4caa7c8c3132d8a3fc27c6c72717f13b9e77382bd058236ba7c4c0851469) (q (ReplayFast.packedGroup 6 0xac6a9b869107de57e498186b115b60ac488e8c2d2e962e42158cc23183a2e3c39386310b565822145c5632df2172ca9b899505161ebc39385cb2e2e0ac4bb38c8b176a180c21c83d5239a31541f795f921ea16cc34187d3148a3d1c99883cc948b408422447d38b6617bc8d542b198de1f4c5d5428b8b9600cc15895372e2e0a2c6cb95f885171c9cbb88933110624bc4728691223a5a34522828b17660f5417c883b21925c626cbc7272ee2249c7f790b9125a235c49788db0d22365c2d581732ae6337cad2944c9b2f2e9c63686312bd529fe31893990ada1862158c5cb2a6e1a442e59717002229fc88e8a51176e0f5441d94a30b4a26bc5fc933122720fbcafc86832356517c1584a7f98e22eb43e9c53d0b5605cc063957289b35a349c697708863144452486e3082e6052107c6030ed61a4439386310e625dc4af1892f125a239446d88d72b1a186437195830e9608b4218851509b205443f088ed107a097c130820e8ac7158c78f87d3195232245488c45195e327436fc4390d7a1ce4301853d0b7a1204c1188c9118e228c47288b509da139c65a89150aea15f436f85130c6a51fc6cb8f830ff2098c06047d39e3e158c3e98c8314fe60343d74f578b564bfc3ec893124d929fe6418ca308721af439c8a7b14fe1d1c64b853d0b5616f424092ff1b6e54f446488c71146239445a84e7122a413c2be845d01be08c40a2928e8fa71f4c6138adb186210e42de92ff1192228c472861f122a4cec60d47d38fa63d5ca4d8691223a5c8464d549b8d2244746484f578d2249bc3b58c7d147a28e464387390e4e18c4af1877d125e24b447288db11ae498cac686e32b061d2c192822f0b06522441a82f9041d1f4e3a380110d2249bc7ab911d19221624348911d0fa62ff4adf862f122a238482a87d712024cac84385ad22d32dac7e98c5a8fa71cfc39c86030d221cac9759217293624bc49685410a7e239442c8915209e18bc89c8f9918b60e3c61487d322d13d5e348926f18fa31d430187390a7a16ac0b992172656031c5f9892f124e239485c968519be31441e992e704164cec30d4e3b9eb23d5c2b78e3aa103226c5244f1f9e3e420464086c1187a3254b2bd657304542062b18f1f21014c9e10f82e305ae0baa486c31f121942069379081184a4c9c6175829919236dc47282c7209d4c9e2408adb1372475c31785a922723062840d26f225e1cdc3cc893d1272228c847955b191e31cc21c89b90c3e18bc89c8c589e3f158c78f90810f5e1c9c9938c6f19161b042e189b9287218bc34b9827a2723152840d26f21021a44a8898110b8641f4a1c893d191a228c21c89b90c3e18bc89c8c56b0231cdc638973918d93c7e2b18f1f15b61aecc088c2b184216aca0f58118d761a44a75893d1272228c84787d73022170c21c89b925fe187c3179139182160464e78c1c9e3f158c78f580998a62d8c7e98bf4aff34cec4dc4f1faff260242c4981107d625cc2e186c1191610e4baa89f51e3e2fdac08c5c30e6e40fcb3e893d1272239484792ff19162ed448a88f90c5e56fc5fb5809ad8a31babfcd26f0d2254443a380110e6e5fe42e1907d26fa24ec49c89410e161cac45a87d711064cac1eb963f126a525c0b581890cee0ff41ff82390732204ca52830110c615f4522842f20695fe6a88873713ea24dc8fc8be92ef35ecc7e98b5690d710e478f472d8e5a24da2b1c86b0ac632246228caf0d6e32740b985bd0902608c46488cd114643fcab98cc7179a2dfc36983eb1f420894133842d2ef20baab0fcfef07aa5714b2f55a78a221a4c1ea95e52b8a597c47e45638ac6309c61f8691223a30c22b1c5632b4e587c64b87af2ecf16f4393955cac3f1a4488e8c9b0e661c9c9ee892f125a226c46d88d7302e316c2d9933b0e96514c2bf97671775569e6418c8718ea1a4439987270b5605cc52389cf2a8e2ec4496831d25270facb0f45638ac64a4c64b85ab02e616f4801957328922f1a949c691223a298452e86b723e6316c2d692590a2220ec4978bbb11b6569c371456398ea16ac0b98a4717620fac11292e70ac521ae39b886b30124a4c6128c3d1882170cb2d893b127222d48478c2f0a7a1204b6a979b0b4a529c5cb91e79f42479cbb35293b0121f1c39b83d7257244bc3ce976b127a24e44a0955b108e3f244418c73192a52f45b487452ff231647e983cd25266082bfcc6932ff160262c4912f3012309461e8c2f0d8214f42408e4f23ae24e42d2908f2f36529cbb38b96b01344bcc048c81192a602ebb59822b01344bc39e87370d6a1e6449e8939211e3f24aad83d718e65714c0597f93011602e3499809a3e63162bfcc479113e59acc08486b90d65fe4840d0810d221ad4a7589390fae273c9ee8c2caff3420435a94eb12721f5c7dc54eb9c9e41f460e5081984225cc6154fb9a65616ac2d691f3182121ae43587c71f720f5c84051e18e4e4c9a840c737244a42043d78c6f0e4e1b0449b960f0b5a2d947e98c54a1031a4435a906923c253ac49c872716ce1f5c7e989af26553ee639b83cd2102602cc0483d72525375634886b520d2478449c870d1ba921ae7dc83d70b121cdc91298270b8641f443589391f921f5ca9997f92d0e5cd61039734aff3606cbfc932ab04f31bc35a893723e65eca912c7370b5605cc2df92249f731cdc840980b304a) (ReplayFast.packedGroup 6 0x48945fb8bb51f625cd45b249bf8b5614f4bf1968486670fac2e483350666468c809840f217e17d4a6d45639c6a09ba217c5ab0a7a05cc06383ac85170a2c373828b085e158c5058c89193a31142de9519119a43fc46488e502e614f41f589bf19621ccc33a8c0d06562d1c5bf8259075e1c3438b8bd8984b3e849418e8c97b31ccc2de9519118e235c46488e5299232a435e891526ae18bc89c8c6a968f099c183969324b6082c8278ca8937f2a5c36689be941744bc5058b4717b230926dbc4390c0614f48218db72096232405e825311ca5d7c1754bd989021b0429e873720fa475c49d85a50b5222d460c91e72ff22b6a5a3ca0b225e52c2505d12f185e31cc1eb967d127a24e44728fc907d621b45b483cf11be3d347a785d30bc23d2c0c48e9490db099c183969324b6082c8278c8e8ac71b3443685631862309c97f88c911363d5c621869d0ca645143e292570df6105c60d850f28b5158e2b185ab2556282c4b98c229417467c56d86bb0b7e282a2b1cc1d0d82170c39b89eb0d9a158c61689bf8f8a37b2436c9bf10da0fac2d58b4717b2120497f85bd11921f6445189312ede2e6c9368b7d1afa576435e8ca697b30fac5a3853d02e616ac3668bd9190e1ccc393926d2aba34bc497892d124e551c62888e511ae42e418e92572992451c3178c7d0cde5ca430c4bd9947e3f925a3c53d02e616ac0638b470b7a4474335976d2ab92d1e3e2853d02e616ac643872724da34bc4938c51217214c42d9914708ee46aa4dfc86d18ea1b345ec9003193626fcaec8c91168e5afc92b83070c5e2dac48a938d2f292d1eaec8c9118b616b492c8b47125d26fe4df8bfca007298c7f2c6cd1bdb1cfc37e4bd98f8a326c4df8bfd2bb232445a3892f1f5e5e548b44b478d7a180c47289150c5e48ac89c8b6b2cba316a4dfc393137e3ebc62d95d9140b44e4648862f08724a324dfc733125a216446b93412e0e07cc317943090db5b14436435d86ba2d32436c3eb10da1b34502833b17b24d1c4df85ad168e5afc18383cf22f9354e39f912297b3170c36687c520fa26fc49c89410b5a3f243eb8883168e57641eb963f2a6606241ff82ed2dc218bc4dc9808968f41f449c87d7137e00dcbca95d907ae2d34c0497531d89281643689bf0b5a26ccaec97f913ea2fd24d9c9f517bd21b639b89f517d20f5c1f5832b10da31c43e292d722ce3d3c32e89b3079d21b61eb87272bb231b435d960f208d10be145842f10da31146128c2f172e44bc39b853d0902281462083d92eae585449c89410b52423c4418c192f360ff41ff839305e22f647e98b469a8310e429e85a930523542523c4810a7a1cdcb3e96151272423c2d1979b02d206340c78ded25be3502502cc2f0a7a1cdc1ec96150b524cf460c486d885e21b45e68c89193a239ec1188cd21fe55ca436c28b10da44bc39b88e713bb608c3ec893f07ae59f2473cfe5175d21b68978c7317721cdcc1087371aa62504441893d11ca211c1ed886d11cd00d6363864f006a5afc50491890b1646ca436c69d10da48ac3088b6903e60bc41ff8187050521b63178645122a323a217c28b207a10bc4368c31184e3d5c621486d90da16acb9892ab283e308a4cad04f058e48fa436d731183a30b439b85c30ac71c9c3cc89390fae2774608893b11ae27ac4ca94390b4a1a648648b3e885f10bc2b181730b5621b4b6a85bd0fb2400c498926d140355cc5e5486d948e2ec22b1c42f193631d45dd872707aa158c62d853107aa16cc500979516d63f447e981f317fa0e4c4364a018e4e1ccc531892d124e235c7f793df17fa3f448d596a303fe1da62458f1a885f10bc4b985ab0e6e16fc9558fe5175910be3b489bf0b5a41f42178b9d12722edcc1287d72f2a4872217c9bf0d82170c39b8d53127a097c1ed89391f9257146148a03178619a439b85c307b6239c0b7816b1aa624e449d88b51282220c7e496af0e320c940c4870d11ae24f447288f90b4a0ff41ff949704720bdc868842f1fa65b0c89c977d16c510be4d78a01140a10ba868cbdf13a22fe459a90c99fa25a8c0fe980e885f102421785810ae910263ea805f0f92224c21a841d081126fe39b89be8ed331c45d387330ed22f0c3619047aef224da81ecb9b05153e1e2c48a409253411c4944a659c16194c8cd8a6520313d1e99e8c5097371cfc3e2892b8b12466a3b4c3d713ea48945f443098e6e311c94a8b9a84371f14327864b23ee43dc49583a3027207743b48166819745cc10d86512fda164c80c892b0612032c8684f1f87b2365e34b8f869a3718bcba44c3d83fa50c24dfc6c1126d2656acf905724d923a6397961c91cf0f6c68d47db90de428a2b1c5ad2ded0a2e2b1828b0fb630944748c2e917310e4b4688e111ce423c88388b90b4613b42be8169017a04d40e948e9adf212042de8c3d0f7631042e583ef2bf24c0c3418adb1142143c28891ad18311f6e2e587db19023254c1188cd21fe55cca9b8bc48fb7172ca9b89950b965c5c3ed8bb9175e26fc36f8bbe8fb72ea412f82f907aa3c7c6cb95e707de1d0c7a3968d11c223a47e487db1106428c81e83fb063a54fa7a3c3d504be31cc5f895730656550278fcc85193237ee29e81733005365e63d8dfb191e2efc3e9c53d02e616f492942b1ac3e23f4865428b8ac60a2c4ca85cb056230ac3d78f571841)))) (q (q (ReplayFast.packedGroup 6 0x3244a3786bf2e5d148e03e91890c9e51bc68d8c90885f1a1c23b848f209a1afc648952d2e823c6a1d1cba507aa0e8a1b6cc6919362f2cab9853d085d004e14580c700260db4137c5270b9242fc24680d328ee45dc8fe83eb04de01ac7fa852286db28cc1d6873706d9158e3618f1e86db0db41ec8e8b17222e542d692aa86db0db45c88c11185a1b0c6cb4013818e0a2c2e4852723fa0eb400980d307d609bc85f917728ee3fd4246806b0a47468c881914b027615240e885ed0abd0eb62e4852723fa1b2c3508f33090e16cc2919021266e3fd43278a0900fa162c2fc401394661cdc36585c9075a0f3c90780130b5616b45ce8fb11699004e2b18697140627ac39392ab164a60941eb909f04b20294009832b176635dc65d81f32a5a154c1b243ad8e6e172429391fd0d960eb42d285ab0b5a00dc4d98b9d2c5624ec46b8a61245617e432a865714110eb639b85c90a4e47f436585630d2e4964501892d124e235c7f789eb0e4e4aacc1283d72e76427c3388bb3075a193c0b48a61097a282453d816700f912f632684bc82cf04e4098839d02cd29ee50680cd0d0e123c0e781cb2a5a0df41978f1a94c315fc2c3858b12524624b4e49ebad8a2eda494c7270e95158e2b18ba125562e722b1c7370d8624da217d10b2d090e8e5d28c5b04be10ba1b6c5bf1251097680c8760818f031c145825d06da30fc6218c310d221c9c2d58783125e236c3e383a315b618c46a7951728a6082c176962317310e8e62187270d2230c42d58783125e236c42389fd0b921d1436885631732514caf2862f0a1e4fbc31391af043a10fc60d8a092ba617fc2fe8b490aae219a1b6c36d074526fe3a2856286db1ad453d836d124e2b6c7d387450ac61c521d1c7af23c230aa1b6c7350d6a29ecb9c8927270630b212ec589074630fc4fe8c310d2229ec29e892f125a249c49988e511b6216485c888306da2b6c30186b30e7209745cc80d32a161b641f589bf18360ccc459950f22ce094c0b48303293a0b9c28bd4db04325bfa12ec6b30c06236c4238691186227ec2c482f928a657943178f992b7e46bc1c78bdb1836100c39588b32ba6543c28b81d7030a0974890834886db27f439f85c90da2158c5cc94530c5e4fbc3138f99043a0db421f837320a2282406681d087470e8c61586138e6e16ac2df853d1c550e8e5308adb14f6249c7d3909d21e60f4c1d185bf0d6a298456d873514f6249c7d387150db2542c84e83d3125e236c47288470e7e17244f58c11066616b48b38303167e45d41e7920f145a0bec1419509197618bc0f9918f0c2529ee99585ab0b5a46bc6084a618d6a1cfc2b18fb9124e3e9c38ac7371c9e4fd233cc7311cd5031e5ec80c705161c5433c4a5d8a3e352233cc67914f61ebc64b8a610e4e05cc29e8bc71a5e542c63246798b9219e439387332ee224bc49388e521722974a8583eb1cd6324462f85ab02e63a3623e91469cd71acc318958d0c3229ae105842d28d529763939771124e3fbc85c892d11ae24bc46d869114ba2f045dd95172b0616ac0b983f319bd29763939771124e3fbc530957314b919e6348867919362f2c4e7853d2a16249c63490b92d091c561458bd9018e1c543d787270e5e3d5c069950b0db20fac535471585161cdc74a80d30db20fac38a4bd985161d142b186d11d1a031c7f28bd90e4e400c3d74bd98da217245ec8bbb0b5605cc29e8d2f174a147c2d995150bfa068c735500394ea2f2a7f2c7450ac63a543d787270e5e3d5e81f9225176a280c93e86970b4a4e1c62a4e958d22280c99789271f4e1ad439b83d720cd3a3606387c68cf31ae412f86911936329c3018679235e31a26f6c40f022a468a6dec73717665ce45db4d098da2571c281862f0a1e3a82063c28b018e3a3468489bf87d60e8e39f85c90b12448c4df91c707420e8c03393a69a1334243a380110b1229845dd924717822f1c29e8b8b0c061ce4b884d098e7e0f5c6f680d30db20fac6848f4f079e0f34133924329960a441cf8a571b7937b639b8dec9d1b0a2c06386509bab16248e449bf8e7e162489191c70ec2196482846518e7e1b44ad18589224619448e390508e2b0f5c95c97550d22375490b81731d19031e1458715018e542c4df87110e0e1cdc39c8c9118be05cc69749bf87d61b64a8580d30e2a29ac74a8c97137e319274ac5c90d223a542d58173139e249c85c914708ee1624b5a90bf1ce217a48884e9587d6542c6488a6318b61acc19985ad24b2459c497884711ca0c0cbbf8b6a8607034c2e4830304ce1494a4e850504165662535c3d713ea48947468c8b18aa1aec5354e8d87ae1a4435a8dd523f224d449b818904a616b4c04972b1fb9031e3a38011018e1cdc39c8a611781031e3a380111bda29845e38bbb17821a442c485ab0a7a05cc30186b3139e485c063892f124e2e2c47290b92b7e337c31783d32f3a38d610592e694c3097c1ea842f192e298441d85ad235e316a6f6cbbd07ae544449b981b0b5a46bc62a4a0b83b2075c8c347158e7e1b442b18a0b0e0e1c4c39b8bd9178e2eec34897710b5605cc38a89270cee42e48a34a0b8e7e158c36885c9141616245ec8bc717761a442d5853d02e6273c063892721725a148a38cdf174a19cc1e9851f2a2a16cc90b85f9171606a498e4bd984be29d41ea842f192d282e1eb89f53036) (q (ReplayFast.packedGroup 6 0x5ae2e1907d1272423ca8c8fc9127a236c39b92dd0d6a0adc5fc8a51149a0f5c18f915d29164ad40b7816b0cee098421a8c5722723f44215862f054a53ec3714435a0fa24f446d88a30b861cdc288861f2196229421a8301236203024d8c6b5136227ec532d6911c9d27ee5f4872907ae0e4c6d58a670c6231b24f5c73713d65964b4785a910aa21ec4658bdc93d745745f449b19cce52c463848e78e7e2992438cc4b2ba62d6a3e9cc7116ce5dcc5fc42b196c2574c628428b96ba574c626406b8b6a4d74035828b29421ebc1588c83178e239c64b42b1a07e1cbc1588bab13ba2ed2158c25f0d86349c5ba92bd0f364dd45fb884327b25a1c17883ff030e5b647e8428b8b6a4d7403583090f5e0a2c6418bc7192e319423c83d50fa50a2e81f828b27b20ac45cf923317690ac6397877104be1b0c9ba962b257231bc62a967316c901ae9ae85b519ae01aca5082b110e22ec45e58bbb09021cccc09982302e62e2c46488cd27b243fc6638b2e90e3528424985b51362579c1ea89eb27b227ecab988710fb2608c53d4b23a9c644e253dc3d505f255cc437884f00da21c43ec88db108e05cc12f8b610a7a1a5484394e12a96579431d8fb70b3927ee99d8b6b2b7a421a4f5c25f13f637ec5fe49b184be399c6438c9b2af60f5429e953a8563335c1588b9713624f641eb8625127a24e44a088471f92220ca5e8b252cae2c8a4d8c3d70c4a24ec49c894110b2423c44188cb2ab62e12465c3d70e5e0c7c39483932ade4572158d3790926335c12f83db257a1e6c421891705621cbc9608b75256e05a40b9870d11960c4c1e595b707fe07546ee93330a9e4cc2465c72f04f24f6486842b187b6399c53d971f1fce4f6449c81731f9252f45b3406b8b6a0c24035836d05622ec45d28bbb0a221ccc29e85bd3026307c5c593d9165d0ac69ae85b513621a4c66b88cb27b20c4c77882b118ea2d842d48ce126ad26c612f8c5118b605cc29e84810b7a3f0a465c9f713f61a4c28889ea80d7335c2da8b87172e1cbc03593d911960f5c7b492331649232e59095cf173901ae397877100d61a4c465817302de05ac5d389b1136a2e141eb85c320fa144423c831f0e520e4c900962f114a24ecbfd8a6722ca160c2c082610f9a18f4ba348cb87ae45745c285a911952e5e7338bad30162eda5c3c25f07b62e1c5cb92c10c4a05cc95e879b1272210c7e48ba10d2658bcb3b8b56974352f45a64b979cce0f6cb8f8fe7127205cc7e48c712b4e315a5c3c3db04be16d49ec8a7b0e5e4b045ba817317d260745ef4a7b87b6399cb8f8fe7127205cc7e493df17f129ce991952894c3144490349fbabce2fca4fbd5e717cd27aeb0f88fd2bc921a612f83db25750c262da87c10b12491c3c7428b8e5e0a2c18481730a7a16fc23e8d1910d219d45c3430998de2ed4c0c8bf68517312c5f1981318a901ae184907d1272423c7e49823173a45ec5ef4013851626f4009806b051631144f5950b183230bc29e85bf1aa21f6449f89bf2c9127ae009806b188a0a2c5cb8737185e14f42df97571272423c6a891af183101ae14589bd00d526ce97b84c91fea46a2291ccb1195218c4657406b8516004c03540c7834a0684382406b8b92031c069950b0db209bc1f589bf065e077c0ee806b0a4a17ac2f883a30d160b9c217ce89293901ae4df83eb0db2034c8fe90bf28ee1414b278687091a5b2c0358ff509fa440ca8691a300f6003c18d96db1dd50e8e2e496b5222239c2197c3eb01a653d40e78ded03a1031e8d785c9085e031c1d1832f193a148c62c83d504be465c39b879b191e607cb158843127a574c4278b69117e325429386cb0d4626cc8bb8503017a0dc434582cf05da3fa24d9cff5241922fe17c86930c62397a197c3d5065d148e36887452b460f5412f85c9193a3164361872f0f36607cb158843127a24e4ae9884f1f922da4ab5816908ea3254293864f097a1a8c504917114f644d42c589b288eb0be43498efc885f28cc2c483a307aa0cbc1d183d5193a325462c8737303e0be434997bd2b7d0e8e5e68bb917460f5c919432faae621c43ec817314e6346463540c799622f244d78c9924aa05cc7854013851626f4009406d84be0f54695401380260e8c14580c700da09bc5cc406d80260e8c14580c71466310c61885ab24da24b446b892f11ca211c39987270a7a172429391fd0d96135c1d68c1b220a34bcae981691692298403680cd085e51bc19783d30c9a4624291842908e9193609c81dd0399148e3518f350c1d10be39985270b9218bc49497070ada2f6cba489b315b6193c25e913480db149c36585c923fa28cc6218733186216ac936892d11ae24bc42383ad1836574c5a48a610e4e14f469781691266220c45a88e509ae45dc284842d091a01b4176830d065e0f4c0e781d303aa282409a8403087e15e456d87492e910cbe17681690b5649b44998883125e226c4fd89f70db60fec1ff8397072a0e4c0ea81d9030e2f6c0b393f32b2e113445f406d8e6651bca8f862f08ce01acb8387450c422f6c197800f00d90e8e14580c7002609bc51983ad06da0e8c2d686970e661c9c2e4852723fa1b2c3c1892f125a249c423884f11ca235c85c8fef1a322eec9ef95d317fa2dac53089b307aa12d42178a0d0a12140c05e842d0c9a148a4d9c1dd02cd1936365843f08ce) (ReplayFast.packedGroup 6 0x794592416f8f8216d42e4881327b20c2438587110e3205bc0f28bfd2bce0e4c5dd8267137e0facaa18c9083cb16d49ec85c90d6a4adc1eb862526d224e442a887b1f92232c1d589d1170a05a48c883eb01a604ec0e9416f8a8214fc38c871109ae294464d8a4d17f207941eb86b5256e42748ae8bb7127205bc0698fc9256a09843e687f71b81204e2e487e90e66204c31886b31356316c5b5869304b20bec052908726460a224d5c5c910261fa431883d70c4a21069449781127a24e44a0842d0416211c46d8fc9110628b45d088bf10822c92409c7e90db611d462d8c9116d61b444df82fb014a483c874447587ae189449e89391282211c7e48883297a2e845b189bf0e8a1b4423a8b248fd3315c64d8f6916cd0c263b888130c2e180c39c89ab0c620c249a88bfc861318c439c83090fd20f5c45f92892f022e14216820b10830faca3547e98e72180c3b8831f0e5221043f490e111ca245cb9649ab8db6315c64d8bf91ed22dd45b38bb72cde4b7424694df2fb1204e0f2873310262ff464895e7137e2eea409c3091d9e2fd41eb89bf0e8a1b443128b85127a11d612f847486133b3c5ef41e599362fe4646873716ea26fc5db406b80262684035412da5ae0f2a035c06b002616d49ae812d184230fc36087370b864cb43d78799127a24ec49c894111ca22d4847888303ca4de461584810a7a5e6c18491e715b6145699d891486132e4c81f8dff07fe0e4c178915f17ad07969ae8c3f0d82305423c8c13185504b6009806b0b6a27ec1848b87025a425c5c7412d802601ac4fd8b8706121adc2da8773171e4de40f2812d18864cec28a83c91692421c48090552d1a1f4c56d4515a6761ccc9bc83cb17b6145448f97068a2b2394b4689aa825b01ac39b85c10d6e1e6449c908f127622d449e88e5002612042da853d23ae168cbcd816d031e2e5c09642a9a6664cc438e85d90be60aa2096c7370d6e1e644a08883127622d449e88db108e4de44f889ef025a0f2c5a2833b0d2a0bec516828308061ba422e82371026445428a87e50aed04b64f993790d5616d47e8842b054a07f461a84d31fc627e40969316935736ac56d41e5a6f212043b7935d03ca310c5cc87330b7a14f417c89a917b60f241898b4913562324b6a85a32f36063c6608ce30bc233324d5c8db267625124d4c39314e6102643f88c73001079635b87370e2a24f449d89391282211c46d8883211e170424984810d6e14f48eb85a32f3605c40b6818f172a2e04a5389a913562c7c34a82fb05120a0c51686e90806079411b863b0a2a0e5c20442f38d2a0bcc12a82889703235c9bc83c9294e29945c04b9f9fa25a8c0fe89f8972b529c5ca4b8f89021adc5c78b9f183614442d496d5095623225cfc7370b821adc3cc8939211e24ec45a893d11ca14f46a88c17172f5a348f38ada971f120435b85bd0a7a2e3c60d8b990d2614448538d50971f14f438a91d7127216a48478b8d2f36529a5c3c30913f61adc2da8773186230b4a7587370b8624f449d88e511b6235cb468adb170e2e443698b8f18221f4cbb09378971f1d1444f4b8785f2432c6089139288e18bcb838a2d17a60f2459f43278b12491c19349fb8b6a309c76987370d6a308c60e94eb0b7e14f449e893b1272236c8478d51181e4de44fd8b8f14e62f441e48b3d16531a5417d8a7b945a545c317973c94e7235c532d33b2e0d27ee6a88c0f294e5e6c89c86692ef501ae009806b13431edcb7c480fa6b2574a36fc25904be2ca221ac69f0f861e2a0b5c3eb2ae901ae009806b0ee616d49ae816b086a320c36f93d9265a2de43d787d30e66328c30184390d7a325cc11935711923194472933b0c311b7e9ae84351906302419387af0e66604c64b443580d610d42da935d27b21dcc36f86c12cae1b045b287d320fa0f5c645893d257226e4b2e862f304d1b7e6378b5b07ae353221ad35d064e1ebc39784350d820f5c833893b1272250442c908f1106232cc118bf6886b31bc5f683d718090c9e2da87c10f1d05ae009816b00d610d499685b527b20c9c53286b727b21dcc40786df16d64cec17d86950fa655f4648890120aa5a32407c6b713f61b7e0b98481101e268436f87d316e527ee5b589fb18b5299635b8c9b16fa05cc240880f901e608a193d3d906761dc43b98c75190e2d840b9825905f61a543e98c7d24de180c31895171f4a240447f8485090641547e488452f3a0ebc53e8327196d27ee12c82fb14e65bf221ac5b50f1e01ac2da87c1086a27ae1e59446886b10d44f59823119223944fd87332d1a604c6d58c0293f72a2436f8dab194d27ae64d8bfd0e520e4c6d58c9113635a347599582886b0adc63a8a3917e6321c0b98dab068631f20b5c01302d601ac88985b527b21dcc3e08434914b4d4c374809b08ee5aea21ac4350b8641f449e89391282211c472908f1f92220ca8c83d7297a2d9cb468b630fa73e84a5584112a5910d639b86b514ca1ad45ab825927b60f5c95e884320ce3f2ca5e416b802616d43c780130f8201ac2da816b07964de435a84350b8641f449e893b127225044238859211e3f2444195190fa60f5c46594bd16691f4e1eb87d2886b1ad421a88a502e627aa452cc471ed22d5a21acc4d1ed22d720b5c6b51362170c83e893d127624e44a088e510b2423c441951902d65a344658dab17e9))) (q (ReplayFast.packedGroup 6 0x170c7414675a0fa1cdc2b5c93b1272216446b87d7186e315c5ef8b9d0e4e49b41c997071bfe18bc0c9924f261915063e296610a7f11d461b8c5488eb4cac97585ad17bd10bebd98c7517d21cac39b927d174e49fc63a87372f662fa4395927d174e0f946239259125a235c1358777030210bc3e38c71060e1a8c88c94ad2d265c1c1b8951d0c5e5b6c157442f83021cdc395927d174e0f9451483310e7e54141d5d641074755e410f82991fda0b821a1c6d305cd0cce3d78b65192a325c63787330e4e1a64c0343278b7a2282184c53d2cb2393c2df97052f65079662380a516ad05c629e85ab223a47ac6978c5082df302c3958cb0819301ac4de801382de01ac00980c902e230c41998b490b9216d484b9045183619ec05285a9241e364a0b8c0c9002601ac0b78333212e17242da935d208a19ec33f920f064e1cdc0b881e517262d0c7da8c2a83cb1ad4b7381e482e30c4c6088b3b1ea216fc79440c980261f043e1806b02de0ccc2e484d70ee60c245a48c3f0d2a0bec2da83ab1862306c3b7853d08fa16a405295090f0a0f2c1a182b701a61b649078d15074634dc0b880c90ff220c421786b308e910be5a480a5186216a43c2847d187e0bec34a89fd085e2124425889d121212ccada9086885f02946b38f9b067654a4141825703e64f4c0fb861520c6355c1148429131240e431093f6874716a423e8169012a594ca8793eb025e23242b2889b245d0d0e61f8b4905f62e641898ce119810c26009806b02de0ccc00987c10f8605bc03585c90b6a0eac1d186d9241e0d0c2df8309182a2d0c2d490cc86130d0c2df853d0f820c2449e893911b6423c6a88c1716761a5417d951708e90d0e3e087c3185a30ac59f869505f60c2449e88db14f50c2635a80d30e6e1f0c2e4906707a60c244df8343065d0e8e39b84d7074614f42df842f17263054b6f8b42885f1ad438a893d1272211c42788db211e354474589e713d2305c5c68b3b1ea2452448d869504aa28b4374822f072e561ca7043a3967e2e44b15893d235e211cae98c1086db235c99043338d5a411419985c90f860db41d1950b2cde12342178c43187e306c34985b527b22f6c1c989bf065e5f6456d81d505da1acc31892e0885f59bc23b950b0b6a4f642178c1518261aec23ac9bf15b510be39b86b51c9e304c49d8c17179e235c39483931f5a560c2bf97a487471f0c35685c9074627f46218c3f17321ccc35c82f90b6a4b749ec8bdb0e520e4c8d78c1b0b521a4c9b3862f0c1e418c73b8429054a0a6450482ab253e3bca1d1c53d0b7e1cdc2da93d907461ebc5c98bd72c560e4c49d89391bfe235c84781d51f5a35442bf95cd18290e8e2da93d90d6a1c5449c908f1aa246bc35a8c17179e2e34745839305f245921b6c7c3066617241b680d32a1626fc1f58c31185a30ac6088adb12f25a543498e6b05da3c521b6c3330f8616d46188c2d18562e449ec87372c560f6417c928517a505be03589bd00264d740b74343a17e5b2cb27807b2dfd0c9e85f83098a4a14a42e4832f06124eba0b7c3a3002601ac1a1816f02e6172426b93a9212e0c9c217873308ea14fc68c85a911922334423882121fe55941b68b788a7f14fc6324343874601ac2e480130ee60d0c2a085698d56121c2db8cdd2a624f8cb2695152042102c34292768a83004c035816f07461f041a1842f02e6172426b847506da31945bc832f07d616a412c869b014a07542fa964f05da55321b6c7330a7e34641b688c911ca26fc1f58e6b16e514fe5aa869505f626fc1f58c5f2a2e53e4735447588ea31945e38b791a32123eaf795d288eb05cc23a8d1906da23344578b2e88eb2d545108a1d174a1a541ea87572b7a07640eb95eb299a5792217cb7d0f5e16d412c82fb06da31a4a8586ab2a62280404d87dc86db1a5412c81731a3216a423e80a50db90d0e0b7836d103617248d78733068630245f38d191192233447290ff2ae62e2c4df83eb1cd6300a1a1c7330a7a05cc33a8d1918ca28744fb8ba5068626fc62f436da35e16d49ec87c1151e17241b680d32cde464419783eb091e008c09d81dd0be6577480b81d28747004c1d1806a87571aac2db8cdd2a624f8cb2695150da23fd21d1c16f0b7e52c20b7c16f085e0eac0b785b526ba46bc1eb8b6504b2172462a869b014a11d45da86d9065e26fc1f5920f191658a423b8d830be60e8a23ac6c32c76574a217d35d192d0eae19985c90b6a4d749ec87af17ee1cdc18f92010e520f5c5ba871b0afe2ed44df83eb0a7615ac2b4855f1fea3dba199c6ad2d3d0cbe4df832e82df17242da816f212e411433d86ad241e079433f86db0b925ad485f84630a520c2606986810cfe3a441f59011085d079636d95b706263c947948d6b031e065472d8e87034a06840d18e3928ee15bc7f98f2082df16d436d85c90f8246bc0b781e527b21fa4399830918b62dac349825905f60294a708843109621347f789092a2e324436889bf241e2eec1898d6907aa481cab592c9289d0c263f485c90d6a0f5c23a90670c6221020f2d1af02de1f042da85c90ee60c2429d81e514c6326c5fe95e71776034c4df832f066617cc2fa87250abe098689e850483cb1c6438886b507ae4adc83393691272210c43d8fc9297a0ea41d5825303120ffc17681e501a61b641f582e683cb1c6438887c1176e) (q (ReplayFast.packedGroup 6 0x21b24c9c6cd065a4994a8183e52f9209c4b8990c31fc607c41ab932692e70cb439b907d12721f5c49d88d70eee25cc3e389ab0b4a16b43b48fb12f2a294c5db8c5704e25f2493286cd2e260604b858fe28ed3264c5b38b4d0d3a3f4421587272d4614c40ff8769099526ae46e926d16cd25ce39b907d12721f5c49e88db0f8a162445785ad11de25362d295032662281c28a48ef91de3ec49978bb491df2c945b28b4d11974ceca2948af91ba4cac5b248a191ba49b492c8b5090db0cb439b886d0f8e2d5c6388fb12f2a1c9c5d3892d2f920f9493288d702d2060444e8ba70e6e5324636489d96ae5e54498881f125e211c39b8fb1174e1b3413887270d3228a43bb909f0d3a5c2c86280291fc61034bd98c4703ca18547d181f307ee0a0a436ca2916ae3ec45d38515865a49940c0816b2c810ce6088816fae4e0322088c0c9067204441e8816f0a2a210654b83e121664124920938f00521a04bad451587a244bc420851517e1210689783d10a2a21020b8c17120f921061e88b5f146e0f848599505271e2ebcb1c96411909145629e907d090205c649c908f218e168a0b7c11107a2032419c816f02e22ce45f98699223905c60b785ab2436249c85c92ff16c21a6439583e121624e3c0b497cb02e105be2d589730a2a2ccc46e853d0e6e16fc8c54111819205bc19c8841181a322408887c7109332c439986a3191212042de853d04d61ddc1f090b320fe05a42d188c9118e233445188e511ae220c5a39707179a18bc89c8c890d8a16f463586271952350421c904f18720afc91f41118f8a32bc2c484810b7a14f454b826b07c20cc4824907f0756459c0b48bcd0222168c17c88c911b6432c63585b30856159a420c33904d644bc420870517e1210619c912f10821204135853d2fc241f2420c339225e210464287290e6e09ac1f0833120fe05a4b4789172e0e18bc424913906112126b3d86bb299231ea420c53d0f8a3204b2a8939211e35444108c4e906316242d98fd108562532410c53d146e09ac1f0833120fe459c0b488ef0b46169423b90a08e0b14f4377d07d09025f820b7c0c9067216ac38286ef17e6447497f86970d221f645f38c0912624cf43bf926d02dd1bbe2d5921b124e42e497f85ab2436249c85c892d11ae09ac41087c7190e1ccc7d6907f0afe1a8c29e826b0eee05a48a3950f0b3a11dc62885bb20de1bbc2d986c70bf229140d08e44904328fc13587c519061fa41d58bb08fd31a442d5921b125e236c17c95e52bd6143c31785890a7a16ac90d89331106249c85c872b20fe3e640b4838f02e2167420185b30b7652ca382c0c9067216ac4b987050e6e16fc95590d517de1f149f3470581920ce428ac5ab0e5647aa19cc33907a214545b48bfb193a1c143e28c992c7254145dc470596d2325417d83e12a0a2ee418983d91df5145628a8c7517fa2dac3828c970f8a326ca2183931f9e24bc42395d30eae316a382cfcf125e236c39586b72dfa4dfc99d8c5a8a2b0e8c3608515166a274434c907d0e6e170c49c8fb128721f5c5c28bf90f020f94ad991bb0b4a36842c484232989145628a907d0de71cac49d893911ae1f5c8f6975916ce2d3439b8a648a2b1f14b30872b23da4bac5b243a396ae1cdc7d89505174d0ce619c8bfb193a31cc897907d0e6e24ec46b851518b20e8c5328c9887471b0452d826b0f8a32543798bb92f920f9419890b30e7e541483f83a32a4a00a43698c8f0fd226e21d5c3e504d60eaa379cbfb04d60f6417c94a722ca07541c783e10662412483f870500a206e437982991d05145664e907d127a239421787c7193208ec5dc83e510d908ee39b907d1276235c7d685810b065c1c1c986db08f22504441893d1146295452c83d91bfe30e40ec823b0fc2222c31f84318d8210e476282bf09d910be23c907d127a236c45187c5192a1a4c288861f269a5794b53842d191e2ee431786d32b5d0ce6217843106722ff428a87c719360e4c3abd6c31409145653187c5192e1adc34892eb125e239446d86dd17765f241f287570a2a32423abc73d0da6531ca9246dda67613a219cc6dd0f8e14c4249827920fa24ec49c88d70fae1d5c2d2833917f21cdc39390d08673169439b826b1fa210ac40984c902fe0ce415283be90273f448d5913903fa18bc7f1970714a51d5e936921b17f11b763e296610dba16943ee92eb13a21d5a3f4c62f0842219a3eeca4b0eaf3f44215858903fa603c2af46dda4364cac5fb4431885e31d45f484310f8e31c41c98541174e0f9486196928a831cdc395927d2c5637fc49d819310b25e341a444318e6e1cac514826b0f8a31bcb0b83d307b22e9c1d5c33121661cfca8283ab20fd10be135907f085e09ac3bb81810a82316c5fe85ad0d2e5d64497892d1136236c46b86dd177610c43e38c9b295a1cccb83951d302910c63e28c970d6e10c236ecbfd18b65d6449688d7125e239439584790d2e16b43b58a11192e1f143518c9b0e665c1c31786dd0c4e324482782c32ac5189e36387450d1a5b5c31346dd97fa5d6449688d70f8a326c39997070c5e0e4c351893311062164497889b0e561a5c2d683fd07f60bb436e84b3082e219a36ec09b0322493c1574541830210bc3bb85410f8e19d4a56849108260f94b49830722321a8c36694f7034606f475a83750db91c568e797068dbb) (ReplayFast.packedGroup 6 0xeaa0f2cc9d0e6e44bc5dc97571282220c1ec8bfb18e60f8419895c903ca09f464c83930e5230e490c8f8105f215fc0d391b3192909f652d823ba2ce086e39f85b30b12448c8c283a1200d079664e87372eae24f446d88e517f63164b6f8b6903ca1a8c11d8c9914b61cfc10d97d5191e18bc1d141e59fb63252065c111019209f40f280cb06ba0f948fd8b6b0d3219d449788e514c631d43bb85150fa6264c64d8c912d1a325a1aec0cb17765c9c5b5869906ba24bc33ad795193616244b9435d84aa0bc442382b9af1a48b2065cc75065a316c2d6835d04e20f9493291fb02d22dac06582b88c4f547486240cb814a11e434b85ad14c624bc498889b103e41e42588fa3192e143c0ea86cd13d2326c2c480cb0bfe32442dd85418d7a0b0a1aecc7518b611e434b85ad0ed62eec362972716d6574c12a8843108e23c4497870924690cce7788bc718ca56545bc42c38872228c47284ed1622413a0f2c0c9022209f40f282c32e4e41f449c87d71276235c49e88db0d820cb43bb835d04e25f241f2926503024d1c2a083332ec65c4c36697cf2e1600a22a0c69127ba2c8c5b3435d8e6e16cc24988ef267a1da4bca8fb1176d0b0e39b972716ae3ec45d38a290eee1f4c4c98515302231ba0f2c0c9022209f40f297272cc20ae42d68b4d23da5e544d785890e0e3ec44a68b9c857326ac92c88dd06ba22ba0f2c32d0eee5ecc62392590e6e249c4988fa7103e58ac5d397c907ca49948fd8169030253445ab81e51f46360c1fa8d73073e1f4c6388c6d30222274199427d84fa04440648c750572298c5fe82c3177654141e889f10756325c64d92eb26761ccc38a42c397fa0b0c64d83930dba1d5c64b42c38e7e4cf42c48761192e18bc27442b997fa316cbac892d11ae24bc46d889b14c631d415c8bbb2a0a0f441d58c9b0e66605cb8396ad192d0ae68598c5b2eb224cc441892d11ae24bc472884718ea11e434b85ad0e561dac3bb95d314222dac64b826b0d46150464d87332e0e18bc3138c91209e558c16182b918711506531873f04365f54648862f0e720e8e21c974884fb044413e80c8867327c41e897e6855310e44979805125909f61f0827d05520ce41e8938f2f950ce613590b3295e41fc0bf833913a216cc2158fd11c260a946ad9524867341f449c87d71276235c2e1873725d6486c2d280b307b20ce44f887dd14ca1eba19ccbb5067214c440940b39f02069c75581950326360c70e80b327d20b1219cd33d0fb909f6154907d12721f5c13e8c3717bd09f683e89390fae14fc13e893d1146170c39b86c10e564df43348d7d1f0e19d2154c2a907a20e8a154cbe9067215045d389f107ca0aa463749f1860e1b34b5f42a9945209ac34886b525d624bc46d82a88a831cdc39583d90a82585c1c98c6f267a31c219cc73717d21cac3bb97b30efe49f44968ba711ae0f9419c8c6f19864464a56862f019e1244b838413270231c219cc73717d21cacbd9927d174e0f943bf892f11b6311c34b8a2904d61ad4154d0f90756604213ec27d0b5a2f7c7e78b4c84fb486c46e8b34822303243bb8111065a09f419c82a9152e5c9c5bf811d179a0f94932816913e627c463549f3991216f429e84810b46232444d85a90d3641e465786cd133f123c3e98ca8891f16f43b786bd1b6d047664485bd0a7a10c463585b3023a232442388e51fa244e40f9862f0a5e245465796c31951047629e8c890b7a10c46358481152e168c0b4832d07c242ccbfe899f2eca3e5420f812f023910c62478d50855344bcb9389f30d821204196853d20fa475c60989391282169484788830b465e6c0b49265086227dc5d18777055242c24fbc3d921cd10c683e8941110624f44518b2d07b20ffc2188b7107c21d14bfe49f3a25e0cb43bb8a3716be279c932816913de5ecc4f8c9930a2a1f1a4f7d6590d761f4c63d49e78a7a59ec5d78e4f07b20954178893d12722504423908f11060ffcbcd8669051210be0ca81872cb10ce613e80c902220ce4b93842f0b564bfc88e87d90d321a444988b7924da1f145be442f8b560cb45b088dd0a7a249c85c842f2a0649940b491472a1e11dc62897130b661f1c2c49330885f16ac5b088dd124e42e449788470d322ec412a82f105620a2404d85b3085e1f1c350853109a24c2423b857ba0fe05a48a3442f87c20cb43e297af073e0c4c06395ba8673184c13ec11101920ce464e832d2e4e31cc52d912f16d241f449e88a311ca09f4be49265030210bc3e3899318e61b048978c5908f231cc3bb87d3191e10e482784ed041602f48ac442fa0fa24f446d8a5b0f8a10bc64a8c5909b71a5417d8a8b0c5e3f5213ed07d1282220c49e884f16d21cdc360876d17720f6487e914905e2246c10583ff071e09f43e28c9907c20e0c1c281350e8a323c4dc84390e9215ea13ecbb911b6211c5b48c9506261a5417986e90a5e065426d827d19c2174c671486d8b124a2a19cc0c902220ce4b938c7514c62dac43687c719365e5449789e7177627a44c98c5a93d35e5449788e5108e226c34c85ad08f2029425984171dde1a74307977d1921279e423869905e20954ae982852f1a316a436c6990f8a162464b897310da24ba4b9ca630f0216942d68c5b1fa210ac0ff8567001e04c48ea486d85f631d435b85890d32236cae186e486730324088833912e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12048e2927e82df1cdc5f897b31902595449d88d702de2994642416f9902595449c908f104102ce065806f019202cc01a411d86623092059d70119021ad48429658806b01bc0658111019200d40598bcd2e4e04745bf40b382de02cc2d285a9225e05c428a835317460eac3824353a25e16942d481710a2a120439b853d2eae24e44a0908f1106168cbcd81690af60d4a1d5c5310d0a09dc1d5457b8a6242cc83f868507574c249cb96be86a727dc5a9421b91925c720b8c7370a7a16948fd92ed2a3605c40d296792f6502ceb3d912f016505be897853d0e6e05bc2408171234a0c4c10d8bc5165a1a5483e8f0119ca24e44a08fbf211e220c12985a32f3605a41ff83d31a39086e29e873702de05c48d2848107b25d5c49c8941211e220cbcd83fe82e312048fd951b07a605a498c416f93ce2d7c97683c31ed502cea0f967b0a2a47eca8d83d302d2366201ac06f0196044406480b319122f340b781710b4a16a4635803507a2210201ac5310b7a120454b826b006a32a439c843920fe14f40b491850b4615fc8df41718db6322436285bd0a7a3034b6a88c9119a228c472888302e22dfc178843118d614c49ad8ca904fa30e432141719912303442496d5118e22d446488e5114616f429e8a9515221d1c2c497ed19521ce421c8915209e54f491f857d08be083405f81450fc905be6448bcd0d8a16f4240853d0ede32bc17c816f16fe0f44189869504aa3364476857b209505be5e68caf05f230342de84810a7a05bc2d48c6b02e232c439989a882e309ac54b83e10662086a0b7cbcd2daa232446d816f18d61abc54b85b310622f3465782f9181a32c41c98f4129fe3c920b7cfdb195d02ce03780cb225e0444064853d06a605bc2d285a901662ebc5c4848107560f440b843ab974614c4135907f267a46145e4857f0e520e4c90c40b3a25e02cc24087370a7a5d5c49c908f0b4605a4bf8853d09021cdcbab8939211e168c0b497d681672fc4bd983d907c24cf40598c852c722d7a059c26b216652bc059907e82df032c037967b019205bc1e8941f175e431c70a416facf605ba1a9c0cb00de04440648353075646943ab457b919233040c785a28a2b279c5af43ab8a7a44bc13586ef0755086e8b3821b20fd0eae2d2873717e228dcbd98c810d5e0eac64296550e5224ec46b8b9e87571abc51b883086a7032c037967b283e0d4c037967b019644bc5d78b5f19021cdc29e91d723d211f442188fd189e14bc4a281f3284d0d4e065806f2cf603240b7d41f04d62ebcbee8e1480df032c08880c900de05bc309832d24ca06040b483e523f616ac1a992ff0fb224c41d586cd0a2a1f7434c9235091e1c9c653869d22d65b0c31345158d9a1a743299145218a495ca8e43ab8b560f948fd83a3a65623745bc43538b5628e451e8b6103ca320c1a987d9126219d434e9145267a189a1a9c53d228e543c23b971318a1079634c853d0b560bec46e892f124e24c4499884711b642e440f8883228e543c33b866f14fa0a2484386e9046e027c22e918703ae06640a4840282df0324037978f01920444065806f07460f942d5816f090216f497f88c90fb2228c49881e5056235f466186630d7a48c43228c028563486c6048c0b0e4e59a20f2d2ff0fb224c446488a30b7a12042d581e51afa330c33186bd0c9648c460141e5a5fe1f6449885ab06a65d64918868f0d222a044188c6482df16ac5f9872b02de321c399839324da24b446b97070c5e330c641958325c631f20b7ca3f075501be0658111019201bc309816f056216ac2de92ff0fb224c42bd87dd03ca14523eed26d16f915ee196877707c24b5c1cf92470e7e4b9c32393d72c490ac62d5972716c223745d8972716c2095417886990b5624bc493884711b642e4144922d0562026c0f987dd190614c4350911f08ee1a2c2bd47dda84e514a28ac515179519d65b08c870a2b1c9c91a41e5890216ac3b78699246a079438588c9208501be0658111074614542d580c90cea2e2c5f992ff11921f64423893124da302c03787dd03e62ce434c82f104aa0a123eec9e511cd19d68ab86748c8716f42408439122a413c91f84e7046202fc32146758b562ec433a8b610d3248e41788255125e211c158978d050919d629e85ab04d61a8c33a8c870e66486c49688d72e0e18bcbf78c510a6216cca1987031ece0a7c26846758cea5d647a3467584d64cf449390b90a7a5fa462845158192044406583a30a2a2fcc1a9c353181114562d591550e5628e451e8bb11906335c27482f91bd619d464385150eaf0f44b034675a5d624cc4418927217224b446b850f08ba1ccc1c98fad0c7a100c2bf858303aa07642ff91870b76424228ac26b0fd1136e34086a32f210e8e30980ca84fb10e44ca41e5a46a1c247fc40cb822203243bb80cb18e6296c0f2832d04fa09c4be483e524ca47ec0c08b690746264c64e8a5b192a41f449e88db09b50e8e5b48c9d18e6316423c83a30d9a31cc360912f0fa6323c16197768747327464a8b4120f909f60f28c9d0e6e44bc13e8bb886bb47ec1898f0c84fb5d5c4a0888307b20f8485991fb16d20bc4489820b12363e041ff8f0d071e4e5c1c18d830372061c73241e5993a44bc63981e517f63274360950507a209f464c83930e5241f498d893d0c5e239466192e3192a5a34647427d94b6) (ReplayFast.packedGroup 6 0x1cac84f88e50d6a1dac050847b086e512c47b861d04ca18d4a3340a18e561a443b587c90f9e0994a2580a103b2075c1fb92b30c6618d43ea40a191b6180c0cd81990142420c24b812305fe08ec371427dac5624e43eb91af08e908ee31987d482e34acc7f886330c6a4c2a090c3312b9205a439f913702e216ac9958931103e249c85c84d70a7a543c10d8121235e2f9a10dc21b1749048639585ab0a7a4cac49390b90b42120c242950f1266220c4968859125e236c39f86910e8e004417c95e52bd6117431796410b1207843b3800b071e0482005c50f0b121d9c1c7840303aa076443685191442002a10dc51f10da16cc0ea819b013626ca0b8c73f066244dc5dd8bfd09d218bcb20938f261e0f420b7c0c9006a033c3e381018b92149c8fe86d107c20cc485984db0c9e12f4ae48a0902fe01bc37b810107a241249c7868b297200a2080c4bd0e8a0cc4368877704d652bc89494b704465dd415282db070a0e340ab8100819f1b4439e95a30b920f8419891670c8e032e3a290b32b8e4fbc037843f043a05fc09d93c680df1d14ae393ef0882474a01ac0c9006a01bc06596f90b96263c1f4930323f605bc3de81710a7a033c6408ca1090216f421c86bd04761b5c13890c10586086a11dcb77062646945e28f1708620ec408885b318c5033e2e583e9260647ec3de898f02de05c429e8733065a00cc11d86b304fa1b5c13897c9218205a40c080cf0c621acc51b8b5f210e240447f9055211e5d4430c950f041610b462782e3236e31fa13ec6310b960fa498187bd02e20c4c8d2827d0b7a10e479392fb1e2d09f631887bd0b960fa49818baf16be251448088ff20aa2114ba8852f041607ccafc95f30a8508ee3de81710a7a31ec5b885bd291a31742d9953716e20bec18993311dfd05c66478c73192a2da435986312d1a53e4843416f8f7a32643d78c85194a2dec29e80330b7a10e4a468c670b6604449988f588223444422540cb806a172ca9b80ca819f12042de82c31192168a065c0352df201bc01a85cb01920fa4981898f0f7a032c3de85cb07d24c0c4c7853d019e05bc6408c07178a328424085bd022210e436285bd0902232446688a311ca220c276827d209e0afc61c416f8e6614f43de85cb07d24c0c4c78ba902de12042de88b909022efc60082f90726102446b97070c5e44e462e90cb277e35420b7cba917e22ebc63d83930e520be431894e526ce082c3498a85189e4ec48e19138819f14f43de93030f5e32145e48a83150e32945d484810b7a033c088d5810b45033e21c87390b7a120429e88c9118e233445188e5116a220c13e84e7196a413c48a8575292e144c11887e4819732646478c7317f6325439986312d1a3accb83406f806a172ca9b803501920fa403780cb065a47ecb7c87bd062616ac3b585cb07d24c0c4c78777019e1ebc393926d125e249c42390b925fe2eac63b8b5b10e2180c35f869904aa0bc4aa885b311da026c23b874321ea3b645228544819f16ac5d480cf0e4e0444b3440cf97521a442d5932b223a24bc5d68b5d108e236c843933b0515032e01a96f9019200d403787bd0b56263c06787af0e4e1ccc89387bd131e1ebc2e583e917da486c49688d701965c1a067c5ab0b960fa498186911752033c3938783022324bc49388e521721ccc29e951302d2167453f89fe819f1a4488e85cb07d2263c5d68bef09d2032e31795f921ea033c308406f80de5be406583e923f6172c981898f0f7a04445da8c8b0f5e2d9417897950d8a180c12a892f1852211c15c8c5482230fa48fd80cb0b964c0c4c780330222172c2d993311f990446adb86b702221c9cbb895e3125e18c44238c5316c659dc5d94111976e315c5308b6681970fa48fd85cb2606263c5d38c7118da2d5c35f96f90e4e1ef4637863126fd01be1f4898f00de5be42e583e92606263c3de80cb02222fdc64587af072610e499d928c82231a44088892f0efa4bac7c6411191ca0444b468bb30dba2fd2088cbf90dba2eda065c7bd0a7e24bc46d88e51136172c1f49303131e3f34afc90f507a21a1406780cb19162454317930c81971a4406585ad08f2144484490ca819f0cc43a1823f150a0e349d993b1049201a2065cc5701675a34629406f8b964c0c5f48ba718e231b4b7c87bd24e631ba01ac0c90eee0444065806f006a0f940598a9702de47ec5bf80cf02e2264c63541718d9a32242d4869b133d033e6578c890d6e16f429e87770fa6033c654886b196105be64483e502de32bc19c85bd0a7a09c46358d51119223945a38b7f07a20ef405294d282df32240b78c6b152e0f94198927f019e08ec658416f8b7a14f46a888c91146187c21684391f4232a2067c7330b7a120429e927f02d2168c46488c711ca22d4b46811d195102ce01a80c9019601bc05980cf065a49940b4912f0a7a4434196926502d21ddc51b89932f6627ba067c32d24ca05a4897853d221a0cb4932816907ca47ec6408b5f0d6a0c24b4788fd267628b2059c06f019644bc0648035022202cc1f2877702de16a4bc785a50d9a27c4351969319860c1c88c94ad14361c0412280cf0922547487b84130b16157a0b7c53d07ca05bc24086c12daa23244518d7d2f1d05be1f2978f0db627c4b498cc3189e082c3178d5111925bd4b5240b380de032c064803501665e3c29e912f02de)) (q (ReplayFast.packedGroup 6 0x393cb2c89390b5226bc8478ba317ca0e4c2d1891b08ee41645a941d999322fec5dc839307b2246cb158b691276250446b88832e0e30e431782ed28dd066604e800b006a17240648a9707c20cc4ae48c9d02d205fc29e81d90332149c36584db03ae1bec3808bcd0c5e093c090868b090e404c8248c6b07a20a64a8794b71bca2324654820b11ca255a0ccc0c9006a002c04e81d9152e327429e833107c257240b48c0d19621ca43998393152a2a442e484d7195e06642918ca901421d34a728bcd123e2464490820d05f2239446d908f11065d24375950f080610cc5054199995e0cc41f095c902fe42cc54b86d1137e06740378bcd03324ecc9d891bd27f6192417c909b258e2824933969a83b3327429e833107c257240b48cb1181a1ca439983930f8e149c365826f075a2f34635950f1192231c42388d72ba61d345bf862f295e4c3414c946e813b00d404e80c881430f8419895c902fe417c36c950523460f4424682a1203902761f083310e7e44dc8b380cf21661724b20938f07a2384c3548e0b03fa3fd4214861127724fda008c027088d002e00580a10022032401a8613013906760bf90b306620f843a2806f27260e143108139036a08740b8d3b92e4502762e4809d0a4e1b2c8fe81d90c9e12f41f083312166136c50495c922de04842ff817f091a404c0b281238446378a04ec3e10662572439b809d17f22fdc13e9739170a340c5fa409d82fe172439b809d0f5e048c8d7853e8247292c85983e1125e24b449388e511ae3e9cb83962b0c5e2ed4a77806f04e21234b878c8a813b1cdc0bf83e1216617243bb92eb125e24b447288d704fa0274a018fad0c5e15fc8e3812304e2417c4c086d92a0a295c120831b043e404c14841239b7a26dc037409d87c2294c5db82711302340c10f8c8d20265c3a008c00b014200d42e480c9002216ac04e85270d9605c4605812324d905c601a809d0d96149c06480a1001600442d585c92436048e49390b907c20cc426d95c9229645bc0b4824f024211dc8a341218a124074856409d819200d4050800b002216ac2e482b1125a235c04e8c090f5e14f439587331f5a15fc1f083312b9205a469791cb18c9027600580c9006a028400885ab056224bc46d84d70d220f8419895c902d2027460589e313be1c9c0f2853d167234bc5f3950b21362e2c36882f92a2e300a04ec0c9001600d405080110e560f8419895c902d216ac1588927217217243bb853d228e34bc23b866f0ce61214241809d0242417c36c950505220f42090c72b125a1dac091890f06420c8c498881f02420e4c1c8833d15122a345e58ca7033a1f2417c817082471ce43998ca6824324b446b872b235e317cac18c68813b19bc23b83e1066257240bf90b30eee1b444df87451a120664ad1844104d652bc0148295296d00462e48011192e149c26d914b193618bc399935b0336316c7d7871517f900465fe872b25d6004449688d71922326c1c9958280230f8419890b3137e1d1489b95c9177605fc274862f00dd002e01a8a33001600d42e480c90eee078400881210245004601a80c9013a17243bb81208017078401a85c901921ddc5198121019200d405081e1146609942e4819904d6002c604872b0a7a41fc0b48d2f18ca147c6ea400b819216ac995892f11b6002c5c589e528a618bc98690b304764e02005c0c904d6172439f907f02d21cac2d5932b1262207c49390b90a7a451c69784850906086c395932b1266220c49788db125a1a443b584d709d25794317845d0a1e375417c87470022317caa283230642002a132c5c9192e099413883e520be542c36c82ed14ae0cc429f8c5b192246ec49785ad0e721acc1e888e51fe20c0c2878ea484cb325c0cc8bfd0eee0f8419890b30e7e44dc5dd84e90c5e4c34392823b83fa3c6a0f0c035014219420ccc3d106263bc4780416f9b7a2ed2050c16f006a032405087c703ae066430981d983ae149c2e4897907c20cc485984db033657240bf81d917f22e142b18bde83b325e48fe86cb03b258ac5db8b9d1f5e24b446b97070c5e1bfc3078ff5084650c4a608029048e07f418841d98ad61bca0ebc3e529aa3f020ccc0c9006a17240b780a10f8e066c365852703320f8419884db2b9205a429e81d718160b945f341d78a7a16ac395921b1a5e24b44938c6911ae42e43999707228e18bc23b95910c1d066e365918d2bf6426c9f141998b921f1c29391fd0eee0f8419884db2b92326c5dd8bfd02fe1ccc1d68c5b1f5e24bc496884711ae574cb838b6b0c5e09ac61e9128814305bc01a85c901921ddc3e280a1024309c4be483e520be1b6452b833123760f44148848d234502863e2816f006a032409080a10247184c1f083310e7e44dc39b8bb517ee322cb1583d91f621cac49c909f16ca1f5c34788310a7d02863e285c918122a043958c970b5614f43bf8927126242e440f83e121661cfcb2097fd271e05a41e88d2f228e0284632412182de00d42e480c907c242cc04e8120814311dc28f886d0b6653740ea95d6813b032439b83e121661d1c00880350c2609f45d9809d0b5a028204ed32f0c262e14395892d066257240b4873f226e1dac1d39641271e3f641e8853b2a8a0c8c04e80a1a35e2e7204ec27903c21a449978931103e24bc44d8927136a028404e847f0966105c70940a18d22) (q (ReplayFast.packedGroup 6 0x172401a80a10eee15a41898ef1216602e4b4d41d7a0fe1a04822419d9e863ca20b7cff5281905b67a88b4e8143497401ac035013f4124340935e806b0f849b087c30b921e1401a905f1aca5f3c04f40358f0e17249b08035014242cc05c83e103ae05b4342868b076e3f5c0f081cd00a21eb20b6c7370f861e1c3c285c9014242cc05c83e10f8241fc0ce8bbd062617240b781d903ca5b9c0b641e5ab6e2ed20ecc3d902020bc417c8d2307f22d949f485bf1e71075e3e1936106261e1c2e48035014242cc05c83e11de2075c342868b076e3f5c0ec81e18be617d42818ff5215e157a0eccdef0555075e3c387850b924d8401a80a1216602e483f816f033b07742f985f50346405cb918ff50acd05be2e487770556014480f914f09e217e201ad3610b921ddc3688035241e0f8485987452b4605bc82490b124824e3c345819d00de00a480a9305088234842f4850282df1b443a295a30f0a1e1c7ec90af02dd066e0d4850882df1b443a295a321661ddc83f868d02fe0674845806f202a3ceca5b860d0acd05b67a88b20820358ac4a0888307b237fc1ff89f705f21ebc1c98b36819f23ec1d98d22814b16d496e40a18d5616dc28f8cdd2a5e3fd49f1964c806b1b4435585b70a3e545480d93e3261100be00589bd0069002e01a85c90192002c01783e123f64664067852702da032c0b780a103ae465c080819b07b20bc40ec80a518ba16fc7ee842f1b01029612a80a50d3611f4ae98cbd26b107661ec8c59191e574cb19909c83af46645bf8c9d195231ac5e6847d02e102868fe8777014105c634d860304aa1afc40740cf87c247ec2e48171019e1f1c09091fb234a0d7418983d91e5216fc5dc40cf87c247ec19685c90e7e4e04973839f263a44dc29d820b026a027c067905f177a1cdc8d281d703b22efc5dc85bf116e3a0c21681a92c9907661ec81991e1216fc5b441d7820206640cdcba32dce2ee20ccc3d92c3a40dc8a4417187c246648fd85c9152e32bc5bf8c9d05f605c43e3809f20be33945e6809b235e31aa04fc3132f92260410c821f013d05c654b90b307c20cb48b3938125ce0e7c98e80cf0b12580cb2085471f3206d410b941702e105be2e485b3124904065b496e716a5026e052847d198100be00580350b9203243bb8101005e026c29391fd0142032401a85c902da066c39b86cb0a4e0f848fd816f0c262c945db8bb3173a1a6439397950d7602949be892f125a211c47288d70d3a066431786ff28620bb4b6c419991ee15b4494416f9f6258ac49d893911ae1f5c45085a50b5616b43b4416d8b920f848fd80cb0eee07840b640cb8d964f8c8c6920e813704041f091fb0b921f1c09083e123f61724189809b0332184c1f091fb02de2ed45db89b701961ad4adb862f2bc506661ec96668137184c5b38b2516ca1c9c39783d92c2d00be0648035001604042e48777005e149c8fe809b014309c4be480d31302087ca3b91288137032401a800b020200bc1f091fb013602820b6c5c90a4e47f432784bd2a5a28240cc409b819200d40058101005e1b6c1f091fb21661dac19d84d7074e026c5e58b2f177614f439397950d3216ac1d6892f125a249c5d280b91136211c85c80a508fa543c6aa81e1096205a40b68bc120fe49241298fc52e66079c455851a81371b2c293810107c247ec3b585c903ae16ac0ec869905e2095446e892f108e574c916828903e6026c0f0819b18be180c35f88ed08ee140c7fa97e483c3172429391fd07c21d1432784bd0196282437b96ab00fa0e7409c902a83b316ac1f087dd0a7a24bc49383ad21722d5434b950f02d241fcbfe82530e8a045c5b941d796d6326c39383ad2aa2029462d4199ad2e152c2ff41178c061afc45940cb8e8a42cc1f0877700de032c1ce8116805f0f848fd85c90f8e00bc090c2712f92417c4c086d90432087c52b809f9f364ee480990be805f17241f091fb0ed60cec26b83a71de20c4c1ae8ce51e5204842d583a3125e24b4423802f178e2f2c4e289c9165e0f7429e81e50e4e1ccc43a816902da243c83f832904a6079c916402f89ae0c4c2e48ef11e5204842d583a3125e236c4238f2519ca066401785b3066500be34c884704aa0a2404f922d005e574c46d884f0ed61ae4a2995e511da11742cc8519114e1fd4a0482cd008207920ccd0b307c217245bc8b7d134a1a44a2995170c5e2dcc03780cb02fe1932090cef11776325c5b58c9b0b8a1ae439388d92bc6515caa8888d0c76029404f851882030f843bb839f0e7e045c196913727021724067810101a6468c0b584111a25040606783e1065a1cfc89b931d073e4b9c9c090b30b9258942c496032c82151c2aa8f99036a07fca0b940d0c29028636585270b92140434e935b0cae19548b781212a4e1b54b65409d8b5640ec450400b801600d4064809d03320cc41f095c902fe172408080a10a4e1b2c26d91fd229645bc12781210d161234809904907a20a64a5b941722ee068c2ff85870b164622050c73706620f84ae4817f02d242cc0eb85bf2d1e3e0448b83d903b209c482f86d91a06295c05041d9978a270c5e48b8907261ca4b8395830c5e01bc5df41d787c2296c0eb8d030141075e5fd8c99072632545dc83d905f23cf4a7f8f0c82031cdc19883e12b9205a42e487c70a4e1b2c08081d70336465c0ec853d0b7e) (ReplayFast.packedGroup 6 0x3a1c0c98f2485733b9c7868edd058e36e214ac531052a0ac63409162852b1c0c3518d8b09990a2e3ae816483df07bcaf042898c425e7a13ec237134509ce13b841484cb1ddcb0042199bb2086212ecbeb0f5d08ee06f821d89c24a7210dc6ad0d56534210cc2731be205146eb41e787261eba0f2cf610ae238fa0f0d26b019107660ad91b483af0e4c3978dfe83371cbc1c9831f07ae4da497841879f5227da0b7c06500c60e949e7412387b227dc7d4961c806b1c8c29d84390e7222d482a95c0805f00d4064802f0b961edc1f487b10cf64c42090c6d7091d04461d88110823b1734064802f07d21edc9fe41198eda1b0c12a90928203034c1f5911881bb15b42b98e3c819f06b40cd403d8cb210a44334035805e00d401e8eb8817314f4a0d409f8b52241a03ac3e5023900f62da802e806b00bc064809f005e1f04064803503ae00f40ef81dd0be601d41d983b50342405c3c381e680eb17840ea87870f821f0c9b08075019e0374733872f020249fc05c40dd9a72097472c8d69031e3c8a03ad36100ea033e859941280eb17840ee81df0f821f0c9b080751a72072493f828a80eb0144099801d2f9203541f081d2807b075c064802f006a1e1c3e087c326c2048c13883e500ea49fc06793e328da5344a7e943b0686124c06e80712766266480b8a77047604640b78ebd0079033e064802f006a4d843e1878703ae048c03a927f03020f94be487c1019e01449f49017203e097413e807900ee018c038813d2bbe29dc10c8e2f007e290c1c181110cc24e6c10f8e9908a607847b285391e05033e0b487870f821f0c15590ed0242033c3d781c90e5e0e4c9f38bf717da0a243cc40cf87ca1f0c3e090ed279e033c07f8989119e418a067c7c30f8243b41f282d70f0e04841da8d25019e06e46a385f91cce0e4c2c3956d1f4238a41a6863122722f82067c3e50f861f048768787070e453c38e85d90ac101d60648035005e4d840eb812307ca5f243c3878505da49fc0c080cf27c65344a7e943b05c201d40308264819f0324017803526c21f040eb812324fe0f943c287c3043a060417683e50f0e1f043e180cf07e604849d88a4323860d340c381c91a8e17640de82e10092087caee41c98b7e170c63741878f820bec10d8e670c622d8c5178b58824700bc3c387850f821f0c06483130246061c1d981c927c65344a7e943b00ea01c49d9901714ee08ec08c816f1b3e39e473d83d909be2eb41c98b82839303241d9802f0f860c4c3c382ab00a24fa480b901f04fa29dc03c95df043238bc2b890d91cf5061e091802f0f860c4c3c380c9030e37749f1805107c20722091c02f0f821f0c064812302d20ecc0ec81e507b20bc45b28b5b0b82291a0f2c0b903ca56245d541d985f24794adb8beb01721204acf853d1189048e01787c306261e1c3e080c905161ebc14a93e307c242cc0e49627039e4024028813b0bb217749d9812303b239fc1fc83f30e923aa214ac7770f5a01441f090b3039203540398071276604cc1c1854926710a2e58e82fb05f24794adb8beb0e5202e42408393255a5294317907f164e1a143a296c884370bb43c287c10f86351c0de821a851314f4b82423b84763bca13ecd591cea0654779421b84360b82137c01f2f9501d6a4f84cb0916409403a900884bb0c4c7cd9796830f09740c38195031234ca0c3ce57030e359a12ece4b1d02063c69d41d983b209740c981891bbd097672e8e0e83b33934747818d1bd1075e064802f006a1e1c3e083e10662075c0ec81df03ba17cc0d0901703cf4be410641d9819200bc01a81d702fe42cc1f093610f861f043c381d927c651b4a6894fd2876124c06e807500c201c49d9901714ee046412e81e702de048c01e8ef105c255b4132c21f083d048e030807300ea19849f88123224900f674c8d9f1bce3a1401e802d08ba017c8c388c109c2507474185d91cfd09763e093b30f8608ec7788a43133244e211dce75032637f20ecc0c9005e00d40eb83e126c21f0c3e0878503b2087602893e907064e4c10dd39b212908661fa81951ab907867188a6f0ae21f943a48eb083b305a41f087c30f0e0e9c69181d902420fcc1fa82ab06260b5c15b83dd10ea1f040f387c30626259c3c381e100ea035c07f956d1a4a3e846d189991bc20d320f3c391072e302a0f0c31b119e093c83141d98f821f0c1d393b321da4ec41558ef107ee0adc52183dd238621dc1a6888d22720aac29c8f031a4a11743708b79192e319428d85bd24c1075e85983e10f0e49fcbb281d703be17842f980d51fae074c02895dc83af1f0c9b0927f1de20c4c859833107c21f043c3877729ae377402881c901aa01cc03893b302660e0c7ca933882df064c70041218242383c74781911ae1048669e8193032a347a05cc5bf2e6d00d601780c9006a02861f085b5288900d6064802f014200d42e483e126ba076409085c921660cc41f081d702fe05bc0eb816926ba0c4c3bb85c90ad242cc05c83e1058a4054b4d8d951a5a41841ec87972cb207920ecc3e10142172409090b306620f842e4803503ae05fc0ec816f83be07740d181a1202e07840f3820d0b6a41140b78df2841b0e341c393b11e21079e1988745272644dc9fd806e83c3077c19883e1018e4e0439f83a12fa23a8c32c825c83b300d42e481d703b2407c2da85fa83b3)))) (q (q (ReplayFast.packedGroup 6 0x16fc58142218e6e112c39383431f7645044938fa721e61e6433786c3038e42fcad689812f9205a4809859f04422bfa225c73715da2c0c835881d2c562c2c4df8abc85a32c645788b0708a61c9c34b91410a7a39a4497844b108e05a4ad681c72fae2ab41788255050a07cc83f86810c2909ce2d2809d001645142dd827316362bbc5828b170e6e14f423e859b0fb224fc92f9757103a0f5c55f8b0d05a22b82258c727064e567c49c87d722820d0e2678ae684e7169404e800b0ba645142dd85c9068609ca218caed16063f8457c43438d3a4d6c307862f06861c9c19384312282415cacf4343961626e457c432795e6443c57243239a06071a139c5bb03d32c64578910f160d05c65769091160505769c78322824356a417140b38e620e5431c874c813f0cac1c4409d82ba027c3d780b3013a2c045758b130e4e5b3caf8409d8b96169404e8c9518c611f43b7802f019204741f491fb19024c0c5bb8ca10d3605c40908bc4813b1ebc393802f001e172c2d280c9023a0fa419691fb260648a4139878302d2060449788e5268a3f342a1853b0aa642bc1a1835703e2082c04e8c6f209e322a04ed21f013902ce0ae809f0f5e16940058b0116264aac58a409f82ba02cc0f485cb013e2c1458b82a395de11f41f789bd26062bec15183271619027e0f480b302ba00bc007802f0b961694064811d07d20cb48fd962704e605a404f8c5918e6241c5b4409f823a00bc06483e923f6027c2e593030b4a12c49a295370a76154c8d283132a1e358c4648511108e2ebcb3b8b5e8963313c62e913b2da9027e64c8c67190a027c5bd41e9816616940058b1b0d6a11d2059c15d0b4a02cc0f484b08a0725544ac8ad510762aca0f4c5cb0a0625a45818ae712ca1c9cb34892f11b607a457f87410d9e5d3c8548ab714ea2b62281c4ed0e4e59a449390b90a065b544de8ae48a071c9cb34892f11ca443c140c9ff273215b414044ed8b962bb44bb897b09da2b7c41d959289db14f4348876b07d24c0c58586030d6613b456792eb0e5624b4697954502d20c74ae444ed88fa0cb48fd8aa911ba24bc49388b32172094c8f79146896302cc0ae85a509622c0c58387272cd2249c7d3965b0b765e4a26dc32f156d12c60ae80b30b4a12c4bc944cfa5562bc2266d2ab15c5110658c85bf088112c634885bb0b9211042598727220a2bc2059c15d0b4a12c400585cb005e032408e83e923f64c0c26687272cd224bc44d88e511b6133c0598c46899f133c28890791d8e2d8a267ca27144607a463644cd98ae31c44838b66896300bc00785a50016172c26684b082e705cc66f44cd8e4e59a449788db005e1a44064811d07d20cb48fd930304e605a4266895f189256845a544cd8e4e59a449390b91d1909ce1f4930304e512c6005869102ba169425889cf124e42e408e96d5189912c600585cb005e003c0ae802f019204741f4832d23f64c0c258816904e743041dd81cf077a4f543458272896311f429e809c89332adc41d8ad883d355fc0f4444195da102458c41e98e4e59a449688d7125e236c348876b0d6618c49cc8d4f1d8e545cac192630b0608bc0f442818e620a020aec5a502ba11fc5808aeb088217fc3dd8b15092f11f48eb86c30d762aeca248b0888832c4c2e485cb15ee3f8458a415d888212642a9815d0b4a12c42e984cd0d6a11d439b8937092d13360ae898716362c1c4c584530a7a39a422581692f5e2b8c41d832f158112c670191990bfe16ec2e484530d6a11d42598ae715e65bec23c8511127a24e4686889b1146236c47984b109d60aec86544b38ef6102457244998882154c005815d8eea1cec471815d13b1125e9c0819e82bb05748ed875488831104248c7bb091f172c2ff444188fe450c2a485470a76169422085d3091e39a424b816908961264248444b96362bc4583847d1a5e112c2d044998d6a11d4bd381c726560f6417c892f1266236c44194532de20fea24bc47f0a92151cbd78491130e2c6c4c58ae310765e9c56044918d6a11d40cf8737126d123e22986b508ea5bec23dd6b71271067e56c819f15a9110623f91430e3a16942ff87610b761724317844102d211ea241caf1160e46e4569447b9c06114c35a847511862b9c57996fb20e2553a220c5bb08f61d1c92383cd088111eeaff83d308f511fe005898f019111ee22986b50f3e24e43eb932b08eb2c140cf8aee88a72c6c5788b07220a4244225c72b0fb22b4c498920d11ba2ab2140c6b30501111e30186311219110670b8f631d3e398445d8f54887f1ad43608af6886f20ec56b443195ca10be4dc8ae8817316fc05c441f8d5e20c220ac6c310d10666361819888273e7c522401b8042006a1d6c3eb07590eae2d983aa81b3036496144098b4e41ac869870708fa1c44878859a87cb1ecc3d443dd88aa5ac21dbc02b0fd9006e00d87a0876b119c50f43ad84ce133a1d5c6a718690e8e0228d30874308d4962439dabaa0e321c8c7392f690e161528f2e86bb086c3c843539d162e941ea8c1a869b1d0c8154273879e3474bb2827286870cac9a29279279e59fc1b1433dac0a3b8219cd7c5070d0cce37882908653007c104407980f221ca191cd35030200a2190c72f26aa1d3a184c3711c190b5616a81ee860716dc355953085b75e8c1dc42d79cc2385c0c68f66859b130c24c42c39c12) (q (ReplayFast.packedGroup 6 0x5a41ae876f0be61de41a58b1915a62c5429e873308ea0e9caf38447081e4dac587832f295511d62bf858904361edc58c87331f5a2464847891f11b6211c2c385b526ba17bc2ec816906ba14f458a898d15c65ba40bf8aad05f6511c7a483670b46451c73491af15e211d435c97a7156111d634a86e92eba128cb6c436788ee11f48d58af086971cdc1b38acf0f5e133c35a87990172457449d847d09022b7c45a8aed15f25ba486d9379069604d48a8436786ce2b3474d8fac86cf11d41eb836688eb189449d88d71f5a02e423b847d23562b121b3c3d9156216fcb2d893b11ae3eb405c847509022b1a1aecb01160e2c0c35a873706ba2b24900872907263eb4190891707b23e9c558965b08ea39a21aed3d91546511c1e28ad907ae594446f421b8f6e17cc9ae85b5043600bc009849127b20f141ae950306260c9c1b3421b8f6e16d424887b70be617649ae85b5005e004c9ec9209078a086ca81831306ce3bc42df8d78892300bc70c8012891f116c22884551e423c64789913d25b1123625f84b70d19120e2e781e488eb26fc069968088a7192c39e97d4889716240f244418d464072218c72f117d0d0e317954e864f56dcacd416d9ea2563c0b641e58b6a0792166c3930433446c31241e9859a36420f2c0390bd25be40ae408f811e518a06ece3b01ba07920aec1e902ba002c582415d864e00e410c85310a4e07a42d2800b160e2bcc73487370d82057486f4327807208642f48482843316cc0f480390bd2143c00583270b4a2c0457386b50e6e24dc56c8219091a2c0c73487271d8e394457f8d03156d0866923873f159208643b04327801607a458342198c5e3a820f4c0390b4a002c0f482190a4e14c458d8afb0d8211d210cc00b03d22c6c2d2803916261ad423a97010a3e2bea0f4c00b007217a428785a5043214dc29a85270a620d0c19381e908610d0e73483428433002c01c85e90b4a16cc2208219089616fc246421982ce0862220c50f15e22c541a18e690a4a14a40f48441091e1c9c72889bf15810d0e29e8af108fa114c2cd84172d8e232210cce6904310c9e73483431fc20c9a247caf1162a2c647638b0e890714dc29a81e88897149429481e885471a44b534273817a13aa0f4d0511aa500e62d98038813b249c7d3892f11ca570c84e890507a638d201cc03909b6169404e81e9091e174c3de8273160a2c5c1518b1284e71ef422587bd090609cc39387bd221e5e24b67892f11ca26f41408af6890713b43d7444b92d225945808ad9107654dc55b427395d654dc28141e9892200e204ec09d0aa24e4401c419f8e6e1e620b3c6910d2e2baa01cc19f007202742a884db0b4a09cc2ff816709622bbc5828b1715c216fc29e83d720da3fac92f4167a3322c6c5788b0716322b8c0f4869708fa1c9c7349141124e3fbc3e3832f15820f549ef825f096a2b4c47881670d7e2c3c32784bd2a5a01f43438a0c84e716942dd827308962bbc5828ae10a7a5dac836444b8b76112c139c5bb03d1067e01c809d09b61694139819f15de2c1457085bf0a7a41b446687d921fe24fc24185ff0f8a59545894483960a16fc39b85d3248e2b4418f83d7193e0ea20cfc09d09b600e413985a5096617fc3e284831cd2067c19785150d2e280c9b9419f95ba1ad40cf4483882e120c1978515092e25a44b28499160114562818aea892f102424b44b3813a136c01c85d3148216ec13984170b4a17242414273882e169458d898715e2262c57182730bfe1f1458a932b107624bc560889b14920cbc57e427396362bc434b8b070b4a16ec9a490908073027426d85a5007209cc25985ff0a32148c23a86c30a29148e28c87370a46057449c879d07b21452291ce6920fe350c89e868514bd14660f48e690f8e1b2c83f8d43227a297a259c5a50b76174c0f4873709662bbc582853d20da1f6449f962b0a2b49fc0e344b383d21cdc246815d12721e743cc83d30d86071c138902f0779123639b817102ba24e4869448389062b9c5808af3091a5bea241c43f0432088633491d684331dec2598af6807302742a884db0b4a05a401c93810432088458284752e02385435d8afb038e26fc586421996362bc458396ed163105c658087af25562c4a0aec7d7211e05c41a18727228100e60b4809d0aba136c20b85a50b76174c2e481bf0372527c1398515007205741e88483205e071c1ec8e1d2782390a0aec17f0846057201cc1b9043206f40df85bb06764bb4b138d1103d238dc0ed90311046389470e8e211b361fd41ec80388a2b07a421f873708ea1e64800893d15ce2c048408af28907120c58d41e983d22c6a289c6810d0a1bea26dc00b013a15449a2802e891b41045244273813a15449c0409d813a09cc3de848e85a3559cb6a4273801616941398b1b15de2c1439b84750a7a11f42df97010d861aec2cd8afb157e2c343ec893f0f3a0f5c6818ae084e7027413985ff0f8a002c2d282d1091a12c639b844b1cd2133c39383432282249c7d3962b0b7e136a225c4b1089610c2258c3430d2e48ec25884cd87ae2b62258d1ff2eaa1332246c5a516322bc4583845315c649b434b8e69125e249c7f7832f15820f5412f95c511661afc8b58b0e85a317fc3e282d10443088473484b10861088639b8221099e1c9c1a19141124e3e9cb1581c7217e5f2424697a6899f) (ReplayFast.packedGroup 6 0x11bc0dd82e903120ecc71c8a310ae6200c78c88251f0a36e427a956c8ad707542fd856b1c723c840a782e9037606240df81bd1b72036c0ed8825100628c470493e918c10ece1b78373036a15e478642e9867606ec0c482e91e1a0ecc71c8373036a15e676e8db905c215d616382a88ad707540dc85fa876706ec80a83b285d306ec19d90151c1206241b78e391dee0cec0dd836f1c72405417443b39c1206249e042e9a78638220ddc56b1df205340c481bb036e06fc6dc8e3901b63e1441193011e520ba426b8e68831307541618f250312396c78093e9032a35ac2b583b31a7d15ae0ea82c48ad3036c26ac1c31b7101de0aa8e3902c63c8403b8f1d0bbe0ca62b78f2880ef01dc0aa816302b6058409e80f506510e2e2b88f1886533c84704845b1c223be471c838b1d923a9c26a833b1e02403c1528328871704141c5833f28c9107609f81052d9a049c11488072aee223c20e8f128aab0224a1e91fb0305087670485691cb6041c0c685551e4a3ca42f585e71e3a3c84017814b067604a42b788011c721fd40d48db91c2208722b4c0f5282a50f478091a70ac700bc80580c88aab06342ea8f248a8b0944787453fa8b6226484845258a6e4e7a0fdc6a1090e1b2c8c1808b03f64e5a291c73f0f8a448a01cc0390c01146639f97d48a2b0f641ea8ae283c30784248450383ca17ea1cbc9d7072e0ff2276c3d522c108d67b4823489b73fbc7d385c12ed1134612f88510e121c3454987da865f1a5417d884711b60cba267c6d3044a18a494b942f04a2119c47a81611e1e03bc170411d95da315c88e811d1899132e3c984918922002a037d5c7009601ba11ac6b50d2a09645ea82fb11be29f41fd86e907fe08d422e814d138112fe900857f063e584c42c872907265ffc38d41ed83da4e6c1239620896f0cec01744b58e4e1cbcb0b44b383ca17e2258c1a52a351266bef81e4892f24cc441892f108e0a1491e83fa85534dac5588911092e2b0439b975507ae1c6c1548ab6892f4dac48885cb07de5be44de87432606454c3dd8ab515722aec26c8abc85532ac418f8aaf0e264dac7cb891105522b042df958507ae1e7455989390fae3f4c3d142a98e260c7438c936b1222172c1f78743137a4c0c8a98ab515722aec2de82a92ee111d601785cb01922a640054447a21207148f8440f8ffa334a0aec7870bca05721dbcad515da2b149008af087471cdc72785bf0a7a3ffa1b3c6b711e10d761e2802e812f025c8894353afba02e21a5c3930641098624080b884371cdc3998b18812f086c3db935d0b6a1de42c4857f012e09845808b0716060d2c56c96e91c322a8c564963906b90d2e35a920107ae2b2431293d9288e24f4551884711b61a5417d8259065f29f40f9975c84c3025c10d85f30bb24d742da87790b1215fc1308737065e0d2c3d7835315ba3864566839312360d7693f936a86a716fc1eb879d127a24ec42788b521b604d40e681cb07d602f47cb82f12c310d2e19785890436098439b80970be617643bc857f0d6a0d4c2678799127a24ec42788b521b604d40e681cb07a602f487e834a86a70cbc10d82610e6e025c2da835306ba0e8c49e8a2b04f218bc4f5836703e6418a1d1c5bf2cb50d9e17d8695127a211cba1828486bb0bec34a87731c32595449e88db0d4a28b4a8b862f15b6183c2a6952c86a70bec34a86b507ae4f6c12c8f691cbe21ec47e92bb0c760fec1ff86e909020e5c415432f8b12086c1308737012e17cc2ec935d0b6a1de42bf832f154e2aa42df9655127a24ec42788b511ae436c7d68135153607340e58e19017a2a74036834b87d64daa197c26104364d742da85890afe4f64b74832f159a1ebc9008adc865f16d42bf85890b0e4d742f785d90be6086c13093d906965ba439b80970ef21ad41978acf099e2b7c47c879926d624ec45a90db026a5562197c5b525ba5ba49ec86ad0b12086c39b85f30bb24d742c3857f0a7a16fcb2a832f1276250445a88d711065ae486d85751f5a04d45618acb03960f5ca7494df0c625e042199497278210ac2ad8e07076e0dc4694432f8ef216fcb2a893d1276213c45a88d721b63eb409a8ac3039602f403683ad26d509863b7809704361edc2f985d90bde4d742da87790b1215fc58c8b150a7a1ccc1b3826115a60cbc55696e915c6579c223936b075a2c3a197c73315a63eb44908883122e22b41c987290a7a0e8c13c82fb26ca0fec58783d3288e07341e581352bfe436c2bc8fd91cd210b438f86d114be0f02130c58904361edc9ae8b150be617641d185b50ee6161c9ec8e19155a2b8c34a82fb04b20d4ca96854d0d4a57a430790bd03e618bc76b82851f2e212c48495ea812f086c3db85d90bde4d742da85870b1215fc0b4835d0ede0cbc13083670d4a025c57893d929a22ab43b9920915c609641a9952d0e8a1534afa8d8f0da239a21a9cb151bf25a8458740978d56025c904818327d604bc98b426182d21dcc2bf873706a60cac29e85bf081e168c23b847d09022bac57b86ab26f213442658ebb04c24b62207c5bf0a7a231c3ec88b5127e1e74b15881d07a60f5c5588c2516110d4e39b81690a7a16fc05c965508ee11f4240893b116a15d421691ab27b21dcc5728a9f0d4a276c85f85051f220bec1a981bb1e110cbe2c590170afe16242c385b526ba17bc2ec87b70436))) (q (ReplayFast.packedGroup 6 0x173c2ed8dd11b4e4a6c0c58d9b0ab608046e4418b820a064cb604189808e36740258dcb0ae6374c2b885d71b9d05ee18c8008825305049514087805e0aa2008c467051218840084077829e117c9da400d824e12dc094400980ee38e40438009001a05ec790814f02a23a1c77c836f1e1a0dcc0d496f91dba36e417084910ae905ee004817b1d0e053477c80771c72051c7048ce727fd05ee0068e5b001201540438f2500ee38e42f885db1e3a3ca42ca81a9035636e478692c909c24a743c987f7102e12440bcc3d702f5003603b8e39010e06840dd8e868013021c0c58e87069e062c743808703120024071800d1b71038e06d91331f090026004800d80ee38e40718f21039a056400680f30382011c673817906d60ddc4e38249165505e60c582c48013135c0438f2501c63c840e685d71e5216540b4818b1d0e062403b8e391b72073c0428f8509ca208c78c8815106a0ec40bc861706fa0dbc0048edd067a084a0e6c08703163a1c0c480e31e423c9403b8e391e3a17f4bd4882510a6073426b81c32aaa501ca4f84051e26127422a8418839b021c0c58e8703123c74bd488230fea03a42fe80771c724a7426a418b81c63c842ed8f290be23c7403b8e39010e3c940d08e5b0b2a062c704818d020e06a46dc8e11010a1384bd880c28317021c79280e31e42176c79480771c72068472d85950be23c740ac8ce7260206a40278db91c22124404284e10186278481487f906ee0e04247833d12ca1f8a071c0871e4a01dc71c80e31c12054c0c581a11cb607347948595260206ac2488f0d20522c1c1eb83d915b2499415441cd80ee38e40d6818b9d0e021c0c480771c7215fc2fd81b9038a070c72d8f0d1b7226ec1638edd06e60b12076c4712789038e2bf808700ee38e408f80e31d0e17ec16185692796041cb5940e381da3ca40438f2500ee38e40d08e5b031a51d40838595100220540d480e281db01dc0d68e3881c74a646dc4087810e3c842f385cf0bc63c7403b8e390ab238240718db9036a32b474380e92f8e396a071ce871e5201dc71c80e31cb606dc98080ed026b03240059251005d03b603b8e39036e0ecc16240e3828e06147c4408780ee38e40238ce70afe07942f585d51e3a3ca422d856d03423c6472d808700a206a4195855d0aa6013c6dc8e111e261c9496884e1253a00c41c08ef90ff20cf4a38408780ee38e40d08e5b1e3a116c7948e090296041c0438d6b035236e470884e1253a1fe4402821d024d021e01680771c72068472d8f291e3a0554071818b03be06a40278db909c24a74a0587f91e261f8c114957680ef01dc0e680871e3a178c79085d10651021e0768f2100ee021c0e640ed81da01dc2ac81cc81db01dc74380e9028238240768db31db6076a076c0ed1e4201dc0e681350b660dc209ac077039a173c7948e8701d205046dc84e1026a50940ed413580ee07342e781351e02453c06440ed80ee07342bf808783ca012c1c5407785be0ba416e8f25010e3c842fb80771c123c7472d85711e3203b46b580e3031e020c25180a90fd61fd426383dd1e2503b62b88f1902b6396c07a81b11b7238440768493093a02ec2058f1281db15c478c845b028a056c01f87cb09ae527c78980ed1e1e3cac13e8ec9077208f41188ef91dba0d6cb6d43b9807e0514018845b229903b603d82290886101476f408780ee38240ad8f2505ba396c08482e91e3a176c7948595077235ac07a85731e32119461d841d01da021c1b840ed9e4a396c2ca8db91c224b242658818810f119481280870ab603b220ec0f51e3a135c2708db9010e0dc49f193b7035e099c9899033234250da03bc2dd1cb63c940c6813f02120ba478e81271002201c3fa87f108c23c842fb845b0ae23c642638f13093a41ec6b580f50362384403b841c898f13fca4f8db91c22508a230c13f05ba396c084818d024e202443c8801102a0ba478e81630bb63ca42ca85af07723a742b98493093a35ac6dc8f1924ea3c4c07a840baaee389c79a42dd85ba3c4c20581a71e5215cca4f8f1888170b7c17482dd1e26102c704855b2309102e16f8f2505d23c740d18db905ba3c4c673813f020a127c6b594150976131c0d385092c9a1a14230840b24ed0b7e2ea85e705bd127e0cb92cd28550b7616e81a71e510b761748f1d05ba11540d18db91c221384a0042dd8926127c16e42e98bbe17c416fcf290ade3c8216ed4151ad5073616e8e87031207346dc80db037644c472d41cd839a175c7908e8719ce06f427b8e5b05d235ac2b893b71e32521423186d309f60dc497a93e2839b3a1c2fd85fd0376073216ece87069e3a1c0c48f1d01d244c20e6ce5b02123a1c0c48f250bae3ca42ca81cd1ad6371c0418d44839b175c09a8ce70ad6147c0e681cb276e0b7416f92da8ad73a1c0c48e5b22623a1c06d83711b710ee6071818f0106128c95f80a8869f06ec72d42e99e4a053c0c480e103b620941748f13100651d40418e09069e38e42b88f1906d313cca4f434f829e076c41187f519ce071478681c31b724f9476e838106f6520a174c45727f106ee2b582e9037606247928369037206fc2eb81bd1c723c746dc81412f52209489588032f7e28c46b58e090ab634fc9f4834f24060ee4b7196dc86d306ec2b58ce70af238249f4854f06d231822bcc1d50bfa3ca40a3811f0ad6) (q (ReplayFast.packedGroup 6 0x547fd40dd802a42ba04fc01521c5026e00a908c80fb00548454077802a4172035c01520a1019e00a88f480cb00548094063802a3f8a030c0151e35012e00a9026805300540144049802a01f2023c6b92e950116a9b97170f6e26f401793452bf214ec34287bb008a31e463d87272ee2032463689272a2616ac4ff90b92b390116017832b137a01145d78c850c620324ac5854316be251448088ff20aa2114ac68cab0a5d0116348876b0c0600bc4de8ba90192562c8f29745175a2d7463885ab013640b499d811c802b00540178049008a012c03080630a0a011c0358065078a0372032c0970093005401780490015018e00a8063005e083c06481bf288a174c9284063802a00bc10780c90b9612442e9927080c301840d98015005e032492885e92889018604f81b302f60054031806100ca019c017820f29ea3f5c2fa9363001647ec03b83151322002204fc015013e083e2e5800a813f05ec00a8a79036653d42f885eb0bea292c2d5809e83d307a471141cd8d6e083a0d9c3e1036505ee0bd81b3819200520bdd35d002a11d40bd83e92c5905ee005801482df1ad473741178e4e0be46f540498092011c3a183ef2e1101de1f38076813f012c0238e4880ef5f3c9c4960a8077095408b4019a7a620b46754017a7b623f451640158096011404f8985002e00540ea80190bea1f0c3db972312ea26344b185c307d6529c1544019802e005403081b3013e26140338019212e4d7482280970a1a14e42fb4019813e16d44c24015802a006404f898500761f04926403b813e2614527897500c201944a3831b05f61f040044019802e00641f089528033005c00c83ef131900664be801707a6250c01d872f00320e3c0b782a90d86097c95b8dff257a1e6c38683fb122e1d3419082f505ee01da0b7c3eb002d006600b801907d6252a00cc72f002a005c1e9809f130a012402280472c564adcbfb89390e320c740b4908f0712072c3a285bb26f225c44ad896b117e41b44ba85a50869005600b83d3013e2614030803b00ca00644a983ef07d6263415486c304be00544be872f257a1e6c5ba962b108623f44a8893907923f244a3831105e2062400487c312e9005604f89850e7e05bc4ba87bf002a194c3b14015802e0fbc4c6804b0e7e05bc4ba93e112e21cd404f898507d60aa400c89530ee6018c0308015008a011c0328067073e554c4a781cb0b7623e20b7c01912a6005c1f582a904be0fbc4c686c307a6012402382f9257a0fec1c78389063a1cdc95b401987c2005e0b78017002a00640c194d6803305ec0b789530096011414e85df0bc217244c6896307ae3dc47ba84df003105ee0b78017002a4e8a0b7c17b039a17540b741cd82f6018404f89850092011403281cd27120b84be790c5063605bc2f6925c839b25ac0bd8061053a263404f89850096011403282a907b20d3c3e1917724ba258c4a383110b8207321a7c061053a263415483d900960114032897506320be47868f090bea17041c5429d813e26142e592e482f753d4a6b816912d605bc2d2817b0b9626320bdc5bb02f6258c360948f0fb224fc0cf417b8092260470a82a882df05bc4be97d1270105be04f8985288a1d1c0b7409f813e26344b585bf02f6027c4ba898d069e0aa41ec82f9053a05a44b586b50d22012c022971f127a24e446d908f0dd24dbc287848107175c8c4b1434f853a05a41a7895312d605ec4ba809f131a01244c0826112c50d3e0bd89750d22027c4c6806300c201940338a032c7e28944a5429d813e26340bd89750d6a1a44031806100920114023806500ce0a744a983d71406252c1f5920b144a0b841c792b0853b027c4c6877907c249fcae594d723f60aa40ea8f53128d05ee0258045069e45dc4b1809f0092011c0bd89710716254c1f08331071a39a44b5873f053a25f21c5c09f131a1cd4360833d07ae251c8338939141e25441c2d7ab24550d3e2dd809f131a17244b1896b02f625c414e897d267a3f844ad429d813e263488789b92676256a0bdc04b00921b1c94b409f813e1b9c4ba409f869e25f4393955f12e21cc431880650db6019c33086b30d2201840248045008e0a74154831905f205ec2749367094e1e9c4a8838f013d0a761a7897d0e4e557c4b886312f32251c3598049008a1b5c14e82ed2e890d3e39d87bb02f65d3c4a5417b8db6018403282b705f205ea19ec6c127410ca634c8a0305510ba61788aa685bf0be415442dd85f21a443b886b904be0f5416e877d0e121c3427690a3017a21bc46d88ed2bca11dc83b42dd84be1ae43b8892f124e213c46d8fef289e5794ae280bd0a1e54d2162c3b125f61d82161c69109a10a7e2ea8482846b21bc49e92a4843b00bc56742018d6a1a5417d825927b62f5447e88a4839b0bc47844099847208f4372408b811602620e0c2f1001106ee1898008832f0954197418b8e5e12fa0c4c6b507ae08d4843404f88fa02e200ccdbf009e36ec0238d9d002e4fb46cd93c1003206240278dbb070a018c033806500c25e8414f80150ac602d20c4cd1700c6005c0c5833b0266366c0c48047278236720c5c04f1b76005c0c58d9b237a0d646df418b8312011c93d8d9c8313012c6e580471b3a065c0c88dd11b4e17542b98dd2809f011c6ce804b1b9615cc6e985711b9e01246d7822f0286013c0c48dcd08a2) (ReplayFast.packedGroup 6 0x3e9cb2d81970b7e2c120cbc69505f62a2c47e8fa72cb616ec397890111ae5c1c72f905507a61dcc0cb8ac3014a2b6c73585c315ad065e34a82fb0e5e397c1e9978b0d2a0bec3978a8b11fa3e9cb2d890111ae5c1c2df8ac882174b8c57440a5aa5a4b8c7d089bf082252a2051c681209100660518569288e1edc3e087c316320e4c56980191629028e3db87c10f862c542b480a5155a0bec34a821b0216028c1d6410b8f821edc58c87c3162a15a43948ad30032511a052cb19162a029440d83c7032d028e05180a10645028e58a877315c6028c56993d92a5a2ab4583854704b2165c15486b907aa274c1fd8717110221ec18188b315fa46bc57840a396322b8c3b88b1506760c7c2c180a32e0e4d9c48f8919124219c433688db1f92215c44183af26a21bac1a2840302163a5a191cb1915a60e4c58a96e9155a0bec3528b15155a1a5458c8ad30e521dcc198821b075a1d14392854706464d9c317860f0c2210a49cd942d2ac10c8e35b86b906462bf21d6cb19162a37e458786b326cd065e56983930e52025c57185830ee20c7c0518197161e180cac1873126a2246429d88571c3d065e1d683ca814718bc9718df880331edc04b87850ad21f0c3e083c924124cc45568ae315e21a543b88259043600643178df90c224b8c0f98b07055229f423e86b907aa065c421921510de571200ccae30676028c480801911fd028e34a82fb2a9e2514a8b8afd055226fc587401991ae415412c869505f6262c4c38fc9108a0a14a7081f3014657a421180190e1a0c943a6874b072a05442c0929103ed006685182a9003256345878597937e52aa2bec0e92b7114b636182a8899716d43c744c1aa1639a225bc3d704b258da246c7930f3258ac2dd82a924fe05fc245ce69076f1b6406984fb0a110e1eb8391cf1f5d0d9e2f581e486071dbc240836685ab1f449dd42cd95360e4c55441c7a6ba071a14bd71512dd071e14b90b1078a00bc0e397851629071e1f0927f059a1a54bb283c5005e071c16f86b90a865ebc23a821b15a62c643a283930e5237e49b342cd89960f1401783c727222ab214bd0b124fe0b5414b802f078e0b7c18981c72f5e0f84004878706062a6c55483d905990c0e3c9821b0d2a0f6448d8e5519b63c1c08185971f650b561e38297005e2b3455397af24fe1ebcb1c81c6852f49c42b48e1883f3240c3dd829703f2032456f429792061eec3db8c4112061edc0fc80c915c107e6a9b85c712061e942dd87b70f7a1b5c8878c1d18560a5c0fc892f24d90a5e61785ad15b107e634988db113e5154aa741bb81920aa208dc6db05f606ea056c0ad0b6e511c75c85dd129102b69bc86ad0ee60f1c1db80ad2ca6046c08784b68227085c0fc40ad89260c0c05683b70afa206c7348113098216dc3b9829705aa09b4134809709ed0b5629685b709261ab43b9868d091a409416a848b070e5f6c736448bafb638b21c3c38724d2361a1c3c107028e4bcc9348d8885ab394c75f8eb71bea3ab4757810702964bca089c6db0b6e1ab43b98051012e17e429982970b321a34246848b0abe5314a78811300c246f41c482d5070d1666133826d01aa072a14bc29725b50ede05683b70983025c25943b7876e0a9426095e8876f1a0c2db86ad0856134a0ecc2f9043102b69bc881b005e0754a508493076e0c0c05683d303b25c7c3128b030b822be20ecc3d30b360fac154410395920e4c58140ada12e124c1818e690be617d41e385b71036528424983b70d6a0c0c36d80ad02060f1c1ec82a90c5e4c146d5819f2f7624f4a6f88e5120a082ca0c83828207109c831820309a902b624982790ef21dcc7b98f7b1eee02b470d81d9085653c2056c14b0b62234c46a88050fe251d409380ad1cc6040caab8d80876f0c0c1db94a115fa2c649bc83c9078e2b4c2c18729072636ac4d88b0e876f16e40174303876e121c3b993150d5a528440d85b70606147c05893791ada1b442cc802f0b920aa41ec859d0b36075404b85f88b3b189484e8b0a8b37250444196f28b331dcc9bc83c71036528498a802f0b072b045718b192bce2b4a25bc09723810ede1db881b005e2b121dbd3610b061ab41db84b72d3e2bb21dbc747067612dc56a83b703360f5c2bf81d503ca062a2c1caf10afb206c01742bb8d263eac86582bb1165005e35a801687db07cc9a0427384e60fb226cc72709b115ee3eb97708af31c34383934e8aeb18bc97182a88ad71cbc39389291232245c9538fc90fae3e9c48e85950f3915a62e985e90bda179425945638b160122286c06325e90a7e17c8008802b005414f4483802a120a281c0150a0500e600a803889ff005486444cf802a133a259c0150965057600a815c89f700548ca4499802a12620f2c01503c9112e00a844a89f30054a8344f7802a577220fc015083d13b600a964089ab005450444cb802a57fa263c0151e0912fe00a9664815f005405744a7802a4cfa068c01501a1124600a9188891f0054538428f802a0a3a23ac0151a85118600a9524883b00548ea440b802a1bf21f4c0152a450f9e00a93b887bb0054be043b9802a285a1d9c015301d0eae00a8e928717005427c434f802a28ea190c0152f710c5600a8ed48623005432f42f7802a0eaa17ac01522510a7600a9124841f005488041bf802a3f520d9c015200d05ee00a90f6823b))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc3498017025a24f446d8fdb21961b8c15482ed0c5e18c41428a9d14862a92142d6e92e790a062f1836684af2a8c11bc017160d028611b8afb01422be412b8afd0f6a0a043c5867b0b96464a140c23715f6028457c825715fa1ed424986db05020adc17c80092e360a12140c0a115f208dc57d825715fa1d9439d82a90dae126212bc11b0d261ad411b8afb025a24f446d86e30c5e1ba417695e50552226c00b8aa10d5a183c20b8257078e2b5c1eb823715f6028457c80171542046c096893d11361a4c46d95e505521ad437482ed0dc618bc356860f082e095c1e38ad724562b1c49c8fc9256a19dc25585a52fa5095e3568791248a169425640a185022bf40508281046e2bec57e881b04ae2b1a140c23713422bea11bc693046e2be4140828715fa0b9c35c82f3aa6e0aa2173c2e7023608dc57c86930dc623fc3eb8fae85cf046c11b8af90e4e515c55086930c5e18c49158af5158e4bac49782cf91b602a2143c7270d6a1cbc00b812d03c65cec550893d158e2b5c1e1826b265108de143823715f90a76317922a850f0a0408d84930db600cc3dd9237050e17dc2fd80fd0a7211c44714287889617ac7c98f8f0ade06ac72342818b76046c57985a72122441446487d90e56226c4988ac728b6105c90688dd1541046e288828715fa172c14e82810a22046c28786930f0216949ee85f70b122be214ec2810a220a1c57e811b0f760a72140c51115e6144449788e5050e2bf449390b9023625844ae90910b4e11f48a381690502240c935843705510a0657e87bb05022be214ecaf90e4e5e2457941e383c64baa143c511023608de349812d12721f5cbdb8780823714442878afb02362be4142823715f90a163e087650066096e0f28600846f144457d811b15f21f0400b93a91541046e2888afb046e2b1c08d82578e5e005c0968aa11276216446b97070c5e4c340f9934126c22b5a08dc51100322bf46fb811a846f144457d823700322bf4a48811b9542240c08d42378a222bec40d80a181422a820f1c9271f4e04b20becafb209e2c320b7c3eb056e04b449e88db0d6a1b6406989bf02de099cb4a949d05da0c14105821f02fa59bca858e030dd2143cab4417d825a24f447286b50cfe1a1c23b848700ca543409d817d15b62b5456c958d2fd6475c56f8ae10b4a3b4a0bec737025a24e43eb8fc9002e1ad41eb85c903a605f40b485bf123a4574582881b159105f66e197cd1b0105be06986d907d6005c36d8aa3153a16fc0b784770d1602e4a4e82e702d2145a0b7c3d7002e0fac2e480d30db20adc6838dc3217e5f347c58d80825b0bcc3bb812d032e1b64a8297c920be1cdc27d8291059d04b673e96fa81531b8caf28574802f1ad400b88ff1272419428780a8802f04b439b86b5274209e400b965520fa58ac1548ad9059e2bca054c6b5025a4e840f14017825a1f5c8f6870b108a12bc46e92eb1f92005c39b862f01421a5417d86b5127a24ec4a088e511b622d444190650a1e0a1c1ec82a9052e02a40be8403222a16ec2e185bf02de5f241db8af282fb0bec34a80a1002e04b439b88450fae4bac46e84af1282220c35a893d11b6419431788e5050e0f6415482970152143c49d88b50b4a47b438587790db61e4c0ea814f028215dc2dd85f9260e17f2054c25700ae08dc11e82850506100c12d84a3015205f4bd4425788ba15f4201839910be218c432882f206a26b4b99828304ae07da14bd71525c625ba143c3fb07fe08f40a688612f5108ae2c495be82df2b644b48188825b08ac00b80a104f21ad409682a902360c0c832816f03332c0c3e08b0482df1ad41ec87372c5624f442790fd01be211c143845d033208c4020853d0b7e1cdcb15893b116a0f64a539497276904b60968737002e028434a82fb04f25f24859950524fe05a414b83230b7e5a3c0b7884305390c8e3178b030e7e1f0404b8760853b1a5435a9659017219dc24a848509025384b99912c852f18bc39b86b5162e2c141e885bf2cb202e4adf92d702d605bc2d284950bde0a74577412d85e624f449c8847109e239446d8fc9025a08ac05082fb04f21ad4154811b07b256ac0c48adf0f822b82096c22b002e18bc050827925c604b414b8188825b18bc56f8ae10f8204b47fe42f38e6e1ad4b2a84cd20cd08ae35a888110f6236c7d393db20ca143c0f1c7372caa123456c40178d2a0bec54588fd1f4e41f40f1869505f62a2c47e8fa71202415400b827904560bccb2a8af285e70f4c35a89bf033e16ec3ca82cf15b623dc535861a859f1ad436d898120be0904a79848c84571a5417d87371cbd078e34a82fb151623f47d3884d11fe211435a876d05520f64b1582552496248c167909d0e1e3e94271852f05e6078c11594090ffa084a181c8fd1f4e065ebfa82a881431a5417d872f0142005c72f83d9032e0aa2050c3030e5e09e435a80a10552046cb158255075e0cbc49e40a1860618c4317872f0d2a0bec35a906303e602841919067127a211c46d828504b22ca2050c3030c5e418c318827901420f7c93f92e302d207b457f826115e90ebe18183ad8ad2511a181c30304f21b6c3c987470f8e046c318862f064612d49718b0c86474b8cbdd430384f21b6c3c987470f8e046c318862f0e5e1ad49718b0d2f2a1c9c49394571f4e143c24641978d2a0bec545940311fa) (ReplayFast.packedGroup 6 0x54c02d8cef025604ca09bc24f013d04ae306813680b7181c301804319aa084c41b8853000233d402ac60523c5010e0008cf5196618141b9837b070233a4021948319de115c20d889110a6222c412805919f61c942a983b519ee33c42b68cf9035a06e40e18ccf199632fc06d89cc80870df4676837319d20e041bd800119ea0154475804319de016467d824508da0fcc1fa8cd9199e055407d804880b3180c3a4823d08be1902021c00106e60dec1c08361198a00b46748cf51966181c302841708ae106c4488889112620cc40483a119a207acb6d872500c20ed403f8cf100861f242b6810719f206e46654055998a33a467a8cb30c0a200c417885307423344392805523c633ba02acce919ea10ac2a8860d19ee511c67d87670e9226ba029c5f319f900066598055199e00042a692d106f2014c674400199de01640008ce880a70fd4676400199de000402d80531966181c30185650286181441b88532ce2178c679405b996608bc09e400180b601546678159009a1814017805919d20004114805d0472106c66c885307562094bd48cf28003016402d802f0a96151c38e872300aa333c0298cc5005a056402686050256106c42988931012142c6ed8ccb000206d43ef80db197d04ae303845508b2113c6798cfb19e20474719889719b2188465f8cd52f0e0afc4b68cca80b3016c0178055199e014c66286070c0a180c1b7837319da33540958213106e20e440188530ff2142c6ed841b1996000c02c81b527ca32fa095c22d19b20a2c67e405b80aa333c0298cc5009a32cc30386050c060cec1b0837325a233542a58cf7032604ac4008807106a223c109805d08350156659805b19f60d3c66c814911260154677854d25a20de467483f319d9052602981511989016e02d8053198a052467780551126054640481510342332a0a8c04d020e049c0c685e719ed052665986070c0615349688ce9047a050e109813da59e335202dc053198a013441b880310a60154677855719ee0684665810728e5015630296710be233ca029c05300aa333c30386050c06016c66a8213106e214c2ad85f119de59c4679405b996604f2029c05319d20564659822f00b504f61bd838127ad016e66a838113c101560298ce919660fd4676854f06f1014e65993fe809b32cc0268ccf028e053c0a68141198a33d467493ff1991013602d86070c06013467a814b028a05446628cc919d20dcc66a8213106e20bc028833b06b60a1a026c1491992050c674813f198a04f4659804d19aa0dd44f0404d828633a4029804d00b604f430386050c06084c41b8839105e1fe402a8cbf01de06c40d18cf9199604243e6807f010615cc65c8cf1282630ec13c82491e6e334202ac82f028633a409f8cc500b6181c02a80850102332c65c96e5201a0cec143c1f719a1015602a8053009a181c30293e50f9a33b408481a51995052602a805b0c0e180c0d081ab0352332c6768cbf010a052466a82130ffa4f920a4c13d19660dcc1c08ce90292278466242738426335208dd38d23d9045e317913915d102a635b87270d2202a408b9771125e228c46d86e30dd218bc31882df0236515c5524117a8ae2ab2054c6b70e4e1a44054829d04e502a635b87270d2202a408b8273a0e61b8a08bc6310c5e120435b8727022e0aa418292eb125e37ac45182ed13fe09ca08bc6b7022d046e24087412bda10b427385bb07e102a63a386910db62b4c975892f1d42236c0548df881431a4c08d80a10d6e06641428287052e0a8c58c8b070e4e169cbc48ec7125e0b3c58742a38d6e1a4c7f08b030e4e1cbc0f182572e762b24b938ad8852f1adc3498b1b162e2c14397970d127a236c371863101522c32143c28502360a1c7348296850f066414282871636162405084790d6e046c15d82c50abe2c1c734853b0b4e424468782a2858b2c6c20b8b071cd214fa15dc199050a0a1c050811b057616ec58d85890d262c1c2d390911192226c46d9459082e157c1a1936c857716ec0cc8285050e2c6c05084790d6e046c2ee8b070b4e424429e8d0b0547232445188db057613aa14bc281002a15a47c942878332028408d82a3052e41f4afb893d161a236c39e889f0da60a1a151c2851cd10a5e050811b0e7e3f8483e95f7127a2bfc46d82a30c5e1adc23c88a309ce10b48ef82879fb60aa2142c1f9006602842e581af8e76276447187bb07d207948f89237035e17ac16284dc83f3172c08d80a1033207e4a9b82a91fb6240482a82852d1a2c5a142c6930c063f6c47e965f11fe1f5c480905508f21adc6d492eb2d1a2b7c554958b043907e60fc937716162c3439382f31422169c57f41f983f20bcc35b82851616045c58642858e821b3c98183d305f2097c3b884790d6e1a4c8658efd11fe21bcb1a41f995c22b7c0fc8727055228442d38ad884c7005c55441998b6a030699680a102360a140608b1900325be2060c77908f21adc3498017025a2aa449e86ad2dd2226c45188db0f162b7c7ed90cb26a60c041318f2d014e1fac0cc87f50b8203042754285814211e435b811b0d260a14143812d082a24f449d82a911ca236c42c90cb0dc60bfc180862f0c6218ec14b82e710360c0c182d2e315950c0e397872907260c7c0cd915d1ce60d12173c12d127a236c00b80a915490a16050811b050a0a1e00c8eb8850b)) (q (ReplayFast.packedGroup 6 0x14c7b585f10bce3d7c7b381a11cc216540d481ab03c236fc7a7808501be138496480c30fee205c0bc4053835a01640dc8e6100b6385c0838e9f00aa014c9e5405b82b234040e28f4f14260ddc4f040599d3e014c7b1814f038a06e40e18f4f1cc236fc4dd82c71dc60dcc509405794263d3a02ac0db038636fa029c05300a206e40e292270191014e0dc8d90809b340407480e701b63d7c7808dbf06e24f8c35784b9052613c416993b6808716cc485403180e204c41379008805b1a9c21590bd2272121c26990e5244603e480484712f42007c330858f29b204c42b34005801639a2000c031000a33bc2ab8cf7005a010c6628001199217c42eb8ccf19f215cca028cf101b6477427a8cbe80870014677855b006333d4016800519de0004664856f0ae233e41b48cf0805b010c6628031005a33da018c03119ea00142ab8cee805b00046648105005a333c67980e92799010e0188cf5000a156c677402d800a33bc0188cf508d633cc0008cc9007e0134303860502c6010c6658109005a32e401580830f9220040298cbf01de012402a92cb1989014e0008cc90212014a02ac6050c0e00046648043199604240168cb9005600fc04187cd106e33cc072800519de00c467a846b009a01cc11487df00ae117467d402d806233d40028cef005a156c662402d800a33bc0188cf50bce33dc235838b01ea000466480431996042401f804d0c0e1814016818d024e0b54404807f10f2176c67c85730b5e33c424980b71c4e39da021c055008632e202ac03119ea0014677855719ee0004664855b198a0414679804d093e068c65f4043806233d40028cef0ab63314016846b19e60004664803f009a0e2c0d19415097608a465f80df008633c422882b50111010ea4f8ff50da2176c28440318062010c667405381be00146778001199200fc02084d709be527c67840418c0e1814649403183aa15fc259800519de0004664857119e21724a4f40058c0a00c400291e319e9001601886050836014c679846f0082333c0b180fd009208a40028cc508b2113c02a8cfb19e220dc27c8d6f105e33a40a18cd080830014662805319e6010400093c11991014e01886052ce100160188605000a33ec22c841a800b00c4302841b08e6057c303805d08aa113c6798cf1023a33640028ccf00aa03f441b80491ade20bc66881f703ea0cec13c827f274a32e2002c15f023a33640028cbf296a0fe4674400582be047466c8473000233240298321278a33a40028cd480a7181c30180f91972014c66a82bf081e0842029c62100a614ac4cc875919f9014e31083b080632244444883d0fea00c4226805d08ae115422c844f19ea33cc67d8cf100a6336404f8cc500ae03cc07c8cbf1972334ca0482b7057e135c66a9479004e0a2202bc6070c06057c9e2827280a700c422c8cfb08aa33cc22b8cf500a6333c449880900023324026811d02be331402092d48063014c6678889101622444198001199200c406b805701d900c60758cc50062224c02d8cf50002332401f804d1966017c02c8cd9047208b41198ce919aa33441ba835480b30004664803f009a224c018805f0452016c67a80eb198a057c0298ccf1112202c1d58cf300b232fc0788c3b19e215cc67c81bd01db04a4665405980b633d40758cc502be014c66788850fde222444a8031011233c402c80f719720204a088559032a33da044c6050c060222075c889013f202c00093c31991022626f843a80af181c02b80e701c2336465c943b143209e40fa8cd080b72224029805b1996105c04f8cb901d602242bf8001199253142af806127d609d42b782db19f103ae2bf81e4813f014c667857f10a62094026809f03ca33da04fc0e1032a076a02dc80b0002332402692a280b3224c4488001199200fc026860308ca30ec114805f01d63364744824719aa4bbc66840558c06115c22a8459089e33d46798cfb19e2058c07e80ed1ade33547ae8cd080a7010c0298cf48087010c67c85e119f9010e000856f199101060c88185032632e466584c319ed0006026804319aa01540ab836f19da0164677805b198a00041148231045a33ec66c809f01f603c407b8ccf197e32e40c882c71b09000602d8cc5005a0164677805500863354020800119ea01343038603042620f409e8249029233640a88cf308b61f8407480df199e06a465f415188d203fc034414980aa04f412486070c06010c66a8213106a016c662802d00b233bc1b78ced0082000467a804d291233cc23490ef07ee333a09ec6070c06010c66a8213106e20bc02c8cef00aa055c0008cf519a23cdc13c813d08b6117c6798cfb023a094466c86ed04fe32e209ec6070c06010c66a8213106e20bc6688f3700aa0dac02d8365107e234441e8cc5005a01646778157008201343f080d707ba33ec320863f0e8e0bf4aea8cd880b70164677805506ee0dac659948280b301541b78ced02ae010c66a800119ea181c302860308ae016c118822d19f6336420d8891107a08541638cbf0daa119c678856d038633e202ac04319aa000467a86070c0633a41178213106e214c02c805519dd0166674804319aa08bc3038603042620dc0008cf5107e234402c8cfb027a331441781430c1a33420a1c607067e07da09ec00119ea33a43038603008633541178213107e234402c8cfb021a) (q (ReplayFast.packedGroup 6 0x15a4562841f0436087439384fe811702240458ad2812b027c055821d012a5284568409586622b240618acd01122b4c0218ac70ef202ac10e809f012a0aa41388481017205a41df841f07a1030e055821d267a027a05bc57b127102ae564808915a61cbc0218ac72e1a24e4847809505521704240908526dd027e0448ad31592010c5638ac501422b347f0809e812b2b240218ac701122b4cb80809515a22b242d38ac501122b4c0218ac707b242dc49e88db0156232c56640ab80862b1c564808915a60f6404a8ad1216e24e43eb893b11ae169c56285a5267a087439787272f2a13fc54d409581122b4c5648043158e170424083d9216e24e484781c702d24dba021c095159a010c04fd35d15a1010e04a8acd00861694564808915a64aac04f4095808616942da8ad108f602240968ad2808702245698043159a02ac561809515a2005cb748a9a812b010c566808915a61ad456491af012902ae05591af158902ae1d38043159a2b240448ad308fa1a4c20a80a782de0aa2046d2810259010e053877315a2010c0468ac48087010c05392232bfa1a2433e97c301560a6c00286f7261902ae29086cb28de183415640a780861b2c0448ad326ba2b440468ac528ba121c99e909b25ea094c10e8ac305521cbc39383d70d861e6c48b84fe811b023404fca330439023656485a701124aac569404395362b240448ad326ba2b440468acb0d76010c10e933d012b5fac5624043a6ba2b44393808915a62a6c9ae8ad1011a2b2402195851589010e35089250086141a046c453043a023449c87d72f290236564808915a616fc72786c305522b24229821d221e542c562408b802e02b454d4089adf202243dd821c81135be404487bd15990226b7c87b715a226f42e58ac709b25c5c565408595de028458940838f7a435a040c7bd2d7d01fe31694a90c5101c6189800900bf0aa416f82e880bb408c136820f0711016e7728f09057e370a02cc3d90861015e04a808a80ab1d14267405382be2782026c489266900fe1348112806b0cd40118115067100ae38e8034804b10a42639644804350c456e401da3ea0232006c34f023a17da003c5b3085646ac35390bd0365001600380531c8200147538e16800f014c72080051c2e041409f800c800b00747b18005000e17c47af401d800e3d7c00280531c82177cb684007800a014c72080211cc2007406b80fb01de03d40048dbf1af6001c7b1814508b6009426b84df1eb6527c7aa802b101a204489587fb275a02ac17793c88057008473080071ec6014c72081452545009602987ab1c81007600e8007800a179c2ed8f671ed60084730859500a63904084855b1eaa115424e81e1000d007600e8f6300a6390400a96d0803b3d8c22d80531c8205140108e61000a056c01f8f67003a35ec015818f09460394a0787ef0fe622f43f188b10452147402485850ae218f47ad84671ed9007628780050bee3d8c0ad8d01009a04cc8da8025003a53c405a842500a639042e48443287d013628780050bee3d9c0298e411ec605140108e61007e0cec2e481b11b7e15c406f8f5b2222527ca548f551eda127413e8ecb06b63cc4b1e823d2c61008600281a700423d9c7b5810f000a5b9428781a5034646146df855b1eaa11546d285551af5008602980050ab21754bd64005800a014c7208e9f028201342418f67004235eca4380550ab6175c7aa8f5f08aa4fe495440559ece3a7c02685bb00a639040a08f630c02143c02a81bd1cc24eac2b884a51eb60da47aa405580a6390474f814119fe00046df92a10102076c41188250fea44ac0619429014e11e436284a904aa1f9c883857109cd00860108f5f1ece18042ad8f55093a161c0af8e9f009a00140298e41028200fc02a8405080e50847ad405588aa106476f8853045222a4024851d01ee0bfc0044021800a175c7b180531c8215c47ad84f308c64362002ce9f0a06014c72081410ab217f402a8005004a043c44b94071cc25a646df84d701c5001628180550ab217f42ad8f5502be014c0998005112e501c6df84d714ba14a41848f671af6521ca3440058bfa3d9c0298e411d3e3dac0a08021000a35eca438dc7094a20949d5912b1cc250a40c18dbf2a060aca002c0210bfa3ff407c80b514ba04448f8800480ab3dac0298e410ae63d6a029c05b00aa014c1bf837700ad014e02a8e9f009a05640298d0100be076c02e88251006208c3fa805300b2015474f93cb0a16000c73080c3036a36fa02fc15900aa3a7c680814700bb278470b405380aa014cb4c81b7260204d2026c0e1009a35ea02cc05500ba135c0298f6b00b206d46df84e109ca3d7c7ad81e908c611242238e6880b3015474f805d1c2e135c7308d91020e017c02c93ca80bf017470b8e61020e01546c88e9f1d2e3d7a02ec05b0a9e015468092d106f2015a02dc05500a6140a02ccd0101ce038406d8f011af636fc1b893b7097213141694055834201540298f6b035206ac02c8f631cc236fc042805d0bd6016a02ece611c2e041c7b382d728ea1654a1a405b9cc2385c0838f63029636fc7af80df09c24a743fc880500b600bc093405b8676489c064812480b306ac7a781a91b7e06840298f6b1a02043498090b100b23d9c9c2855325a60e0477182c70bd6032424582a880b342c47a78e610b2a03242668b0680ab) (ReplayFast.packedGroup 6 0x100443e887b1f921f5c7d3961d213a419c15486c100960c54213810b25c63ebc586404b87d609343b9881b014a0c6c5528adb15ea14d446f816901cd00963c9800101c20754397838f004a012c1fe887b1f4e189483386c100aa2b74b448ad680ab0e3c1fe887b1f4e189484e872f20ce0154002887f11ae066c9b480430e1a3ae41ab874d0f12484a02ac7c3161226fc21f404b83aa1cbc1c7804a804b0754397838f004a012e6ff82a8804b0fac1c78793000207540708025008605843a380e501de06a40258055079e4f8c77d94bb07fa35d45708b0d155609ec35d92bc81cb058431181df00960f3c00285f50f8e1b3426386fe81c31e4c00081d50e5e0e3c0709505055258ac4a0888308020bc41f090bb21622a8c0d385bf1e99038e25891fa81c3038c0ea872f0e8e0e3c6ff83fd055221ec1ef927f1f4e03840d18625213a0f145898b0d044a4562071c1d50f260e3c00094ba804b066ca5d8ae08003058400081df004a012e91583dd24190096012804b00020e6c1cf816103aa0e3c03f83d7002e2b7c56e817b26ba0f6415483d700fe005c56e86cd0e5e2b843939795125a24cc46b88830e9a100c31782ed0d3a1bfa03fc3d71539012e012800106560f4c8fd804b07b20aa4a6197c924ca06041cf89ed06ae0d645518aa9155655e495580290b4a3d22025c00107a647ec3bb80e3298609c41e283571a3a068c03f804b2f920604abc83750052151c969407f80020f4c07194c3078a47ec1388d1d0346445c00083d300fe038ca6183c506b20d5c004915b0f8d038e045802480ff009403f808b87b20aa203fc00107a647ec1958271078250f4a618357078a0bb4012905f0346069c88b801716022bdc2e095711d850096000832b07a605840ea838f073e0e6c035802505520f5457191fb2a422ab4178808b271e412434583bb0d0a038c03f950081c70aa40d181a70a1239a41608db481172c641e28b1b0e4e47b485a840280ff42cc3bb87452a5a11d40d0838d04460182012c16100020e6c035839f07a6038c0ef84d50116039c0128b0f1f421d143698225087a01fa012cb1901ca009458a40eb879e0012073c5c901a642fc28281d306e613f2045c0e302c200041cd806b073e0f4c0d181a1034e0154587808b0db242fc28294770d0e13f41ba95f48117180c5718b1915fa1af40728b1522322ab412c935d16361c9c34c91ed125e3e0cb2e808b15e1039657e80a115e2039400c909681cb2b8c4c3898b039a2c6a071c001073e2c640ea838f13da54ac93f8b1b155a068c39391ed1266220c20182ed05f6352c58a40e182c2068c070406b82f60f9c0d98b1501422bc2000c00100d60f4c93f833102c242cc0d181a101c21cfc1c6821f09d903861d290eb2a9101ae15483d9055200041e980e100d64974a9081c1155901ae07081df05520cc40b095c9034601ac1d290eb04860ae2035c2a900d6164401c92fd053e2c52070cb070a7a077c198804302c215a42f98019163657243958169202a0684697856725f22bc4106842500d5000600085150551000602183d302c20e3c0708ae3063e02dc2b493050be617d400c92e301c60f3458d8b0f162a0004395869125d61ce490b892d0a76216470f40b7899602da070c04307a605841eb80e1260a17d40718add03c605bc050801715c22b540568a9c81c71f1436683a521d6090c09040e18086038456e80b7086a1a7c140878d205e0f2a070c1e302de0284570909715a9035e17082b9055102de1e6800481572b9c5788ae504c22baa054c02f008500e601c816101520c4428c403188fe00c452740a983be00e2025c0672a4251f417540398f8a00e412d402d8f8a1694536804b015200b2025c04b0a4616242d287c50a6e14d437c84bf26da1582054c523009616243e280fb02c21cfc253404b8ca6148c2c485a50f8a1c0c29b85350d3a466c9e8804b25f100e629b853500d500c61ae80c8805b162401c401d805a2ab42d98031154e10ac36487751866020407b801c806300c48d78aa0806300b455696ef1556135c0198031154a172c0d784d9155100c60168aad006616cc215855f0a9253c49088fd109ae022c36791f300fe2aa40f580a900c65aa2016c08b0b7e02ac55385b3005a2aaca7391390c5e00c455491af23e62a844dc8aa4806344e43178fd108561ad4397965b0e4e24f449d88db11ae1b8c3a596a30a1e15fc2a491ab0992159c031803103fe04ca04bc0b7025900b69bc85b3005a2a948f98aa901ae1ca402180972661035e0558aa7005a2a948f98aa92cb624ec46b872f227218bc9bc85b3255a1d2c2bf9331059900b689c862f0b66185c01689b9154102ae2d9842b24462a84b6197f91549022e0558b0701165bbc58240c3a73601fa045c08b1602030c5818aa301ae1c9c99d937e81af022c58080ab160e1ae435b82a92e9a2bca061c08b16022a8c11b80c3212e022c002807121320f3a061c08b16021eec12b400f88563f440ff8567001e04c420e40ab8116027e58080171545022e2d9808b090e14848d5408b81164d74582408b95461a64579808b160e1b0499e8b031cd250e2045c6a10f7a4c440029371079d022639b853d23d2249c3c086630441010e021808926ba2b34050808b1589022604a8ac300862b1c564808915a62b441e6833d09b6001454d8fe1122e)))) (q (q (ReplayFast.packedGroup 6 0x4d0c49e884f257a4f6c48b8579072e210c17892871236048c1ca80db03b6208c41287f5105e4a7425b93ab03ee0a0a047c07b0f8601a4001801315b900fe03d80690f8600fc0648adc807f023c3b980a500f601a43e1803f01922c2201fc3d700f601a43e1909d127a24e44728fc911be05a4059803f019218bc48a8af70b9202ba059c5bb039202be1f586d901a6536c0e985f5027613ec067403f87ae427449c8fc911be05a435d857927b6245c059872f04b24af41cb83eb056e09e401f84d70b92542c06994db1efe370c0ef8637018a02ec6c0403f80f601a406482790f86000c01f913915d5023e03d856904f227aa03dc0690f8615a403d89db005e2b34b1c82a880f701a413c87c313da01ec317927f02d20f7c4f687c320c600bc0f68af716020724ac4407ba4fe05a4397802f01525c1c74d8b0080d315a4a23806900b70f1402d4073ae7a06ea034c0c9002d016e017801680a7446c3ce404b80061f1a023c3c30009011640d80a8807f2c5455384b715ed00d639387710cce3fdc9ee40038e86000c3de85690f6e1eec2e589bd07de5e0cafc90f52e9e1ac406482a9006a00fc56f8add15b6136456b403f8f6e15a43de80030b9626f43dd978301920aa401a803f16162c2414282f9022e578a01fc7b70ad21ef400185cb137a1eecbc180c9055200d4022803f0096011c57b404b8872012a01fc7af058600fa025c3d50b7a13447b7841302cd01165808047160500d6586808515f62b8421c841307aa2c142de8f6e8037120421c85bd240a4dba001c3e32f06172c2b48003071e2a1479f87bd2a6e544c7e681a100360c4c12083c3063202a407f8045006617e200dc003071e3cfc3a18a850f6e54dca898139034242ac33d8a691f9a0cc43ba801b044e00d41e181ef0152011401984b3036651ea022c7bd0f76079a01ac38f13aa520c30a401b87c61d0c001838f150a1edca9b9513216642ac3418a69006a3f344d383310eea01ec10b8449005201144ea9483003501161f18003071e269c03d8449150a085c03987432a6e544c85586850cf629a401a82af01a24b1a020c04b00b500fe3d7804515f1000e1f180030f7607740ef803f034201043a1833104190106001803f03421ef41f185e126061eec1a68fcd21ea0d5c1cd8fbc807f000c2f0951280070f8c02080530b96000c02881d080070f8c2e5930300a601043de87b70f76000c36b905b200a537c1e84003af0a0f8c2e58053007e01043de85690f6e1eec01789bd02fe06040548a8505524c0c534800329020c4c81c828e800729dc741806906a20be40508e751b6237f476080db028e4f341a081db0006209451a88871bd616c2034cb011626169c7e88aea80a7172ca89803f036a3cfa01fc5cb0f7601044d383310e864ecc9d883e32606544ca9b8f9d006a19ec34280530302584422495d500d2092401f82af015e02d2029c0411f9a1edc1e840418b9654dc2e580ed065a0104afc80f31f99010607683e323f61ef42e5808f03a2014c25994fd062606043db9783137a0cb42b487750e8657e47e6868501ea3b34a4181111ab629dc02080e51b623bd42728eec81eb15a43dd837307364a7c0f884f680a70f8c8fd87b70b960cb43ba95f90e863f34029868501e627541b981f10a8503ce3a18357047e5e1a047c7bd0f6e0f8c3dd80ed137a172c2b4808f0bf247ec9f1831302d21dd43a195f9268a014c97b853b0a9a00cc3d780f30556469419382e502d903ce189805f1abe2baa076c32d07c60f04342844481cb5ecc0708afb0b4e2b92020c05f1da205b201ec03d01ca2c6c58280ed1626595449e8ae115de11f405c817702ea021426b8e0312fe260c05388db109e01b4af2966b01be0102076c03d01ca2c6c58285bf01e62bbc23e8ae1233a00b44d783d724be24f449c88e51f9203d457d84b701d903d62df85a50a4e03d432789bf097a135415485f90d8615fc2c583a320ea012207ac6cb07ae2bbc23e8b0d0c061aec1858aab02020aa412f93df2cd6126c02184a12456363432a83712da503ce01e80e516362c14577847d15c216ec2e4808515f641f449e8939096e23947e480ed955603b415493df008648ac3178645122a2c32076c6cd060e0fac133854124b62c32072c03d0f7a26f4042403d81da00f43de81670b4e2b544de85cb15ca1344179403d81da169c56a8af101e6059c57586b501ea16241eb8a03277a04b40f1893505522a7c49e89390086094c46d87d70efa1c1c7059735007a48ac26a8ae90c5e5e0472f96a704160bb4287968b01ca12ca07ac7c701e703b42d38af115aa169401689af07ae1cbc3939495063e02a42df879d046a24e447287d72f2a2a7c915862f0dea195c32286550ad61354574857f0bf224542e48ae481db2b9c07687bd0f7626f40fc8b0081db2b645738697160e0f5c50182a901da00b44d7872f0e4e4f74a4a909f125a0c749498afe81db2b645738697160e280c1548b0102de0382072c5bb010a03840b385a715d62b545788ae52caa24e43eb92e9015203b44d793bd01ca03be91597350c5e10ba076c7470f8d039e36d948081cb2ab45538a9f1546102455540e195ce0284580406781422c5202bc6d900ad01563a9873f0ea21d9a025c2c11b5a0af46da402582c2075439787470f260e3c0708001004a0bb407d806721d6) (q (ReplayFast.packedGroup 6 0x135c00180990eea0a4424494a90b961372024c0b10091029e2158e130766157a04fc0c3162a2f0c56e408f941e24e495290fb1f8d009655180db0b4e0072000c1df004a000470297d7015e03b4ad88277055201c406685271cd203547c08dd3058e0674b068ee8804b381409a40019c0a04d40b08e0503be00047c08e6909ae399401285eb0bce044c7ba8f790352116c28280a71b8a151411d87ff1162146c6b0824d011d00960008e651efa165406f8b07004a2c0c0168b01013e078c07180a8822700042f38e430ade3de2088c25f07b61b0c3cd410f9602030c2d38aea819b0ac418b8512815f01b4002403b960e2c64399804b01761c9c29e803b0c9e043c49688b5015e2bc48878d2f0b7639a40b48527097a1354259857f0b160124a6080cd085a5cfc0e540af80765b0c025403b807624bc087403b961e02ec58c872711ca0424556803b15fa5b3c48a933b15e100ee05d86990a7a1c9c8d78af1221e34bc01d85bb02d202bc154410f963202ecbca81091559043602580b6821302ec08480431632043c317913915e23ebc4968859021a042c571410f872602ec39987272e0e0e1c48c8af110ae10ac7e885b31c2607cc1d98349023e4c5a084cb190e6602ec3938fd32e4e4834103922b15e22b8c20b862f1f5e24bc496889b11ca216446b832b12521d342bf838f06c61574583910f28b616ec2878109009617da086cb1904d61aa405d8727160e14f485d907f02d205fc6978af108563f442d98e13054a018c2694109963202ec399810b0c5e195432b864512521354587857f122a2bf42938108821748ac98683ed0085041e2d984fe801f0bec2d2800f125e236c05d8691227246bc317957d15f9003e05d979525d62c640218589001d02b623e85a72d7a451a049c05d00a101ae58c80510456017658385490b121f1458a80bb0ad2010c39592eb125e24cc44d888300ba4c7c1c791bd0ace105c89c8af128b6441428785bb0966075400083fc80bb2c5405d862f09d20aa4975892f11b6239439587230e421a443238b0f0d662454bcc86e52f3a2bf455682ed04161b6489f86a901260182028c0bb16321f1458a86910b1215a42b0855f023e01ac02180510e564bac497892d11b6216439f938115c602b418f8345068e0e3c0f987670c5e108c30486470cb62c3c35997990dca2ab4176805d055901ae58c806b0cb6041a035cb190ad216242b081310abe01ac083846d0856019c26a81098b9212ca083c22b1631019e58c8af10f8a019a07fc0ff020b000cb7c40ff80162b5201ec00b160d004e009803c81fb004c0be40858026021207dc01302e103de0098e028017004c00540f58026123a079c013135d03b600983bc81d7004c4bf404b8026012a074c013079d03960098b1681bf004c58240db80262aaa068c01315c1033e0098b0c8193004c57d40c580262bba061c0131625030600989828177004c58d40b3802632ba056c0130799029e6e280df1ee9028e18f876b127624e448787d70cc9026600980ea811f59d483f407b962a0f5c56e401d803a2a7a039cf811d7e0fdc004406d80260f42034c6030d7622ca02dcfd127e2030a022d1d926dd00362fe85f7244250cc0b1800c807f028400c40138026444a00ccaf1002e2a7a009c01300320324009801906ba15a401f80a3241100fe009802f0031004e02280c90f861f0400987af007e098a022c7c30f82004c3d7804500b60eb2022c045075a00fc3e08013168a0f140178aa8808b1f0c009803f0f8201cc12e87af05da15a41d6806d07ae2d9c0228b510d2611f49a9825300f641a449c908f1f9201a4131404580261f0c3e087af075a00fc039825d0ad201b4a85804516b901ee39a95db16dd01ce3e087c30ad2004c3d783ad00da00fc039807b16ce1cdc35a937504c501ee1eb86b50cd654e447e933b0dc901ce3e087c30ad2004c3d783ad00da0f5c01f953916a21a4c4ce899b07ae1ad443d88fd07fe0fec37286e9029a026422e80e9273a1f8c84e882716ce24e40ed908f1f9201a2036c3d70f0a1ad412c93db1ed2080419792bd108623f450a886f031101164ee8262807f15a49ec802f007e0f1c00187c30f82004c3d780ad025a2c0c5768adf127a1a4c0cc847d07ae4ae4b3580a6807f15a496e40138ad2511c01f881b002615a43c29209008a032454e4045807e1f0c2b487852412206c009804501922a9a022c3d70c4a250444189391f9224f442786b5007e1f0c2b487852412206c009804501920074154805f153e5bcc1fd8059029a0aa402f96af00da5bcc82983fb064a036c0ed83951052084a022c03f0ad21e14904881b0026011400e8a9f02de0302022c5690f0a00fc90480c8807f15a401f83d700e6062c0224073ad0600fe01780130f8615a401f8add2dd22a9a01fc02f0ad2000c03d803f015a011456a8393018205bc15483d903b100fe009872f16620e4c394803f2e0e299c956891f122e0f4c1ec85bb11ca3e9c0dd808f15b626fc039408f8cf201ce83e8b3c807f01cc15b83d9007d01ee01780130ad21f04b748a9b059a04b45518729127616fc46b92ad2b0618bc55291d10c56418a039c62f0c6201ca034c5a902e500fe1c9821905f206ea009c00300f6004c01f852d00f61f0c034803f207e023c13c86df05520296397906712723f241d4832511be) (ReplayFast.packedGroup 6 0x2764a76401d883e44e48f9862f009601445b28b6d16b60074168405180a2001c89c91f30c5e012c02c8bf717fe2fb416885ab0129016602586991fa244e412580070412008c025872b23e6001c89c862f00b2238449c91bd13b2012c02e8c83072231da02ec91520fa328a02cc72b26f501468f98007227218bc025805115b62f5c5a18c21122a1cac08d4051a3e6047c00391390c5e3f440f9804b0ed6014434c825900b22fdc5ff8bed0c061af448a84811fbd016634c811f1fa207cc395831f10b901460258b3716da2d6c395831f068e216c48a40078b663f440ff9139049610ac3538007262e159c2a4847300c646ac26980f90ac5001e7e881ff025e04c403180068097012c08280b280971e4c00580c2807f018cb8940398e7e102a01bc0cd01e20ac201ac6db009500c6bca8020804b1d7c01c4021804a008401840258dce00dc373800b004a003a019caa900662a8a018c6e70062002c55640318dce00c401a803780162a8a01ac00b0067009495540318dce002c55440218f7200c4556401d8b560092009c1872495003e2df808880070414010800f000602ec0728013019e007415495d91f4226fc025810d293e483404c401d8e5e0f5c12f86c32c56029449e893901b6236c7e493df008648ac3178645018657ac7e980f680270084007800301760f5c07286bb213a24f449c908f1f920074154825f014a4f7c06d8043245618bc4dc80c90b9246bc06280df00b214f42df806920da030c25080132e05007600780bb00420f5c001909d127a239435d86030c2e03941f5801d019203f44dc968d041618bc061969301b644e4b2e80c4803b003c1f5802101760f5c2e4950b02de034c06280c32232149c8bb80e901963fd47a24003807e003c3e280c3003a003c00180bb018a004c9ca80de803b003c00180bb0f8a030c00b841f01b5003e007801d0e8e00cc26b8035006e000c20f8066806f00d400e96f9006e3e1c58a4037adf200d401984d7003a003c0508036807b1d1c0018092806b00cc01083d7007a00d402181e3011e1704580403d80661b0400e80210f8a24ac016872c806b00cc26b800f006a3f4c5758fe101c100d601984d70142007400780ef003a107c0074033804200cc01a89f5008500d600e839f0e7e448c2c48033006a003c7e997350026059c0468781013a2c22019c035003a1d1c00780210066272c01e898713162c5441d82a9007e0144390805d0a92532c0329498807f4d1c05b403395ee2bf40198003012100f64e5803d0b4e00de20f8af0806b2e6c00ec021006e01ec39783d72eaa00d418f8043096a00fc00e800f07d6017c1338af7060e5a4c92d820b15ea0a74bc0405f804200dc03d872f07ae003c39386c12cfa170ca1c893b10b2235c083805e80f7003c02b81091206007201fc037003a003c01f80571206015c0358727162a5dc449788e507d617244df8679161d01ae293902e80af000c01d403f801e0074010803707ae12d4080950b021e03ea01bc00f020a2c6401f810d0f5e1a440468fd3006d00fe007801d0202003c010810516322be44fa80432456191401f401d820a003c08482a900ae1c9c01097550e5e0f5447480a3008624e40888917124e49b442a8a03003a017c3978727020e003a02fc697001e00840b3810b0c5e1914217401d8b4a008450186970d1e003c00e816700262b948b7850123025a5c90681dd026d0076010800f07aa007202bc2a90042280c34b8aed0d221ebc8d796c322722be401fd7ab161500765078fd30085003e00780030131003e0748021013201fc02585690e8e003c1e9807b07aa0f5c154806b00a201743ad85490e421c8c1af816b0256459c3058061083a015c01f400f813201fc2b4801d01d20084007805f1e95003e010801d271624e404c807f001e020c0408b148107005c84e8b08801f026403f801d0042004c041800f15ee0cf458a400fa77a003a041c0210b921b44a8582a905ba027a02fc69904b22374b36892700863fbc1d4831d092e0fac02f407f803a026401080e90f8a00ec1eb833d06524e2c49c83eb0f8a15a47a580132a162be4260925e803b008404c8083155a5d5403f87c515521c9c3978035063a0074496892711ae3e9c088909d0552586c552401d81321f1400e8aa881072ab45538691004a023200ecfaf00390206007801280430084040800315c61f1456e80d103c6010c00b8a9d01065cd456d40838042000c57187c515ba005c54e80d103c6010c041838515ad020604080208107008404180818102024692380b6810700844e58ae301a21f1456e8ad90b7e10248d780fe81031624010cadf020a2b8c0108ad501a21c9cac28ad88043034456f8727012e0204571872f010600842dd85c915ae1b049be869901210086041809701022b8c56f872f01a200842bf933b1251020e04b808115c62b7c3978ad9122e3e9cb8691af15ad008604b8add0a62020c25981dd03be2b74a4984c709aa08140104097812e0414571409781a22b7c39380968107020c0588ad72a160aa428f85c90086034456f872701022b8c36185150696075c2bf81d5096502c60688adf0e4e020c0408ae315b21cbc36085c12e1a4df449d869911ae02460838a9c81071b6c0864081810226f456b408180062b7429886a1013227c4364808101061dd426b8091000a))) (q (ReplayFast.packedGroup 6 0x44001832d073e1cfc85983e12702592c8b3858900c211d406e95bf005205a40dc802f018e17e2008c023008200441548027007a033c06f81050176012404297f90191012608280bb0eee4c540629085009d00f60118105004e02ec39b80110552037cb2a85bf0a7a24ec45a807480231ae40118041001a00f409682f907b224f44a0884f11060fec198838f002219ac165820b07c24aba008c0230082003401e83d905f204b44a0888307f60e3c198893d11b61ddcaf5862f0b120042020c041004f010c0f1803d004d01060828017017500eebe483b6805f06cc1f380588053092ca2040278046003401a80ae80234c7c02a400d820a5c9c01783e104d64124006829920fe05a40bf82a5054e0044154905f1cd242cc1988027006a0164004803b0d0652fc01480411e8601cc10181610749010600a842109a500ee135877705c607ac2864027ae4e00bc1f0826b2092003414c907f02d205fc15282a700220aa482f8e6906621ddc077809701a607ac0de81a300fa3a0c1ba872480235c9c017821b01520044b93802f04d61ddc734803b006a023401380f08077002417c809e8023004401d8b19160e02ec004910f05f2044c57840118d86014c334801100ba4df2008c6c30f322504441893b11ae03ac07280c107b21ca41c981d726960e5c7d6806322c90036b93802f043609ac83f816907c202a4020820b001a004402d804b00ca0124029847720b1012658c8b070176012488786af15e10196b93811d08ee014c01d8b19160e02ec887936f15e2231c1b680d080a71b0c3cc893b1272250446b908f11064dbc06f8b0312ca25a408183d900ba075c9a583971f5a014c031c5812ba1012e10d86b100960234044806316322c1c05d910f1fa22bc2031c799127a24e4472908f0fae03f402e877d0cd24dbc5798aff07b23b12025c6b10cf6086c024879912721f5c97580e507b20be41c98052809302ec90984e880230104006820b04d641fc0bf816920925c9c01783e1015255e411280110092012c358808f00c6067c58c80bb15fa13645874063927a24e447287d725d603f202cc0a10155012e135846124860dc435482ae809301ec16c80a108c202aa008c17f20be1b6403282a104c90036135907f02fe4124b93802f0eee39a400682a909f6417c36c8290801b5c9c0178e6909ae16ec105821b04d641fc0bf904907c202a43bb8279001a00d4025803b010e0234061962b07b203c449e8941004e213c44182ed2dd60b241fd80d9072603cc6bf400d856e09ac83f817f21661ddc0248087021e01a4052809f001a0044b91805903460792024c2b705f2002405880e70482048474483e70a0a471c008828d00de440a020c26b20fe05fcb93802f07c24124198877703e2010473480651302043c02d803505f20024150809b01c10106859826b20fe05fc19881f100525c9c1f090490eee0124031808701de03c402d804100fe035405381150122103407f40a79dd23e041638dd2808303bc08f93b70081018e017803500c6035c0d1807280c703843a2839d2f0d0126198826b03e25c9c1f0907f216641240dc899707061d149d88049014e4c32024d72727624fa49d9817f005209ac3bb808701e2112400a804902ca13da024c2af009202d2013c26b20fe04740438027024e018c07c806928c1049eb93802f007618bc0fe9727005e1cdc054826b2af252dc19b805b041658ac1ec893b2f02235c9a58b0a80b3161c2c5810c8043541402c4017802e036a00ec021003900de01b801c807300e400e403180620072092cb9b00390096012801c807f00fc00e406b80d60072091d1790039048636d94ce801b003400e40ab8db602aa016c02d003901c636d8070810b1b6c042411fac86007208ec4410039046e0fd801c82334cf400e41178a4a007208ac3330039044e14a801c822357ec00e40cb8196007200fc01f0039043e852801c821b124400e40f581ea0072085d17f003904261dc801c820f0c4400e4101a7c2007207fd645003903ee661801c81f35b8400e40f185ea0072077d693003903a6862801c81c7576400e40e18db6537a069d4ad0039034692b801c819b433c00e40c3a8ba007205bd1f7003902ce9ad801c81631b6c93340a78db6470a052d14b0039028e8c0801c813f45bc00e409da2da007204cd18d0039025e88c801c812b192c00e40938f8a0072048c6f70039023e366801c811b1b2c00e40898d8e0072043c6a30039020e34e801c8103197400e407f861e007203dc307003901e6298801c80d3149c00e4067861a0072031c6ff0039017e381801c80bb1c9c395821c80b747ec0434059820a002c154404d8b824c92025c5ed02b9006e35e801a8093151c026401f803e5c2a00ec04b00b20414024800b0b7e00740444059820a002c58a401d803a043a028c7370d320f64b07870902310126082800b1601007600e80490b663f440fe83b3262d012600e80071fa244e4125842b0b6637cc2b385890b1643740d983e4804700bc001401da35e44e400e802308e616cc05340239fa200740fe9139049610ac2d983b30abe057c02482f6803b3f4489c824b000e007403c85b31fa244e4125842b0cc2008ca78815f10e5008e2d98fd12272092c104801f0856016c1f28d5b0a66402200ec0071fa244e4125801d0392107c1048023237a) (q (ReplayFast.packedGroup 5 0x1c04680870126027c00a8109014a045c0338593004a01dca28815b0ac10026003800101be0024b8080c8801300b400640058002037c0068007005a0004003800d019a02ec0498119018a1cdc29e85bf20da23243ec88e5127e5d5c15480fb00d618bc04a80c9122a033a000c0030002001c002800901260464016800f008e010c395801b00222b9cb318af28037024c03485c91d4a0422008c007000600140048093001e011c021872b005a47ac000400f800e0072004c003000200340194005800a000439b8003000e00245819795124e3e9cb15907d05522bcc0348018801300140008699000e16fc00785a500120aa4361964700a203cc23b8079235500260008005001e000c13c83310eee001c04782712f925414932806d02d25a3c493803101e646bc00f803e800b001c01688dd124e3e9c00080070126065c003808f007100060038105002e2c643938b0700060024002804707c214f40088af1221e34bc2dd8e6902d201a400c80ed000200dc0e74011800e041400b800304360f840048005008e00740088927217224b446b8b190e4e2c1c3bb807901662c3c00d8afd1cd25b5401585a52d45006e2e4811b022100662e4803a802f001c09240118d32001c08293dd11ba00b458c4005800a02bc004c0070126015a002c003000e00340498005000e000c006810b04d6021c198907f0e7e0f84583816922ce00245878011021a005c317810701462bf401682d0802f001c02f81230a1e006c57e4011800e02042c640098202027405b846301e9001e00183e100060414004800701761ad4096893d11b6005c00880f72bd61b94bf982a8802f001c06f8003020a02ec00b826b019212041a940118006041400380bb002e1abc24980df0b7e14f40968941110624ec45a893d11b62394135873700121ddc26b901b262a033c154974905f20f6421986eb292e20ac1ff400780060414008802304e2009c05780ed02d2095c05680070031009e00191fb00864bac49390b903c6008c13897dd0006041458387770069008e004800300220aa403884e923f6010a004c0110c5e009c0118029055201c417c800905324c32014c0270052000c082877724ca05a401791fb00864bac0f18927160e42e401ac0ad15e2130498a936f09022bf2017c003004e49940c081692f9200a43178105002202bc12b80ad037e0062014c0030662000c08280bb025a2504441893b116a24f446d801704d61cdc07580c10eee0f040b480df0b7e14f405c804f0cd2120406280c90d5e406c98a80cf055218d431983d9294e5794a4b9724804f0cc400140238006004490191bb00e100460828569006a) (ReplayFast.packedGroup 3 0x2041400540018006000406f8105017616fc004832d000e020c00282a924ca038c0748169019e11dc0224005820a000400b80e501be14f405d85bf0e6e001406d80eb01821b0c1ec825505e25d5c49e893b1282213c45a888321fa02f400680c9009a02fc1fd8013292e0e549da91310b02436a006c3e10002041405d876d000a001c2e4800d1a0a032c04c85691b02031424d8f7a801b0f8400081050176001c2e480691f02006404540098002041405d800501b6001c021806d01be0084858963902d203940168e14800b000c000800d000e001408580ba800b0014135800d0eee001c004810f09de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39687 : (runProg 6 (evenMask 217) (s39687,get4 s39687 0) p39687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h64 h78 h79 h91 h96 h106 h109 h112 h114
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u107 := (R u43 Z2189 43)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s39687 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R Z4481 u109 109),Z901,Z901⟩,⟨(R (R u32 Z1631 32) u64 64),Z5410,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 Z2506 112),Z7109,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3617,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1095,Z4720,Z1095,Z1095⟩,⟨(R u53 Z1885 53),Z5748,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z7430,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z384,Z3828,Z384,Z384⟩,⟨(R u32 Z1202 32),(R (R Z4879 u78 78) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2022,(R (R Z6568 u30 30) u64 64),Z2022,Z2022⟩,⟨Z2909,(R (R Z7651 u30 30) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z639 79),(R Z4042 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 Z1387 91),Z5194,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2250 43),Z6853,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7795 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,Z4511,Z956,Z956⟩,⟨(R u114 Z1744 114),Z5538,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,(R Z7157 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z243,Z3683,Z243,Z243⟩,⟨Z1117,(R Z4757 u78 78),Z1117,Z1117⟩,⟨Z1938,Z5864,Z1938,Z1938⟩,⟨(R u117 Z2782 117),Z7455,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z446,Z3864,Z446,Z446⟩,⟨(R u57 Z1244 57),Z5061,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2059,(R Z6738 u30 30),Z2059,Z2059⟩,⟨(R u121 Z2940 121),(R Z7681 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4185,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 Z1429 91),Z5255,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2320,(R Z6936 u30 30),Z2320,Z2320⟩,Z3237⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3521,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4629 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1803,Z5584,Z1803,Z1803⟩,⟨(R Z2690 u50 50),(R (R Z7256 u30 30) u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z302 u15 15),Z3732,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1137,(R Z4783 u78 78),Z1137,Z1137⟩,⟨Z1963,Z6077,Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z7501,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3886,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1308,Z5110,Z1308,Z1308⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6784,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z3036 121),(R Z7729 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4246,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1499,Z5306,Z1499,Z1499⟩,⟨Z2415,Z7005,Z2415,Z2415⟩,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3583,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),(R Z4647 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),Z5702,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,(R (R Z7361 u30 30) u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z345 4),Z3786,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,(R Z4824 u78 78),Z1176,Z1176⟩,⟨Z1986,Z6477,Z1986,Z1986⟩,⟨Z2878,(R Z7587 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z589 68),(R Z4007 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1337 u122 122),Z5147,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6822,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R Z3099 u122 122),(R Z7760 u30 30),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z811,Z4310,Z811,Z811⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5358,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u112 Z2490 112),(R Z7058 u30 30),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4493,Z911,Z911⟩,⟨Z1680,Z5414,Z1680,Z1680⟩,⟨(R u114 Z2598 114),(R Z7117 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3632,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1100 u30 30),Z4725,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1903 117),Z5752,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R Z7434 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3832,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,(R Z4894 u78 78),Z1215,Z1215⟩,⟨Z2027,(R Z6600 u64 64),Z2027,Z2027⟩,⟨(R u57 Z2916 57),Z7657,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z656,(R Z4046 u78 78),Z656,Z656⟩,⟨(R u91 Z1391 91),Z5206,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6866,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3204,(R Z7822 u64 64),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z4524 u109 109),Z970,Z970⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5561 u109 109),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R Z2661 u113 113),Z7168,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z250,Z3690,Z250,Z250⟩,⟨Z1122,(R Z4765 u78 78),Z1122,Z1122⟩,⟨Z1944,Z5868,Z1944,Z1944⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7459,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3874,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1256 u27 27),Z5069,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u112 Z2065 112),Z6745,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2950 57),(R Z7686 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4197,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1469 u30 30),Z5263,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2357,Z6953,Z2357,Z2357⟩,Z3246⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3533,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4634 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1816 u107 107),Z5658,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u114 Z2696 114),(R Z7289 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R Z307 u15 15),Z3738,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1150,(R (R Z4791 u78 78) u109 109),Z1150,Z1150⟩,⟨Z1970,(R Z6193 u30 30),Z1970,Z1970⟩,⟨(R u117 Z2834 117),(R Z7511 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3982 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1314 u30 30),Z5114,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6791,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3072,(R Z7735 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z752 79),Z4251,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1544,Z5310,Z1544,Z1544⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z7015 u64 64),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3589,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4697,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z5706,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z7392,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3792,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,(R Z4844 u78 78),Z1180,Z1180⟩,⟨Z2000,(R Z6493 u30 30),Z2000,Z2000⟩,⟨(R Z2883 u64 64),(R Z7631 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4019 u78 78) u109 109),Z599,Z599⟩,⟨(R u91 Z1368 91),(R Z5170 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u43 Z2190 43),Z6826,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨(R Z3104 u122 122),(R Z7766 u30 30),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u1 Z825 1),Z4375,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u79 Z1595 79),(R Z5365 u109 109),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u112 Z2494 112),Z7071,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z4501,Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5524 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7126,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z213 65),Z3639,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1104,Z4729,Z1104,Z1104⟩,⟨(R Z1919 u109 109),(R Z5831 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2755 53),Z7441,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3839,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),(R Z4898 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,Z6716,Z2033,Z2033⟩,⟨(R u57 Z2921 57),Z7663,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z663,Z4124,Z663,Z663⟩,⟨(R u32 Z1406 32),(R Z5227 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2285 112),Z6879,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3209 u122 122),Z7837,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3491,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4538,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1771,(R Z5565 u109 109),Z1771,Z1771⟩,⟨Z2671,Z7191,Z2671,Z2671⟩⟩,⟨⟨Z270,Z3696,Z270,Z270⟩,⟨Z1126,(R Z4770 u78 78),Z1126,Z1126⟩,⟨Z1948,Z5872,Z1948,Z1948⟩,⟨Z2806,Z7472,Z2806,Z2806⟩⟩,⟨⟨(R u106 Z482 106),Z3878,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5074,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2070 112),Z6764,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3001 57),(R (R Z7696 u30 30) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4221 u109 109),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1474,Z5267,Z1474,Z1474⟩,⟨(R (R Z2374 u42 42) u48 48),Z6971,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3261⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3543,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z4639 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),Z5662,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2700,Z7303,Z2700,Z2700⟩⟩,⟨⟨Z323,Z3743,Z323,Z323⟩,⟨Z1154,(R Z4797 u78 78),Z1154,Z1154⟩,⟨Z1974,(R Z6361 u30 30),Z1974,Z1974⟩,⟨(R u117 Z2844 117),Z7540,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3988 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1319,Z5135,Z1319,Z1319⟩,⟨(R u106 Z2167 106),Z6801,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3083,(R Z7741 u30 30),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z756 79),(R Z4284 u109 109),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5329,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2482 112),(R Z7033 u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3595,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z4710,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R Z5729 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z7411,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3801,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1184 32),(R Z4848 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2007,(R Z6541 u30 30),Z2007,Z2007⟩,⟨Z2894,Z7638,Z2894,Z2894⟩⟩,⟨⟨Z608,(R Z4032 u78 78),Z608,Z608⟩,⟨(R u91 Z1374 91),Z5185,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u43 Z2198 43),Z6835,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7781 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z859 u113 113),Z4411,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u79 Z1599 79),Z5371,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u112 Z2498 112),Z7077,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z948 91),Z4506,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1734 u42 42),Z5530,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z7141,Z2634,Z2634⟩⟩,⟨⟨Z225,Z3671,Z225,Z225⟩,⟨Z1113,(R Z4751 u78 78),Z1113,Z1113⟩,⟨Z1931,(R Z5835 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2762 53),(R Z7449 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3859,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u96 96),(R Z4902 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2052 u48 48),Z6732,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2928 57),(R Z7672 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4174,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1418 u27 27),Z5234,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,⟨(R Z3232 u64 64),(R Z7850 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4549,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u43 Z1782 43),Z5580,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2675,(R Z7237 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R Z279 u78 78),Z3722,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1130,(R Z4779 u78 78),Z1130,Z1130⟩,⟨Z1954,(R Z5989 u30 30),Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7482 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3882,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u121 Z1280 121),Z5087,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z6776,Z2079,Z2079⟩,⟨(R u57 (R u43 Z3013 43) 57),Z7702,(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4233,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1495,(R Z5290 u109 109),Z1495,Z1495⟩,⟨(R u106 Z2391 106),(R Z6981 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3295⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4643 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R Z5685 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2706 114),Z7340,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3754,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1162,(R (R Z4818 u78 78) u109 109),Z1162,Z1162⟩,⟨Z1978,(R Z6453 u30 30),Z1978,Z1978⟩,⟨(R u117 Z2848 117),Z7575,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4003 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1326,Z5143,Z1326,Z1326⟩,⟨(R u106 Z2175 106),Z6818,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3095,(R Z7751 u30 30),Z3095,Z3095⟩⟩,⟨⟨(R u32 Z772 32),Z4301,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1562 32),Z5338,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2486 112),Z7048,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3613,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z4716,Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z5744,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z7425,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3809,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1191 32),(R Z4856 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2013,(R Z6557 u30 30),Z2013,Z2013⟩,⟨Z2904,(R Z7642 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z621 u15 15),(R Z4038 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 Z1379 91),Z5189,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u43 Z2213 43),(R Z6845 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3158,(R Z7790 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z891,Z4418,Z891,Z891⟩,⟨(R u32 Z1623 32),(R Z5394 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2502 112),(R Z7081 u64 64),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z903 114),(R Z4482 u109 109),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5411,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7112,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3619,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1097 u30 30),Z4721,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u53 Z1888 53),Z5749,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),Z7431,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,Z3829,Z387,Z387⟩,⟨Z1209,(R (R Z4880 u78 78) u109 109),Z1209,Z1209⟩,⟨Z2024,Z6577,Z2024,Z2024⟩,⟨Z2910,Z7654,Z2910,Z2910⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4043 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1388 91),Z5197,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2252 43),(R Z6855 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3183 u30 30),(R Z7796 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R Z4521 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5539,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2658,Z7159,Z2658,Z2658⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨Z1118,(R (R Z4760 u78 78) u109 109),Z1118,Z1118⟩,⟨Z1939,Z5865,Z1939,Z1939⟩,⟨(R u117 Z2783 117),Z7456,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z452,Z3866,Z452,Z452⟩,⟨(R u57 Z1245 57),Z5062,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2060,Z6739,Z2060,Z2060⟩,⟨(R u121 Z2944 121),Z7682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4186,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 Z1430 91),Z5256,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2321,Z6939,Z2321,Z2321⟩,Z3242⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3527,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4630 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1813 u107 107),Z5585,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2692 u50 50),(R Z7264 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R Z303 u15 15),Z3733,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1140,(R Z4785 u78 78),Z1140,Z1140⟩,⟨Z1965,(R Z6100 u64 64),Z1965,Z1965⟩,⟨(R u53 Z2821 53),(R Z7502 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3894 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1310 u30 30),Z5111,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 Z2100 57),Z6787,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7731 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4248,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1531,Z5307,Z1531,Z1531⟩,⟨(R u43 Z2418 43),Z7006,(R u43 Z2418 43),(R u43 Z2418 43)⟩,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3585,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R Z4648 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),Z5703,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z7367,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3787,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R Z4825 u78 78),Z1177,Z1177⟩,⟨Z1992,Z6481,Z1992,Z1992⟩,⟨(R Z2880 u64 64),(R (R Z7596 u30 30) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4008 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1338 u122 122),(R Z5167 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6823,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3100 u122 122),(R (R Z7762 u30 30) u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u1 Z814 1),Z4311,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1592 91),Z5359,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2491 112),Z7064,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z4494,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5416,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2599 114),(R Z7118 u30 30),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3633,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1101 u30 30),Z4726,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1907 117),(R Z5828 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z7438,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3833,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1218,(R Z4895 u78 78),Z1218,Z1218⟩,⟨Z2028,Z6657,Z2028,Z2028⟩,⟨(R u57 Z2917 57),Z7658,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z657,(R Z4047 u78 78),Z657,Z657⟩,⟨(R u91 Z1392 91),Z5207,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6870,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3205 u122 122),(R Z7829 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3475,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4533,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5562 u109 109),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R Z2663 u113 113),(R Z7169 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z251,Z3691,Z251,Z251⟩,⟨Z1123,(R Z4766 u78 78),Z1123,Z1123⟩,⟨Z1945,Z5869,Z1945,Z1945⟩,⟨(R u117 Z2787 117),(R Z7460 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3875,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5070,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2066,Z6746,Z2066,Z2066⟩,⟨(R u57 Z2953 57),(R Z7687 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4199,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1470 u30 30),Z5264,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2358,Z6965,Z2358,Z2358⟩,Z3258⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3534,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4636 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1817 u107 107),Z5659,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2697,Z7295,Z2697,Z2697⟩⟩,⟨⟨(R u79 Z315 79),Z3739,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1151,(R Z4794 u78 78),Z1151,Z1151⟩,⟨Z1971,(R Z6253 u30 30),Z1971,Z1971⟩,⟨(R u117 Z2835 117),(R (R Z7530 u30 30) u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3984 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1315,Z5127,Z1315,Z1315⟩,⟨(R u106 Z2163 106),(R Z6792 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3073 u64 64),(R Z7737 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z753 79),Z4266,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5311,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z7021 u64 64),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3318⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3591,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),Z4701,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z5707,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7394 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3794,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,(R Z4845 u78 78),Z1181,Z1181⟩,⟨Z2001,Z6509,Z2001,Z2001⟩,⟨(R Z2884 u64 64),(R Z7633 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z605,(R (R Z4020 u78 78) u109 109),Z605,Z605⟩,⟨(R u91 Z1370 91),(R Z5171 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u43 Z2191 43),(R Z6828 u64 64),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7767 u30 30) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4392 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5368,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u112 Z2495 112),(R Z7072 u30 30),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u27 27),Z4502,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1703 65),Z5527,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7133 u30 30),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z214 65),Z3641,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1105,Z4730,Z1105,Z1105⟩,⟨Z1924,(R Z5832 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z7443 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1230 u96 96),(R Z4899 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2036,Z6725,Z2036,Z2036⟩,⟨(R u57 Z2922 57),(R Z7666 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z665,(R Z4160 u109 109),Z665,Z665⟩,⟨(R u32 Z1407 32),Z5231,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2287 112),(R Z6880 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,(R Z7841 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4545,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u43 Z1773 43),Z5577,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2672,Z7193,Z2672,Z2672⟩⟩,⟨⟨(R Z275 u78 78),Z3716,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1127,(R Z4772 u78 78),Z1127,Z1127⟩,⟨Z1949,(R Z5914 u30 30),Z1949,Z1949⟩,⟨(R u53 Z2807 53),(R Z7473 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3879,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5077,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 Z2071 112),Z6767,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u43 Z3002 43) 57),Z7699,(R u57 (R u43 Z3002 43) 57),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4222 u109 109),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1476,(R Z5287 u109 109),Z1476,Z1476⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6976,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3557,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1023,(R Z4640 u109 109),Z1023,Z1023⟩,⟨(R u4 Z1827 4),(R Z5682 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2703 114),Z7304,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u79 Z327 79),Z3745,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1158,(R Z4798 u78 78),Z1158,Z1158⟩,⟨Z1975,Z6377,Z1975,Z1975⟩,⟨(R u117 Z2845 117),(R Z7563 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3996 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1320,Z5136,Z1320,Z1320⟩,⟨(R u106 Z2169 106),(R Z6805 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3085,(R Z7744 u30 30),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z757 79),Z4293,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1553,(R Z5332 u109 109),Z1553,Z1553⟩,⟨(R u112 Z2483 112),(R Z7035 u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),Z4712,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5730 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7417,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3803,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1186,(R (R Z4851 u78 78) u109 109),Z1186,Z1186⟩,⟨Z2008,(R Z6545 u30 30),Z2008,Z2008⟩,⟨Z2899,Z7639,Z2899,Z2899⟩⟩,⟨⟨Z609,(R Z4033 u78 78),Z609,Z609⟩,⟨(R u91 Z1375 91),Z5186,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u43 Z2207 43),(R Z6838 u64 64),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7784,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,Z4412,Z864,Z864⟩,⟨(R u32 Z1611 32),Z5372,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2499 112),Z7078,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4508,Z950,Z950⟩,⟨(R (R Z1736 u42 42) u50 50),Z5531,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2635,Z7142,Z2635,Z2635⟩⟩,⟨⟨Z228,Z3675,Z228,Z228⟩,⟨Z1114,(R Z4752 u78 78),Z1114,Z1114⟩,⟨Z1933,(R Z5836 u109 109),Z1933,Z1933⟩,⟨(R u53 Z2763 53),(R Z7450 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u96 96),(R Z4903 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2055 u48 48),Z6733,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2929 57),Z7674,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4177,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1422 91),Z5247,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2316,(R Z6900 u64 64),Z2316,Z2316⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z88,Z3503,Z88,Z88⟩,⟨(R u4 Z989 4),Z4550,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z5581,Z1788,Z1788⟩,⟨Z2683,(R Z7250 u30 30),Z2683,Z2683⟩⟩,⟨⟨(R Z280 u78 78),Z3726,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1132,(R Z4780 u78 78),Z1132,Z1132⟩,⟨Z1957,(R Z5992 u30 30),Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z7483,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3883,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1288,Z5103,Z1288,Z1288⟩,⟨Z2083,Z6781,Z2083,Z2083⟩,⟨(R u121 Z3026 121),Z7703,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4238,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1496,(R Z5291 u109 109),Z1496,Z1496⟩,⟨Z2401,(R Z6991 u64 64),Z2401,Z2401⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3568,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1033 53),(R Z4644 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1836 4),(R Z5686 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2707 114),(R Z7342 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3756,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,(R Z4821 u78 78),Z1165,Z1165⟩,⟨Z1981,Z6457,Z1981,Z1981⟩,⟨Z2859,Z7576,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),(R Z4004 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1328,Z5144,Z1328,Z1328⟩,⟨(R u106 Z2177 106),(R Z6819 u30 30),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3096,(R (R Z7753 u30 30) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4302,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1568,Z5339,Z1568,Z1568⟩,⟨(R u112 Z2487 112),Z7053,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3614,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1079,Z4717,Z1079,Z1079⟩,⟨(R u53 Z1877 53),Z5745,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2737 117),Z7427,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1197 32),(R Z4857 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2014,(R Z6561 u30 30),Z2014,Z2014⟩,⟨Z2906,(R Z7643 u30 30),Z2906,Z2906⟩⟩,⟨⟨(R Z622 u15 15),(R Z4039 u78 78),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u91 Z1381 91),Z5190,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u43 Z2214 43),(R (R Z6847 u30 30) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3179 u64 64),Z7791,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z895,Z4419,Z895,Z895⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5395 u109 109),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u112 Z2503 112),Z7095,(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3415,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z905 114),(R Z4483 u109 109),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1659,Z5412,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7114,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3620,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1098 u30 30),Z4722,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u53 Z1891 53),Z5750,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),Z7432,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,(R (R Z4881 u78 78) u109 109),Z1211,Z1211⟩,⟨Z2025,Z6589,Z2025,Z2025⟩,⟨Z2911,Z7655,Z2911,Z2911⟩⟩,⟨⟨Z653,(R Z4044 u78 78),Z653,Z653⟩,⟨(R u91 Z1389 91),(R Z5200 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6859,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3199,Z7805,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R Z4522 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1749 106),Z5540,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2659,(R Z7162 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z248,Z3686,Z248,Z248⟩,⟨Z1119,(R Z4763 u78 78),Z1119,Z1119⟩,⟨Z1942,Z5866,Z1942,Z1942⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7457,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z461,Z3868,Z461,Z461⟩,⟨(R u57 Z1253 57),(R Z5065 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2061 112),Z6742,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7684 u64 64),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u79 Z734 79),Z4188,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1446 u96 96),Z5257,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2348,Z6940,Z2348,Z2348⟩,Z3243⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3528,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4631 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,Z5586,Z1814,Z1814⟩,⟨(R u114 Z2693 114),Z7274,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z304,Z3735,Z304,Z304⟩,⟨Z1143,(R Z4787 u78 78),Z1143,Z1143⟩,⟨Z1966,(R Z6129 u30 30),Z1966,Z1966⟩,⟨(R u53 Z2822 53),Z7506,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3977 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1311 u30 30),Z5112,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 Z2102 57),Z6789,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7733 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4249,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1533,Z5308,Z1533,Z1533⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7008 u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3586,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1044,Z4693,Z1044,Z1044⟩,⟨(R u68 Z1853 68),Z5704,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z7369 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3789,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,(R Z4838 u78 78),Z1178,Z1178⟩,⟨Z1995,(R Z6489 u64 64),Z1995,Z1995⟩,⟨(R Z2881 u64 64),Z7602,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4017 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1339 u122 122),(R Z5168 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6824,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3101 u122 122),(R Z7763 u30 30),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u1 Z817 1),Z4312,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u79 Z1593 79),Z5361,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u112 Z2492 112),Z7065,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z4497,Z924,Z924⟩,⟨(R u65 Z1692 65),Z5417,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2602 114),Z7119,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3635,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1102 u30 30),Z4727,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1909 117),(R Z5829 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7439,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,(R Z4896 u78 78),Z1221,Z1221⟩,⟨Z2029,(R Z6669 u64 64),Z2029,Z2029⟩,⟨(R u57 Z2918 57),(R Z7659 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z659,(R Z4048 u78 78),Z659,Z659⟩,⟨(R u91 Z1393 91),Z5223,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2282 106),Z6871,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3206 u122 122),(R Z7831 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3488,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4534,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5563 u109 109),Z1765,Z1765⟩,⟨(R Z2665 u113 113),(R Z7171 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z254,Z3692,Z254,Z254⟩,⟨Z1124,(R Z4767 u78 78),Z1124,Z1124⟩,⟨Z1946,Z5870,Z1946,Z1946⟩,⟨(R u117 Z2788 117),Z7465,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3876,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 Z1268 121),Z5071,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2067 112),(R Z6747 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,(R Z7691 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z738 79),Z4206,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1471 u30 30),Z5265,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2368,Z6968,Z2368,Z2368⟩,Z3259⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3536,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z4637 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨Z2698,Z7296,Z2698,Z2698⟩⟩,⟨⟨(R u79 Z316 79),Z3741,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1152,(R Z4795 u78 78),Z1152,Z1152⟩,⟨Z1972,Z6301,Z1972,Z1972⟩,⟨(R u117 Z2836 117),Z7533,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3985 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1316,(R Z5130 u109 109),Z1316,Z1316⟩,⟨(R u106 Z2164 106),Z6799,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3074 u64 64),(R Z7738 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z754 79),Z4270,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5312,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u79 Z2447 79),(R Z7026 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3593,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),Z4702,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R Z5727 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z7396 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3799,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R Z4846 u78 78),Z1182,Z1182⟩,⟨Z2003,(R Z6533 u30 30),Z2003,Z2003⟩,⟨(R Z2885 u64 64),Z7636,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z606,(R Z4029 u78 78),Z606,Z606⟩,⟨(R u91 Z1372 91),Z5183,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u43 Z2194 43),(R Z6829 u30 30),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7768 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),Z5369,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2496 112),Z7073,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),Z4503,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1706 u113 113),Z5528,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7134 u30 30),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z218 65),Z3642,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1107,Z4731,Z1107,Z1107⟩,⟨Z1926,(R Z5833 u109 109),Z1926,Z1926⟩,⟨(R u53 Z2757 53),(R Z7444 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1231,(R Z4900 u78 78),Z1231,Z1231⟩,⟨Z2040,Z6727,Z2040,Z2040⟩,⟨(R u57 Z2926 57),Z7669,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z667,Z4169,Z667,Z667⟩,⟨(R u32 Z1412 32),Z5232,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2299,(R Z6882 u64 64),Z2299,Z2299⟩,⟨Z3230,(R Z7845 u64 64),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4546,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u43 Z1776 43),Z5578,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2673,Z7197,Z2673,Z2673⟩⟩,⟨⟨(R Z276 u78 78),Z3719,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1128,(R Z4773 u78 78),Z1128,Z1128⟩,⟨Z1950,Z5981,Z1950,Z1950⟩,⟨(R u53 Z2808 53),Z7475,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5080 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2073 112),(R Z6769 u30 30),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3010 57),Z7700,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4223 u109 109),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1479,(R Z5288 u109 109),Z1479,Z1479⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6979,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3291⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R Z4641 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R Z5683 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2704 114),Z7334,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z330,Z3746,Z330,Z330⟩,⟨Z1160,(R Z4814 u78 78),Z1160,Z1160⟩,⟨Z1976,(R Z6409 u30 30),Z1976,Z1976⟩,⟨(R u117 Z2846 117),(R Z7565 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4001 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1322,Z5137,Z1322,Z1322⟩,⟨(R u106 Z2171 106),Z6812,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3087,(R (R Z7747 u30 30) u64 64),Z3087,Z3087⟩⟩,⟨⟨Z758,Z4294,Z758,Z758⟩,⟨(R u32 Z1555 32),Z5335,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2484 112),(R Z7036 u64 64),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3609,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z4713,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1865,(R Z5731 u109 109),Z1865,Z1865⟩,⟨(R u53 Z2732 53),Z7423,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3806,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1187 32),(R Z4854 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2010,(R Z6549 u30 30),Z2010,Z2010⟩,⟨Z2902,Z7640,Z2902,Z2902⟩⟩,⟨⟨Z618,(R Z4036 u78 78),Z618,Z618⟩,⟨(R u91 Z1376 91),Z5187,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u43 Z2210 43),(R Z6839 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7786 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z887 u50 50),Z4414,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u32 Z1612 32),(R Z5392 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2500 112),Z7079,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z952 91),Z4509,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z5534 u109 109),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2639,(R Z7144 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z237,Z3677,Z237,Z237⟩,⟨Z1115,(R Z4754 u78 78),Z1115,Z1115⟩,⟨Z1935,(R Z5837 u109 109),Z1935,Z1935⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7451 u30 30),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,⟨Z1235,Z5057,Z1235,Z1235⟩,⟨(R Z2056 u48 48),Z6736,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2937 121),(R Z7677 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4179,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1423 91),(R Z5250 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2318,(R Z6916 u64 64),Z2318,Z2318⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z4551,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1794,Z5582,Z1794,Z1794⟩,⟨Z2684,(R Z7252 u30 30),Z2684,Z2684⟩⟩,⟨⟨Z281,Z3727,Z281,Z281⟩,⟨Z1134,(R Z4781 u78 78),Z1134,Z1134⟩,⟨Z1959,Z5993,Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z7484,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,Z3884,Z546,Z546⟩,⟨Z1291,Z5104,Z1291,Z1291⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6782,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z3027 121),(R Z7704 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4243,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1497,Z5303,Z1497,Z1497⟩,⟨(R u43 Z2412 43),(R Z6999 u30 30),(R u43 Z2412 43),(R u43 Z2412 43)⟩,(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3570,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1036 53),(R Z4645 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1837 4),Z5700,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2709,Z7349,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1169,(R Z4822 u78 78),Z1169,Z1169⟩,⟨Z1982,Z6469,Z1982,Z1982⟩,⟨Z2869,(R Z7577 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z586 68),(R Z4005 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1331,Z5145,Z1331,Z1331⟩,⟨(R u106 Z2180 106),Z6820,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3097,(R Z7757 u30 30),Z3097,Z3097⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4306,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R Z1579 u15 15) u27 27),Z5352,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u112 Z2488 112),Z7056,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3615,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1082,Z4718,Z1082,Z1082⟩,⟨(R u53 Z1879 53),Z5746,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z7428,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1198,(R Z4858 u78 78),Z1198,Z1198⟩,⟨Z2016,(R (R Z6565 u30 30) u64 64),Z2016,Z2016⟩,⟨Z2907,(R Z7648 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R Z623 u15 15),(R Z4040 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u91 Z1384 91),Z5191,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u43 Z2215 43),Z6850,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7793 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u114 Z897 114),Z4420,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5396 u109 109),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u112 Z2504 112),Z7107,(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z908 114),(R Z4484 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u1 Z1663 1),Z5413,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7115,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3623,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1099,Z4723,Z1099,Z1099⟩,⟨(R u117 Z1900 117),Z5751,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),(R Z7433 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3831,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R (R Z4882 u78 78) u109 109),Z1212,Z1212⟩,⟨Z2026,Z6592,Z2026,Z2026⟩,⟨(R u57 Z2914 57),Z7656,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z654,(R Z4045 u78 78),Z654,Z654⟩,⟨(R u91 Z1390 91),Z5204,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6860,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3200,Z7812,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,(R Z4523 u109 109),Z966,Z966⟩,⟨(R u114 Z1750 114),Z5541,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2660 u113 113),Z7167,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z249,Z3689,Z249,Z249⟩,⟨Z1120,(R Z4764 u78 78),Z1120,Z1120⟩,⟨Z1943,Z5867,Z1943,Z1943⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7458,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z462 u42 42),Z3873,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1254 57),Z5068,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2064 112),Z6744,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2947 57),Z7685,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4190,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1447,(R Z5260 u109 109),Z1447,Z1447⟩,⟨Z2356,(R Z6945 u64 64),Z2356,Z2356⟩,Z3244⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4633 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1815 u107 107),(R Z5655 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u114 Z2694 114),(R Z7282 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z306 u15 15),Z3737,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1146,(R Z4788 u78 78),Z1146,Z1146⟩,⟨Z1969,Z6145,Z1969,Z1969⟩,⟨(R u117 Z2833 117),Z7510,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3980 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1313 u30 30),Z5113,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6790,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3052,(R Z7734 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z751 79),Z4250,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1535,Z5309,Z1535,Z1535⟩,⟨(R u112 Z2435 112),Z7010,(R u112 Z2435 112),(R u112 Z2435 112)⟩,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3587,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),Z4694,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),Z5705,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),Z7373,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3791,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,(R (R Z4841 u78 78) u109 109),Z1179,Z1179⟩,⟨Z1998,(R Z6492 u64 64),Z1998,Z1998⟩,⟨Z2882,(R Z7604 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z595,(R (R Z4018 u78 78) u109 109),Z595,Z595⟩,⟨(R Z1340 u122 122),(R Z5169 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6825,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3102 u122 122),(R (R Z7765 u30 30) u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u1 Z819 1),Z4373,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1594,Z5362,Z1594,Z1594⟩,⟨(R u112 Z2493 112),Z7070,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),Z4498,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),Z5521,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7124,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z212 65),Z3637,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1103,Z4728,Z1103,Z1103⟩,⟨(R u117 Z1913 117),(R Z5830 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z7440,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z4897 u78 78),Z1224,Z1224⟩,⟨Z2030,Z6689,Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z7661,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z661,Z4122,Z661,Z661⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨(R u106 Z2284 106),Z6878,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3207 u122 122),(R Z7836 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3489,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4535,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u43 Z1770 43),(R Z5564 u109 109),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2666,Z7190,Z2666,Z2666⟩⟩,⟨⟨Z264,Z3694,Z264,Z264⟩,⟨Z1125,(R Z4768 u78 78),Z1125,Z1125⟩,⟨Z1947,Z5871,Z1947,Z1947⟩,⟨(R u117 Z2789 117),Z7471,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3877,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),Z5072,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,Z6750,Z2068,Z2068⟩,⟨(R u57 Z3000 57),(R Z7695 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4210,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1472 u30 30),Z5266,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6970 u64 64),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3260⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3540,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R Z4638 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),Z5661,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,(R Z7297 u30 30),Z2699,Z2699⟩⟩,⟨⟨(R u79 Z321 79),Z3742,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1153,(R Z4796 u78 78),Z1153,Z1153⟩,⟨Z1973,(R Z6309 u30 30),Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z7536,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3986 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1317,Z5134,Z1317,Z1317⟩,⟨(R u106 Z2166 106),Z6800,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3075 u64 64),(R (R Z7740 u30 30) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4281 u109 109),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5328,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2481 112),(R Z7030 u64 64),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3594,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),Z4705,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R Z5728 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R Z7401 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3800,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1183,(R Z4847 u78 78),Z1183,Z1183⟩,⟨Z2005,(R Z6537 u30 30),Z2005,Z2005⟩,⟨Z2893,Z7637,Z2893,Z2893⟩⟩,⟨⟨Z607,(R Z4031 u78 78),Z607,Z607⟩,⟨(R u91 Z1373 91),Z5184,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u43 Z2196 43),Z6833,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7779,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5370,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u112 Z2497 112),Z7076,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z945 91),Z4505,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1712,Z5529,Z1712,Z1712⟩,⟨Z2613,(R (R Z7136 u30 30) u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z219 65),Z3651,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1110,Z4732,Z1110,Z1110⟩,⟨Z1928,(R Z5834 u109 109),Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R Z7447 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3858,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),(R Z4901 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2046,(R Z6730 u64 64),Z2046,Z2046⟩,⟨(R u57 Z2927 57),Z7670,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z670,Z4170,Z670,Z670⟩,⟨(R u32 Z1413 32),Z5233,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2304,Z6889,Z2304,Z2304⟩,⟨Z3231,Z7849,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4548,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u43 Z1779 43),Z5579,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2674,(R Z7201 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z277,Z3721,Z277,Z277⟩,⟨Z1129,(R (R Z4776 u78 78) u109 109),Z1129,Z1129⟩,⟨Z1951,Z5983,Z1951,Z1951⟩,⟨(R u53 Z2809 53),Z7480,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3881,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u121 Z1279 121),Z5084,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2076 112),Z6775,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 (R u43 Z3011 43) 57),Z7701,(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4224 u109 109),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1481,(R Z5289 u109 109),Z1481,Z1481⟩,⟨(R u112 Z2388 112),Z6980,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3564,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1030 53),(R Z4642 u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1833 4),(R Z5684 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2705 114),Z7339,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z334,Z3749,Z334,Z334⟩,⟨Z1161,(R Z4815 u78 78),Z1161,Z1161⟩,⟨Z1977,Z6425,Z1977,Z1977⟩,⟨(R u117 Z2847 117),Z7567,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4002 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1325,(R Z5140 u109 109),Z1325,Z1325⟩,⟨(R u106 Z2173 106),Z6814,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3088,(R Z7749 u30 30),Z3088,Z3088⟩⟩,⟨⟨(R u32 Z770 32),Z4298,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1557 32),Z5336,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2485 112),Z7038,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3610,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z4714,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z7424 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3808,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1190 32),(R Z4855 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2012,(R Z6553 u30 30),Z2012,Z2012⟩,⟨Z2903,Z7641,Z2903,Z2903⟩⟩,⟨⟨Z619,(R Z4037 u78 78),Z619,Z619⟩,⟨(R u91 Z1377 91),Z5188,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u43 Z2212 43),(R Z6844 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7788,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z888 u50 50),Z4417,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u32 Z1614 32),(R Z5393 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2501 112),Z7080,(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),Z4510,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1743 106),Z5537,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2645,Z7148,Z2645,Z2645⟩⟩,⟨⟨Z242,Z3682,Z242,Z242⟩,⟨Z1116,(R Z4756 u78 78),Z1116,Z1116⟩,⟨Z1937,Z5863,Z1937,Z1937⟩,⟨(R u117 Z2781 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨(R u57 Z1242 57),Z5059,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2058 112),Z6737,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2938 121),Z7678,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4182,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u91 Z1424 91),Z5254,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2319,Z6934,Z2319,Z2319⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3506,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4552,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1797,Z5583,Z1797,Z1797⟩,⟨(R Z2689 u50 50),(R Z7254 u30 30),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z291,Z3729,Z291,Z291⟩,⟨Z1135,(R Z4782 u78 78),Z1135,Z1135⟩,⟨Z1962,(R Z6061 u30 30),Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R Z7487 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3885,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,(R Z5107 u109 109),Z1302,Z1302⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6783 u30 30),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7719,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4245,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1498,Z5305,Z1498,Z1498⟩,⟨(R u43 Z2413 43),(R (R Z7000 u30 30) u64 64),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3301⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3582,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R Z4646 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z5701,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2710,(R Z7359 u30 30),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z341 4),Z3784,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,(R Z4823 u78 78),Z1175,Z1175⟩,⟨Z1984,Z6471,Z1984,Z1984⟩,⟨Z2871,Z7586,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z587 68),(R Z4006 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1336 u122 122),Z5146,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6821,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3098,(R (R Z7758 u30 30) u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4309,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u91 Z1590 91),(R Z5355 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2489 112),Z7057,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3351⟩⟩,⟨⟨⟨Z175,Z3616,Z175,Z175⟩,⟨Z1088,Z4719,Z1088,Z1088⟩,⟨(R u53 Z1881 53),Z5747,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),Z7429,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3827,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1200 32),(R (R Z4878 u78 78) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2021,(R (R Z6567 u30 30) u64 64),Z2021,Z2021⟩,⟨Z2908,(R Z7649 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z637 79),(R Z4041 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1386 91),Z5192,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2242,Z6852,Z2242,Z2242⟩,⟨(R (R Z3181 u30 30) u64 64),Z7794,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u114 Z899 114),Z4469,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5408,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u112 Z2505 112),(R Z7108 u30 30),(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39687 ok39687)

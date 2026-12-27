import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 1022413881966198798) (lf 90117)) (node (lf 8412526037914533249156) (lf 8456192005) (lf 6125012668180596998164) (lf 8412526037914533249156)) (node (lf 113813078204559) (lf 8456093740) (lf 999906875724660804) (lf 113813078204559)) (node (lf 8523735087) (lf 963883575726948406) (lf 8523735087) (lf 8523735087))) (node (node (lf 7379454317793767374980) (lf 3277185) (lf 124809335046180) (lf 7379454317793767374980)) (node (lf 1466419) (lf 981902375571374166) (lf 6125057705276382412822) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1008923970718318636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 138546787287098) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 5637505029) (lf 639588118269378572) (lf 14161191059)) (node (lf 16711622809) (lf 3892674588) (lf 6125057710773940551712) (lf 16711622809)) (node (lf 123710025162959) (lf 1117005965339246638) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293443) (lf 9298276018015710412876) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 1026919677798285317) (lf 8191327223218675843084) (lf 18143888236565)) (node (lf 7047028805) (lf 1008918473160097820) (lf 1044938478649671716) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 918833288486420532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 8412697199984778100822) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3539301) (lf 1130512368053829652) (lf 1597575)) (node (lf 7046766631) (lf 1117004866834595916) (lf 8191075026037589147668) (lf 7046766631)) (node (lf 6107603027) (lf 113254932594732) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 1035945568885194806) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 8925921308) (lf 1022424879901212728) (lf 1155085)) (node (lf 64324987297813) (lf 1117012563281772634) (lf 7305793441184017317910) (lf 64324987297813)) (node (lf 136904298930377) (lf 1035953265466703916) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121032761) (lf 1035951066443415610) (lf 8121032761) (lf 8121032761))) (node (node (lf 810731505810817156) (lf 136348368306220) (lf 990874390789013516) (lf 810731505810817156)) (node (lf 12685025441) (lf 113254932529180) (lf 7969786161343779700768) (lf 12685025441)) (node (lf 53332287299617) (lf 1008926169741606958) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 8265123242996786741326) (lf 3162383) (lf 3162383))) (node (node (lf 14966595727) (lf 5637586949) (lf 675618014800035854) (lf 14966595727)) (node (lf 5302214723) (lf 119852807913500) (lf 999890383050244134) (lf 5302214723)) (node (lf 136904835899593) (lf 1135006070466052148) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 1117010363788755030) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1022407285701640218) (lf 1613957)) (node (lf 15637881001) (lf 1117005965339246597) (lf 990888684977258516) (lf 15637881001)) (node (lf 12544308436063486623764) (lf 125351036928044) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 125352782102582) (lf 2023635) (lf 2023635))) (node (node (lf 9961448974183116652550) (lf 119855693643804) (lf 127558584074344) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 123154363039840) (lf 7969714100451206758426) (lf 134702591025301)) (node (lf 121510733439131) (lf 1008905279020367918) (lf 121510733439131) (lf 121510733439131)) (node (lf 1024123) (lf 9150512914241415659596) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 5637521413) (lf 720652911562194956) (lf 1677910037)) (node (lf 55531042086981) (lf 981883680853491740) (lf 7305793446681575456800) (lf 55531042086981)) (node (lf 811075) (lf 98959939256372) (lf 811075) (lf 811075)) (node (lf 3195163) (lf 1035941172449427534) (lf 3195163) (lf 3195163))) (node (node (lf 1297089471455625232) (lf 8926511158) (lf 7305658328797149446158) (lf 1297089471455625232)) (node (lf 44535388921925) (lf 1035947767908483100) (lf 1044938479991849016) (lf 44535388921925)) (node (lf 1958125) (lf 9298167918430513791028) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 8486529217773582450784) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 1022435873407041568) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 125353386082388) (lf 999880487445594132) (lf 11068532857727317475340)) (node (lf 103367511432038939215151126) (lf 963883575726948396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 112158642372666) (lf 8389566517) (lf 8389566517))) (node (node (lf 82209907429036952849072140) (lf 8455946247) (lf 138003608223824) (lf 82209907429036952849072140)) (node (lf 31339772813337) (lf 126452763705446) (lf 7305739400187512029210) (lf 31339772813337)) (node (lf 138553499295948) (lf 117653516009518) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 8265123241897275113548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416458905) (lf 8926511150) (lf 8191183108030599725068) (lf 12416458905)) (node (lf 118211393151171) (lf 136347495350300) (lf 6789149506826970382372) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 981883680853540916) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 1026943867054456916) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 119855693643834) (lf 8191237152325639897102) (lf 12013887651)) (node (lf 1062962225558880396) (lf 1135043453861691420) (lf 972886383780364358) (lf 1062962225558880396)) (node (lf 7315693645) (lf 123151745237046) (lf 7315693645) (lf 7315693645)) (node (lf 3391829) (lf 1135033558391292006) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 124804099866638) (lf 286731)) (node (lf 56628540203047) (lf 112155823800325) (lf 693635711844433940) (lf 56628540203047)) (node (lf 1071970524325265550) (lf 927840484519739436) (lf 999920076843630662) (lf 1071970524325265550)) (node (lf 16040911055) (lf 1117005965339246646) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812062219) (lf 136348502523909) (lf 1022424878693253158) (lf 1812062219)) (node (lf 3557187603) (lf 1117010363385823237) (lf 8191093041535610290198) (lf 3557187603)) (node (lf 66526963769431) (lf 1135024762163740716) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 1026938369496236090) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 119852807585797) (lf 6051198665889813790732) (lf 12013756563)) (node (lf 1414197357163397146) (lf 117653515894812) (lf 738678305187987488) (lf 1414197357163397146)) (node (lf 14967070935) (lf 119852807913518) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 981897974504915022) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 1116991672560844852) (lf 6051198666989325418510) (lf 1279039888305635348)) (node (lf 13490512069) (lf 1135019264605519900) (lf 999889283538616356) (lf 13490512069)) (node (lf 57731273498665) (lf 8265069185507607035956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326257) (lf 8412724221582542372950) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335443) (lf 3457383) (lf 1022401787874983958) (lf 1335443)) (node (lf 3825606697) (lf 112158642372613) (lf 738671708118220820) (lf 3825606697)) (node (lf 5839151123) (lf 123151745204268) (lf 5839151123) (lf 5839151123)) (node (lf 1007699) (lf 1008926169741606966) (lf 1007699) (lf 1007699))) (node (node (lf 42334217805837) (lf 3892543495) (lf 124807724630084) (lf 42334217805837)) (node (lf 11363716796102272647188) (lf 1135026961925505114) (lf 8191246163922941165590) (lf 11363716796102272647188)) (node (lf 1117015867454570648) (lf 1117019159478976556) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456473) (lf 1035953265466703930) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 98966248267908) (lf 138547525812268) (lf 6493947545257412608012) (lf 98966248267908)) (node (lf 4765294659) (lf 123151745138716) (lf 7231952427191074488352) (lf 4765294659)) (node (lf 123710025212121) (lf 1026943867054456878) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326223) (lf 9298140911126400680014) (lf 3326223) (lf 3326223))) (node (node (lf 1269903) (lf 119855827861558) (lf 7969687072256372719630) (lf 1269903)) (node (lf 6107521035) (lf 136347495596060) (lf 8191183127821809025072) (lf 6107521035)) (node (lf 9150634525732254580904) (lf 9150548929844295155764) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309881) (lf 9150593986731289870426) (lf 3309881) (lf 3309881)))) (node (node (node (lf 581639) (lf 3473779) (lf 1022424877887946778) (lf 581639)) (node (lf 3959791659) (lf 1135020364721520718) (lf 8191183112428646236180) (lf 3959791659)) (node (lf 1761367) (lf 8456192044) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1135043453861691446) (lf 2056371) (lf 2056371))) (node (node (lf 927820697673220230) (lf 125353251864604) (lf 124809335308356) (lf 927820697673220230)) (node (lf 9002857885867424759956) (lf 1135032458745249797) (lf 990882088310046746) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 112155286749230) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072827) (lf 981896874993287244) (lf 2072827) (lf 2072827))) (node (node (lf 2214797333) (lf 119852807602181) (lf 6125057699778824273932) (lf 2214797333)) (node (lf 125907840344261) (lf 1116991671687872540) (lf 8191237162221244547104) (lf 125907840344261)) (node (lf 1859779) (lf 963869282075590708) (lf 1859779) (lf 1859779)) (node (lf 3440925) (lf 981902372551442516) (lf 3440925) (lf 3440925))) (node (node (lf 1319057) (lf 112155286781959) (lf 7969786151448175050766) (lf 1319057)) (node (lf 12248998395249496195084) (lf 1026943867054456860) (lf 8191237175415384080440) (lf 12248998395249496195084)) (node (lf 1941675) (lf 1026919679543509044) (lf 1941675) (lf 1941675)) (node (lf 3244363) (lf 9298194964217533874272) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1384583) (lf 3473789) (lf 1022439171941974048) (lf 1384583)) (node (lf 91277957880799342247591950) (lf 136348368306260) (lf 1044956069761974292) (lf 91277957880799342247591950)) (node (lf 119311441748119) (lf 1117005965339246636) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582645) (lf 1008919572671742010) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456909) (lf 98964972404780) (lf 999917871176597592) (lf 11879456909)) (node (lf 66524279119913) (lf 1135043454599921784) (lf 972880883940524058) (lf 66524279119913)) (node (lf 69825498701915) (lf 136347495383086) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529118) (lf 981896877409255500) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 98959939239941) (lf 120958896668684) (lf 1269787)) (node (lf 7896134315035445444742) (lf 113254932627484) (lf 7969741127546529169444) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1116991671687921716) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 123153758814292) (lf 3260711) (lf 3260711))) (node (node (lf 55528357404707) (lf 123154362794042) (lf 999877188910710798) (lf 55528357404707)) (node (lf 1695823) (lf 3624255532) (lf 14765490256) (lf 1695823)) (node (lf 7315497005) (lf 138546787074102) (lf 7315497005) (lf 7315497005)) (node (lf 3539285) (lf 1022398488668962828) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1130491477332590612) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1008918473160097797) (lf 6125039689778361270292) (lf 1035920284480454790)) (node (lf 53331750412365) (lf 1008905279020367916) (lf 122060555403344) (lf 53331750412365)) (node (lf 130857723297968) (lf 119852807913526) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 11476770955) (lf 8925839388) (lf 124809335062566) (lf 11476770955)) (node (lf 3959840787) (lf 117656804900950) (lf 8191147084731138834454) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 1035947767908483116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136356019618006) (lf 117656200593466) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 46731190509587) (lf 123151745122311) (lf 846758103201513484) (lf 46731190509587)) (node (lf 1548473) (lf 126450682658844) (lf 6789149504627947126816) (lf 1548473)) (node (lf 1843297) (lf 136347495596078) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1117005965339295822) (lf 3227913) (lf 3227913))) (node (node (lf 10805797015) (lf 98964973010996) (lf 7231790287708884205582) (lf 10805797015)) (node (lf 15638012101) (lf 981897974504865820) (lf 846777896155938854) (lf 15638012101)) (node (lf 136904835916005) (lf 9298086853637220974644) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473717) (lf 8486529212276024311894) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3342697) (lf 124807187447830) (lf 1089541)) (node (lf 11879653543) (lf 113255335444485) (lf 6494001592850987663380) (lf 11879653543)) (node (lf 14698569923) (lf 138546787041324) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 119855223881782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017453136398098436) (lf 112159246352412) (lf 16845865040) (lf 81000834017453136398098436)) (node (lf 101716973740181) (lf 1026943869403299936) (lf 990910675344359446) (lf 101716973740181)) (node (lf 1794139) (lf 136347898544172) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 1117019159478976570) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777027746147745798) (lf 9060728876) (lf 7969687071156861091852) (lf 10256777027746147745798)) (node (lf 14161584323) (lf 138546786975772) (lf 8191183119025716002848) (lf 14161584323)) (node (lf 123709958095064) (lf 1117018059967332398) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277077) (lf 9298167932724164952142) (lf 3277077) (lf 3277077))) (node (node (lf 1826959) (lf 125353251864630) (lf 6789122473134578204686) (lf 1826959)) (node (lf 14698520779) (lf 1008923970718318620) (lf 891809488611885104) (lf 14698520779)) (node (lf 892971) (lf 8412697181293080428596) (lf 892971) (lf 892971)) (node (lf 3440955) (lf 9150612001129799385178) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3408249) (lf 1022418281220735008) (lf 1630343)) (node (lf 11476942986) (lf 117653516222469) (lf 999902481302142996) (lf 11476942986)) (node (lf 65427317923927) (lf 981896874993221676) (lf 65427317923927) (lf 65427317923927)) (node (lf 9224480056518695862450) (lf 112155823800378) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473615) (lf 136347495137285) (lf 1022435875957178438) (lf 3288473615)) (node (lf 31339772796951) (lf 125353252077668) (lf 990883187821690906) (lf 31339772796951)) (node (lf 139103322218715) (lf 119852807667758) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 1117004865827668044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5972959257) (lf 125353251864622) (lf 7969741114352389636108) (lf 5972959257)) (node (lf 1026932878448541828) (lf 112155286749212) (lf 8191246169420499304480) (lf 1026932878448541828)) (node (lf 59930162274341) (lf 1035926877187260468) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178785) (lf 1135024762163740756) (lf 3178785) (lf 3178785))) (node (node (lf 15100813457) (lf 113254932627463) (lf 828740402130911246) (lf 15100813457)) (node (lf 121509793849541) (lf 123153758814236) (lf 972878680488017976) (lf 121509793849541)) (node (lf 1958059) (lf 9298276004821570879540) (lf 1958059) (lf 1958059)) (node (lf 3490125) (lf 1135030259856408672) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384581) (lf 3383707) (lf 1022413883442593828) (lf 1384581)) (node (lf 1450033) (lf 138547391594580) (lf 990876590483390486) (lf 1450033)) (node (lf 135804250415303) (lf 119852807913516) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 1135020364117164090) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 9060139052) (lf 124809469722718) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 136348502573176) (lf 891797393983979546) (lf 11511308765289750265880)) (node (lf 52232909938767) (lf 112155823800366) (lf 52232909938767) (lf 52232909938767)) (node (lf 8389599329) (lf 1008918475173527628) (lf 8389599329) (lf 8389599329))) (node (node (lf 50031738707987) (lf 918833288956182580) (lf 990899679556829196) (lf 50031738707987)) (node (lf 8486466157489704943750) (lf 123151745237020) (lf 8191147092427720228900) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 918833285667848244) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506477) (lf 125352782102612) (lf 3506477) (lf 3506477))) (node (node (lf 55528894341157) (lf 126452763508794) (lf 6493929535256949604372) (lf 55528894341157)) (node (lf 61029271347279) (lf 5637521452) (lf 999917877149286488) (lf 61029271347279)) (node (lf 16980484325) (lf 963882476215304246) (lf 16980484325) (lf 16980484325)) (node (lf 3473751) (lf 103363489062924) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 124807187431444) (lf 1597573)) (node (lf 1384489) (lf 1035940071326973957) (lf 7305631310497920057364) (lf 1384489)) (node (lf 12396644407632502259728) (lf 1135006070465789996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15839592624) (lf 8456405046) (lf 15839592624) (lf 15839592624))) (node (node (lf 13624270987) (lf 98959536390149) (lf 124809335144496) (lf 13624270987)) (node (lf 1482805) (lf 1026940570868416602) (lf 103364159995926) (lf 1482805)) (node (lf 136904298930391) (lf 1026943867054456876) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440164409) (lf 1117012562409111610) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 46732801187861) (lf 125353386082348) (lf 990873291277369356) (lf 46732801187861)) (node (lf 1515681) (lf 98959536537628) (lf 8191102054232423186464) (lf 1515681)) (node (lf 6510338129) (lf 1008923970718318638) (lf 6510338129) (lf 6510338129)) (node (lf 3195149) (lf 8265105228598277226574) (lf 3195149) (lf 3195149))) (node (node (lf 10805764239) (lf 8925954102) (lf 8191020979543525720078) (lf 10805764239)) (node (lf 5302231115) (lf 1117005965339246620) (lf 999902482510102566) (lf 5302231115)) (node (lf 136904835915945) (lf 1008905279020630068) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 9150621006130030886998) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3457387) (lf 1022435872735952918) (lf 565253)) (node (lf 12416524453) (lf 981897977390645326) (lf 990883187419037716) (lf 12416524453)) (node (lf 64327403610181) (lf 5637619756) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007251) (lf 1135030259721961526) (lf 2007251) (lf 2007251))) (node (node (lf 112159649513604) (lf 8926167068) (lf 15235514556) (lf 112159649513604)) (node (lf 103916265447573) (lf 1135030260326170720) (lf 6493974574551758274586) (lf 103916265447573)) (node (lf 12765696388194831515674) (lf 927840484519739438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9187586568371679461560) (lf 136347898544186) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429659287) (lf 8925921326) (lf 6493974566855176880140) (lf 14429659287)) (node (lf 55531042021443) (lf 918833285130780700) (lf 972880884343177248) (lf 55531042021443)) (node (lf 123709958062240) (lf 126452293746734) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277079) (lf 9298185947122674466894) (lf 3277079) (lf 3277079))) (node (node (lf 1297054836503805968) (lf 136348502523958) (lf 7969714093854136991758) (lf 1297054836503805968)) (node (lf 13893197963) (lf 1135024762163740700) (lf 999895880608383024) (lf 13893197963)) (node (lf 811083) (lf 981883683269722164) (lf 811083) (lf 811083)) (node (lf 3350935) (lf 1035947769519194202) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598021) (lf 3506553) (lf 138001327063072) (lf 598021)) (node (lf 11068262641749675245580) (lf 123151745449989) (lf 891794095449096212) (lf 11068262641749675245580)) (node (lf 52232641470487) (lf 1117004865827602476) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121131093) (lf 1026932871938015290) (lf 8121131093) (lf 8121131093))) (node (node (lf 5435957261) (lf 138547391594524) (lf 124809065988176) (lf 5435957261)) (node (lf 11437512781245968695318) (lf 1135033558256893957) (lf 990888685379911706) (lf 11437512781245968695318)) (node (lf 123160135155916) (lf 138546787041326) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548161054703836) (lf 8265105227498765598796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563877015) (lf 138546786975749) (lf 990888684440387596) (lf 14563877015)) (node (lf 56630687948871) (lf 119852807667740) (lf 990910676015448096) (lf 56630687948871)) (node (lf 107598678058756990325784612) (lf 918833285130829876) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293473) (lf 1035947767908483156) (lf 3293473) (lf 3293473))) (node (node (lf 11476967587) (lf 9060384826) (lf 120958896685070) (lf 11476967587)) (node (lf 130305886822541) (lf 125352782102556) (lf 999920075904106552) (lf 130305886822541)) (node (lf 1663147) (lf 113254932627510) (lf 1663147) (lf 1663147)) (node (lf 3244369) (lf 1117018060370149476) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 3506559) (lf 1022424878559035428) (lf 1646737)) (node (lf 1369121227842846736) (lf 8926511188) (lf 720658409120333846) (lf 1369121227842846736)) (node (lf 8191327264458147414166) (lf 136347495596076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 123151745450042) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 112155286667269) (lf 5903597691702104670220) (lf 5570224147)) (node (lf 16711622837) (lf 138547525828732) (lf 990910675612794906) (lf 16711622837)) (node (lf 12913153249393756520526) (lf 113255335444526) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162371) (lf 1026932873683042380) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426299748362) (lf 981883680853491717) (lf 972854491232206860) (lf 10404369013426299748362)) (node (lf 5973286983) (lf 138546787074076) (lf 882808892064038948) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 8412634130898297126964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 1135043453861691476) (lf 3440943) (lf 3440943))) (node (node (lf 99517145063587) (lf 136348502523962) (lf 7969669061156398088212) (lf 99517145063587)) (node (lf 52232104534031) (lf 125351036829740) (lf 891820483728162884) (lf 52232104534031)) (node (lf 8523735143) (lf 1117004865827602486) (lf 8523735143) (lf 8523735143)) (node (lf 3277145) (lf 124809334849548) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 124807187382286) (lf 286725)) (node (lf 1026919682161262724) (lf 8926511162) (lf 6493947549655459119124) (lf 1026919682161262724)) (node (lf 122609439662223) (lf 98959670804524) (lf 999920076709412932) (lf 122609439662223)) (node (lf 7449731119) (lf 981897974504865846) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3309953) (lf 1022418281623388198) (lf 1138699)) (node (lf 3691421747) (lf 1026938369496236037) (lf 6493992586751244533782) (lf 3691421747)) (node (lf 1777753) (lf 1026938369496236076) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 8456405050) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 8926167084) (lf 7969633027961332547596) (lf 10403111059)) (node (lf 1116994424494424216) (lf 112155286667292) (lf 6493992592248802672672) (lf 1116994424494424216)) (node (lf 15101321431) (lf 1135020364117164078) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 1117004866230616140) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236557) (lf 1026919680013271092) (lf 999920072951316492) (lf 18143888236557)) (node (lf 5973352521) (lf 1026932871938015260) (lf 990899681167441956) (lf 5973352521)) (node (lf 1908841) (lf 927840484922605620) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 9150566962934502342742) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3359079) (lf 1022435872601735188) (lf 1204363)) (node (lf 3288670245) (lf 1135019264605519877) (lf 6125057704176870785044) (lf 3288670245)) (node (lf 5704933443) (lf 5637586988) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 1117010363385823286) (lf 974947) (lf 974947))) (node (node (lf 24740957888523) (lf 9060139036) (lf 972878681226281016) (lf 24740957888523)) (node (lf 11363716797751741530148) (lf 1117012562409111559) (lf 882787995705966614) (lf 11363716797751741530148)) (node (lf 136904298930329) (lf 1117018059967332396) (lf 136904298930329) (lf 136904298930329)) (node (lf 8120901689) (lf 1117015860944044090) (lf 8120901689) (lf 8120901689))) (node (node (lf 83572884127876) (lf 136348502523948) (lf 8191029985643268849676) (lf 83572884127876)) (node (lf 12416589985) (lf 5637521436) (lf 990888685782564896) (lf 12416589985)) (node (lf 6510288929) (lf 1117012562409111598) (lf 6510288929) (lf 6510288929)) (node (lf 3244303) (lf 8412697195586731589710) (lf 3244303) (lf 3244303))) (node (node (lf 1826977) (lf 8926167094) (lf 8191029986742780477454) (lf 1826977)) (node (lf 6107553867) (lf 123151745450012) (lf 999920074696146982) (lf 6107553867)) (node (lf 136904835899561) (lf 98964502904884) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 1135024762298269782) (lf 3211577) (lf 3211577)))) (node (node (node (lf 122887) (lf 3359091) (lf 1022408385213284378) (lf 122887)) (node (lf 1400875) (lf 1117005966212005966) (lf 8191147083631627206676) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 126450682773548) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 1117019159478976566) (lf 2023603) (lf 2023603))) (node (node (lf 9961593089371192508422) (lf 119855827861532) (lf 1022425980218163268) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 1035953265466703877) (lf 990879889286758426) (lf 103915996881045)) (node (lf 121510733373595) (lf 1116991671687872558) (lf 121510733373595) (lf 121510733373595)) (node (lf 1040507) (lf 9298086866831360507980) (lf 1040507) (lf 1040507))) (node (node (lf 2214797335) (lf 8926167086) (lf 7969714092754625363980) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 1008905279020367900) (lf 882793493264105504) (lf 97926090784102505085681668)) (node (lf 811043) (lf 918833285130797108) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 9298276019115222040654) (lf 3277083) (lf 3277083))) (node (node (lf 10625756950164750401552) (lf 9060728886) (lf 747675608838094862) (lf 10625756950164750401552)) (node (lf 42336231399437) (lf 1117012562409111580) (lf 882806687403638840) (lf 42336231399437)) (node (lf 1941731) (lf 1008905281033994292) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 9150612004428334268512) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1106053) (lf 3391869) (lf 120957017284640) (lf 1106053)) (node (lf 11068532859376786243596) (lf 126450682986501) (lf 990910675210141716) (lf 11068532859376786243596)) (node (lf 103367511405016791359471638) (lf 981897974504865836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564565) (lf 113255335444538) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731956877) (lf 9060728860) (lf 127558583386192) (lf 9731956877)) (node (lf 66524279136309) (lf 126452897923174) (lf 990893083426488346) (lf 66524279136309)) (node (lf 1826911) (lf 123151745237038) (lf 1826911) (lf 1826911)) (node (lf 8523800687) (lf 8412697194487219961932) (lf 8523800687) (lf 8523800687))) (node (node (lf 14563942553) (lf 9060728878) (lf 882808890453426188) (lf 14563942553)) (node (lf 127007486173379) (lf 138546787041308) (lf 846768000416923684) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1008905279020417076) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309861) (lf 1035951066443415636) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 119855827861562) (lf 990900779202691086) (lf 8338730055520019054755)) (node (lf 1062970472097464460) (lf 136347898544156) (lf 120959568150598) (lf 1062970472097464460)) (node (lf 7315693613) (lf 125351036928054) (lf 7315693613) (lf 7315693613)) (node (lf 3424597) (lf 1135043453995942008) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 124809334865934) (lf 548875)) (node (lf 88858040197222780681601030) (lf 112159112200268) (lf 990876590349172756) (lf 88858040197222780681601030)) (node (lf 1071978770998050958) (lf 98961684070444) (lf 8560289158177139441734) (lf 1071978770998050958)) (node (lf 16040927409) (lf 1135020364117164086) (lf 16040927409) (lf 16040927409))) (node (node (lf 5033385995) (lf 138547525812229) (lf 1022425978204897318) (lf 5033385995)) (node (lf 3959873587) (lf 1117010364258517078) (lf 7305658333195195957270) (lf 3959873587)) (node (lf 66526963769429) (lf 117656200593452) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 1035945568885194810) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 119855693643820) (lf 6124985642184786214924) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 119852807585820) (lf 990882088712699936) (lf 11585104749883086422042)) (node (lf 14967070927) (lf 123151745450030) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 1008919572671791182) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305635340) (lf 1135006070465789957) (lf 6124985643284297842702) (lf 1279039888305635340)) (node (lf 14564270279) (lf 112158642372636) (lf 8191327236412815376420) (lf 14564270279)) (node (lf 13282196222757367775272) (lf 8412643138097551884340) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375413) (lf 8486511197877514797142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3539303) (lf 1022405086409916438) (lf 1597587)) (node (lf 7046832169) (lf 112159112544332) (lf 7969732111551181389844) (lf 7046832169)) (node (lf 14698602707) (lf 125351036895276) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 1026940568519524406) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 9060171804) (lf 124807858847814) (lf 80999653353768227677749252)) (node (lf 11363716797751741415444) (lf 119855693938778) (lf 972859988790345750) (lf 11363716797751741415444)) (node (lf 1117012018962432152) (lf 1135033558256893996) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775325369) (lf 1117018059967332410) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 8456077317) (lf 6789095450437302304780) (lf 1237015)) (node (lf 97322144410151951708749891) (lf 125351036829724) (lf 828750297735561248) (lf 97322144410151951708749891)) (node (lf 123710025212065) (lf 1117015860944044078) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522833) (lf 981897976920883278) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 123151745204229) (lf 990876589946519566) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 138546787287068) (lf 103365904826416) (lf 99739700883462732043010058)) (node (lf 893027) (lf 9298122882434240004148) (lf 893027) (lf 893027)) (node (lf 3326265) (lf 9298167939321234718810) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1171591) (lf 3506547) (lf 124809334964250) (lf 1171591)) (node (lf 3959808043) (lf 1135020364855738446) (lf 882808890990297108) (lf 3959808043)) (node (lf 52232775721043) (lf 927853678659469356) (lf 52232775721043) (lf 52232775721043)) (node (lf 1859795) (lf 136347898544182) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 125353386082332) (lf 1022439174357893188) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1135032459349426276) (lf 8191093043734633545754) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 113254932594734) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 1008918473160163404) (lf 2056411) (lf 2056411))) (node (node (lf 3825410069) (lf 119855693643822) (lf 990882087370522636) (lf 3825410069)) (node (lf 918844288368394372) (lf 1135006070465789980) (lf 891800692518862880) (lf 918844288368394372)) (node (lf 1859747) (lf 981883680853508148) (lf 1859747) (lf 1859747)) (node (lf 3473693) (lf 1008923970718318676) (lf 3473693) (lf 3473693))) (node (node (lf 15100813457) (lf 112159246352442) (lf 990888684574605326) (lf 15100813457)) (node (lf 12249124497688531386380) (lf 1035951066443415580) (lf 891813886658396216) (lf 12249124497688531386380)) (node (lf 1958115) (lf 9150620987438333214772) (lf 1958115) (lf 1958115)) (node (lf 3375437) (lf 1035951068054077536) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646727) (lf 3506557) (lf 1130525562998865952) (lf 1646727)) (node (lf 11142328842871013457934) (lf 136347495596039) (lf 5903651740395191353366) (lf 11142328842871013457934)) (node (lf 122610110881991) (lf 1135020364117164076) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114405) (lf 1026933971449659450) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879587985) (lf 98965106622508) (lf 1022439175700070488) (lf 11879587985)) (node (lf 66524279119897) (lf 136347898544133) (lf 120958896783386) (lf 66524279119897)) (node (lf 53332690001999) (lf 138546787074094) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523849849) (lf 8412724216084984234060) (lf 8523849849) (lf 8523849849))) (node (node (lf 32437539397651) (lf 98964972453940) (lf 999902480765272076) (lf 32437539397651)) (node (lf 8486430125394151096454) (lf 5637619740) (lf 8191102056431446442020) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1135006070465839156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 1035953265466703956) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 125351036928005) (lf 8191327224318187470862) (lf 29140078370853)) (node (lf 44535523139599) (lf 3892690988) (lf 122058407919696) (lf 44535523139599)) (node (lf 1941733) (lf 8456192054) (lf 1941733) (lf 1941733)) (node (lf 3359063) (lf 1022405085738827788) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1022407285298987028) (lf 1138821)) (node (lf 1035920284480454790) (lf 1026932871938015237) (lf 6493974571253223391252) (lf 1035920284480454790)) (node (lf 44535523155985) (lf 1026919677798285356) (lf 999920078051590232) (lf 44535523155985)) (node (lf 130857723297968) (lf 123151745450038) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 13624254603) (lf 9060057116) (lf 1022418282294476848) (lf 13624254603)) (node (lf 12148170915) (lf 1008926169741606917) (lf 7969822184643240591382) (lf 12148170915)) (node (lf 103972048137830297584074776) (lf 1117012562409111596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2039929) (lf 1008926169741606970) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122323) (lf 125351036813317) (lf 7231790286609372577804) (lf 46732801122323)) (node (lf 1548465) (lf 136347495268380) (lf 747685504442744864) (lf 1548465)) (node (lf 53332690018385) (lf 138546787287086) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 1135020364117213262) (lf 3260681) (lf 3260681))) (node (node (lf 10805797007) (lf 98964502642695) (lf 7305577264003856629774) (lf 10805797007)) (node (lf 15638143177) (lf 1008919572671741980) (lf 8191183122324250886182) (lf 15638143177)) (node (lf 16712016103) (lf 927840487741177908) (lf 16712016103) (lf 16712016103)) (node (lf 3506485) (lf 9150611998930776129622) (lf 3506485) (lf 3506485)))) (node (node (node (lf 106501) (lf 3359083) (lf 138001326981142) (lf 106501)) (node (lf 12416524455) (lf 113258623828046) (lf 6789149498030877360148) (lf 12416524455)) (node (lf 14698569875) (lf 8456159276) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1026943867054456886) (lf 2023669) (lf 2023669))) (node (node (lf 112709673787531) (lf 113258623778844) (lf 118759873077336) (lf 112709673787531)) (node (lf 103915996995749) (lf 1035951066443415557) (lf 999920073622405142) (lf 103915996995749)) (node (lf 12765696389844703002698) (lf 138546921832492) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1121531563521933528) (lf 1135033558256894010) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84023517546404981246148614) (lf 98964972404782) (lf 990876589812301836) (lf 84023517546404981246148614)) (node (lf 13624729795) (lf 8456093724) (lf 882808891795603488) (lf 13624729795)) (node (lf 1013431976714764448) (lf 1135032458745249838) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162391) (lf 1008919574685155406) (lf 3162391) (lf 3162391))) (node (node (lf 999887088542466190) (lf 126450682740741) (lf 846764700405596174) (lf 999887088542466190)) (node (lf 13758980235) (lf 1026938369496236060) (lf 8191246178216592326704) (lf 13758980235)) (node (lf 909411) (lf 8486484157588052852788) (lf 909411) (lf 909411)) (node (lf 3473723) (lf 9298185953719744233562) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139269) (lf 3424633) (lf 1130504672277626912) (lf 139269)) (node (lf 24741897609229) (lf 119852807913477) (lf 1044938477575929876) (lf 24741897609229)) (node (lf 52232775720983) (lf 1008918473160097836) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 963882476215304250) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 136347495137287) (lf 124809335324742) (lf 5435957263)) (node (lf 31339772698647) (lf 125353386295396) (lf 8191102050933888303130) (lf 31339772698647)) (node (lf 139103053766861) (lf 123151745204270) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104664527037) (lf 1135019264605585484) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5973155865) (lf 126450682675205) (lf 990883186882166796) (lf 5973155865)) (node (lf 1026932878649892996) (lf 113254932594716) (lf 972865486348484640) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 1116991671687888948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 117656200593492) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 113258757996602) (lf 990893082621181966) (lf 1335331)) (node (lf 112713566560397) (lf 1035953265466703900) (lf 120958627741752) (lf 112713566560397)) (node (lf 1859787) (lf 1116991672091082804) (lf 1859787) (lf 1859787)) (node (lf 3359055) (lf 9298194966416557129828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646725) (lf 3408255) (lf 1022418281489170468) (lf 1646725)) (node (lf 26941189365801) (lf 138546787287047) (lf 6051252714582900473878) (lf 26941189365801)) (node (lf 119311441649815) (lf 123151745450028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 113258154016826) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 3892674565) (lf 138003609256030) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 138546921832453) (lf 8191246166121964421146) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 1117004865827602478) (lf 69825364451415) (lf 69825364451415)) (node (lf 211114689265784) (lf 8486529206778466173004) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 50031738707979) (lf 927840488210939956) (lf 8191237151226128269324) (lf 50031738707979)) (node (lf 1646665) (lf 125351036928028) (lf 846777896021721124) (lf 1646665)) (node (lf 131407277777095) (lf 7896125296833490157620) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 1117019159478976596) (lf 3522861) (lf 3522861))) (node (node (lf 88253503491431971867082756) (lf 126452897726522) (lf 6789077440436839301140) (lf 88253503491431971867082756)) (node (lf 52232238784527) (lf 117653515911212) (lf 1044953873423073368) (lf 52232238784527)) (node (lf 15906676941) (lf 981896874993221686) (lf 15906676941) (lf 15906676941)) (node (lf 3178841) (lf 124807187365900) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 138001326964756) (lf 1138823)) (node (lf 2751782949) (lf 1035940073407561804) (lf 720657309608706068) (lf 2751782949)) (node (lf 12396644407632368042000) (lf 98964502642732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974965) (lf 981902372551442486) (lf 974965) (lf 974965))) (node (node (lf 11476885643) (lf 98964972404764) (lf 103366441852984) (lf 11476885643)) (node (lf 31339638579237) (lf 1035947767908483077) (lf 972880883672088598) (lf 31339638579237)) (node (lf 123709622509721) (lf 1117015860944044076) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131113) (lf 1135026961187029050) (lf 8121131113) (lf 8121131113))) (node (node (lf 83417800140907063963435012) (lf 126450682658821) (lf 8191020978444014092300) (lf 83417800140907063963435012)) (node (lf 1450145) (lf 3624255516) (lf 6789194540624220913696) (lf 1450145)) (node (lf 53332689952801) (lf 1117010363385823278) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 9150548944137946316878) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 112159112134710) (lf 6051207674188580175886) (lf 1319063)) (node (lf 5167996995) (lf 1135020364117164060) (lf 8191237165519779430438) (lf 5167996995)) (node (lf 16712016101) (lf 1026919677798547508) (lf 16712016101) (lf 16712016101)) (node (lf 3473719) (lf 9298194958719975735382) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3506539) (lf 124809334931478) (lf 1155205)) (node (lf 15637749925) (lf 1026933971449659397) (lf 8191102047635353419796) (lf 15637749925)) (node (lf 48933972254741) (lf 117653516009516) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 123153758814262) (lf 2007219) (lf 2007219))) (node (node (lf 112159850864772) (lf 9060384796) (lf 14765490299) (lf 112159850864772)) (node (lf 134702859493557) (lf 1135030260460388448) (lf 6789122479731647971354) (lf 134702859493557)) (node (lf 104576584825607806998102042) (lf 98961684070446) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531562716496056) (lf 138546921832506) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429642899) (lf 3892690949) (lf 6789122472035066576908) (lf 14429642899)) (node (lf 46734412161093) (lf 927840484519739420) (lf 120958896832544) (lf 46734412161093)) (node (lf 123709823844512) (lf 1135043453861691438) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293463) (lf 1026933973194670158) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164750401552) (lf 138546787041285) (lf 990879888481452046) (lf 10625756950164750401552)) (node (lf 14698504387) (lf 117656200593436) (lf 999920075367235632) (lf 14698504387)) (node (lf 811051) (lf 8412724202890844700724) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 9298276025712291807322) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3539321) (lf 1022424878290599968) (lf 204817)) (node (lf 11068532859376786292772) (lf 123151745449991) (lf 8191246162823429537812) (lf 11068532859376786292772)) (node (lf 47834326425623) (lf 1135019264605519916) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131061) (lf 1035940071326974010) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288604689) (lf 138547525812252) (lf 15235514448) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 1135033558861054054) (lf 8191147086930162090010) (lf 11437512780695877238806)) (node (lf 138553499295962) (lf 8456159278) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054703804) (lf 9150548943038434689100) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 138547391594542) (lf 8191147079233580695564) (lf 10805780629)) (node (lf 98530627489893313900199942) (lf 123151745204252) (lf 8191327234213792120864) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 927840484519788596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326241) (lf 1117012562409111636) (lf 3326241) (lf 3326241))) (node (node (lf 12013838499) (lf 117653516009477) (lf 999902480899489806) (lf 12013838499)) (node (lf 130306960629901) (lf 1117019159478976540) (lf 972885284268736580) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 5637619766) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260753) (lf 1135032458879664228) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384601) (lf 3539327) (lf 1130511269615927332) (lf 1384601)) (node (lf 1369121227708629008) (lf 8456404999) (lf 7969714098252183502870) (lf 1369121227708629008)) (node (lf 9076798002144061571222) (lf 138546787287084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 125351037141050) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 112159112134700) (lf 6493893502061884063756) (lf 10134659219)) (node (lf 136901614280873) (lf 3087368220) (lf 8191327230915257237530) (lf 136901614280873)) (node (lf 123710025195735) (lf 963883575726948398) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195139) (lf 9150621000632472748108) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 981883683739484212) (lf 120955674951692) (lf 14698111123)) (node (lf 7047028807) (lf 8456192028) (lf 891816091318796324) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 8486421107193269551156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 136347898544212) (lf 3457327) (lf 3457327))) (node (node (lf 125906229436579) (lf 138546787074053) (lf 990874391325884436) (lf 125906229436579)) (node (lf 52232104501263) (lf 126450682675244) (lf 990900782826569796) (lf 52232104501263)) (node (lf 7449927759) (lf 1135019264605519926) (lf 7449927759) (lf 7449927759)) (node (lf 3293529) (lf 138003474382860) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 138001326915598) (lf 155655)) (node (lf 1026919682362613892) (lf 9060728890) (lf 6789095454835348815892) (lf 1026919682362613892)) (node (lf 131405532684431) (lf 98959939239980) (lf 120959567265862) (lf 131405532684431)) (node (lf 1958119) (lf 1008919572671742006) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 3342721) (lf 124807187578918) (lf 1006739467)) (node (lf 3959857203) (lf 1026938371710943318) (lf 7305649325995941199894) (lf 3959857203)) (node (lf 53332287348821) (lf 1035945568885194796) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 981902372551442490) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 9060384812) (lf 990869992742436876) (lf 12013723795)) (node (lf 1414197357163462698) (lf 113254932512796) (lf 846766900636844064) (lf 1414197357163462698)) (node (lf 15101321423) (lf 113258154016814) (lf 15101321423) (lf 15101321423)) (node (lf 3449251) (lf 1135019264740130892) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 1035926879268028468) (lf 5534689832924518449166) (lf 15944730714125)) (node (lf 7047094345) (lf 1035940071326973980) (lf 8191237164420267802660) (lf 7047094345)) (node (lf 66527500755045) (lf 7896134304032744914996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260721) (lf 9298140915524447191126) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335435) (lf 3408231) (lf 120956211978260) (lf 1335435)) (node (lf 3825541157) (lf 1135019265209892940) (lf 846766899831537684) (lf 3825541157)) (node (lf 5704933395) (lf 117653515976748) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 1135024762163740726) (lf 974931) (lf 974931))) (node (node (lf 24740957921293) (lf 3892543493) (lf 124809335210040) (lf 24740957921293)) (node (lf 11363716797751741530132) (lf 1135026961187028997) (lf 8191237156723686408214) (lf 11363716797751741530132)) (node (lf 1117015867454570696) (lf 1135032458745249836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 1135030259721961530) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810731505810817156) (lf 138546786959365) (lf 5903651734897633214476) (lf 810731505810817156)) (node (lf 103366442483872) (lf 117653515911196) (lf 8191147090228696973344) (lf 103366442483872)) (node (lf 6510223393) (lf 1135026961187029038) (lf 6510223393) (lf 6510223393)) (node (lf 3260687) (lf 8486484171881704013902) (lf 3260687) (lf 3260687))) (node (node (lf 10403111055) (lf 117653515976709) (lf 5903651735997144842254) (lf 10403111055)) (node (lf 5302214667) (lf 125351037141020) (lf 828759093828583472) (lf 5302214667)) (node (lf 16712016073) (lf 8043744285419708792884) (lf 16712016073) (lf 16712016073)) (node (lf 3227961) (lf 8412724223781565628506) (lf 3227961) (lf 3227961)))) (node (node (node (lf 188423) (lf 3391859) (lf 1022418280818081818) (lf 188423)) (node (lf 3154485291) (lf 1117005966346223694) (lf 846777894947979284) (lf 3154485291)) (node (lf 12544308434414017740820) (lf 136347495383084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056419) (lf 1135033558256894006) (lf 2056419) (lf 2056419))) (node (node (lf 13892722831) (lf 123151744991237) (lf 124807723745348) (lf 13892722831)) (node (lf 6936804533563976614036) (lf 1035953267547095140) (lf 8191075029336124031002) (lf 6936804533563976614036)) (node (lf 9224371956933029675210) (lf 1135006070465789998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007707) (lf 927853681880711244) (lf 1007707) (lf 1007707))) (node (node (lf 3825410071) (lf 117653515911173) (lf 990879888347234316) (lf 3825410071)) (node (lf 125907571876035) (lf 1026919677798285340) (lf 7969876233336327274528) (lf 125907571876035)) (node (lf 1876195) (lf 927840484519755828) (lf 1876195) (lf 1876195)) (node (lf 3375389) (lf 1117005965742243918) (lf 3375389) (lf 3375389))) (node (node (lf 1319065) (lf 112155286781957) (lf 7305703364793423233038) (lf 1319065)) (node (lf 44535388872717) (lf 1135026961187029020) (lf 7969876246530466807864) (lf 44535388872717)) (node (lf 2056429) (lf 8486529193584326639668) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 9298185957018279116896) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187975) (lf 3416479) (lf 124809335013408) (lf 1187975)) (node (lf 26941189316623) (lf 126452763508820) (lf 8191327227616722354196) (lf 26941189316623)) (node (lf 122610110882003) (lf 1008919572671741996) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564533) (lf 963883575726948410) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456911) (lf 8925855788) (lf 120960775381080) (lf 11879456911)) (node (lf 66524279136297) (lf 1135043453861691397) (lf 8191183115727181119514) (lf 66524279136297)) (node (lf 53332690034775) (lf 125351036928046) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523735135) (lf 9150566957436944203852) (lf 8523735135) (lf 8523735135))) (node (node (lf 14564139161) (lf 98964972421172) (lf 103363488907276) (lf 14564139161)) (node (lf 127008023044291) (lf 8456159260) (lf 7231871364596804927524) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1026919677798334516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162407) (lf 1117015860944044116) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 123151745236997) (lf 972855590743834638) (lf 1351717)) (node (lf 8707854107422429315212) (lf 138546921832476) (lf 999907981544636486) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 126450682773558) (lf 8389501005) (lf 8389501005)) (node (lf 3473749) (lf 1022395190134030348) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 1130525561790906382) (lf 286739)) (node (lf 127004935774371) (lf 981896874993221637) (lf 8191048004439824875540) (lf 127004935774371)) (node (lf 1071978770998018190) (lf 963869282075574316) (lf 120960775290960) (lf 1071978770998018190)) (node (lf 15906709681) (lf 113258154016822) (lf 15906709681) (lf 15906709681))) (node (node (lf 9597722763) (lf 9060728837) (lf 124805710479398) (lf 9597722763)) (node (lf 3691405347) (lf 1135024762163740677) (lf 8191102048734865047574) (lf 3691405347)) (node (lf 66526426865737) (lf 1008926169741606956) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 1117010363385823290) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 123151745122309) (lf 6493920523659648335884) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 123151745122332) (lf 8191093047033168429088) (lf 16980091061)) (node (lf 14967038159) (lf 125351037141038) (lf 14967038159) (lf 14967038159)) (node (lf 3178761) (lf 1026933971449708622) (lf 3178761) (lf 3178761))) (node (node (lf 1279038238836817932) (lf 1135006071070359604) (lf 6493920524759159963662) (lf 1279038238836817932)) (node (lf 15638012103) (lf 113255335444508) (lf 792724799251415078) (lf 15638012103)) (node (lf 13282196222757233557544) (lf 8486430114392524308532) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391797) (lf 9298167937122211463254) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3228009) (lf 1130491477466808342) (lf 1597603)) (node (lf 7046897705) (lf 112158642372615) (lf 990882087907393556) (lf 7046897705)) (node (lf 14430134467) (lf 126450682740780) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1117012562409111606) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 112155286536197) (lf 138001998381126) (lf 81000833945388945089052676)) (node (lf 103916265447603) (lf 119855828156506) (lf 120956346040342) (lf 103916265447603)) (node (lf 9150593986187843141784) (lf 126452293746732) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 1135032458745249850) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832446984211) (lf 8926511148) (lf 846761401736445964) (lf 47832446984211)) (node (lf 13356277955) (lf 126450682675228) (lf 7969822190140798730272) (lf 13356277955)) (node (lf 123710025179297) (lf 1135030259721961518) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178773) (lf 8412724217184495861838) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 123151745204231) (lf 8191048001141289992206) (lf 1237135)) (node (lf 13893214411) (lf 8456405020) (lf 120958896963632) (lf 13893214411)) (node (lf 1007725) (lf 963869284760207412) (lf 1007725) (lf 1007725)) (node (lf 3359035) (lf 1008926171754922074) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3539315) (lf 138003474497562) (lf 1237127)) (node (lf 3959775267) (lf 113258154016773) (lf 103364025778196) (lf 3959775267)) (node (lf 48934106587159) (lf 112155823800364) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859763) (lf 138546921832502) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 126450682527749) (lf 1044959921273897028) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 1135032459483644004) (lf 6789149501329412243482) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 5637586990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1026932871938080844) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 119855827861550) (lf 8191093036038052151308) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 98964502642716) (lf 7969885240535582031904) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1008905279020384308) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1026938369496236116) (lf 3490077) (lf 3490077))) (node (node (lf 1843361) (lf 113254932627461) (lf 8191147080333092323342) (lf 1843361)) (node (lf 12249124496039062568972) (lf 1117015860944044060) (lf 990900782021263416) (lf 12249124496039062568972)) (node (lf 2056431) (lf 9298194940028278063156) (lf 2056431) (lf 2056431)) (node (lf 3440973) (lf 9298276029010826690656) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1187973) (lf 3539325) (lf 1022408385884373028) (lf 1187973)) (node (lf 11142328842871013425166) (lf 136348502523988) (lf 6789095455934860443670) (lf 11142328842871013425166)) (node (lf 135804653084887) (lf 113258154016812) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114357) (lf 1035941170838618170) (lf 16712114357) (lf 16712114357))) (node (node (lf 792721505079378060) (lf 3624239109) (lf 999917872787210328) (lf 792721505079378060)) (node (lf 11511025036863824265240) (lf 136348368355448) (lf 7305793443383040573466) (lf 11511025036863824265240)) (node (lf 69825498701911) (lf 8456192046) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849825) (lf 9150593979034708475980) (lf 8523849825) (lf 8523849825))) (node (node (lf 32437539397643) (lf 98965106671668) (lf 1044938477039058956) (lf 32437539397643)) (node (lf 8486466154191170060422) (lf 117653516009500) (lf 792723699739787300) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 98964502691892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 1117018059967332436) (lf 3440941) (lf 3440941))) (node (node (lf 55528357437477) (lf 125353251864634) (lf 999920073085534222) (lf 55528357437477)) (node (lf 52232238784583) (lf 112155286683692) (lf 127555966140496) (lf 52232238784583)) (node (lf 2072813) (lf 927853678659469366) (lf 2072813) (lf 2072813)) (node (lf 3408215) (lf 1022408384273760268) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1022408384810631188) (lf 1204357)) (node (lf 126455112851590) (lf 1026932874152804428) (lf 6789122476433113088020) (lf 126455112851590)) (node (lf 53331750412305) (lf 1035926877187244076) (lf 53331750412305) (lf 53331750412305)) (node (lf 15973843120) (lf 136347495596086) (lf 15973843120) (lf 15973843120))) (node (node (lf 10403045515) (lf 8925855772) (lf 1022424879364341808) (lf 10403045515)) (node (lf 12148170899) (lf 1026940568519524357) (lf 8191183113528157863958) (lf 12148170899)) (node (lf 103972048137830297449857048) (lf 1135026961187029036) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147497) (lf 1026940568519524410) (lf 8121147497) (lf 8121147497))) (node (node (lf 46731190542357) (lf 125353251864620) (lf 666609716033650700) (lf 46731190542357)) (node (lf 1548449) (lf 138546786959388) (lf 7969741125347505913888) (lf 1548449)) (node (lf 6510338137) (lf 8456405038) (lf 6510338137) (lf 6510338137)) (node (lf 3293449) (lf 113258154065998) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 98965107228724) (lf 7969660050658608447502) (lf 1319067)) (node (lf 1044953874296258756) (lf 1026933971449659420) (lf 103365233737766) (lf 1044953874296258756)) (node (lf 15638257865) (lf 963869282075836468) (lf 15638257865) (lf 15638257865)) (node (lf 3522869) (lf 9298185951520720978006) (lf 3522869) (lf 3522869)))) (node (node (node (lf 172037) (lf 3391851) (lf 1022424877619511318) (lf 172037)) (node (lf 15637749927) (lf 963883575726948357) (lf 7305658332095684329492) (lf 15637749927)) (node (lf 48933972369429) (lf 112155286781996) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056437) (lf 1035951066443415606) (lf 2056437) (lf 2056437))) (node (node (lf 79174300680324) (lf 113258757996572) (lf 124809066807384) (lf 79174300680324)) (node (lf 103915996995733) (lf 1035951068658057312) (lf 8560289131788860375062) (lf 103915996995733)) (node (lf 12765696389844703002650) (lf 98959670804526) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1121531563521933496) (lf 126452293746746) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256777044238889312262) (lf 98965106622510) (lf 8191048000041778364428) (lf 10256777044238889312262)) (node (lf 8338874188302428700867) (lf 98959670804508) (lf 891816091050360864) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 125352782102574) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211543) (lf 8486529207877977800782) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 126452763508790) (lf 7305631307199385174030) (lf 1318945)) (node (lf 13893198019) (lf 1035945568885194780) (lf 972874282441506864) (lf 13893198019)) (node (lf 909387) (lf 9150566944242804670516) (lf 909387) (lf 909387)) (node (lf 3506491) (lf 1026940570264436826) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204805) (lf 3449251) (lf 103364831240224) (lf 204805)) (node (lf 26941055082509) (lf 119855693643860) (lf 990899680093700116) (lf 26941055082509)) (node (lf 48934106488855) (lf 1026932871938015276) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 981896874993221690) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731789) (lf 136348502523932) (lf 1022439174492110918) (lf 2214731789)) (node (lf 30239992635415) (lf 1117019159478976517) (lf 6789194537325686030362) (lf 30239992635415)) (node (lf 139103322218701) (lf 125351036895278) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664395965) (lf 112158642438220) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893333) (lf 136347495284741) (lf 792710505600253964) (lf 10268893333)) (node (lf 1630279) (lf 5637586972) (lf 120957017128992) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1135006070465806388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 1008926169741606996) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 5637619717) (lf 8191183109130111352846) (lf 2617548835)) (node (lf 121509793849485) (lf 1117018059967332380) (lf 999900278654894136) (lf 121509793849485)) (node (lf 1859755) (lf 1135006070600597556) (lf 1859755) (lf 1859755)) (node (lf 3457359) (lf 1035953267077333092) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253521) (lf 3441023) (lf 124807187562532) (lf 1253521)) (node (lf 26941189365777) (lf 138547525812308) (lf 6493974572352735019030) (lf 26941189365777)) (node (lf 135804250415255) (lf 125351037141036) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 117653516222522) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 8925954092) (lf 127558584336488) (lf 1812127763)) (node (lf 12416622761) (lf 138547391611004) (lf 972862187813601306) (lf 12416622761)) (node (lf 69825364451407) (lf 1135019264605519918) (lf 69825364451407) (lf 69825364451407)) (node (lf 211114689265760) (lf 9150611993433217990732) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 10404224881745549475850) (lf 98961684070405) (lf 990900779068473356) (lf 10404224881745549475850)) (node (lf 4899528773) (lf 126450682773532) (lf 990893084097576996) (lf 4899528773)) (node (lf 128108608413863) (lf 8043699249423435006004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359023) (lf 1135033558256894036) (lf 3359023) (lf 3359023))) (node (node (lf 88255274378863047984037892) (lf 136347495383045) (lf 7305586274501646270484) (lf 88255274378863047984037892)) (node (lf 61028331806735) (lf 119852807602220) (lf 122060556173406) (lf 61028331806735)) (node (lf 16980484301) (lf 1008918473160097846) (lf 16980484301) (lf 16980484301)) (node (lf 3211609) (lf 1022424876948422668) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1022424877485293588) (lf 1204359)) (node (lf 3288670247) (lf 1117004865827602437) (lf 7969714097152671875092) (lf 3288670247)) (node (lf 1728595) (lf 3892756524) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1008923970718318646) (lf 958563) (lf 958563))) (node (node (lf 13624369291) (lf 98959536390151) (lf 124807187726392) (lf 13624369291)) (node (lf 29140480991253) (lf 1035947770123173978) (lf 120958896750614) (lf 29140480991253)) (node (lf 136903762043081) (lf 1135030259721961516) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131065) (lf 119855223881786) (lf 8121131065) (lf 8121131065))) (node (node (lf 83418980732527781374738436) (lf 126452763508780) (lf 5903633720499123699724) (lf 83418980732527781374738436)) (node (lf 12685090993) (lf 3892690972) (lf 7305703374689027883040) (lf 12685090993)) (node (lf 6510338081) (lf 1135024762163740718) (lf 6510338081) (lf 6510338081)) (node (lf 3260685) (lf 9298122896727891165262) (lf 3260685) (lf 3260685))) (node (node (lf 14966595735) (lf 113254932594693) (lf 6124994650483552600078) (lf 14966595735)) (node (lf 6107537483) (lf 113258154016796) (lf 8191246172719034187814) (lf 6107537483)) (node (lf 15638241481) (lf 1035926877187506228) (lf 15638241481) (lf 15638241481)) (node (lf 3506487) (lf 1035945570495938646) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1220741) (lf 3539307) (lf 1022439171270885398) (lf 1220741)) (node (lf 12416589993) (lf 1026933973664432206) (lf 792714903646765076) (lf 12416589993)) (node (lf 12544308436063486623812) (lf 119852807700524) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056439) (lf 1117018059967332406) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 117656804573212) (lf 16846127292) (lf 1171471)) (node (lf 101716973625493) (lf 123154228822112) (lf 846764701210902554) (lf 101716973625493)) (node (lf 122610379350227) (lf 963869282075574318) (lf 122610379350227) (lf 122610379350227)) (node (lf 1121530463204868280) (lf 7896134317226884448332) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 963853893275631750) (lf 8925954094) (lf 846764700271378444) (lf 963853893275631750)) (node (lf 55530505183301) (lf 98961684070428) (lf 999902482107449376) (lf 55530505183301)) (node (lf 827491) (lf 136347898544174) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 9150621001731984375886) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455658008) (lf 138547391594550) (lf 8191075022739054264334) (lf 1297089471455658008)) (node (lf 14698504331) (lf 1008926169741606940) (lf 972880885953790008) (lf 14698504331)) (node (lf 614443) (lf 8486511179185817124916) (lf 614443) (lf 614443)) (node (lf 3490115) (lf 1117012562812010586) (lf 3490115) (lf 3490115)))) (node (node (node (lf 598033) (lf 3187075) (lf 1130511269347491872) (lf 598033)) (node (lf 90673421184014633310388236) (lf 125351037140997) (lf 972858889278717972) (lf 90673421184014633310388236)) (node (lf 52232641372183) (lf 112158642372652) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 1117004865827602490) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436088337) (lf 8455946245) (lf 16846127184) (lf 5436088337)) (node (lf 1515577) (lf 1135033558995271782) (lf 846777895350632474) (lf 1515577)) (node (lf 1135030266232520908) (lf 113254932627502) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054572732) (lf 9298122895628379537484) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416393365) (lf 138547525812270) (lf 846777894411108364) (lf 12416393365)) (node (lf 127007486189767) (lf 125351036895260) (lf 999920074293493792) (lf 127007486189767)) (node (lf 128108474179749) (lf 98961684119604) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 1135026961187029076) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 117656804573242) (lf 7305793436785970806798) (lf 11476983971)) (node (lf 1062970472097464516) (lf 1135033558256893980) (lf 120959433932868) (lf 1062970472097464516)) (node (lf 1941613) (lf 117653516009526) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 9298276032309361573990) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646745) (lf 3178881) (lf 1130512369127571492) (lf 1646745)) (node (lf 1450153) (lf 9060728916) (lf 990879889018322966) (lf 1450153)) (node (lf 9076770979996205891734) (lf 8456405036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 126450682986554) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 112155286667271) (lf 6789041407241773760524) (lf 10403094675)) (node (lf 136901614280857) (lf 98959536521244) (lf 999920073890840602) (lf 136901614280857)) (node (lf 123710025195727) (lf 981897974504865838) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 9298194953222417596492) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 981883683873701940) (lf 999876089399083020) (lf 14698111115)) (node (lf 5436416069) (lf 112155823800348) (lf 120958896865316) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 9150503893848021368884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506479) (lf 138546921832532) (lf 3506479) (lf 3506479))) (node (node (lf 810740302977712260) (lf 138547391594554) (lf 8191029990041315360788) (lf 810740302977712260)) (node (lf 100949364644900102929465414) (lf 136347495284780) (lf 8191246189211708604484) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 112158642372662) (lf 7449927727) (lf 7449927727)) (node (lf 3342681) (lf 1022405085873045518) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 1022424877082640398) (lf 155659)) (node (lf 1368103) (lf 927853682350473292) (lf 846761402273316884) (lf 1368103)) (node (lf 1071978770998051014) (lf 918833285130780716) (lf 8191327255104513048646) (lf 1071978770998051014)) (node (lf 1958095) (lf 1026933971449659446) (lf 1958095) (lf 1958095))) (node (node (lf 1812045835) (lf 8925921287) (lf 138001327112230) (lf 1812045835)) (node (lf 3557187619) (lf 1026938371845161046) (lf 738672807629848598) (lf 3557187619)) (node (lf 66526426882133) (lf 1117010363385823276) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 1008923970718318650) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 117653515894789) (lf 5903624713299868942348) (lf 14161207443)) (node (lf 1414197357163462682) (lf 5637505052) (lf 7305649331493499338784) (lf 1414197357163462682)) (node (lf 122610245099727) (lf 117653516222510) (lf 122610245099727) (lf 122610245099727)) (node (lf 3482023) (lf 963883575726997582) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 1116991671687872517) (lf 5903624714399380570126) (lf 18143888187405)) (node (lf 7047159881) (lf 1117004865827602460) (lf 8191246171619522560036) (lf 7047159881)) (node (lf 57731273498697) (lf 8043708256622689763380) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309873) (lf 981902374967394390) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3424615) (lf 124809334915092) (lf 1597579)) (node (lf 7046766629) (lf 1135019265344110668) (lf 7231862348601457147924) (lf 7046766629)) (node (lf 6107619411) (lf 119852807667756) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 117656200593462) (lf 974899) (lf 974899))) (node (node (lf 42334217707533) (lf 8925954076) (lf 138003474743352) (lf 42334217707533)) (node (lf 93091568007182266614972436) (lf 1135026961791287386) (lf 891795194960723990) (lf 93091568007182266614972436)) (node (lf 1008925627905540248) (lf 125352782102572) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 113643491687329514818043960) (lf 123153758814266) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 98966046916740) (lf 138547391594540) (lf 6125012663782550487052) (lf 98966046916740)) (node (lf 1597507) (lf 119852807602204) (lf 846777895753285664) (lf 1597507)) (node (lf 12986944728738332016672) (lf 119855223881774) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293455) (lf 9150566958536455831630) (lf 3293455) (lf 3293455))) (node (node (lf 1269911) (lf 119852807667717) (lf 6789095451536813932558) (lf 1269911)) (node (lf 6107521091) (lf 126450682986524) (lf 990893084902883376) (lf 6107521091)) (node (lf 16712016041) (lf 8265105214304626065460) (lf 16712016041) (lf 16712016041)) (node (lf 3277113) (lf 8486511200076538052698) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3424627) (lf 124807187480602) (lf 319495)) (node (lf 3020251171) (lf 1135020364117164037) (lf 990893083023835156) (lf 3020251171)) (node (lf 12544308436063486509076) (lf 138546787074092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056403) (lf 126452293746742) (lf 2056403) (lf 2056403))) (node (node (lf 13892706443) (lf 123154362794012) (lf 1022435875822960708) (lf 13892706443)) (node (lf 9002857885867424759972) (lf 1117018059967332357) (lf 6125057707475405668378) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 98964502642734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007675) (lf 963882476215369804) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 117656804573230) (lf 8191075021639542636556) (lf 5972893719)) (node (lf 125907840311491) (lf 1035926877187244060) (lf 990899680899006496) (lf 125907840311491)) (node (lf 1892579) (lf 98961684086836) (lf 1892579) (lf 1892579)) (node (lf 3391773) (lf 1135020364251758670) (lf 3391773) (lf 3391773))) (node (node (lf 15100813465) (lf 112159112134714) (lf 792711605111881742) (lf 15100813465)) (node (lf 12249124497688531386436) (lf 119855223881756) (lf 990899682509619256) (lf 12249124497688531386436)) (node (lf 1941707) (lf 9150611980239078457396) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 1026943868799320160) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253511) (lf 3441021) (lf 138003474546720) (lf 1253511)) (node (lf 11142328842871013457958) (lf 136347495596037) (lf 999920073488187412) (lf 11142328842871013457958)) (node (lf 119311441748167) (lf 1026933971449659436) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 981897974504865850) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805715085) (lf 98959536521221) (lf 124809335472216) (lf 10805715085)) (node (lf 66524279136281) (lf 1135043454465704056) (lf 103364428431386) (lf 66524279136281)) (node (lf 53332690034767) (lf 126450682773550) (lf 53332690034767) (lf 53332690034767)) (node (lf 69826975227999) (lf 9298140910026889052236) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7969822190145161576596) (lf 98965106638900) (lf 972880883000999948) (lf 7969822190145161576596)) (node (lf 127008023109831) (lf 112155286781980) (lf 747687703466000420) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1035926877187293236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 1135030259721961556) (lf 3227943) (lf 3227943))) (node (node (lf 29140078338083) (lf 123154228576314) (lf 120955809169422) (lf 29140078338083)) (node (lf 1062970472097415308) (lf 98959536537644) (lf 118759872987216) (lf 1062970472097415308)) (node (lf 8389500973) (lf 136347495383094) (lf 8389500973) (lf 8389500973)) (node (lf 3490133) (lf 666609717308719116) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 1022405086275698708) (lf 548883)) (node (lf 92370185240710) (lf 981896877879017548) (lf 6051252713483388846100) (lf 92370185240710)) (node (lf 8781650092016033906830) (lf 981883680853491756) (lf 999917870841004112) (lf 8781650092016033906830)) (node (lf 15973843176) (lf 117653516222518) (lf 15973843176) (lf 15973843176))) (node (node (lf 10403029131) (lf 2953019397) (lf 1022435873809694758) (lf 10403029131)) (node (lf 3959840803) (lf 1135024762902249558) (lf 792716003158392854) (lf 3959840803)) (node (lf 66526426865689) (lf 1026940568519524396) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 1135024762163740730) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 123154228576300) (lf 6789068428839538032652) (lf 1220629)) (node (lf 16912982196) (lf 125351036813340) (lf 6494001599448057430048) (lf 16912982196)) (node (lf 1008928926708973774) (lf 126450682986542) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211529) (lf 1035941170838667342) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305586188) (lf 98964502642693) (lf 6789068429939049660430) (lf 1279039888305586188)) (node (lf 14564270277) (lf 963883575726948380) (lf 8191147093527231856678) (lf 14564270277)) (node (lf 15638257893) (lf 9150512901047276126260) (lf 15638257893) (lf 15638257893)) (node (lf 3424565) (lf 1008923972731666518) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 1022418280549646358) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 112159246762060) (lf 8191093040436098662420) (lf 11342766245)) (node (lf 14430134419) (lf 136347495350316) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1135026961187029046) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 112159112134684) (lf 15235252304) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 1026943869269082208) (lf 999881586957221910) (lf 101716973740197)) (node (lf 1117015867454455960) (lf 1135043453861691436) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641107641) (lf 125352782102586) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10256632912558071889926) (lf 8456077319) (lf 693631313797922828) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 136347495284764) (lf 990893083829141536) (lf 13624713411)) (node (lf 123709890961569) (lf 123153758814254) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 9150593980134220103758) (lf 3195157) (lf 3195157))) (node (node (lf 1826967) (lf 125351036895237) (lf 6493974567954688507918) (lf 1826967)) (node (lf 13758980291) (lf 981902372551442460) (lf 999902483181191216) (lf 13758980291)) (node (lf 893003) (lf 8265123228703135580212) (lf 893003) (lf 893003)) (node (lf 3391803) (lf 8486529214475047567450) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1130494776672829472) (lf 1368199)) (node (lf 3959775243) (lf 113258758389838) (lf 120958896734228) (lf 3959775243)) (node (lf 52232775721031) (lf 963882476215304236) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 927853678659469370) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 126452897726492) (lf 124807857963078) (lf 2214731791)) (node (lf 9002857885867424645268) (lf 125352782102533) (lf 7969741122048971030554) (lf 9002857885867424645268)) (node (lf 123709890977997) (lf 117653515976750) (lf 123709890977997) (lf 123709890977997)) (node (lf 1711436586065756268) (lf 1035940071327039564) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825475609) (lf 123154362794030) (lf 7231871351402665394188) (lf 3825475609)) (node (lf 1026930679425286276) (lf 3892756508) (lf 990900780410650656) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 1026919677798301748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 1117010363385823316) (lf 3522845) (lf 3522845))) (node (node (lf 15100813465) (lf 113258623778874) (lf 7305739393590442262542) (lf 15100813465)) (node (lf 12249124497688531337228) (lf 1135030259721961500) (lf 8191246182614638837816) (lf 12249124497688531337228)) (node (lf 1958091) (lf 1035926878798266420) (lf 1958091) (lf 1958091)) (node (lf 3457357) (lf 1117015861346893920) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253509) (lf 3359103) (lf 747687706351681572) (lf 1253509)) (node (lf 11142328842320922066958) (lf 138546787287045) (lf 7305604289999667413014) (lf 11142328842320922066958)) (node (lf 122610110881943) (lf 117653516222508) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549861) (lf 1117005965339246650) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 8925921324) (lf 1044953867785887832) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 136347898544135) (lf 8191237158922709663770) (lf 94300641405253634983526424)) (node (lf 69825498701903) (lf 927853678659469358) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523817057) (lf 9298167931624653324364) (lf 8523817057) (lf 8523817057))) (node (node (lf 50031738724379) (lf 918833285130780677) (lf 882782498147827724) (lf 50031738724379)) (node (lf 8486466157489772093574) (lf 119852807700508) (lf 990888686051000356) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 7600977391653600460852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 1135032458745249876) (lf 3457325) (lf 3457325))) (node (node (lf 55528894308389) (lf 125353386082362) (lf 5903633724897170210836) (lf 55528894308389)) (node (lf 44535523106831) (lf 113254932529196) (lf 120960776110168) (lf 44535523106831)) (node (lf 1941709) (lf 112155823800374) (lf 1941709) (lf 1941709)) (node (lf 3424599) (lf 1022413881831981068) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 103364025933844) (lf 1335429)) (node (lf 126455045701766) (lf 1026932871938015239) (lf 846764700808249364) (lf 126455045701766)) (node (lf 12396576851988690042896) (lf 1116991671687872556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15973810352) (lf 138546787287094) (lf 15973810352) (lf 15973810352))) (node (node (lf 11476787339) (lf 9060073500) (lf 124806381568048) (lf 11476787339)) (node (lf 98968060313746) (lf 1026940570734198874) (lf 891816090379272214) (lf 98968060313746)) (node (lf 123709622509769) (lf 119855223881772) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295481) (lf 1035947767908483130) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46732801155093) (lf 125351036813319) (lf 7969660049559096819724) (lf 46732801155093)) (node (lf 1515697) (lf 8456077340) (lf 990883188224344096) (lf 1515697)) (node (lf 53332690018337) (lf 981902372551442478) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 8043744299713359953998) (lf 3326217) (lf 3326217))) (node (node (lf 14966595739) (lf 3892756485) (lf 990873291411587086) (lf 14966595739)) (node (lf 1663051) (lf 1035941170838618140) (lf 120958896881702) (lf 1663051)) (node (lf 15638257833) (lf 981883680853753908) (lf 15638257833) (lf 15638257833)) (node (lf 3408183) (lf 1026938371241181270) (lf 3408183) (lf 3408183)))) (node (node (node (lf 303109) (lf 3441003) (lf 1022425977131155478) (lf 303109)) (node (lf 11879653541) (lf 963883579015348302) (lf 747678907372978196) (lf 11879653541)) (node (lf 46734814781461) (lf 113254932627500) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 1117015860944044086) (lf 2007267) (lf 2007267))) (node (node (lf 918813498284261508) (lf 5637373957) (lf 14765490275) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1135030259721961477) (lf 6125039693076896153626) (lf 99517816152213)) (node (lf 12765696389844702937114) (lf 98959939239982) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1121531563521802424) (lf 1135043453861691450) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118207768879251) (lf 3624255493) (lf 6125039685380314759180) (lf 118207768879251)) (node (lf 1613893) (lf 98959939239964) (lf 103364831084576) (lf 1613893)) (node (lf 123709958095008) (lf 1135033558256893998) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227927) (lf 9150611994532729618510) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777233) (lf 136348368306230) (lf 720654011073822734) (lf 53328528777233)) (node (lf 14698537163) (lf 1117010363385823260) (lf 120958090870832) (lf 14698537163)) (node (lf 909355) (lf 9298140896832749518900) (lf 909355) (lf 909355)) (node (lf 3522875) (lf 9298194960918998990938) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335877) (lf 3473785) (lf 124807187529760) (lf 335877)) (node (lf 59926403915789) (lf 119852807913479) (lf 8191237155624174780436) (lf 59926403915789)) (node (lf 52232641470535) (lf 1035940071326973996) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131109) (lf 1008918473160097850) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473613) (lf 138546786828293) (lf 1130525565549002822) (lf 3288473613)) (node (lf 11437512781245968695334) (lf 1117019160351539302) (lf 792718202181648410) (lf 11437512781245968695334)) (node (lf 1135030266232520908) (lf 136347495350318) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104127525053) (lf 8043744298613848326220) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805780631) (lf 136348368306222) (lf 7969786150348663422988) (lf 10805780631)) (node (lf 47834057990211) (lf 117653515976732) (lf 999887084515360800) (lf 47834057990211)) (node (lf 107598382910851810972958756) (lf 98964502659124) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277089) (lf 1026940568519524436) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 8926167098) (lf 103363623125006) (lf 11208532131)) (node (lf 121509793800333) (lf 1135032458745249820) (lf 8191327247407931654200) (lf 121509793800333)) (node (lf 2056395) (lf 112155286782006) (lf 2056395) (lf 2056395)) (node (lf 3211601) (lf 9298276031209849946212) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 3473791) (lf 138001327095844) (lf 1384593)) (node (lf 11215841098488869093392) (lf 8456404997) (lf 6789122477532624715798) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 126450682986540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 119852807913530) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422740499) (lf 9060171820) (lf 1044957166320771166) (lf 3422740499)) (node (lf 12416622745) (lf 138546921832455) (lf 120956614475802) (lf 12416622745)) (node (lf 69825364418639) (lf 112158642372654) (lf 69825364418639) (lf 69825364418639)) (node (lf 211114555015264) (lf 9298185946023162839116) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 10404368996933625331722) (lf 98964972666932) (lf 8191246158425383026700) (lf 10404368996933625331722)) (node (lf 5436416071) (lf 136347495383068) (lf 8191183121224739258404) (lf 5436416071)) (node (lf 131407143297191) (lf 8265060178308352278580) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408175) (lf 126452293746772) (lf 3408175) (lf 3408175))) (node (node (lf 88255274414891845003001860) (lf 136348368306234) (lf 675621313334919188) (lf 88255274414891845003001860)) (node (lf 43435743043599) (lf 123151745138732) (lf 127558114312296) (lf 43435743043599)) (node (lf 1957999) (lf 1035940071326974006) (lf 1957999) (lf 1957999)) (node (lf 3227993) (lf 124803965648908) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1130511268542185492) (lf 1335431)) (node (lf 3825541159) (lf 1117004866700378188) (lf 990879888884105236) (lf 3825541159)) (node (lf 5839167571) (lf 112155286749228) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 1026938369496236086) (lf 958547) (lf 958547))) (node (node (lf 7453250302387237781643) (lf 98965106622492) (lf 138001327259704) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 1117012562409111557) (lf 999902481436360726) (lf 31339638464533)) (node (lf 136903762043033) (lf 123153758814252) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121032793) (lf 1026943867054456890) (lf 8121032793) (lf 8121032793))) (node (node (lf 83418980840614172431630340) (lf 136347495268357) (lf 6493929530858903093260) (lf 83418980840614172431630340)) (node (lf 12685090977) (lf 112155286683676) (lf 792721500716531744) (lf 12685090977)) (node (lf 6510288977) (lf 117656200593454) (lf 6510288977) (lf 6510288977)) (node (lf 3326221) (lf 963883578411368526) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 113258757996598) (lf 7305586271203111387150) (lf 1319055)) (node (lf 5167996939) (lf 117653516222492) (lf 120957419782182) (lf 5167996939)) (node (lf 15638241449) (lf 1116991671688134708) (lf 15638241449) (lf 15638241449)) (node (lf 3522871) (lf 9298276023513268551766) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1351813) (lf 3285391) (lf 1130525562327777302) (lf 1351813)) (node (lf 15637815465) (lf 1035941170838618117) (lf 7969786154746709934100) (lf 15637815465)) (node (lf 12544182333624451366932) (lf 123151745237036) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023651) (lf 1135032458745249846) (lf 2023651) (lf 2023651))) (node (node (lf 43433863553039) (lf 119852807454725) (lf 138003608993886) (lf 43433863553039)) (node (lf 134702591025317) (lf 123153758814215) (lf 720660608143589402) (lf 134702591025317)) (node (lf 122610379350171) (lf 981883680853491758) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056315) (lf 8043708269816829296716) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 112159112134702) (lf 7231844329804901122060) (lf 1253401)) (node (lf 55531042054213) (lf 963869282075574300) (lf 1044938478381236256) (lf 55531042054213)) (node (lf 843875) (lf 138546921832494) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 9298194954321929224270) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455658000) (lf 138547525812278) (lf 7305649321597894688782) (lf 1297089471455658000)) (node (lf 1679437) (lf 1026940568519524380) (lf 120958897029176) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 9150593965840568942644) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 1135026961321525338) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598041) (lf 3219847) (lf 124805307826208) (lf 598041)) (node (lf 11068532859376786292748) (lf 125353251864660) (lf 120956211822612) (lf 11068532859376786292748)) (node (lf 103367511432038939215151174) (lf 113255335444524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 1135019264605519930) (lf 8389566549) (lf 8389566549))) (node (node (lf 5436219409) (lf 8926511132) (lf 124809468690512) (lf 5436219409)) (node (lf 31339772813353) (lf 126452293746693) (lf 7231952423892539605018) (lf 31339772813353)) (node (lf 138553297944780) (lf 5637619758) (lf 138553297944780) (lf 138553297944780)) (node (lf 1139548160517701820) (lf 963882478899740748) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14563877013) (lf 8456093701) (lf 990893082486964236) (lf 14563877013)) (node (lf 127008023060679) (lf 126450682740764) (lf 1044956070567280672) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 963869282075623476) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 119855223881812) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 119852807700485) (lf 882783597659455502) (lf 12013854883)) (node (lf 990904631520952460) (lf 126452293746716) (lf 108864268271686) (lf 990904631520952460)) (node (lf 8389501029) (lf 119852807700534) (lf 8389501029) (lf 8389501029)) (node (lf 3375445) (lf 1117019159881777254) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646761) (lf 3244417) (lf 1022435873675477028) (lf 1646761)) (node (lf 1450129) (lf 981902372551442437) (lf 8191075027137100775446) (lf 1450129)) (node (lf 9076798002144061472918) (lf 981902372551442476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 136347495596090) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 113258623778860) (lf 7305550241306580729868) (lf 12013707411)) (node (lf 16711622825) (lf 3624239132) (lf 1044956070164627482) (lf 16711622825)) (node (lf 15101321435) (lf 1008919572671741998) (lf 15101321435) (lf 15101321435)) (node (lf 3260675) (lf 1035940072937799756) (lf 3260675) (lf 3260675))) (node (node (lf 119857170497674) (lf 1008905279020367877) (lf 990910674673270796) (lf 119857170497674)) (node (lf 5973286981) (lf 963882476215304220) (lf 999902482375884836) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 9298077846437966217268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178801) (lf 8265123247394833252438) (lf 3178801) (lf 3178801))) (node (node (lf 1026913085091496068) (lf 138547525812282) (lf 5903651739295679725588) (lf 1026913085091496068)) (node (lf 122609439695047) (lf 138546786975788) (lf 972885277557784644) (lf 122609439695047)) (node (lf 8523735119) (lf 113255335444534) (lf 8523735119) (lf 8523735119)) (node (lf 3359067) (lf 1130491476929937422) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c7df85d70b9a41ac27384e51e8e3e8c203840b093e0394a424801955e100c57c84a329f9100e82c85930b4e160c542853d155e1b2c2eb85cd0806128c24c8801151e53f434086bf0bae1734025805115ba10242fc86e92a0a292a38cc85f0e312a3e54794fc9003138c40084f309ea2a3c78e80811fff0394205480189c62aa47c2808109ee03942058f28880741642d38aaf0d96175c2e688011f562aa420184e309de13b47948f850816127c0728080900341642c98aaf10023f247ff849f1f1a13cc33f85f91d4a09c435f8c9d1a5a0924a5082091c713ffe55d94fc900341642c984e90b9a175c35f880108072abc82c85a7283a41ac20185930d96175c2e68211005a5444287836d20ed100e2d3941d0d62164c36586932a22143c85f8403035e0db419694fd027e057c18990b10a4a414c7ff902d209e404482e821f0086034c169803506fa527aa88c49f29f941ae870852520d550760b180eb81d6020285fc5d70b9a101c83bc1b108112006274804b00a22b7420485f90cfe292c1d186e910e62194400941d14e941662e686110c6a18f418b86b4950b1734542901b8b36183a557c5cd150f16943074a85950a0c5c82c4a85aa2a406c31a863d0d6a169c2d286b720b22a145658acd29f92a16365827f2a222b4c3768aaf093242f429490bf09e62a1c5428080a0b3173430a501ba0b2166c80d50598c7a18d435981650d69406ea8a83010c7a18d435b84a302c6057c3248635059201bc03d82050c9218d4164909f20b2406c85890770a4a0a7c6dd55158b9a544e189861495332a6454b808095631f7c2204aaf955e2ac4040551195322a5ca7e550fa85a1e5a389c0610e261fe2a86c711109e1f62a85c31d0c2154263918761909e1d82569cad115a60202a83c32d06d9541643b94ed29c5540e0b28080aa03066c29c48078d0213cc21384b5100e20543da8879061216dc37454ff89ea3c72a7ec27f04fa0202a7dc249061153e618494f5097553de11181f2a9eb1edc3dd8808a9e7092412681f28fdf21543f754798d8e05bca3c54f18f761edaa77c79b29db210441454b18b7e52c43d954af8d8e52baa75c3670af153a6a2a8860a9cf109c27284b28fa721c43e954b58a7e52d2a72c5d30c96132aa71c3590ad953862f480a928a1537e054834107991cfe42e873ea9bb1d5ca6dc71300c1536642787a48ff71fec3d4c80d0f51535e2ba85a88e171c2c3b554d58bde183aa69c8390b7d218e26886dd0c721312381c70310c51ffe43887fe9027181c30747098e12204aa4dc06129360bca254c5ed0bb512962f686da88ff129403e84a888f311fc3208478a9a3181c2ed43b987720ed401745718a7e15c2a67c235045e1582a66c5470a960842419c70b106616faa65c5030a71532636785bf10c221c441954c786261842a62c709100d530e4328800a9830ef41dd802e87670ecc1d7802ea8a7514c40054bfa96e21d2a5ec5490a9600baa5dc42b0a1213323e7c8410f9d50ee26a943a8f5f151433785f10ac11c1e29f85bf106a1c0c3bb882510e609bc2b883fb0dd10fde29f87af0f661c0c3838777104a20e4137857107ee16faa5cc56f0ef31de4a5bc855104d508ea1185bea96b0d642b847f1905221043f854a18dd2528413354b38b7e2014a58c84110715136a2686e8a95f0a2c18254ad84965082a55c41f08bd52a625983cb0ffe21c43e554a78ffe52964388860a94721043bd54a18ef6210443b549f85e25276030949b8f4e1c4e41f8712a9330cb41b542cf807e08bc0eb8200858b0b1431d82cea92f013c118820ea92b10ac26340ff820203fc3285493807a19b4094549188ca11b4328548f807a0574040548d8a8e15dc2ed541983ae07fa199c05106660eb41b45341a6820ddc1ba9342a6834d2c1be934087ff0ffca0c836d065a0f72a0cc38907b90ffe1ff9418a91718241d685da8003002c000843b0685522610e82232601048607e815d0241521e1d885daa90b01441c68080816b00ec05a475f90be1d7aa41c22f009e075c1095481809e08c410a547f8e1651f643086cea8f71b043d687b50e161c244308807096a12dc30f85af0d9d5126363839d02de512438587ad0ffe51e6185862f097151263a287cb2892062aa3bc1f10e0951d636485f10cde1b6aa39c2ff06020202a38c65f0d861a0420f946fa8da1b3c430870b0f5a210c18285bb0c6151b62d585b128d718c41829469908e21543d8546781f6049a382c3410cc602a429e855b10361c14a32c76d0f9a518ea1594618b7a0f32a2fc075094d51763e885bf0e1220eaa2dc0a922f9516620f848508bd515e0bd817d005d515643887aca8a71c0c439545188220e641e5544f8d1a1adaa0dd41b099950ae2f4942aa89b50bc18454278a7a19942f19426a897046422054498a4a0f2aa23c5f509b1511629e85e10682111c14f855aa8871ffc21083410e161f7c21e54418a8a157aa1fc1e504e2096aa1ec6cb0762132aa1dc5f50dbd50e617c82c8a86f0e3c3595435868e00baa19c6cb0856141c1db84c4a8631b2c2158507076e1332a17c873285b21943d7542b81520982a14c2850609509e0f8855aa84b16fc439942390ca20d2a10c28b0615507e362941d884212ca437c87110dd506e2188433005d50661998370a82f13ac1cc835907f95056125824917f9) (ReplayFast.packedGroup 6 0x51fc411477b923a23bc47288f50a7e17f43438209049642fa018c2110d8201044138063002e01c4018820f24662594499898312d6261429e85df04960a2c18282090d0e17f43d983f710821dec4b9496580c601c400b82110062083c91986c10082209ca9385e712ca25444f68ac5048a4adc29f82090d0e17f43d983f7108228f43bdc77b1052181c133950d0add259610880312a4e0a0c36089652a4a24f24b2c2110062549c00b85e70cc2018c038820f0d82259495b947f0f5925960f89233007e27c4104830f26c5221e104856e806354a44b285e70d82010441380310d2619844cc89b1110e24e41258285256e14f40f887ad10e2205c3b5878b0aaa156c12d82a3055208ac1c082750296527aa92c2492a4a0c12a95c2710c311c2e38587acaa532594a93c6c10082209c47288f5122a4adca92c7ad10e251f2a91c63908d21adaa90c53d102e1e2c2aa82a30b060b7435a547d8cba177c360947caa2f19742ef95118d821b3a919c547246554362c1950784e21842a5cc7910edf21043b75469807601041f354298746507a9b2c6070c214ae695c9213030a44e2206c60708194b362fe868704120fda95bc24b285144de95b9137030a4842919c5930d16286a89ed2cd24660604988512da0de081c1388266a0fb181c30a506f8b262a163028610931b109c27984b48fab21043ea4845908a44f40c292bc908b06040c3912c8feb10ec3fa483588ce194235fc03d007e1afa108d07d106a164c56d85830082209c565853d007a018c00b803f00e2256c10885fd150a26f4343820920de4d94911856f104a2194422898d05f20c54162498d8b262b6c4de86870082209c565853d131a19941418631086e29c28a4c2970ca12a1641a8593150a2b6a870c6c704960c12856c2a3103b20744208790a0fb20d42c98adb007a00ec0318017007e01c44ad8211215a26f41049223229241f498050dd84b6435e40d88550ed942b641a859315b6256c542c5fd0b0601044138acb0a7a00f401f8a85131a19b417c82cb137a0a043438209124e27f42b782450d8e42b2542c041104e2a1456550bf8ade42b64008304a14f174430a506da9461eca82cd4690c6109b62fe8687041252e4136477590e21dd241ac03f106a41642a38adb00c6005c038895b042241b410489bca0b320d4020882720b22b2a83ec18711b1416631b863f0d6a249c0f882f913194086a8b8060955f10143074a8583e2249a50dc6050af520d657a8835102629224cfc6c30dd1244634684990d6520e634094aa906b01044138acb00c6005c0388927106a2b6c3458605041e15ea41ac67f0bc6256c12285ff0d8626f410483f7295e27f2413c5450cd6166c2af46bf85f20b2a31ec8411039100e201803b008241642c98583150a14f436586bf0bae173430a83e10c7a177c32e882713ae240c5058a7914ca295412485f9073a5322413c65d0d961afc4138a2b1436271c507867f084251bc145899a904f19742ef853d0d7e0d0448885528c7b09c429e8aa715ea27f456d8a250cfe17e42f0839d124e256c12485bf106e20e441a88551082219441388770eee407c374826b06aa13d405e84091491100e82c85a7155e1b2c31e85cd0c6a18544cf90b1080609fca7e94730d6e128c810507b8a0a14e2810c4db20cd407e2fc856c8e23213c388806083771f740dd87b90eb5403620c87a5aa1a0182201d00d150a4164201899f0b9a18542c98583155e18f431a869304fe53f4a39813f0d6e120c24f84a302be407c3d286cb09b6429a80fc65d0bbe14f435f81e50aaa244640d885510ce1b3a3d2c6cb0c9218d416590ad0a4a03743d2891108321f6c41f8757038124461bb837d20fa541c83d47a58a9a14f436587a506ee0df4488829f1b4e370c6d78dbd084e17e427987f09223407c810832d069d1e96112803708321f6442787a50e220bcc03081f11221421e40d885510cd40361f48a8520b2267c2e686150b26153455786cb0c7a175c31a827f29fa51cc35b849f09460dbc2879511210e43841f7900d0192009c046834f07c242fa858d41d20661ada3f9c7f30e67217439950ad89b6437284fc4a30101421e36590d6a0670584075499f8b9a1854189899ea00b21944228630933f175c02585cd00a21024027804d062e42c484f9005210e42b481982d307de267aa8fc1bb2023404439b47f5aa3604743fa872f90be1cbaa52c6310d9e529442147f78fee213ca8ec7550381435e287951121ad546e1bf8494aa33018405595178e321c3a0e1c75503852ad657186ed1569253e4b186ed129d54560788130aa23544478ccf1909ca139c2748f1e9e333c6479984f11f1d3c6627984f51e31544636595111f5a3c8679084f71efd544636594ff2a0b3e1c2758f2aa9ff13b42778f16880717342018614a1e73f447d584f31f1942fe26b90f2a0ef05fc0d9506b8cfe1a1c7264d55850a0a2c6aa479990aa1e6282ec665108f215442386308f1b21943c65053909e1fda827c7510e432174390502d83761fdc808c84f0ea92a3e54794ff1f092a3e27984f71e51100e201863d0c6a0c5c35b4801a9da1eca201d0590b4e100c5578af9283a20047e88a8f09c6164c7f086cb1f7e120c2c18a850a7a175c2e68f7d084209fc040849f1f46143c69f85fd0fe20d5483b47f18d0a117c3f8856c951f)) (q (ReplayFast.packedGroup 6 0x1784a3754e7a9ce505aab3c4d50a6d559643994c3282d529ea539510aac7179ca885561845a087c42a555f8266557639986feaab719bca2055598bea1b62aabc5c70db1555629786baaaa71a1443b887529da1fbc425845f0b06554624186baaa9f0e7441e554d8b060d54425554b8aa6552621e95478fce207aaa2c5f509a61b62aa1c41110b954fe125953eaa830edc26884c4aa7f5444a748308aa7317d436d55238bea1b7aa90c46b09595456213839d096553ee26784c4a9931b0412594c8a9f308dc10254f78cd21ad2a79c3a30965539e21e94e38fc6200aa69c70f0f0e09eaa54c5830aa5528627d947988561312a37c3410aa551b6125830aa88b091441d5421865a0db2a0fc8030969506e37c86fea82f0e74a0f52b78cca5482383c6030e0d0fde30183f6a51f012494750338d8e53e280fc6c32941263636294a8910b1b04a3748838cca51123f8c53f0fe121c61ce9478900f1b1c40348658d96506a2d6c5ad28d9157e2a2855e84db14fc13648638d0a538a42fc6cb10c50ffe02883fe8e0b17a4382485d8bf6505a42ac53f2a711ba636186e890a71904a91484f8d8e4ada426c0452a29212e29f901e909308f481948438d862632420c03729e520fe36394fa907b1b14a73482d806e53da000c37f00010c2636383088aa714f42a9411b806a046a2b6c53f0ad907d601b81f483ef00dc0fb41f3806e07ca1a1c039068502be01980ae815700cc05540ad806602b2058c033016104ce0228132826301140984135808a04d2097c045025d047e01a811e8183010c06040c38086030a105c0470415047601a811c90471b1ca10435b80920d6a2b7c53f0add1d1e43287468fc321943f0481990ca2062395c8710e55205643888228fd721c43f54011907e00423e0c83f0f811da641f87688e3b20fc38e4785907e1e12392c83f0e491f6e41f87da8f8b20fc3e246fd909e1bf23dfc84f10591eee42787be8ecf213c3b34737909e1cda070c7bb01c11e7e3dd879e8f2b1eec3ca47738f761dca3a7c7bb0e9d0cae40a832a8fcf20543f347d1902a1f423a6c8150e9920ee42094d290372154429478f90aa1e3a3f1c8550fc5203e42a881a8f731ee440747c38f721f0a418c7b910611ff63dc87fc8fbb1ee43ee482f8f7222123e3c7b90f8d2036406882e8f0f20343c34763901a1d8a41bc80d11051bee42f86fa8e83217c3a046f990ba1be2405c85d10151d9642e87648c63213431847c9909618c23dec8490c611cae42186308b7f20f42df4717907616fa38ac8370b7d0eae3e483aa86571ef419540e18e560382030c71700c11c3e38a80608e1b1c3c03046ff8e1a0182008c6ff00211c0638080108dfb1bf400846fb8df60042a26c6010d8605bc125944c8f6f1edc3dd953d90f6267a182c6c706090c1e363830686171b1c18544b78d8a12da25dc6c5097512ce36284b2896b1b1425a44b98d8a12e22aac53d0aa9156629e85588aaf14f42ab455b8a7a156aa3bc5e928ed46962a491a48d7f19b435f4a1b8a8e286aa9dc5ef20f951a62f7946888071b2420144a58d921292a98c0e90169533e2a294cea9330144a4c543b8d9250eaa5dc6cb297552563659494a83308bca0c4121807a0482a72c08f0169083e027820e8427013c1094217809e085a1b6c05106d90dc6028837086d701441b5436980a20da21b7c05106dd0856027821483ff00fc0ff44c98d961322263c6cb098d133636584cc898b1b2c26244cb8d96132a36ec6c90db902e601d80b883c7152c0f143358a920cd2093c03d024d048e01e81228193012c06445818a8e1602a33c03d28cd04f6026813c816f00ec05b40bb807602ea092c03d024904a601e81288ac315142b045658a8a15922bfc5470afd15f62a3857c8af7151c2bd45798a8e15e20fec03f03f9081601f8204840300fc1004203807e080a1a6c04106990d2e020834a86a301041a8434f80820d3a1a9c04106a5158e2a285628acf15142b346e18d921b8236fc6c90dbd1b6e36486da8db31b2436c54cd8d8254c248ec03f1239209e2f58826a7cf1b2ca7253a5809e533237cc6f900214a3e06f8377201949ae9c693a505a64a3a88ed11d23de0614935442f885a10bc01745d58baa4cdc28f93388bab149429193e6813f175404f47f5829a00e43fa409f8ba6027ca5e55398bf215baa9bc6370c7e1acaa9ac66b0b361acaa99c5e303e2096aa98c6c50d863efaa75c68d0c0e151c2c994eaaa5f014423c46e98bfa19fc374552d8a7a14fc7e955298cfe1a047cd5527833e06c429c547fa8fe13bc2768f1ca8ff3cc427b8f8c8abf19aca1b855e8d7b51fc35e55258d1a11ec31c86b6aa1b18042fc8d36a8ff13bc2748f288d7b3cc427a8faa8d771aec31986bca34b0e2c1c78334a13f128484f51878302061c89950bf894614e24ccc607075a102a4c2d267030e460a4b2d30d24420a7c998491d80d2007c1004829894214ec25f85388f5b49848cc83ef24b51dee8d290f9030a461a367c607150d084617c82c480630844020882700c6005c03880310cda0be435f82810c86083c35a92330b061b043bd85e7123a092418287ad0f6621c4420886110522594367895092cb25944d88ac5110f14fc44349658d821b3e32e86ce910f17f43438886923b179c36089ed127a26644f8853d0cba08242fe86870ade) (q (ReplayFast.packedGroup 6 0x5154395830b0842107c0b48b27164a13ec263484990922cbcb459559163e17b436c86db16461344593842121ee160c18694a916322bec58e96b104925a845959441066e5a8c2f4876f2a56096ab58c5830b0a5ab459656a183ca07c42b08b2aa1ef556458f85ed0db21344593839d1646108436286db10922cbcb48968b2d422cac87b84e30966200cb578b2d0a7e52a442356af8b1e5ab6302860ea1ef21245979559163e17b459186d90db6134459396a116560e7421086c52d225a2cb5684b3298a0c3458c8b1d050a1f2429f90f70b1e2cb2b56cb33112a225c27a84f316422c9483e88130b3a53f4b55c1c7093614e2b50c39d08425a2c2f083412d42154ab54c69f08795a8e3c887e505461a9421e569990661daab48c6771665539e41d87bca9530c34b4c8b189093556458f8b2310920cdc1a0882716552126aac8b1f109217a457d48498bda1b6cb4884d1164e2c8caac8b1f112a225ca5484e32d462c9434684990d6e1acc59985a509ea2c8483e88490a7152a61ce84210d8a5a2c25994e7100a200c241863d29521a2c5968b1b2b9a0a0c1868b18a9535a2ca9a86b329522caab53c5052d3d5a960e58538ad4713cc59956a1902e207c3ff87e7096610f427184832d3f073429c569d8c7a2012b4dc553078e5a563e8881ea86f0d4c1c89436ad23556436c86dd0bba17c41868b23163e2cac1a0853d15f65a2c58c81f10ab6205c31e96952d221264592841f16661a0436187bd2d330a0c58d569784760812b48c6b32d220e441a95695ad1619d43468b33164a2c6c361841f05061caab48c6b30d6e09041029382ad175a2cb485693861a1b72b45d693166217c4b4556938cbe2c8a415c59b10555a46595866316455a2eb4595ff16315a3e1248304ad1b17d4aff568b8cce2c8ab44c24915f55a1e0eb820ead0b0cdc1f256838c860b1ab40c4fb08ed20ae17c86ba8f3f221c104882b0f3e0b6ab3fc5a7006202023e3c6ad0d52194209bc029004604dcb1b433381fe59e2083c36d06d20cccb124105827a041c08286508e531f1c394567d8b82173c1f043e787ce171c1ef567b87b60f542ed567982b6048ab3bc03301b21bfa058c1870161000600080acaceb1ac41c985a90ace59ce35885eb0b511f0e33985668f0f012402292a884ef1c3c3c382768e3f0d0c3e1871eace304bc006820aacdf0e341b7566d8b82173c1f1566bacd6122c2448c6eacd731e42428c868dc319c43705669844a00dc022814529b5599e0849665811e05fab31d4ed0f79598601681feacbf0424328565d83b60802b2dc0fd024559662ae834eacaf023c05b5655876e142c2665653846e0802b28c55d06a5593e215847aac9b13cca26564b8cf61224272845eac93416442756478d8a1b0c7de5645851622129b6c21d04364db2b21c0d1019e4c7ab20c089018558fe06e80d3235d58f601a8039006e489a406c70f101a1632b1dc427083e3d7ab1cd6391ba6199c7bd56398cb2196c6d15637885e11eaaccc6612b3158d6125826aa8430e24a10563383aa07cab18c15f025158be3b7942aac5b02a40c741e7850e079c154562b890a0464b14c41f0881589e07380baac4b18242ed56238ace58860f2942aac3f038c05d561d8c02267ab0dc1190549217620894e110ba1f4c3e555dd8cbe5772b0cc65f2ac557de2f095f6ac2f0e741e6561582321112b09c7ff0e8958460f282aaac1f147c1e355a189065682b06c1e5066e159ab05c0750245407e300901eac13182434783670af1581e0f886650aa958162de830aac07189c4cf56018cf2211aaffc671061a1b6aafec5b12a2157ee0f882a2abf3108425a55f78682156a1dcc3b90bb557d60b795c2abe71264af055f18d1e1942af7c3ad2b571824ad555ed8ce65102a67c66b299d57ae2dc84b2abd31984ab155e78b06221a3f0c7e10fd95796046802eab2719acac9480782de201aaf1c68b2ba5578634695d2abbf1984a8855dd8bca5442aedc48708c15766243843cabaf179c12d55d58bca529aae9c66d05f21adaae8c6872b9f082444394efa9de0b5aae6c53f0d0e211aa22c6032889572e3958860a9bb53740dc55c98e221c8aae3c07f00f612baa1cc66d287157161458306ab8751ec18355c181ce0f82adfc2a32b7b1e5431855bb84660852adcc5830ac1560e20f9582ab6f1cbc38655b5850a0c2a3d2c41f0879105e3d28416ab67024405a55b182c20202a7dc3b129f556be2678536a99f1a2ca6755ad8e9a062aad5c367080d56a632895a786620d2aad2c667108d568e31e8552ab43160c359559f804a0a5aacec3410bc2198c20f843d0fca1f7c31e87eb0aa6117c2c183550af1533e2c894ceab23531425a54cf8af215fc2e094cf2b21566e0ed81fcab3304642229597aa2256563f3886aab271a2c2c886b30d6a120c17f845f06aa15e42bf85c12b23083c0eb8560ab1f0cb41b4558d8bc21214331841f2b170d0421e83c70f9e1f92ac4c657084e121cabc555989aa5562ac3c235041d56161a187c300c1560e243845eab0317c433786d88b430e2c1c686b28abf16842af43498be60d24a20557f933e55f68028872aaf753143e4555b8be2556aabcc34129cd55de1cc94c8aaeb120c353557380560daaab8c165095d55be22f87ef10054d36292851f269955b6387956b8f0e09e2ab4c58528df) (ReplayFast.packedGroup 6 0x84aa56c6c729595c4e06882792e261dfab43c08d2ead08be1179686addf056cb2d56d187125b42071c0e32ddd5f861c796f2ab1f0e24ac744038b8a100aa4cc3892931506601f9418af630a54bd857df830e49121a4c59d06915f760b784b6afb75df42bc57d989ea12daaa6c5af0bba16c4bec8f6118e6179c2f48f671d9619bcaa295ff1eaa366473c8ba3050a05bc18587b30f6a53b4a6284b70972138c31284271e963da427a8f0b0c0e0eb4af7860f080e55347b157d98bc631cabebd4f506155f56a29899eafa70e4c2575503847a540abe8c23703f95f3e23a813caf9b40143cb82d685830574160579386965e4c1a7578b87225e2a160c2c101fd5f2e02281470e215f263358560af8f181c30997c58b8e102ab28c3912ca15f0ebc48122af8303a4a7257bf9f5a1bac7d557bd8d620c92bddc021069d5ee60ff802d2cb15ede3c28756af6b1a3424057b38db6138204dc09d0136176abd8c293005d5ebe30383ad0bde176abd6d70f0549543e2f2839d078d1f0614582db2a1e0c121a1c7c106855eae1cc83c6af53189421e57a78cd25562bd2c6390c821ada429c4790d1a214c23b57a38b261aea1efc3df07c617ccb6857a182b6048cb2d81010995501ea3f8fd0a3d747aca0783ef280d5e7e3028578af3b190431c86b2832f132c0cb84c4af370d642c287f0a8f31424a3c5799832a068c264579786965df41978406af2b01fc03d84a6acbf0da4bad836c8217042cb2f57938be61582bbac3ed2ee95e4601c837d29b55e3e1c58080aeb30224bac578d897e136abc5c55d0b515e2601180b48f831f04248578782ca1ac41815011a0220702bc2c391069d5e0e1c6836caf030594358839309555dfe07380b4aefb0cb41c4834aaef70e3c253577981b20f140565777810e02b2bbac37706b5547e0a1951f02615dce17897718f521ceabb7c085019a030abb6c59b0bd61842bb5c38b06d15da607e974aaecf005400e8080aecb076c14b54938026006c04042bfa926048a07fc0ff02450abe15f82af0ca15d8e03a8079095d524ea4980feaec30f5c1a5575f8d1a1a2c1b6558580920ca4ac2575d848216a2badc6090af51fee15c81208123024404985da892b12543fd82f2acb30e44b2c41d7845e075abacc3ef0185047601a811caeaf038c05a575586620d42ba9c5eb10255d4628584c48803100420285da84c703cc14f811a815f0954057425984b216c4131574f8e1e5d363d482ecae97057c091545f80f2517aba4c21b03aa07daba3c24104721582a8ec0db2a395d162f783e4ae87022406042c185825ba2ba0c819104902c606a80b0ae7f0254a5e573da0ea4272b9dc0cf20115cae807814d20c1438eb9590cd06fa438a811c1510292408a08ed4db0e620472b9cd04703063fca352d4db0d4a1e9c17956538a8a152cb29573782be12bab9ac0df01a24022b99c38f069d5cc60aa80fb02455cbe1699034a0eb406414f9074ae5b00e401b9078ae570e141c090c4ae5340640c090469fef035406e8ff6ae4f2e142c28b82ae4b00d401c901cadc73fcc0c39018857b0af4b7156ef811a0322875c38b2ddd437e86f906120d2144c82f50dfa1d6436428b90dea1d7148428d90eaae471ce40985721a0b60604824571f830203cc3fa571d90761ecc185571b82b604a2b8cc74d0f695c5e09887f309215c5607e8126ae271c84060571187da105ab71c5450a965b8ab87d4550f155c360a18130ae17036ca6957098092011481b5707974e16145d25705872616a2b81c0c508155bc683290db0a42439ab76d6ed2de15c0618585bd09715bfe2a2854b04760802b7ed4e30881552e2f083412a955beeb7a905aadf305bcb7bc4e5084e12d2b7ac52521895bce2a28549069d5bc682f851f20c15bbe2a3854908d60db213bc26504ed5bb6291852521b1226e44d889f0101225644a889701015bae274944cadbf00f4b6f56e982ba04a2b73cff9030e409aa8ec7112a39168631f86370b415b960be817b29795b8e11c8200adc319942a782a29e433c6479050d5a1aa43ac22a903ca51f0fbc94756df81fa023ca5e56dd8c6e1b62b6dc80929e20c1ab6cc3a3096d5b5e27984e91d0d3a4e74284ed1d25535e1c694d68e271c4c24856d582b211cc09e56d3871612aaa6bc23529ad5b46196834e8f831f043fc56cf876e102ab66c2330425075e0eb81fcac97109cb2556cb8b02561c2bc56c98ace08eca2056c78be60d1c2b356c5a2d64dfc12a93aead8703a41f056c197e234340f88cbaad7f0ec426784c8ad7b163ca2056bb884e12eab5cc539039e0744b5a85a52d6f185c19186baad6b51cc04085a70d755ace1a0969aad4712642e785c70a72185430781cf2d455ac630285930c1d5a8e2d294fcabab5754a8a4619a9fa185e30c85c10c2d218e29f8862ad4319a42525691902a2182a95c42b08ed070e38881c287fb0e641fe548b8a8e522aa54c3b129752cae1db8406964f13eca7d4b1f8da62cc2424c7190f011b4e58e94a9109219c458c82850d8e19bc5958b230da650ec58f83410bc219a459796910a7a5a2c36884d1164e108439588172d62154aa54c6d321ef17b436f46d3909219bc595853d0cd22cbc3388b19164618e4b4586d50da65a44a548afb163a178c12481f121ee205c3b5855504b6160c2c28271150a2cb287bc6c72d16)))) (q (q (ReplayFast.packedGroup 6 0x5aa61a096a928dd64ce361853f0bf2539ac98c285049219dc361853d28d564bea2a8816b25b180c1cc8832b2236444b0c589f8746627a37ed5110b5e606a34cc42102321964142816f0d3212e42de85b920b20c2a1d5c6fd075564ae2f59440b2530d941a3c347066961e629f9878b24f1614b0359258bf215c2c91d44510d11a66142865910062024a6287e30f1e53c422082a506161a642dd87c8b243196420f84870cf642cc42357f78a7e5fdac8fc66f0ac164763f38770b237609430a5915876e6452c8ccb8106822f22c8bc5ed0db1645628584c8b2271424a4a5911a9d220fac10d8c93041643e1598650b21b50b4c589422b2173bc47e38bd128ee370ac5ed0b5317a459ac84c1692861641e3178304b20b0d9c34786092d955f6e30297dab2070cdcb0b58cf8a82150cc675901868236eabedc58f2fb65102c7fc291051e1be43ae81f2b1fb5314a0b58fb8a7a4162a91c4d32a4563e61048570b1ef13d4a1458e18d8e50b4c7058f5b17e6372c77c60131dd63ce138953aa8a7514ca7958f1b02a21cac77c5ff19fd362627a8d88b1db0e3c25758eb871a11e2c74c53f074661e2c73c11916e16396a6298e2a06705bc81958e389c657e2c70d8b12009637e2c78612b1bb17bcc2258db875a0f82c6cc5e51dd556e60f2866f2b71635eaae8130ad0b0284b4258d5900a631ac69c38f06a56346a2e97aab19f622c09858cd8cde17c42b358cba92211fac2bc42130ad6326020803f0acd6086c109846b18f139ca145579884255e2c62c3993101614620f9850abb7107caed58c38bde133c1d883e2b1831f8c21e586b848a61ac43456018a7e5802a1fd43f0ac162feb438408b17b024405c585590c21ffcc17842110ce1f8c43487cf30aa585aaf6c5eb2bd962eebbe9440b173174c328589d8516197cc4e54c185265302c5bc16f097162d6bd88650b167197c360841f30a562c62dd862d060962be1db84c8b13b107cc4e564f89321a34b2758ad830a4512c55c119132162a620f8bbab14f1a2c2bc58a589e250a2c51c399107562863c28738aaef17943019576b13f180c41d589d8d122212c4dc16f30956266a2a87ff084205bcc395897809e01442c047638ec607d23b4c20b0ed21ce2b22c67d2c89625603f8212b0971084c255893848a60fac48c035007211123dcc7b90eb5614e29f9852a29300ac0169148b11f1f9c3c95547aa8e156ac46c5e30aa5622e0088738b1135a54b0b5887849260fac42c43d31071f9c3e458818a7e17ec41d587f82de61bcc3ed4f5061161ee2158650aa5713eca9558798bf620cac3bcdad164e36e2c3ac02d068e5b22c39c4b90b7a0c22aecc41f2bb161c6a2a87deb0df05bcc17524ba666061c925586d8ffe5154b80586b8ede097ac34c4ff2ff9584ec1796130319619e9df96e9249d6196beb982eb0c706049715861b09e617e3d8985d8972616e2dc8846b0b310840b79857b09e60bac2ac1850889614e34288468e031d8c3805851890e1102c27c6c71006202442394f10b760c2ac26c38f0695612e1d184b8b0770e74c1d58478f86611c2b058498662611aaedc67b2bb5611e1c8834ab08b0eb41f154878bde521ac21d77d0ac561063478a1aaf9b14fcbe6583f815217a412f583d87320f32c1dd4b3305d60e69279169030e4ceac1bc5e9107560d60ae965ab0670e8c25d54358ce650d21ecc1e50f850f4e1e983d90bb560c629f86872f9b0824be658278cc60d04c13982f884260aac16d2e3265e060c8af582b873a12e2c14c72b102d609eb4e855ab04b03a405d58238b82173c1ee432f865e0d42a1ac5f3288250d42b0582183f600bac0bd6c9302e0d2ac0fc0912a6115963358591299e15842b28389065a17cc1a5581da64649040c092d886cb01441b2802eaa3f0604a8f581b884212e2c0ccfbd1e8a13c47d05817ad9201fc1c881fd0ac160563628421200950d60fd9434ad93159cb6481fcb02719dc3408f4eb02317bc30383ad1332101cb4396d107c1603e1d685ef13325a1c1f145bf873a16fc41d94f1100a21c2c06c08f01711e6e125828b04120b5c13394a30f355a0e3199682b0172ea476880a918f1602633b86831c29601e2c1980584e2185ac01c5df0cba1552c00c3b109915306327829529821332bffc4c7099210cc1de802eaffb10c41dd84c4aff7181c27e840aaff3195c32e8f78afef092c2fe971d8d8e5c72bfac5e10a7a07c412288330ed650aaa77c20929de5fce2c28886a25b44b49194b2788562c9a42fc5e10bc6313236fc6df0b8e217abf8c6c30c02092c41d87b3100a0c2c31784b8afdf365c1ce8d70afdb1dcc43657eb850a5a3aba6c6650f661ec431e878f0aaa1a8415147078d861c1a24ac153092959fe2d2967e86870dfc1a156d7844a5d32ac2c3752b0926361ce898cad5f17ccb5747a58cbe1e92a8fc0f52a3d3a4eb6b8e92826f01bc09b5675848259d23cfc6870f3d55e63319578afd30a2cb4742638296098abacc0d32eb102be06b80aeace70e4cb3956ab8a065aaab52c5052d495f9e27e95ae8657150419557cf82b25f3abc5c23b2f155e1e1209786aec30e3cbb05751876e5d42b19c21b2c65218e2fd8862afcb17acb5757e3846e07fab21c0d32c8558fe06f963eaac319fcab0554189fa550242ac67f10a921360a0884c909719fc42557578462) (ReplayFast.packedGroup 6 0x37845ad8c291a9a0924bf58119050a1ecc3d887b50ede1f8c3c7874d054a0aa417582e903ca07c4719866f0be2159c19b8447088a12342108e292a8a37d4054983f2a3a063aa91c09b2a4638a4ca28b5b288e353471d86c5013619dc34c8de0aa47651404d94752a4638cc6fa85ed2bfe2d6c6a694771851651604d9968b04317ac3399820a48b0b8c08c9244b2635fa412487b30ede60fc1388614b0bf5fa412499410f65531e1d699448137531c04d867d0cb2617aa23c30d288d5eb608c97ad109d511e33895ff288e1b72c2fcea717a23eb4363828b084205bcabfd84f30be5c02a63c09b1d4e0a2c04d8bd1298e55fc2f886592bfe370c64f82e302325eb4bf5590b8cb2661aa63d4c70bda64c2ba0c24b3325531ec98809b0cb23a9c6978fc70d8e14f4a358f8f32c23bc42f083412e8265b47e588170aa6160cc858605298d64c632c809b1d4e34bc7e38fd10516610e12597bf8bbe664aabfc09b1d4e3f44c4e997d1f1d33062a395f08f1b5154427409b81361b0c33e86590bda57fcabf878d05165efc66082e302320a943c59455109e57140b78d2099830a2c6d78cc1084205bcc3094acaf7f026c2f695ff0cfa19645de8b43084257accaa8b9309b254ec189947532611e3604d85ed2bfe19645b88ce31ac61e3414181191d42181430797e5187e160c74f85e3103955fe32c97bf328e0a2cabf82e302320a943c594552fd265caabfc28b013617b4abf95ff1aee330412599830f3252dccba9971308636f43d986050ede1844138983f1821660e2f695ff0f625fa460859758b0619644078799296e51bccb88dbb0b1e36f2ca3d7bf013617b4abf95ff19c6358c3c68ea10c0a65d43088313328e51d474f59758b1e651c74f57bf813617b4abf865916e22ca45c0828b2f7e1ecc3d8863d29da1e64cba99710b062f2ca37858f17915efe2f695ff2f7d65d62f695ff16860b8c33e8799296e0b5ccb882071796181450d86110c660c4c2525843afd2026c2f695ff18215efe5a197eb161955feaa283b109a618e485181ab0995428ecc186d88137026c33e86592146659c375828b179e616477750a38136138436186932f7e1bac7528eef051634b41258601214651e4cba85c7072e173ca5687b30f6253b43cc99711f92610c7e2826d8a7a178441d409b81361084361867d0cb2659c375828b179e05bcc278d2d31ee428c1368f3081371b0c04d97bf0dd63a946968fc52afe428e349847f1f1a121c851946aaaff0a2ccba94ad2d5e1ecc3d88fc929da1e64cb8409b8d86196429e8abb2f7e1bac1d88ea51a5a2f3c145824b013651ac7c6997529760c2cabf87b11b821e3cccac2e32c3551ae125828b0cfa196420f946aaaff092c1458ab90d9614f433e86590d2605a40bd817d2dca0c2c3d987b129da211cbf9841f1f923e34302997f2be20a4c1b2409b9a5a1804752828b076214f4361867d0cb218e404d94bb2caa3e34a3f841f2afd026e7528d2d04960a2c5e7853d0d8619f432c816906161ecc3d894ed108e5fcc20f8fc901363e32ba0d7f32e8255a2b54c6592d5143be36385e929ce15042a181bd20a909b62f78607075a54ec286860f04e22664ad58583017a09b47e450a38a7a3f1429f8fc90c0a637c2c7831721de1a8485158438d1e65fc2c79842b3270c14cc8d4e92a21663e30298de95772b043758abab31b092c5fb598b8f1e0a8ac28c65930a1662629f85fd2965661e17182832c3563c629e98f086c30d8419a5843b086286ac5dc5eb0b1e62eac21c22f3085650e1cb9942b2db5154697996d321252b2af8c42b2be1661608c881cb30718e42625973909e2fdacafc2090f621e6416b58bbb17615f2c73c27f2b6557ae27a995e8f1b37842f695ff1ac60a0c171867d0cb2082416b87970f1a639c15241bd802206f20dfc86710c2211c3ff95ea837b1d5c02dc1bd00b606fab48d691110d659ecb38ea4a92b10ac2669973292965fe34785090856120423b857902725f4acb4d9691c7165c633e997e81373f44cb88f310bfe32747e883b10d96151c3029487048617bc18394f110f61ed43a687b3294618f43d8868f08561b1c4cf84e32bde1334798809b1a5a09440ee8a1b0b06163c7e2853d0bc6154c2aa8847107610dc1fc818d04aa58d2cc0c7b7061565f614586eb32ea65f4183597f8412221c35082d6b2fb53c44369619193d65eea1687032bfa0c12cbcd4ad32ef2004443597582d252ecc89997387621382cb8c5072bdd65be3d894acb1bf17acc6f596d8d8e3ccc697996b849664b2cb4c6eb1c75659e3758ea6ae0305bcb805965815260fc0c6818b01b604540e059638d8e0924c1b59618762134ca3c5837873260dacafc5ff133e21cca6198f6aad31964ab4595d846a0852cadc25304ae20eacacc7e70881655e2f18716b2ab5604c98cbc932622c32ca9c5b90971654633884a4b29f138cc08594d8ce20c34252594b850a0aa2ca4c30d28e920760f89607103a0aa2ca3cc3f28ee395aca2c60731ea5b441ee594382d21332b87c285049207c4185970f0551650631e876f28de601cc1f522583e24892c85c5ed2bfe153487b84d33216327ab8cd719031964fec708873133d2ac633d8ab0b27b50acb06843c9563196420f84870e562ac2c9dc5e3326964e6124883ab26f1104a7184b2b26b0a14bf581f12e99)) (q (ReplayFast.packedGroup 6 0x10d423c960109c62e14a0b8bc0b2df2e54af58bbeb2d32cecaf58b40ac1b09b418685ed32d21b5426a996f32da19f43d987b10f6a1f3c3b7878f298a0fe4b0695eb30de35bab06cc0f1b0e35d412480a90bd250ac1cc960d079965bec9f87b132d964fe32c867d0f1e0fe4c9f5969b2d265b6ae297e9295e05bc1258bf4b2d3560432c867d05161b1c3d894f10f1e21ec1fc99690a7a211c2108d870bfe267c271909ab2d336c4af58d8ab27f0a2c36397db108e10846078db130be35d2bedc53d0b7636c4c3f8d788a87196433e828b0d8e150cbed841f31c221ccc6f97e90f62211c2d9899f09e613dc5c858df961657ac58257db975e57ac5c757ad9036196420f848730a6211c353853d0b06286c5e945438bda196433e97db0f62150c3c7866f07f25564bd6828b0d8e107c4039853181e35d46d9860532615f6e32c867d05161b1cae297e9316205bc6078c7f07f2107cade45438cb219f414586c70f6253c43c7887b07f2150cbd6cd852bd63692136c6eb248a09b2af6c4c7099218e4aab524589a213fc84dc1cd0a6d150e20f88470a7a16cc2a18d8a90af17fc2a1c4f7133d09b613686590cfa0a2c36385430eee1fb4428885709fe0734ad7909b076e181c83e97fb0c2e101c29c85eb017a06a42c1835509061334353841d248a57b4644997d1db957b632c867d0d8e118c22f82d30dca57b429e954b28d633d2af6cca51a6609241375245971226b45eb509b8cfa19642a18873104a1e5c145833b2136267c92284f719123b7468e985f32e23e54bf28f9aa48b19641458c6b1d86340cc2f99711e72663c79f48578cfa196413685430fda1ddc138832109fe56bc42b841f090e49141db86072ff6101c05e835508be1b94b1a8bff1662573c67a524590ae150c439828b0676426c4cf84f72489215e42b8c88a48b31acae78ec2a1372ee45cd841f09ee64fa513c4fd0a6d150e145942d31c25fa420f8c8887f31964145999484db0c3c0e68b270d8e0c4c84d833b04da2cc45c48b151736092cbf487b3306e14f429f95ed17ad0cee300996c84db426c59384fb085619f414586c704da289c5128c5b19ea3b0c12497e90f661ec4a7894a329da1e6443d9971133e3bf4347860531be3bdc29e85e310760e5c1fc94bb04de60340d381a9040e11ec50d84970936165c076808084db0a2c363833b17fe31ac1258399295e1ecc3d894ed0f3265c4655860531be09b4652433b8532196433e828b04925fa405485e930be1ecc3d894f10f9e1dbca5194ed0f32206c43d942b307e267c01b8223248a0e64cb183cd0796150c19d80df07e607dc30b85390ebe160c24187810d4e09e4173826f008e1c32922cd031e7265c42f586731e7e1a3cbed509b876e50c43aec1a92ff51d4e37597ad05d61d4c3ae81cd32de09c427f95af304a65a418b82e30cfa196484d92452e2a4b768ae932703064b7284dc28b0d862ee458a841f2fd21ec484d8846b2d365a45a5596f839a0c9427f9972b2d335fc60c95cf8bd202a412495ceb243090430b58bb8b8e173c30855adab5a1ed2af6d98f17b9405e03b807506051d4e14597ad0d8619f417586590eba1d4c27f81cd2b5e405c5ff8c8918b651ac20f8487135a14fc6528cab0ce617ac82ac6050b1e62ea80bc1cd09fe56bc138828b0cfa09f413f8857202e57b420f824905161b0c33e86592fd21ecc3d885ad0ede1f8c423825f30a2061c82a55ed890e107c361865911b2236c5c48539010226b41c9838f2bda2f5a80bc27109fe0734ad78857083e092414586c30cfa196417b99692fd21ecc3d885ad0ede6484423825f02be41540c39016b2d3019c037827110ae121c361867d0cb22cc45c4853902be107c14589ad17ae19cc16497e529822f740b4985332dd215e1248bb932ea3b723a9c2eb051665a416e84ff039a14dc267875310ad65ce30b97810a711d4e1758537099e0b7414c828b0d8619f432c99732fd21ec43cc82d905ae1d4cc9097810c2d1d4e3a98edcb2fb617c7ca475daf5a0bac3ae997d039a24a44939944b2fb2c9c0e6824904e265f4bf487b30ede60fc5138a25328965f60e688d911b66512cbac5e90152573ebf495758e16097a3aec2eb164e13ec145996905ba1d740e688578cfa19645ff8c5b0c2e14e42c184832b9e1a9c65588570c0a637c31e946f19491d76175996905ba13ec33e8659039a5fa43d8881b0c2e14e42c195748ea75fa43da874d0f661dbc12480a930be50acba4875d0ebe1ccc3a9884d32ca063c0b5970cb2e719f432c8b891662185c29c85830906573c3538bdd10ae1814c6f863d28de2f5acb6c5ff1a0565a60e68324af5b5eb4c42c6eb1d355eb6c4286eb1b6e0b8c14586591a4a5eb45e259558bd641f2c42c2eb0dd61b0cc42857d9f0a3494a35853d0a7e3ecc7db85eb0ce6163cba985610c0a5104117958f0af962ee2b0822f3175651e29f9663110d62160e68aa9154e140c6929945328e19f432c8325310a0b7477385ef0a72185424186050d4e3edc42b94ed110d651e2c18616b28b140cb5585393253125ca7e58858cfa196419282dd0a72185c24186a710ae18f4a76946f110e3ecc2c78fb6aa471654347860506be15e24d6c53d06826212217c0e303650a362a1828d0e550ece21783b3325200ba4d5c15502790bae32c809b135a26aca919945061a) (q (ReplayFast.packedGroup 6 0x1bac377811f0ea63d723b1c57d0dde047c33e828b0d8e19643a98421108d0f06377857d023e12c43a986eb0cfa0f042678b271ea2344c300824b295e53c443d8857133e3c4c271980e87831bac2be86ef023e12c43a9867d18f63b4c36382492fd25fbc2f495cf01521ecc78982710ede0edc27e860728565fec20381e52d0e5df4b628ff122ca458c37283c110750cf67ae8d1330ba513478984e306791b7e13899548afb047cca886ef0afa1b7c04d8c728dbf15f43cd811f28ea0a2ca1d86df05c6196c3b1885f2b8a213c369816f1a11217e3d8878f05462c1c63a8c4d18e214f442f839d02de5fc4b6047638dbe15f43cd8763109e65b436947638cb60b8c3cd828b0f621e3c15282a307f20a2c33e879905ae0754103821b05b2047ca3a86c7094a18ccbd68b0b0842211c426853d0ec61cea36fc57d1816047ca1d857d0f3651d433e828b0d8e196436f8a612b8a52bc1258afd02de32fa530c7b1108e108460746df8a7a5f6c5a2457d823e51d4377828b2fd21b7cbf487b5298a1e6c08f9475051650ec530857d14e63b345d294b11ead29ce145867d2fd21ec43cc82e305b2011432d878f054a03c401a857d0f6a531412486ef023e0fe45c18bbf073a615c210941702e61b940e690ee94c35fa43da94c514e6366c59e8d711b2e14f45304a73afd21ec43f187b30c7a29cc5a28b4116721084b544a73afd264fc3d8479b823e1bbc3cd809b094a19c4639828b2fd2047c37794750f361b7e36f857d013636623cdc4ff0d351b7e04d8f608d37134436f411f8dde047a214d42f295d0d9ea78887b0f6a531421384f3133e16d425d426d973661745e2411fae9a0a643cd826d0cfa1bac7b38c7b2fd21ed4a7894c510f6047c7ae985d1e26141419ecbab1eba05bc7ae8a7114ea073429b84df108654ecca28f50823f09b4375879b18f65fa43d994ed175619f4bf78f130c0e13f41db840706aa047c32b869b1ede212cbf28f74823f1e6c375826d0cfa31ec5d597ef1e26181c27e96cf2fd21ec440d87b32946092408f80bd039a14e468984830c0209acc0386a6823f1bac3cd826d0c0e0edc203835518f65fa43da874d0f6653b431e87b1175629bc539867d05161b1c17382e50d42212c7ba83672fca3d447b798110a7a178c2a98ed3108e0cf4ae780a9083a10a426681690316063406d95b7023d5fbebf494f110f61ecc2ff88571ea22c9c76999632b9e14f429f82711ede663c7ba574d8f360c3ab06c5ed20f952c60b7839d14c218ac25c479b8dde09b4363830d0f36194c30e865b322e1b5cb008d992ab22cf46058d712fde64c412497e90bd217dca58560189a23662530c16f04921b1c1ce85e92c191e6e13686ef061a2984b008d9905c619f47aa8c732a9a5fa4c9a94f11ec221ecac0985d09b25abc785953b1ec6342c13885f90f3558362df86e5096d5806136867d051617b4b008c71160e05bc18394f110f661742a18c5eac0319f413696012e9a0b8c2f6862b083a0c34364869305165fa43d894f10afa1e3c3cc881b10f60a8c16c81e5025661a4213985d2c1a151433785610ace55642c1858f0b3a5df4353834b090600ac01682970ca21a4423c84e30a02267c2fc8f0eac1b0a2cbf4857d0bda09b4b068ba51e9a41f428082710642559cae78eccb0d35fa43d985ed17423d5c33795591d9264c42fb860732c63c22ba6c5ed061a2cf46058d972fd2109ca788d9510f65d3483e850104e20c84ab395cf1ae160ae0b7982aac0317b42a1828b0cfa6384439830d04da1b1cba6960130ba317c5c69861afd205bcc3056018cfa0a2c2d6826d0d8e31c4bf499350f623d5cb008313331e3d62ba6cd8330ba365a530ca61083a18ac18686ef04da0a2c36385ed2e9a36646398ba304925fa42be87b31ec219bcaa28ecb326217dc30398371e155d362f6830d04da0a2c26895412b0261a4b0685ff31be31d427f95ed214653ec0b4839710be0c1cb8e974d04965b02c6fc5ff04da19f414597e90afa1ecca78996310f63b3442b8b271e9961a63638c0b1b060924bf485ff0f6660dc6b8985f839a568e27f95ae94c30c34377826d05161b1c2f68a611b3231ccbf4857d0f623d84b008313331e3d8a530c28b0cfa63844398797061a09b436384d12b0261a436c86390c765504ad182e305ae081cb0685ff133e138caf690a302d2176418387b10f1e211c151853d03ca297c53081e328ad5836136828b18be3c342be97e8ab470a2c3638c0b1b3663ecbf44f298f7a1a7cad1457d83e2178cba6426d84da1bbc04d44358c0e5352136c43504da1964375867d05161b1c2be8bc5162a1084bf487b1108e580429e8bdd2fca2f5a2bec43504da1964375867d05161b1cc6f99690f621ed4a62960d0cfa196437599691e521ec43cc87b329da0a2c3638c950afa349428099711f6e57bcbf28ee730be3ecacb4d5c52fd205bc64a4f2985161b1c3d887b5298a5834a78887b0f6653b45538aa91e5217fc4cf84e3151e0734ca2853732d217bc26f59698c2a185c69286050b06221c7db58df886a0c3ac2ec5ff09ea267ab06c421170b05bcc2e44358bda10d42a1c31320f910d62f6830d04da196433e828b0d8e150cb0698df2fd21ec43da878f0f32206ca62996905c60a9415182d903ca07c4095996f0cde55642b385612efa160c2c786a70906) (ReplayFast.packedGroup 6 0x18c404d848b0cb219f42a0898504922bdc171811907f21e4c3ca87e710b6111cb3986a695ef17b4aff95f12fb6160c2c78dcf295e1ecca768887198d261608f85ed2bfe196433e828b18360b8c4c287b114c356fc6004541823e17b4aff81730c62026c245828b15ee09245308f291b920fe42a087910f163e5c3e7945529c20c2cc848f3a9e53298404d848b0bda57fc3188af70492196414599410f660c12530c09b091617b4aff81d30c622bdc08f8ef914c2360257bc1d30cb2047c62e8ca718360d0408c83f9311e111a318c11f0bda57fc5a68b1705c6026c24586590cfa0a2c3188bd9130a1ec4bf549858f1e206c15195b90d4d18c608f85ed2bfe2d345308b1685b3047c16c8be5196609243188dd507f21e2ca2a94ae8c630b6408f828b0cfa2f9457b8af303a63c1428886f510fa32cc3188fdb0bd60924417875b02e619643638673130a3e8c20f8487037a14fc82a8fe0930b19cc2f582491e0a1444a5787b30f6a1dbc3a6942b32ca1e5e0f281692e2e611a318c2490cb21b1c17387053282109421181e90f6664522a0c11907f2623cc2842d9a48a05ca146c98526b907ae145995f2b7d06f642387c90eda1f9cc9e4173837a05cc0e98659023e3ba42f2951128d621820dec67d0cb20a2c0de98591e5106f6145867d023e19640e9817308421bc417586cd09be1b1c5c585e5039a54444338861108e1ffc146854120c606f4c17417383a6047c0b98ee9178e3efc2f68c97049202a4aff8db902320fe4a3b87910f161e4c7da876f28aa1d34ac0942b307e56fc0c784d903d6036c28882790dea20bc3c4417383a6196408f867d05161b1c2108f2930b20b9c47088dd17ca2f6458b85ed049261940b981712bfe5b1417182490cb219f414586c731c218c41828797091e121c3d882d9319e211a794c42103a6196408f867d05161b1c62e98611715214678286590bc25d243e6880f28de55a42c196ad1fc10b9e32c82e68c631964c7097eb10a21ec435387e30b0610f419b955a85cf14f44d683410bc23ca2172c24b2d11074e17281d30de20bac0e68659023e568c17398a32c890b9617281d287670f8c1f3966d075e5e14a6a41d383a6047c31883b317ca0fe43c594552b7e34fa1d9c1d3023e0ecc2698bc707f21e2ca35d4552b7e349a1d9c1d305c6196408f867d05161b1c1d9811907f21e2c3c994550fce56fcc288d2732c2347a1d9cbc732c262a41d9476389fe10da318c1d305c6196408f867d05161b1c21086990c62026c245876317b25abc5ef97cd16651d8e21086590a7a60543e4872b10a21f9c3c586a72dc210f2318c6c703a619f434c842105c6196408f828b17ca13541d9d58117b22c5c29e95b683a70ecc37882eb03a6047c33e828b169a1d8cc4e9876886f0ec42fa84d321450ece1d981d30cb2047c33e828b0d8e37546dc84d332c25514ac08dad0c72372420f943d0a7a05a431894f11046092460d43b383a6047c33e828b0ec62d320e9c1d30de20bac32c811f039a0b9417395a3313a3e1a173c5ef039a0a2c5938aad1556349cca286150c2e65ec3028583104a221c7dc42e588421964b2241d3823e1b1cb4681d31f4634fca35853d0a7e3f6cb578fe083a7047ccaa996901365a347df83b117ca2bcc57b8af509160efc32c869305161b1c28494bb02d205ec0be996d0f661ec43da863d29da1e6440d99510e9a18ac21284231a7e092ccb894ef1fc20b9c17286a12bde1814cbf83b31e8e0d947ed860303a632cc2f1988d107610dc19f83a503121be40db86feb2db0a2c6598249061565a608f867d051612c4a23876317c96556c98811f17ca0734caa95a31f7d655633e828b0ec5654e10483f6b08308ec16254ef95f22bd433e86a705ae160c103943530823f6c69f94ef1fc1654608f867d05161b1c42395cd0a7a3f841d98fdab27f08dc192593584e260fac98c6712ab16456185816d0df163ee2a38605303e184ac6fc4e502de57e2c68c5f50dc15a4e3389692b19301240228462837b05bc0b9817111c223740de58a38842107c7c358698be26322ba4c3412e91615ea748822afdf163c2b157db8bda57fc60d8249323e331c0f295bf2f5b1c2ca1555f18bda57fc6c043b38a8a2bd457c8f051baa57c41d955ab89f60edcad557abb01a02e41de94ba8dc30c34370574d87326342ba4c4112f5557c63658673052657c2b8bc3bb29755b165a68d81183605bc1249864ad831ec41855673866e160caad55cfb28a185aadfc28b21c156de0f895be869b0cb41a644bba85a530c25d4f5189123d42abfc607081155962709914a96317fcc1b43fd88220ff21dcc6070771514e0a397168e0300dc3809748a1df011c02282da9fe305bc18344bbac0a12ea5c1c5e531452d0629e85e114e52ce61db84fd099929ce3638601049620ea530c65705160b8c0f897eb33161ec23b1c16f0ec5217e0b496548f37141429b47638d8e1964210957e83eb1c040fa4753aaca267a2bed85d09ea514a1e0c539064a41f430b85c72b560904b39411f8afa1bac377811f01363d9a19ec50504db137c29b411f867a15f437586ef023e19f41458bab0cb21d4c21084b131c21e5c4128873039a09b4598850532e214dc5ee84df2fca604219ec6eb0afa0f04cb494f110f61ed4a6287b10cfa1e6c19e816f0ec61084ca9479b8afa))))) (q (q (q (ReplayFast.packedGroup 6 0x505cb4e90ac93e7101c4f8c38b06d920f634686b8879717ac80d42ab9d6a0aac745883d1d2e13cc1e58ea113e2339c73e81cd2bfe2dd46b3811913e63ac4c2887df0ffe505caf88e5b1cda1414ab349f399ce27c4aff8d6707963a845ba8e7d107a3a5cbd38e5b188617a40549477282e3aa440288270f9e640a41ec3cb1d4227c41558e8b0ec613fc2688e5b2ffa560475a8ea91cfa0d441a0940309ee39b41db97990a6d0f2e5ba883d0796396a41ec83d1d2e27c4aa2866913e50f2e1558e8b19ce27c473e8485083e0f2c6f28c42879757fc6b38667023211043f4874f188602a41e58525031d0f2e05485e928ee199c08c8ea908821f943e7876f079e0f2c19b85bd2c45379633786711d5251dc6b3483d99ce0aac745883d090a39f24c6c5e901522632673c5ed13e127ce75886ef1d6920f61558e8b09ca109c4f88ce71cb639f475a868113e61f7c3ff886f107a16d44cf4ce785563a2caa794c510f2139467385f71d6a1a044cf4ce785563a2caa788050ede18541388b751886624c67349f38bea57fc6b38b750cce512a4f8ceb32e2e3ad44f889f31cfa379474b86eb1d6259c472d85ef2ff25b6473657f9839a1414367907d217e53f2b6cc2ab1d166294a62886b2c32310ab38c2ab1d16379474b84f31cfa1a0467386010ea5379673e865f05563a2c20f84ff0dd63ac40e695af1cb614e44f889f30906128425186190b06166caa58ea88abf13fca7d42ab9d6a59c475496d905563794758855f1d42126434696712a6a3aa26f2c6eb329a3aca155ce7d1ace199cbfc8e9716ea379475a98f710061f8c21081190882111419b878f2ce23aa42f588270ace3ac40f286a305555fe62af8ea130821344bfc58418abe3a8421598410a0613142e386d92ff16106b388ea91d6a5b66337866b2db159c6b3897f90ce239f42af8ea11d6a3794aac85ed1cb62dd462186d9073217841a080a909a20f3474b87cb09ea1ffca0b5671ace25fe62af8ea11d663ad428186eb1d625f6e0e684990a715b1624c96b8ace339f46b3855f1d42140c0e685370abe3a845ba84d51cb651dc621455f9bca27c44f996c51d663ad43778eb10bda1a34334994d18862dd46b396710a123a5c2af8ea90cca39f4c6396fd100a120c31e86b32f9b160c42d455f8d1a157ab38d6c51d663ad43778eb10cd217b4ca68d67094a2dd4621868d1bca13bcb3897cd1d2e658472d8e7d29c251dc33381190f9a3aa43f18827066e111abe6cb750d1a27c44f997cd1d52157e2cd95350abe127c30c57cd9ace199473e96fdb18e046421096fcace3359c62184830a461acc35b95352d2e0c7c75481f1261955060f882a89bcb379474b8e6d085659c4aa08ea113e227cca1896e502f60edc3658eb50dde3ac434686690c0e17b4ca686510bb6078414b56719d6659c4b8bcea12d8b1bb475a56719cda379474b94330a1a5b14b4f4de59cfa39b42868de5039a5c5c3cd4de59bca3ad4b388ea109d21a0c21086c50ea6267c72d8873298612cc2dc86ed1d6617d480295ff1acd4016141866720095c5eb628538adb35b6475856c589323ac475a96c51cb61354b6c56c59d6a126475883bf2e2e5b1474b571789a25b663758eb2ad8b39f421096c51d6219dcb6c857d1cd95b66b628eb113e227cc37586ef1d663a840e699452c195b16258849909b159c667386011d69522e012802902fd15ee30486330c6a15eca4587678462077410747378e6e1d9cb3856bd8ca2042c260817ead5b17b4b44c6690db159ce57b83413111519605485e928c9593ecac8792ac8b120c29c56078d8a553c213957aabef57a40f8998b10cd57c621384f129e557be3d987b50f9e53143a6879782de0e743cb84b70a36062aadcc16f2b6f139cb6c543f8bd6663c2c7943eab5717bc30a54ef873a20eaa52c5e3324d521e36298e88be717ccc3a546f8d96521a09bc067026d215e340885699831b2c66050ad8cc657da831c67f3249415627d964e9e5317bcc6d4af78cc651ba4c2c6632ff1216e2f1960690a35214040804b0819208e17a98408af3160c2c285791fc11e5e1ce83ca8a83178cb0381f121590fe62f7861083a76644ae241738136196408f828b02e6074c2f5885b0bca1504a88886710c21f8c3c7945507f256fc68f8cc7090e62cc3d286731a720cdcb5e4541b13a2eea0e9c1730136047c0e986590cfa0a2c2a085e52a22219c43087e328aa56fc68f8d35090e0d043d241bd977606f45ec45418d8e3be476f853d0bbe107ca5241738136047c0e981730cb2150442885eb10b61794a88886910ce21843b7878f28aa0fe4adf8cc70ce63004124942b0f2e208a42dc09b023e074c32c828b19ee092ccc985e718b9214604d8541023e074c37882eb02e6196442885e52a2221a4430863d0f9e5154adf8d35068255a469c95ab1a0a0e641e680a9180121461458ef9308633da318d963162d150604d811f03a62e2c2f2865905165d0459942e79a3a34dc1ac8d02837b107c173409b82e6074c32c811f0cfa1a4c14586c705b2026c245854117ca3c1427086311fb617ac65982490bd221447d1847f083e43949f781bd0ce60c3a428d7e5286651e4c898fe11e8e0e5c0b4853f0bf65c72318c28b0cfa047c0b982d9013615040e98f0509c21b1c173841f1f4650cc7a388510b8e51e22a0c11f03a6) (ReplayFast.packedGroup 6 0x21dc31e8a732ad22bdc1cc8e450b0658247055749844e19c437596819c2e047c7404253ad02089c33882530dde3d9a707c11f1c1d5a067458226ac67122c1755629a82e55e4402869f0c7a2bdaa30c5e3288934c65938b6c95df17fc3008cdc8e1318e431996808df30edcbfd441387322d02129c6eb044f104c11386ed0cda094c65843f5ad2a5d22129c4130cda3decb0c866d04a63c0c69883370bde089c43087ff1ef60fd47de98c71e8a0eb41ee85110ce2136a1fad4611a6221ac3a6870910ce1f8c434866d04a63c0c11384131ef60b643298639076213345f184e307ea58a419c833f066e1dbc78185ef15de2bac2ef86c10a7a0f84050818f022a10ec08885271a7a091412f826104e609d40f484170dfe51141d286f8ac530604a548fa123531214b1443f5882619b4a3082531e0618e45f183b11a620cdc435874d10d217bc1138f7b0a220b642ef86c10a7a0f840509687031a10eca54965508fe3d1497a91a907ea0facc9c8eb88313062421d8526a8c305a443094550cda20fc75c4d318cda194c7bd82270826219c3f196d91f4221a431e82d90bbe154c2c1886128aa1ffc1298f030d8214f421a8f451a7a631ca228fbd072e52ec7258169295a3ae2129c66d1ef60b641a084130bbe194c5f19619148a1c1443487cf04a52916b0c994110d1089e336822717c619b41138a4528c23c0a522c66d044e32c4113866d1f9e34f412298551e8a3dec16c84130bbe1b0429e86391a62157c434989f1f79089e3369841044e291471b96331e5e19cc6958601329e6182b19c66d3082089c52285ff2c6638dcc30c683133d58ce3369841044e291416c84130bbe194c31c84e309ea3ea41d884cd02d23a8c0e98e36948b104c33686392c6661546348f11148a290c680986109c653ec79384f31e360734ca28e092b56185c30285832c325a4479e58618cda3404300899f0d063822c2ac6730a0a6042b19c6390abe104c336963330ba324c7ad8d23048a5864716886128aa52bc74c563385b2104c2ef866d0ca61a0c71684f52faa6022a84c6390abd33ce9d691d904ca4e5a113c66d044e3d9416c8eed0682104c2ef86c10a7a19c432986392a223a8c64d8bcd10d2615412494b11f525c5c797422785b2104c2ef866d0ca6089c73f8c79049254444309455295e3852113c2d90826177c3298227154721a4a88426b89be14c2113ccf3044e19b45fe863d05b242b41a087cf0826177c13582538b7a094a135c66d05b2194cca08b2e844f180431e82d915ee160c85683410f9e104c2ef866d0532194c1138b7715460f3413585bd32812a8e0548c4484d7528c3e783cf079a16f41cf83990c2e09c4135826701a6030ca849632844f180431e82d915ee160ca5184130d8214f4336824b16822e0c1ce822717322f0c30384fd2d9e185c05e82712c69089e16c8b4107360e7c1ce824b0c7a42b457b8227006e104c2ef853d0cda0a6432998613326650455198fe99e70b6420985df0a7a19b43298b871cba54444308cf330c26264772586189fe194c31c953f328629cac20d84110e5611e1229422b087185c24d9928b0831c0c16c84130bbe194ca885815815245c2a30c2d90826177c3368f7b0ca6544443487cf068232c4ca080a928c15fe6125989eafab529ca14575186821784ba844138ce219b47f1866d0ce2104c75b5799866e3ca2ba6c5a90c2d5b6620f9798aafb10841a084448eef18e431985030901104e338866d1c9219c433696d91ef22b9c57482d90ce618e414584131e861ddc7cf850d2afa10847dd965502d20c2c3d9863d30223c04b8b8af7039a160cae7557d85161a0c338866d1a761b0c16c853d0ca618e442387b1295a05a4b2a8fbb02de2f823bbc28b0d0619c43368d3b0c021b0c7bc82d90a7a194c31c841f108e1ec443a94ad133e05a427996551f75104e14586830d8619c43368f7905b214f432984131f3e107cabe885688271a0c338866d1a761804b6c86c31ef20b6429e86532faa267cc2e84ef1f763f3437b8b2711023c045f08785068217841cc992d2846205c3e5974d079a1ddc8568af708260fcc054822704f658d2beac28b0d0614f443b8873285a6054a568fbb02d252ec1cb83b116823c02bccc4850879580e36185ff073220ec3d988772c060c12ba8c4112e995c5e2709750adb319c43368caf04923adab38c341311242b2b22c6c305164164a575623890a3e7a7d8caf71e6f421ca884e6d89c65912698d61919610b663398e6d0cda3aac73686730cda34c416c8fd90dda3f0c16c86731cda19b4b118fb10c7213fca7d8ef50bca194ca88886128aa62c4a9f957702d2595479b55fda85a1c0cafe8308ac4719cc736866d05b23f647b696231e6e63dca62886b2c32328ab11ce6d0cda19cc16c8fd90dda3f0c0e684b10ce2583e282958d8f36604426f4e6d9cda19cc16c86eb1ee1512e138901ea8070edc266501b8762133275ac60d0bb53ac61be900c9d53012402390629d4300d401c84469d2f1bc41754e6d85b219cc3758e6c85b319cc3388fdb0ce619b43388fd71ede0b64745c6ef05d50b6633886730cda3f5c7b78ead05b238fa73ec4f32faa210a736ce4102e63aba72dcead2af2397a6f2c86f10ad359e2cd861684a7094c1e64ce788220e64ac64c43a82e20143e7839d06821784b07957896eb)) (q (ReplayFast.packedGroup 6 0x326ab47cc9b0bce3a8ccc9828b1c6d583e43496098c7a216aacec41d2ca9565e2f382490f6a21ac0b795110c420c2aac1c53d0d8e0924cab55098f6a3a8c71b828b2d1e326a38bc53d0bc20e6438b54e9a9d23a8aa82c3a30e2d53a60b78bcca0db56fc104906d04cd535611d81fea96b1ffc43784b7096a16d4312899ea8c317eca5a545d87760cd29ffc3a32fb14f6e333811905514f162f295dea787023c01753298d9661ea925c62f0c4a1edca3651a5ac663f3c2428fa09d2f06f401f803d05952a8e78c9504943753a4185475d8bf65e6a338c53d2ea10b661d6840684a738940b98e8e837b094c0de8e8304a606f463e82530ce206f47be82d90bbe194c124999305163862384c6052d951b961c6836a8ce717f42b646298a7a51821fac5e107ea2bda2afc6c732d50d7e0ec825084d317bc113c3b1099e0f720dec227037a0bac37882530ce239343388253044e05cc75d41bd84a619c41348e4d037a615431c855f05b2177c13482530a7a194c6f58cdb1c6238341d1860329910aee210954a837b0b642ef8269037a094c3298fb11bf909a60de8253044e0b64338865302e63aec2ef82691f623982134c22702e6094c31c855f1d3a615473983a30ce23aec67682d90bbe1b0429e8c49324658620dec2530ca60b641138269037a0d7c31486e505761bc47b48a79073a18cc3028583312e12c42ef86c10a7a19cc33881cd1a2a31f43848f15288a2014af895cf1ea51c260e6960e85770d0421085df057518a62ef85851dfe3ddc210834105771a7cacb843c837b09a416c82270b0a094c1af81bd1dfe3ddc3298bdf195a29141228d38837b089c12982bb0c5206f474e832f82e638c20dec35f0dca06f4197822704a639cc34ac1731c190cbe3ae86050c720cbc26685c70b06183a197c35f0dca0b643198253044e138c27d832f1d2205cc713466d848a29120dec2270d3e06f4134462986be1b9416c82690bbe160c1298653175a185c63e80a904e25444c358d1486bf0b6411385850b06094c1af86291f721814a6a462985b209a42ef86c1044e1614129853d0ca618a430386051e8234e41d18cad288a2a8a314c58329a90d7e11382d904a616141af82692a121bc47e5435f8c66160c1af979e8af319ecac1435f8ce65b441d885830c6a17bcc7d83e0857709a412982271d2e1bc47b4409b9d76026c7264269844e094c3388f7d04d258cc17582d90b0a3f84302858305763efc1af8f4709ce55e4a6a86e486bf582421a8fa31e0a1394ac442bb84a619c413485830c720aec7a384352e2d0aee11382530ce23df4134963305d619cc31982d905765b442c185851fc2181457a8af90cda15e41af860f0c2e17bc782834108224ffc35097632a064f0a2bcc6331436181412986711efa089c16c86371f4613ac19786e50bde51bc3b38610865f121c33d959c84d318cc338822705b2094c2c185851fc2286c7be861704e2181430785c71966081c3298d3f048a16147f086050b06535478285e1065e205c40f87750fa209a42bc432f848a16147f086050b065354782832f0fca1dbc31442698b6a0e741cc82691f7e3d1c05e97fa8c5360fc5f2432f86820cbc3148f472c1257647d14629848a178429e8399325a1f2c2bcd4df17c90cbe31496a8857716147f086050af106f616c82270b0a160c1cc83410bc20efc329951110d2219c3e787e3079a06f43d2832e837b0b642ef86530d823cdc16c8341044e194c57b96a90b061a54350869f0c5e111c0de93c505764f6a0dec2d90682094c11386730e1214bc8d288df11c6610c0de51a5821e061c994924a8e130b641a093c705764f721a9c5c70b9e183a197c2530ce618e4b68832f06a20d4c8d286330e125e7c7ce46e584a63b541138e6105a305cc6fe4253844e19c4c3b86eb1036089cba486ef05d6094c31c82d109c653ec37286eb0d860b6429e8671311a397c5bc8ceb0bc20e64a2e8c46b11b0b44129863909c653ecba482270d860b64338811f0a7a2d8c6fd8cd90bc20e6412588330f96537c6185569aad20aaac44c585109562162768e8eb0ef094c31c82272e921bbc17596550ebb0edc3ae545d848a5174a6f58759c06047c733558d823e38ba129c2270dd6094a994c2bb2651094e113974905a261d427482eb09ea094c08f84e30ce619c470581cd2b1961d61138253023e19c471758618bc202a4b39425385a2089c3388253039a621427a86eb1ce2615419e58419cf2047c70942d1844e1bac168568184c2035c12d42d185a219c4b4082269d17047c70b44618bde136ca6342d188c2089c1688e8aaad3047c72242d185a2089c33886390abe3ace717811f1d35118623082271d160b44113867130aa206e705811f1ce1118621082270cee15f2168c2270dd6089c33882d119b2047c67542d1ae92089c33b82d90ce2194c3008eb3090e107c168811f1bf6267c1a098c110e90b46ba48eb3083e089c24386010cee1b0c16c853d0ce2194c3198de9133e21dc43a95690fde206c42384612b060b441aa86a70b065e7c1554eb38ce20b64113974930823a3c33882d9044e5d2433b8601133e21dcab498611d6555a6a76863d2fe655a46fd5861ae9219c472f82270cee18044cf88770c7a1b0c16c853d0ce22bdc2c19609188e39c412294b0b083180433b853d023e37ec712899f0bc2) (q (ReplayFast.packedGroup 6 0x41d4b7f8201218201fc2b590ab02760db2822c1a7033606b482390572006033cba187210ea206e40929728a08701340279938a053410c81482d3208934e62a38d391fbf3f7c2a3854b042e63ecc9290830556151475785c332863ae432b82e32fe635b441295ff0e063aecca7d5631891650e2a398fb05561514757863f0b8618dc35a8583110e209440c87032a2e3aecaff8c4910b635b2c9cd03105a642127efcfdf04960a2c2a3854521c21ecca7688871faa650c2e195ff3271650e7f0993d8cba5efac9cc5450a8e3f5465698db1b9d64be84e90c10d465aa41c990b4b25365346d15927910e2094c8fd42d2b7d3f7e2a3854b042e172c2e185830c223f7c18990849fbf18fc31b98fb0b061ad42a38fdf02e6647ac92c2ab041233b204dc09b1ef93f7e7ef8e4b041234f2c91c381070e431ab66c5470a965b32283c5470a920db4283836ab23f15142a3986b1ee1645615c96e89f63198c7d859039eee082470c50b1848218fc31b90b1312563fe0f88c00b1f7172c2e183170c2963a63b98260b1b7216cc9797eab19f03a4c60d493016962e61c996a9847e5aa2c5ac5c30b96183aa85c5cb0b86542a7f9cff321520f148574fb18bbe3ec2c55c235042562a61c996a8b14f01e403b96a8b14b1974a9f5071844a08a483857578a8e152cbab58938b96170c30a588d8c7e18dc35b587b8452036c13d58778a8e1524239836cb0d73ddc2c28f7ab0b7036ca4f5855818e102ac23c2850545610e142872aa74b08d49d246e58a8e152437258338a8a152cbf157fbb0a61ec2be2c2850cca09240f8953329720a8abcfd0810a9e4322b9fc1032e7d55e64f18bcca94362ac46f545b97c6374c08c8f7aa81b516c29285232819516e9ac851f26a950266e98dc90b0a373a83bd7d30c2d27be37789e985d61bac7b349e385d63da24eec50308f127661758bcc93a71704be249cb8c5220124b6d4ed10a923de1c897968b0316942d38080844f012c0288581044e10344e94227844e23dc4f4858112da27bc4e594a113c5272e11388f713d216044b689ef2ab227644ee89ca93df18cc31c970093bb13d450249cb939612c411388f713d2160400e801b00960134241957913de5604297907692db5e7c11388f713d216040288021009601ac24184992f4e10344ec89dd13960d2c4e9896d23c6278ca0b9579100a27bca76955b0b06164443182aaa3c71344b56496d89ee2812113c8f713d227fc113849912da27e2113c9ff12da089c4fc496d8dd62812113c04b00a2160420689d3044e278c4ee95f110061f8c21384f113fe013c24189d90cbe11044b6835924660aaa4b6c8f713d21604028801d003650242979351115605fc0c092f2844f277402580510b0223dc4f4896d081a274c26789d9044e0aac1ac940923c60fcca02496d93fe272c47b89e90b0201440278021009601ac20689d3140a1bac4fc8499246627641a589dd0556209c27b835913de0d049fe48f7940a23dc37689fe91ef160447b945b140a1bbc4fc85ed0cd225b436c545b809626624b6c04b0b02014447b85110c0e103c1db84d891ef1604032801b0906274cbfd8a050dda27fcca6896d11ee22ac05a983313961044a2d5833886e27644f196fd8cce5bf2bfdc4ef14095f660358067094d1606bfd89ef2fb2274cbff89cb2fb2274c2c084e300ce01ac24184a713b2141cabc89e2afff181c028804b075a1022bfdd7d913a6008403597fb0b36209c21a834aaff727e42c089e90dde2812becc58100ce01ac25797d90b0227a4bfd89ff003e01a42cd994d03fa1ebabecd7d913fe16044f497fb8dda2812becc9ef0b0227a4033806b0906129c4ec85090cc6278cc63842110061f8c22088ab0232511c4b6579f80ce01ac25545818b0214144e945818a0613fc50289dd13c61a042bfc4270af9089e4ee806700a2013c010806b0906107c255868b0afe16042c185910b8227bcbc282270cc6552c4e5579b8716101abc7d7fd28ae5ffaba8c593314d5d262f39846ae330594253436987165b54239802b06d15c0602680510901550608c9540ad1f221c155555786826052a50c4d12aae5282ad6c141028647fa836c0512f1d3fc605495ad107d3f361428ff09f874f74927843b27dd3ea62fe906c9ecb046492a4eed815245aa25dc6ed17990d9e279842706ce12ec18588731d4716dc4cf4dbf8f6618848704d2b884e60ca64dd71906152f36b478fcd1a563ea477695451a563ea4776968f1f9a134c5e68ea30c72194c0de866f287a36fc7e18f6502d20464b878c9aaa13163cc8f4eed979a3bb464d80a91d460924b4795090e9a3d94b808dbf050a5fac33381190f661ec40c7876f0f1e60fcb0d80db029e1bdc0e0882f0eb55c06b47994d1f995b2e1428661332558d63429460ab6b5154adf43bd837a1b2c2e983bd3169569636598b909993f3e33f899e83d71a1c0f54e37afd650bc42b4d2b9c6e3f3c3418ea305163d942108d2b1f9a12c43639509298a2f34a23816f2e0236fc25c87b10cce616aa74c4212b493cbe0b795b49a57326c7e78ea32a125314a7493ff1e5e5b2c2da839d1dda54ec1388d2b107e1ecca3d94a309c658d405e8998ad97179c12484b90c3e18bccc943cf8c561874311862d11090f261e785af07915aa62a385450b515a3eb54968f0cbe3d92b54cea30492) (ReplayFast.packedGroup 6 0x40d4c8a802305860ddc0a190a12a625cb484a90712a3941e61058003203a18fc31b848307061adca9b82b91ffe519c81a4fff82a203d43fd800d0fe65c323fdc5470a92112422a97832185082e105905b0ff65bd45e647fb8416416c0d280050ff6430c284847f218e58cc001901d2e6240d422a96f51e951fee0d280050b96170c283838d0c1d082e0d18004834b06940aa820b0e5b1bbc1758ba2841706940aa820b0006407439686ef1ffe4124bb490c7000640742e186370db61a8c3fd90a09fff0bac0b78e788e631bbc3758bce840315142a39726834b432426c87310006407431f85cb0ba6192c2e186371ffe62d437281a5179a169c2d286152d86080423e86b7009a523a0d2d0c9000640740d296fa9fff14340024731a19200142e585d30a8e152428784d9086a3ca4bc198be8e5b136c864470f8b8618dcc8a86da8923000c80e870f293e1ea417993a505324224a33972e8417432426d820b2dea416c001901d2e360c3485442ef81ce02d40119678841742a4001901d0c7e18dc7aa991505d62f3435b830d2c6107de2e196dc800b001486441f3990202a476c4005800a43148658003203a18fc325864d0c6e146c289905b218e5da40f9400580064074002905b03ee5bbc82441f78006407431f864b0c9a18dc0b481f3ab4a069202fc0f500be04c204fc03d009a03ec0cc809e834b174c2e1967909b2008c1f095c101690016001901d000a04ce0a1811bae6240d2002d0cb218a0374001901d03821d443aa873320a60014863974b00bb000c80e80ef01f640d402f970c800b43148658003203a0e0c006805f000a03ec81a400d892258cc2494005a196000c80e803d0b96174c2a385490892017c2279035218601341b898552979000ec498005000600347fa81872139003618d800500065f04b9040058b0e428411482250415000e2c390a10296000c81a80f1001a046c02e8004801b161c7ff90a0800b03c402290c50b0e42840a580350a8e152439687310e66536c1b990e306ee430c1b6844902660b4c9d29088800743142c390a10296043c01a864d0a8e18dc026908321561e9c39890c1000a401c021870d0ebe069483c82cb053e098c08d904901de00340f981f7219a3fd412a9095168e000c177908531f543362a5854900764f0a0d2c5cb0a8a170c2a5983329aa184a002d0ab0e6201342c390a1029615142a5800520f200fcb9f904901e6046c14c8202800b42ac39881a5212a43148609083009a161c850814b006a0a7c131811b20920014006973f0e1a00ec3af8ff504aa07ca0d2c587214260cc83c8263034a4122860c0d301ba401c0cc905aa157017401a90c52106161c850814b29b6011c84485872142151485582cf20f20a7c44e50ab821e19342a3863729060b2a841c37307060ddca0490c6a0eb021c06b80aa9fff0a6414f8fff20f140c60ca905a9fff15142a582029c8715142a594d48b0f161cc49476581e640c22c3c31d2151017686280df01a6036402e9094841741e4c19909480bf11242a3854908a6117486389f12185000e80e9757211219342a3863705ba000cc19820920f20b2c14f8b4680074304001805f20ea087c2a2854b05e21e843b2820b03aa5f8c83c405f829e051482d903501f659e2001c003043e011c2a2854b05a640d484181ad034e416c80390492fc6053cc7f97432e5a572202ecff52086401a001c2dd0c7e15142a3863720ea5c9481a82d30006433435a8e3d0b0e390a001c2dd21825c9481a82d320ea017c02e83730c7e172c2e986372d521adc0af90c521560ddc14c90c300061b948758ffeae4b0dcc31f86372fe5430616e863f0c6e60cc86082d3206a5c941b997f3afe64334b5486b730ee43141bb90c2ae4b60cc86082d3206a0c6c82d98ff203a41e414f814b2e4a087c02394db0f4e41d417958ff819e06b480358fb8b0a4332bf9c37332460deca04d8772185430680e814b043e41e40ea829f04161d943d082eca157594c855909da13a416a855d0c501ba053c83c81d52e5a087c023820b0eca1e8437f90e3210a0bc284ec321215141d683a90858d265aa41c986a3218d000e862821f008e0bbc3d087a70eca082c00181d529b641e48718377007e08dca4290c2a1070b4c0cd9034a0eb1a848665043811a54c2818c1490235400e06780db20013f7e2e585c32eae4e943084e978c7e18dc35a86b702be16020aad89302aa0c4c4e089c331f618fc32685450a9618dc74b86b50d6e08fc2d2827f010207fc0af82c72e7a355a74bc5471c8e151472098fb1c961614c9741559fbe30040aa8d3f0a8a34d42ef865d19da34e614581b98492664a0aac155061a06e2100c15f2ece5d2a0dccfdf31f615142a58203040241cc0dc98ff1a6908067ef81b905c663ec31f85451a6a33b46008d3d31b6160ca7b41b99fbe331a0aacfdf1a7263ec84e90430c7e192c3268637040240c40aa8e97059203ec0d3819b035a06bca5e90472b4a415c8018083029e033c0608ced1a4e1c840b78751037105560aa8cc6a08b19342b5c5450a9618dcbf182c684030554c7d909d0c7e19342a285470a9618dc16990850426520c11a82c721821ad4a0441558a8e152c0aa821721090556c7d909d05c20a642a2854b05a640c42b5904500f6055410090748ad70a64c7d909d0a8a151c2a5854901f6)))) (q (q (ReplayFast.packedGroup 6 0x23f6b6d84b49153487cc5692c2905324b453c94a111be039456889910cce00f401f81f128ee28ac91684d31556280c3c3c16f2e1d1d0688892170306481a398c3592955184e4de817313f918364f680e513f915de4e08a7915da05cc50141b98bce06e22bac53d10661daca9944058cc6552a1c4c2850cce17941c444018682509a1c4d991060d0d36a3b892c84631bac53440e58cde61a204bc0970bde025c3c385eb01ca4abc023928d012e17aca0c92890462448c1e288fd142e09542a792910c1a4ad2118c0432346587c2f7809681cb4a9404cc3890699025e02191a3012e039403b8047251a1e1c10a85770aea184a04bc047251a1e1c81f80432346025c04c8575155d02663c38047251a40fc02191a3012e40f420081dd080a084c11882350c25025e0648027004a025c04c948d312a0daa386c0d32f2103feb1881bd01fd1b4631a87310dda2f8231ac9d91745161608f8b6282af1bb45bd40eb81d62dc45bd815716ee19a42b9c6ed16f1055e0758156891b1a1cca340eb96f603ac5bb866b16e619a45bc85df16d6194c2b9848d16d21614bea8b6e8b0b2c040758b770ae612345b481bd166e19a43358b730b0a2db40f8830f0c6a164c2d2969705560dbc1ac937a8c6b185c13e820509fe4dfa246c653037a2cdc3348b790cd62dcc2c28b6d1156229c31c8b010c6a2dbc27e848c8c6b57545b395e9086a21a42c196088b0b126445588a70a065ae22b9c0eb16ee22ac45384e30ae65b145b6457389c603ac5bb88ab114e18e427b84f316d22dbc246cb39039a14e441490bf0d5a1862075c0eb0dd62de215dc1cd0bd6651483e40f3b03e56aa075c66f16e614f43348b77037a2cdc5b580f305d62dec3618b010bc603ac303860516d21b4c15582450b0a529440b8815325a521c4318b671a622dba075c5ed0c2a19bc5b980eb1602178c0de8b3703e217b45b586370c6a09c4c0f83b30da62d9c12290dd215903ce33480f316ed03ae3348b7702ae19a45bb8b6b0cde2dcc26884d516de2d9c07584e32c5103ae33784d509a22dbc368866916ee03ac5b58b7316ce204c5bd8b6909ea58a2075c66916ee2dac3378b730ca6160c5bd80eb09060aec79040eb8b06123431c863301d611da247c5e12d6512363348b7716d619bc5b9865316da107c243954b16ce13540abcb7101e71bbc5bd40eb8b061b543378b730cd22ddc5b5865301d62db420f84872a962d9c26a84d316e211fc5b784e527e103ae3378669071a1b445bb8b6b1156229c31c86331fca11ec5bd80f30b5215cc30a86ef05d614e40ab80ea81e719a45bd858316ee0864790866f16e619a45bb88a51152194c26884d516de2d9c210839d0bc20d0457b954b2d3659cc40b881f091e123406c87ff0fce1c3425c84450e82021c07981749fcb160c3378b730cd2194c2418fe500f65f4c15dc4d109aa2dbc15d8b669fcb19a4337838d0da22ddc2d4857316f6185413f88a7290a126c790c6ef16e1141e270901b09b5027e04f940107de4ff204fc3fb07e64fe2046c08d06363c82046c09f1e42141c01d808d1fdd027e790850701963f94bc4815b0c9a15142a58637013e04947f797e306420b1a7f2cf210a0e3f9404f83231fdf5cd480080d3212d3c8628383951e413f9628380cb2f113c8682f80d32d0e3ff204fc03b0a96152404f45078a0e033406c839520be067c8044507872a3fac2838fe501a20c6c7f74507872a067c7f543959fee141c821839486cf1a0c1458366913f0ca41ad47698ed204ba283c5072d0e400a3fec37b29b51fee386871903065dda248d6cd09210476079811c8fef1a8c5e6473da096060481345878cca2072283c0db01aa3fba248c049008e422a0d2c1a521a50e5606e973a86e73d8c2c28f6086e30bac6cc419996ae047c5b6410d81ea514a046c54b0a92012c046802f0c9619340cc819302190bbe46a811f1145082eb9e889e810b0214b8941a5a1ce115481d41a1883e1112099c5cb0b865aa430a405fa9fe3c8202ed0d500ba113c229903680bb434422e9038800b013408190cc8007000cb7983913169000e8648003203a5cc40999049000a017482d852f218e14ac8659035028e017c39e87fd034a0c648504133a0620176099800500ba14a486280dd034206942c390a0834b431c8628383000a1444001901d0b96170c35184932e6240d43fd860e8343001428887f680bb432c02e81b50a72001202ec133000a1444001901d2e96431402e80dd202104ce00181332039046e31f864b009a014423e409f80965792002c0050a8e15240d284b1013e432425f90490236416c105850b034206741b89007206a430c04480f502ee1d0c39297592189082e00285090349046e001901d0236082c8638005034a027c28482ef0a0e430c22a8bb10a424312177c3730416431c00281a5219212fc82485470a9243142908fff0a160dc41ca420b800a0694001901d02be1424253820b0b96170c543409f8006407483c905b05de00140d29083097e000c80e907920b6431410586930c7e174c2e18ff507c2027c01980d9206a42a40228321210a43acb1890c3322a13841618377214253dc83881450921421618f988ca107000c80e907920b606942e997a0a0f3432486281a5000a000c80e84bf2092060c8548ff52dea41e486390eb2e625d2cb1890c32e12) (ReplayFast.packedGroup 6 0x5c1079233002600fc0f8936312c20824570456380262bb40098563125a004c4b0806f00da005c01f807100e6083c4e0830305c64dcc9c881f104122b4c2d68ae08ac7004c4c843f987f2147c291921a87f34974292921c869b061c0c091288423092c7d440e58cca57ea01ec0e500262b44ca6899104222bb41a68abd125a07c4037803d007e01cc53c84af0916528491542118422004c41443eb841258d204fc09f23be47841f691dc8787004c037806d00e201cc569434d81ca004c037806d00e201cc569834d002629e21a6c01311be65341e18991069a28aa031c6c50b7d00ee2f68614802b178c2ba4013802a018c1f58a250026005c1fc839707320e745248aa70c0e1b2c01d8acb0a8a17ac453403b80c600541f58a2514e2249c1a085630d26184c512803b0082236427098148c27018c00a83eb144a249c01e803b0082144437b882f11b207343ad80a9227e45bc889814901ba07022b1c063002a184c57343f9802a018c493801500c60fac51285630bc20fe44ad86010d86091441d87b3137a5fa44fe4563802a018c1f58a2512b6249c12285e9008200540318acb0bd600fc2b185830b5a2b6c1fc895b0c021b0ca118825110e26f2306c60709fa2caa1fcc53d0a7e2b2c2d68ada87d70054031803b008217bc794803114922abc57382690cee29c4af58aa687cb092c81940638076010444a806307d623ec48183e51e52242c47f98f7101253c447795bf11e90fae031889501ca1b0cca688e911220fac49086770dde243c4818f2109a2242c34c88f487d7005448a994d11d2199447a8285109e1ecc3d8863d0fc61e3c4818af72c36160c16e95511105018e44a824501ca005401d8041114222bc0318a1514be0f947948a97147a10841d184f520661832031c8951142091430086c30076010429e85e300c6282cca683e51e5225dc52a8a33074613d4c4f87150aea21dc407827110b6160c1fc86050dd22992031c895114222bc33186c9007a00ec0098017007e01042f6994d00c6181c794901b12e207c480989c704a21e1c2ed83b7141d018eca6866300c625cc503811907ca28e43c389ce80c7653433186010d86018c3c8880531ee0fac1f2901b12e207c445943ebb29a198c4bd81f102320aa414289e080c7004c03680c9329a178c29e8245007a005c01f80710c7a1dbc41d989f00c60f944bd81f102324624a998265041e488a031c01300da032401e803f203625c480081f124520fac03148b385520a144e348af848a0394361803b0082232445788b90a7a178c1f28f29118222ccc4f880531ed228644a82450c02039436486c300de01b4009801700e201cc2f488a1119222e42f6994d0a7a0d0444d8003284e205c419992d072e22cc30388a784a2176a450c5e9112a091430080e50d921b0c01e803b0026005c05488a104a2229c52f85ed329a260cbf581190f663fa47f394b1107628f41cb94d0914f2394ca688a691cb07c4bd697ea914f02a401e803b008225dc33183413282444c8b187b3062a20fc0c0913e91430054ca6860d12d651dc4eb489580de01b40388073329a24cc4728895127a250c07289510cca0464a3b8787127e0f944a543c389aa51a2118c3411ec906fe33486da80c700f401f80412312153c8c84015846217941df81bf00c6005452f865d1346275c69c89028033179429e801880c71bac11885e5037e1b0c020894312ee29a4300882714be14f44818245003307c403194272bd221a43b780191075018e40788672bd100661e18260802b018c00a801300326082336c6052ea108c60df8231037e1b3401885ef141506fe0df88a70d9a00c42f78041104e197c49c89b1133623bc33688a092af197c27a97d48b5b17ac2d648a78dd626da0dfc1bf0dd61bb44ab865f0d9a0104453828b13122abc1348a1f0bca34e481849898496197c36680310bba664a453c071002e083c01d804113ee279c413923304d227b415589c70682082447a914f0152229a4abc65f0d9a255c01885dd11ca34e449e45ad807e0104bf741bf8b5a1b34037806d008201c403986eb037e25ec550882700622a642f78a0f1ffa242a0dfc5ad037e0a0c145896a837f108437585ad0d06197c36686c3008206fc49989890c02209c01889830bba17bc29e897111d20e7412294e6837f1084375865f037e57a4490865f0d9a00c42ee9510837f01c400b820f0d061b0c43381bf2b9a285c27a84f3158a290c545990515ad2b16020882724662b122d6c65f0b5a40c42f38d390dd627da818c921023e23d22d6c6830cbe1afc140903111ca23d4485824b084216b4cc9503180e2005c107865f0d86179ca888d3910ce278421092332b9a0aaa80ec65f0bca529ca0b501b915e04644b84ffd86823ff2804c6670bc66612803c1bd20070be435a500190b62bdc4b84915924e039448a4fff8516664a7fed5e9210e509a7fbc5e929bd3fd6a629582842300f401f82109fdf1a2c2c986b29fcb1a0cb2243e58bea00ec02083b109a60f92790c06f00da00ec020807100e63c8447489832aae226a790c03d007e01047908341270649540f8811911213c8601e803b122a23240548119223134c627995d496730114aaf4ab9adc2509a557caaf0dd61bbc55c4aaf979a1bb45734aab8bd6159a108c30d0421285e29e905c93b348748a181852581)) (q (ReplayFast.packedGroup 6 0x255601b80353295254e019803704c2246e12289548e0b00cc01b80390e0a246c5638953143a1354c688987123e509c4fa85e310420924c7449538e0a246c5638953153e1344b498987123e299ca3b88d092a7246c5638033006e24cc533491b8cde5604ca4955909a2261c50e8a6712a62a7a382c037007200d48f187051236283445f8909152a65244bc8a5328ca277c333878f329528368f1870512362834ca68033006a22644ba961302de25a2506c953006600e448088b70bd2585c3e589d50ffe5154124887092a70e7401980390cce29943f287df0f9e1ffc1e685e9111e61bc479491baf4e00dc01a8a0d142665244b78a09138a0a145454705af4e1c142f085e311f11c168f18033006e246c382890912662402382c91b23c600dcb50830d12a61c145298037007251944078a850ab629c44b44953806600dc45f8933116d246e8f197a7115a283447c96a1006a0c344b78787138923364668a97143123365348a9b12a62b6451f8ab309a2233401b95811586298c382891a952f29a454d895315b228fc3b18ab2947f29a454d895315b228fc50c84d30bea2b7c377968915a928fe56f8a3f0dde2b5251fca3f0e962a5a51fc95315b200cc01b80390c7a1f3c1e48411147e17b4303860f14c6166c8568ac2952f23340198037007200d40c7891b28ca1f8c54b942b0ee21f441e48521087e298a54bc249055529a653488cc951710843339891311e0aa2542c037007219942ad4a7b8c5e0c2a53cc74908421f8cc484a6994d20aac538c6210c3e00cc01a816f031a61b43a24a69806600d452f818d0e921f8c5318a658842624252fc16f0555295615494b904c1290e3f1878f312218bc15449b3806600e4c1e4953948626cc0198037123609841228952936726cc3b54a4986021aea4d9d4551366254cadf82aa9487179c48d4a3db1e6096251cc037007219742ad42bb81ae087481090748027004c15d4a3380263a5a515c013216116060098580877b004c1de4a25802641b250fc0132f1d285600995ce8c33004c30c4851802621421dcc0130771283e00999449417004ca2b436580260d92503c0132869280e00994c093fb004cbd849f780265ae24f6c0132d69279e00996a293c3004cb7249d7802658da4e7c013213d271e00994fc90cb004c43249c180265212017c013005d02060098080937b18044b949b78c861ada4dac209135926c624c950120a926b6b1a94bf10ad268e10a95bb046a1aea4cdc1c7217d0f0628083c093231b14a7447878cca1e1a4c4c5e71a7101b6142806c93071b04ba4497b8a222a8a4bbc2eb308125ce3408e7c92e31b14bfc496b8cc257da4b0c65f2fa9075602381d48b0f178c2c349218c0e24824adc64701fd1c36021870c92a31984c23494b8c02492a4a1c6592bb124fe1d69702927b198cabe49398bc259ca499c5e12ce123fe33388fe925b1784c13489f86ea227a3b2c1810ec901ce1c58072885b033cba14361885a0d82163c1bd058d0b360de82cc859306f41644097808a025a493c66332811c1e33189ac8e0319fc38341d583aa1c021d9c5ef076524861d698f4922b17bca63490f8cfe64ca485c6c11705240e36194b08a8319942a048ff850a586a47dc6672c3523d6332970e8d331b1434c48ef80725612474c013072608fca0e41d78586075a472c2292a39002e0a080f108ba002cb9148df9ba6516c65892251fb1062e292818a91b3199cb1548c98b82171c2044277843a09da460c3c5268d0bbe17788aa9173007c03481fd03b522ce346847c915f0144026842b2f69229e95483ef255d22869ab91bd07de4d4244ad4172d3a2bda448d4211e51220ea98998e9053057cb9b88290d1a129a414c15f057e5cda165c1bd0595098e0c08262903b40b400647fb8bde5ac22cbc59715091c96009947286b700cc3fd400b8e4a1f14061800b06b51f0e2a7843b1b351c2e2f4816f049260ea35fc0130c821accbd282412b61184e2fa86690d760c7436d45bf8caa197c7ad45ad829e14740e04595806a00cc88340ff82be03fa2bbc21f05a60bc4bb88134823b3dc40f886650bc60a14124811d10b6207440b882128aa1dcc1858261030a2eb208ec5771ee229ec7be95e904920a140f886650bc621a443388610c7a1dbc3c79455284e096cb408261308e0aa41858381045206140a5811c8aef160c7b885771ef661ac2f686050c2209c435097c48aef092414286c71ee207c42f186691c3215dc33a868d0d163d4c7bb8d152b7e640c2fe87b30f621f04a768a1708b615c22bbc285256e56d468a4575804e00ac0bf456381a2035c8824447828e04c221fc4470c3e10fa239d1b12622099498d43c380260204a81823f0d69076e2f5859b2f9101ce23996d500560db2020c65f294e606a01fc1bd062e0b14164823703b607fa01ecdb9313e364a00bc6050b2a183a009c017002615da00bc01312c2005c35f82810082092c01e993d007d01060098a02807f005c01f804100e61f0c1e14073802617ac5684071a1f6061c8c6406f848a60fc38595be807b00f40098af480db1984ba0403187f64ec200bc03d061e005a00cd7ed2855005e0098563132200f401885ef0082209c00b8071041e48cc03689bd127223bc4d8899b136a1b0412285fd003101b6009892d00e20104413801300de01b40398ad300e2) (q (ReplayFast.packedGroup 6 0x1c164e386148b1b5c6cb1391168adb07240e280808ab717a4054816f2bde0c2a2abc5e90ede1f3c05494628a431b14a774457817202ec011960a80af00cc01b8039006a48b488483d7244d004e0098056854f267c28e818e80af233402b845683432364333875a80af068418781bd05f20a9c4fd892504922bcc29084350d6a291c4dd868d00ae2a32290c033006e00e42c1859b1592178c2ab90d704c10a9e15385210492091449d45218bce00cc01b82610ede21a4b0c8a770dda296222bc8cd0342115c5088a230dda28a222bc033006e00e401a8521156e235c4fd8925049217a413087710e9a1f4422b4521806600dc2f282a70a42279412482610ede21a4b0c8a588a43179401980370dda14841308249140114863768033007200d43b8874d0fa20f24292962d11b90a9e48686ed1255071e330895483430c340d081c72d5a1b5c01b803914b2282445b890112ea2754a3285e90492203c542942b14ba1dc43e894e10ab628c20e3c0370072071c4e288a512d223cc33382a728c9071e0198037007200d42908667050a0a9c154876d0f261f9c21f81c7115a223c2f4824904c1071e3e68749006600e401a818f0ada24340e388f88adb00d40198749031e00dc01c94650a462842290c033006e00e401a896f1132239c4bf946504921f8ca15843f0ee21d343e8818f038f14841e441a18cd255140e3897912ea22640d08968838f163429f856d0e0a22fc4ef8a53038e29fc36382850cce19d446c875b883e620a382c6c50e0a22dc4ea8a5102de29c414284e5084e614ca0f4705806600dc01c80350842199c22282a70fd21db44018795318e0aa414289cd147a23ca2c6c9e5118a29640d08a928adb1a342b681c7806e00e401a890913be294c142866705521e443c9863d0fce509c21f81c7152915b601980350ada22dc48089d5049205bc1428c9a8adb00e401b80350842199c22287e90f2a0aa41428283132d156e2cd881288af063c29283c8854f00dc01a8a4283975fb413041c7890654d20d0c033006a05bc5388a790319014e0e381cb0101004e382805315e61c1402981a1002509762fc835909ee1fc20d0ca6f090600e401a89bb124a06843ef843e83435154bf489fa8027004c466870500a60a9c56481cd1376115c546805720f6291a02bc9b512b1014e00982a700a6233429f86c1006600dc567888d0b360164221892b149a257c51485e7048a64b43b5980504b9014e00982a7119a014c02b80590ab615b40d08a348adb27344ce989d1461156e466867f0d8214fc01c8483093228c451a865f083e1e943ef872b139a0a2c4ce44438cd6166c30b8349138e128c52440598b365d4a02bca3b14ba19fc2fc80570cbe5a9c01c803509061264541841f08861f7c437899e80af26bc33f86c10a7e00e401a80570906126452e8a830cbe107c22187df0e560a2c4f5405789c65a7a029c013054e2334029805709c613dc27a8a8313622a5202bc059135e17e433f899f10ea297433f865f00ae17e433f8037006a1e3ca5b856d0b061aec16e82f912a6260202cc9af0cfe14fc1aa835915061264af9855913022a54330828309ea297436084212af650a202bc039006a120c24c8a83083e52ac3f0844280a7004c2cd805280ab0b7435d4053802623342ad84f706b2115c153853f104e50840298055136a2524213867f0af9015636089a711da24dc1d185e7288a2014af840538a22014c02a805900ae073427f940b26a216340e088310eb5156e22b867f0d82269448385e7128a082412283f72fd2276a22bc49903431a34a9a4013854e23343828ae5158e06845448aeb08ae2a7c444855b002629022adc4f514ce197c53294e32851115e57585f90e0a2b9436088890a7e2c9c50e85e5002629041cc84570f9620cc48d891e83431c145728a670cbe06843f188672c32247a22bc5e513650a9e38284570bc20a9c572865d1472207c3f3855b0342299a2adc5e10e0a2b9451c881f0fce1f4432e8511006600e453383c91366156a2acc68d2a550a9e22b88cd054e15642f08a39103e1f4440788670fce1974288803300720f244d9855b14a257cc9e289748ab7014c02a80591d42124c3fc87db083115662f08a39103e1f444d9865d0bc228e440f87e70342268432e85e11472207c3f381a1128219742f08a39103e1f9c0d088cd0d0a205c40a886f0bfa08242b883550ab229dc306899f09e6294a0d0c039006a06822acc5fd0d0a00e4526899f089e1e9451842a78e0a0a9c33f8af2854f1c144dd82a70cc629ba153c5e1006e00e42ad881f0fce0a9c2ac8a6e854f29bc2f08039006e156c0198933154a2bcc27f89590d8620843ca8817102a21bc31e853f0412221c83186e90b060a9c35d82f91315156601c803509061264221841f1519115e46687050ee6261c2ac8a22854f0d5401b80350cca0a0c3de82a708ae0b74546849910a515664ac855915e619fc27185030a0a2a3452389f528c208244dd49f5a96e21d4374455995e6222c2ac8a8d093227da2acc9590ab22a9427986e910ee53b44dd8209110e26b42c18435148d15665938a8d15e6073427f97e70ab2215c523455990ea1f8c43b863d006e00e401a94fb14de18e420e86410cc6110cad08558930f177c32e8f371471254e14182a68ee71c1457285df147220843b98953123d) (ReplayFast.packedGroup 6 0x1dc63349545329a5a8437487af31a61aec18e86168dd3185c18e97d10d7600b4c2645418e8a0aac2f686690a82076c2cd955b03ca0cdc741867f16d6376c61c8cdf048a08244668e79116e551472880a92856155c3b888770fa21ba41e4c5190791233640989111cc626b473a48b79cee39e4274901f0eeb09c46b345419d0615042f6874505565ab4ca686c30bf22dac6ae8ddb187239ec66f85e3048a08243ba8e5109a610d473b8e6307461c023bac24503e25fd4a1583990ed6398c3ba86072a0e099a3cfcdeb050635b22a0c541329a376c1418d5c8a83160c3a282ab329a19a445b879f0d6e0b7446688d72ba235042a08de291af32dc2a08ce4919b3074ae88bea8f3f22dc3a289a305566534346879e918b32dc1048d40917f378c4438ce48f3f5a5c2c18e831aba376c61c8e7b19be39d4361866503e21e7c104848d089a4da245bc6a90b061d14155994d0cd235746ed8c391cf6337c44385e303e2205495b48ad963a4024672478782321e1a452cb4f1bb665346a08c1d2d5a160c2cd8de328ee216c6eb8817103e5e9c26987ff0fce37846ef98f711b237646ee850d302122660b789912d81223ea1694c302de5f7425a85bd14f507d60fa8c40849f181cb6741f59856093c653811f03ea328a127cca7194a31d437686eb1932328c1278c2a911b07140e4858091130a4c0ff48858a0614d2429c99110050e260e881cf071216042508618871307440e785812d6d093e14581f5194a329c34189190cbe093c2718b0f10a6323cc4e888519061074af98b2713ce304c62a84cd02d20e22127cca70d06093c439961d17f1093e32f828b32f507d62018ca70d06244c48b87450bda57fcb4486691942304c29f85f905063104587888919322234647954518ea0464127866703ea267a127cca71232138c27684ef1906319c3468099076e181ca18824d86c205f44f08a0b2d7a07842ed41f585061a0c361887510e61e3c423942d054a0aa42118425295e0b7c126824f03e9223665382d718e92226aac84d118aa31d4647866730b1214e0b788530f6a53c4a62886d18ea1bf632f86fc90a72fe4416c24b06110ef61dd83bc807b36e43628d93007a63523f9c1ff05ea64fa3cec5fd31f108ce1078233046a1ad23c9c421073a0d048568b750efe207c28987d1078d1dfe1a0954921591df626896928ee71f0422e85708ed3079416547618de23c0a3adc6f11f411cde1428a168e470d5433643318b1e64aa060c39106620d3a004c0d10f061dfc3b08721105a00240604379828e0de422a800c888f051c24987f3088d1c7ebbc83c50e3d1bfe0c484e92b211b8e0c484e931f91b5e2748a5f2bf23672313c0350292036c37f45b7843a1cdc39180c1000e00243b445b382be5dea16bc6830312531427486c3084212cc2da85b9133e401443941898dda0622103c66b0d6906260c482d7040e33aa16bc2070c4e062427488790f2218044cf86830d02391416b8e8f29d6382a16bd2330d860b5a235c46b0a1d0b5e1d1822f1c2e076cc638e3f139630c2103c627031213a443c87910efa1b0c10386010496267c31186830d023914712912d29d61774a828e0a840f062443c84e9040e267c3418cd8840f17fc2d986270b6e48cc10385930d1606243ce86c30dc61b5c66c842705160b5c3e482dd0ca61ad22dbc18909d221e43c887b51c8a1a0c4cf85b70c362f72313c6ef03121bb472484e910f21bbc0c486ed0d06267c3008d3a8c370a2c0b7830a831317b40c486d9037a194cac096ad09d221e437787930f6a207c3f8875b1cfe31146b48eab0c3604640f894770b060aa472e8627086a2bbc4cf475b82de1d6a26bc16f107d062626b818909d21dca3adc8790f6a1d6a3b9c8790f221ed4ca6874505561dcc3adc3070c5e1d6a3a2d6a10bda1d12410c62f060d06260c484e910f21bbc68886013012267a26bc6ef09ae06243e6c6ed1ef1135e0c484d70dda385a26bc4e910f21e442588683133e617430086ed0a22135a36bcd0329d6347226bc4d71a6e164c21a8d028313144425884db088a17b436d81bd0ca65a840c486d7084213a437787cc8daf1114b5086ef1bcd062622285ed0db606f4b5081890dde1ed40b787f0888b062427488790dde1e443da8511088a12c426d86d702de0c343b996b10fe1111641084e910f21bbc3c8881f0a2212c415584450dae136421a96af0e8a160c186861a9063144426d4821831213a443c86ef0f22144425884d909b617bc3da86c3061a1dcc3a296af0fe205bc6748eab1cde311457782450a7a0e8ccab47f196262d24bf58b768ee70aac0b78b472fd62c4230dceab1ad2216c6224189831212c427487730c351ef63418e448c37111436b88790f220aac37787930a2213643de8ce916ee180418696af133e35a46228eab0c36189caa047bd8f220aac3a2c68b0b2641bc18e94f6888b144426b88790f220aac37786ed0ff63ada0c4c7730dde144425887bd0dda062475b87fb09ad06263b984e90dde52d440887df0e8a1084a3a96a11d5665343318d6916ee046422284410a3e148c0c447cd90f21b0c341899f0b6618043e4828319851ef63b984e910f20aac3c8c5f91f9d1dce274842110f21ed43adc8fd0612189c751409981325d54c6984768e9361f4c2545b187460104c2585b12fad12a636486050951)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dac944831306ea087c169985b26e10b7e4a689a903d62a7216dc05f05b61e441268f2485b721d443987e3285a0a9c6468c71181e2c2c46c8c7e854f0924bf594af1a9509362ff899f10ae1e443418e2081331b1c64b8d271b723ee47188f2b0492178c96697ea80bf017c4bd8fac80f701fc34996a10e8a004cca686690132076c2cd81e5054e01ec16d8249049a05bc26b87b30f6a1dbca6282df2f4e0d2421a88b91ace271c138861304b6127c2d78f19096d0b7eca696a10132166caad859b0dd2076a126c1db03ca09346a582852fd61ec43c793db1c21093612481db03ca1a4c14583050f661ec4a76878f049a32fc6d987750421093614593db1a123d7c7ac8a5704990b6e04c807b00fe653416f8423181e309c16d884e884701fc16f824b054e02642cd994d0e8a19a40b783090f6a53c416d94c510f6300c6198c2d10861e44142853f0cfe30942748899122231ca16fc09900f60a9c03f994d17ce2fa45fa82db1f9901ee2cd807b03b50b6e03f828b0132166c0ed994d0f620b6c2dd824b17ce3004341807b17e226445fa42db8f6653b4a51807f0d265a843a28013329a108c60d8cad125e300434385fd041207ac108888704de15c416f82e105b5108e03f828b054e02642cd81db329a1d14341842317ce2fec29f807b17e222645fa44238f621e6403f828b0d0643bca78887b0f1e1ecc15380990d265a843a28013329a58742118c15084a0b7447f8c76884b166c0ed874529ee1a34642807b09e63242211c6010d0653b4a51820903d6084444387c104de418c116814505b703441bd94d2854f02642cd807f0e8a0b941538aff15f62c5c58886832b7e180410481eb04221ecca7887c105ba09c4a5194ed10f653dcbb6826f20c61e44346860707f6117463042a780fe0b94ca682a7060a5fac1458b34854f01fc34996a10e8a004cca687b30f6253b43cc82a708462cd458c8b47113a0a2c341820903d60844443906305b6558413a837b028a2032211c6930e8a6534b50801300fe02642cd87b329da0a9ca78887b0f621e3c0ed81e5050a10942118b5f0f2211145ab8e372ea62d4a222c59b03b619a44888b5b00f613a45ac4425ad161b4c59682a316521e4416e84ed29ee1a3459244238f621e643498745329a5a84009807f0132166c3d994ed054e1a0c14290ef29e221ecb0e824d119e359c13f827d063a53dc35d868d139e2ed42768bca849b08240f58211110e418cab082e104ea0932153cb6517be23845998b4d0d0e17f410481eb042209d4443857105be0b84126c37b1019026604c8bd903ea01fc153824d09ae1ed43a694c50f661f3c04c82490cd2108c7e395591df261fc7b8442382de56e479d83ab1df26044c718f70875702a42f48796854f02640fa807f2d5a653433495451df213440548dc91f8e3dc4bf581190f661ec43da87cf0fc61d34a7088d9031a3cecc848f96849b3ed404cc1f500fe5ab43a28099174a09341d582a71d9a134c7ab43abad5a13447ab42a78e8a01fc0fa8099174a0934ca68f6b1eae366c29f85f92fd61ecca78996310f63c343c88f6109da14747a699091fe109367b584d729e221ec29f85f90f2213a40f38ecd2f4e3d820f3c2490bd2018a04cc1f500fe1b1cb56994d0bda1d1433486c903ce2f4c5a288cb0a7e19fc14297eb0cce1ec4a788991108e21ec5df841d083e1e4426895451766138c5e4868d013213bc5ca9655076e181c12641e780fe07d412496ad329a1d1433482a7088a079c7d78dc51f825514bf581191de61ecc3d887b501521f3c3f1874d29c223640c68f3532123e420f3c745329a5a84b56807f03ea092433482a7088a1a4c00985ed03ce36c4aa283ab0f665fa46a743ab83ea35e42fc853f04921dbccb1983f1b1609c483e41e78bf219fc29f86c7050a5fac33381190f661ec43da94f129da1e3c423874d10f63aa415481e70846109420f87910a821474277962d031e028c1d5995a8a8317e429f86cd1f4a1bdcaa2887d1dd6202ccb184f8888b10840b786ff1f8236ec29f867f050a2262153c2492ab213441538faf30fe3bca153c6c70a7e19fc2fc82a71b621c2c6bc42a784920a14bf582a711321eccb068ee30ede64d2153c2490d8e0a14bf588990f663b8cc1b8f2280ff5ab4ca687450556150445b85830b3601fc6b286671bc60a0c75786c3054e3a7c2688e950842123467242a7916e166c03f8eaf329a35946f1874505561a1c2a08b73023207d42c1866905ae3a54aa28e59015222fc2fc8825296e1d1c43a82a680ff22dc2c185412d421d1415596ad329a19a403f8c05166e35b42c38d630792356426984451ac10f262fc867f15ee0d040548817103e21bc3e883c9133d11166b1867f096210842be844509d213646ad94c5096654ec2de8cb7118a512a2c3d55909a23564c308d6080ff01fc6f5807f114a22da03fc5410cc622dc2c18745055614fc34382830b0e1b0c03f87450556161c2fc8687116e160c2a096ad0cd21dc45808c3d02321344aa28c3f186a2bdc1a08817103e21bc3f3899f0a2a10fa3b8c74505560a0c45b859b0b06150442d8817102a221c4564587850622dc2c185411892161c08c8b7a80ff1084395848d102e216c5f5407b8bda19a43b894412d5a1344ca6891d040a01fc03b807b05fe27b4253868d29ed22deb5083130c2d) (ReplayFast.packedGroup 6 0x6204c3c94230f66201440b87cb104a0c1457b88630c5e2cf46ca982b29c21264b008dae81e322dc2c1994d00f6002404b853d00fe301c60485e118162bdc40b855f17cd032e06587b301e220943a2807f00f6002404b88b70b06636c0b88c5717da221c60f41718c7a1b1c2f08af718be2fc463b839904966202065c8b70b0601ec03f98db050a025c00496ad109e0c1406584d117da2fbc5fb83f517e103c645b858300f601fcc6d8009285a20644278bed15ee2fc2065c2e501633f345fa40af8a12136202fcf1900bd02660b786fe812f17b42a196a080135a8400483132a7501ce013802d04a10026b508311001100f6078970c801322dc2c196ad09a65e9c03d807f329a1d14004803d00e6025c64684ef18c5025e27484f518c901ce04c8c6d09ce327a01ec5e331b600f404c8dc309ce364a01ec03d09d2362201ec2490d8e32fc6d98d87054e4b346a540098bda5e9cb5684d3116e002433480732d42169c2d286c90e8a653403f807b02520c5418981af012e160c29e86c70d26004c0d581b10a1e0b6c34686b708d602bc065803d0c2a0f5c2fb85cb29220a0405882490bc6636c18287b329e220ec43d81710746364c3c88d8c82e302643c88db2816305c4211816f016244f20b8cc9117ea07ac61340b1808e4b7c93692e1234e4b54ad6837504ed02be04097670576007c16f98db052e108c0b788f12052524204bc009015e0894b5097a72d5a134c334807301620a7c03f86c9329a04a40b8869305e61e8c3af88410f5620bc2f683130e8a143c34686b70c2a172ca488281012e0c1215dc081113625f449a8967132a1a0ca264263a9265d9c0bf40b1ad425e9cb5684d3116e65343348073025205c405782250d261d140098313035e06c428782db08921a3435b846b04c615dc8f791f123ea461405891f684c748c48c59211246e02c491a4171829605140a78315035e47ba057d6a1329a5ab433497a709a601cc094807b0a9a22dcb4b80af0296053c18a920e815f5a84ca696ad0cd25e9c2698073025201ec2a688b72d2e16942d386930e8a004c2f686c9015e5a1cc6786150b96143c224868d0d6e11ac23794912cce630406581c905b605c4911930125024b1c9b385252a3d05c610f8577250649cc9429287233602c6292928e807b09fc01e40afad420c4c01e40738a1e1a3424f86b6807b22dcb5684d32f4e01ec2a6994d0bda19a436486150b9659f4287978501821a348a4400980f61534ca688b72d2e1694b5684d3077e1a4cb508745002617b436480092f0a5b441eb83d12de6009c015802d0aea094409398ab0bb600f43058073015e4e1c9c4914d25964dac18a804906ee036410f835b261902be11280af2766456c96d93b9062a01241bb80d906b64c92057c225015e446c8be9177053e037c0248377293502be112825501ae09ec3c1878129b21c6417980af053e021c9064073a6ee49249e793d522c24b949c993a900920ddc12a81850575002603d854d329a22dcb4b83bf2d4219a434986cd00121a3435b9631007a01cc9bb93c924920c4c18a93a92662088c06d817122c2095413d8849016105c6b4393d523aa149438688810ded01ceb508315116e19a4004868d0d6e5a84ca69631007a01cc24f844900f61534b4b85a50b4e1a4c0b8934912ca4c34112831305e64c943d3878504c609548a3968726ae1c348de426391d609ec065808082e301ec2a6994d116e5a5c2c196ad09a601fcb5086930d9a05c418993710452036c13198db04f61e2441786f70a4a4e22131c2f30f421e8c399872f0eca4b2c0d3884d251105c603f86930e8a6534112829f05e61e8c3d5872f0ebe20bc13188410612025e3da94f1298a21ec36686f70de61e446d986d7168d01ceca696a12c6201ec2a696970b0601fc349874500261b349179257044a0c4c18a92432442036c04b82f105e6636c16d827b24761e0c02382d30e2247f41ba807324b5025e3d5882f0dee1494930403d807a052c0a78315244100f6924831502924cc2004d94d02e2002409f8129007a49240a693d6807b052c0a9926480131d14b5088b702e20b6cca6807b0b4a0dbc2a696970d26004c0049377270a4e1c9b5938b06260c540248375043e4dc498685232a390026b5083150e8a5a84b5697a7116e05c416d85a506de160c269807b00fe6534349803d28ce025c18981ad034e0024c6d81ed084a05bc59f8b4d16762c6459a89b5168d109690692e525de4b1497992fb06ea148c21d84948013108c0b7920d25ca4b1496d92d3235a0a7cc3d82650011108e5868b07162e2bfc16b8afc85b7169c10a403db29a00f4b8a8129024e01d401180c9036500f63a2994d2d4201fc03d97a72d5a134c45b85a506de1534b4b85a7077e00f20b8d7a72d5a22dc2d284a702c6056409f994d2d4258c43a2836f00f61534b4b85a709a60efc03f803d8d26004c01e409785b6325cc6d8db8807b0854211803d05b6026201ec0970a7a05c49c993c924924cc49e792950436154418980f106ea4ea4a8e86272e16036c399824903e223bca6e956d0262201c01e4171844a10940b8939d273648ec98c831306ea0a7c9c782f301b659a43d34425844a025c95491fd24fe4a941898375053e4a4417980db293905c6169977305a615dc0978427052205c447e4423812e4ddc9c2930d270e)) (q (ReplayFast.packedGroup 6 0x4fb494c93eb23ae45941bd84468f1b19942a9878d102d22fe45f921691fb4d5c8db83fb2695010e02480470086470246ec035007200cc889489b83fa597446e40df9136037a422c049108923e61bb837d254105060a091ef028a485244dc0db1135037e44d80df01ae4502479c035006e00cc88448ef87165482476c36b11d715248a448c5808a2312473c40d076a0db246bc03901ba235a466c045119923961fd93ca913b036c44e487d90fa227244fc149113d21f606f887c91bb152c32848d786fa070a466c049008e4a2a462c0470086467245fd327053e4c1245cc3f3006122de2928523276905c628e81708d4b08b435248ad837a17042e682af0acd05060a58149028249da44dc89b01aa03748aa489ba272036498f40cd913646bc0669138914b229445680d901a643e2456d141019a46da452c0d501ba033c88041f983f20b2a44fc14f028647ca44ed6432c7e471a44dc0d5019e43ea44cc551133d0d96149829513fa0d9419a489385a65d3a43ec0d1236d2126011813c908b010c8cf484181a2035c87c47fd80921ff2352c3870d490d6e27684e5178d0c261ad8308905f61d479347418b86174c1f0472987de5d64394889e8e3f1c7c9d3822326e91c7e112822926dd16de42287408aef09942db400b87f6002a007c1450aed001e3fa843b000e003c38f4815a37e471412a90fe888f0fec223480b82e62e323d5c4e9175d055e0ab994d16f1055e5a78643050218ec3608b7b02ae2dc43758b7705f257cc5b586b516da197c2c18593083e0aac2468b1c82cf04e40b347a382fe517401747a1884e55bcaf847978932532a3c4c6672c291e0e0048bcc8f0306f4c874447819a002a086c0f507060434b1984468813174c2e584088eeb058c2534771868207d23b2c2850232593c9ed475f896e176a3a3cf9728ee3b7a397c58308091c3626895808c4f189c3e446ffb11604ba374c4d12bd91b5e0b7830b29ea210a369c4f3282d189e3f388d8852f009414b4613a36e4c4c132931e875715541d54587850a0a2c6ab43ab875632322afcbb109e62ef22aac55509d213b463f4555992e139464545518d0619fc3408e20892b0a1424a4167838a059a2a1c543265a147c99545438a4a148c9e845418a82445406e91068a83036406a921a89af11f428686e4896f0784128829780460a5a24ac2831bc111be027823501011116ade93da884b053c47244238cc6510cc1743d182161944acf817e875713cc640435b86b613a42768da486b736bc2798da68613370c6dc84e51b590b6e33186671b910aee27984f5171d05c62928523281d0476331855481e30be4b4182c501fe574a065d16b24a2061c99e40b19b4631f408e8e82812f1a34c7586b280ff01fc9f5851d266d01fe28c8525267901ee0b793fe801319a43a296a10bda653403f807b0012025c05880cb057603c462b8c5318ba0b6c3c884ef09da312c0b88c4e85b71d1406580092d4201fc03d80970cd217b4ca680b1057603c4439942d109e2fb215dcc071af6350c6bb8d812fd250bc3c884ef09da35bc6b9817182e2513a065c0b1012e01ec03f96ad2d4265343a2866901960aec18886bb0d6e160c33a868d06120d6c6a68d511a9217e427682db133d0d6e29e994d2fd21ecca78863d29da21ec57b835b1b7a2d0cb0085f903ce36ba1add94d06b6221c3c884ed19790d6eca68d9c86130924ca68d57169a0a2c18287b3124e64a2178c4ef2c050b6eca6887710e618f4a168af72fd2351a15dd6a10622032cca6809718061d1460a86870162304403d86690d761adc2c1868d183630342fc84ed133e21dc31e8af71815032e04b807b0a7a01fc36396a10cd20a1433280f101960aec18886bb0d6e160c33a8af7102e5154395884f083e2fca15dd6a1012e19a434682a786221ada0b8c31d20f9032e03f807b012e03c4332828501620024b5685ed0e8a19a426c8c7318ee308c3438c7d01961e44439942d060e05a40b8959d31c105c662f83990e8a31dcb5680b10012136463e86690bda025c63980cb0f2221dc03d807f16822fc2065c90509c613bc2768c5f18de181c36783b70d1a5c0c39286b68163025c03d807f2d5a65342f6874509a2032c2f08171054e0a140588b0718ee31c41ce816f2fee2fc2058c2850a7a1b1c0588b111616224c57f868708420e244c88707100639b4a0b40b18576515442780b08577205c3c58af711fe01562c18054854f302c6078afd182a300c331842130de05bc1458687309d05c6363824901e205c43d98805060a0a2c6a38b3530de352a0b8c76f05b605c46c18b3d326a41f20b8c63d15ee249c2c188131675032eb5684d1012e002403d853d00fe1b1cca68745019609240788d7b1ae2350c6ba82a70cc60a2c343842120b103c614298db2fd6160c3d987b10d7618f43c782dd1571032e29e86c7180e307c5818c57189a314414286650d0e108482c8fcc812f22dc03d994d0b061d1404b807f019603c40b882ba85bf53143a683aa85b7178c29e8399120662046e742bb81e201fc12488b70b06025c004994d0e8a35bc6bd82a70f6653c4a76887b10c635cc24c8d771b0213bc3c842a7b29a002403f83050516350a0b8c24909065ab40b88b3b1b0609de49384050f66641a0b8c39902e236745a38af72d2a3fda0b8c3990bc6092429e86c70bf6) (q (ReplayFast.packedGroup 6 0x54b44e281f51e7217a417849c58d8619c479f83c918d5255e77e867f289a51e477343f597120fd437194331789212e5c08fb11791200672b8fb11d3d0fd65c48bd707ea2e6a3dece5f14023ab4a1983f51ce1003e16f800f0bde41bca9d86c30f7a31cc73c8d0b2a9a3d8c78582490cfe284470947bd8f7a1bb416f47bd8d1a0b7c0078a0d037a0be435a859b0bde41bca9d86c3001231ec7408f131eea3dbc124867f0bc6344c5088e168d7b50bcb0e400f801e1a3450681bd05f21ad42cd85830cbe17bc837953b05be1bb435e87bd037266343a547bd85020a2c9948c291c0a255c714474b8372288ccc946bd855630fc6f08ce32d2258622a9c315115110a637688c68317355487094f110f61e443de961c801f17bc837953b05be00240078c4719563274635867f09de2ffc618824b08525872007ca170d1a002418781bd05f21ad42cd85830bde41bca9d82df13ee003c7568fd31c7e34cccbb97e8801f1a3435a84830cc6178c2f7906f0b4e085430a85f70b9e0194004859b2a5a160ca9d868d0d262234007982328f20cdc35e8553102e207c43787e72f52267a007c6c30892136c4dd850902d206a40d389c501da0d54050874b001e3a9471c8d2d1f92092441f868332a5003e3a5800f09de062ca76884b0556391469b824912963f923a5ce711e7e200441f418b8e96062a007c00f09de14743098d02801f4abc9d0800f27a927de24f89f71426160250bc68d00120c3c0de82f90d6a166c2f7906f2a760b7c3618b1517362de45eb8bdd0492178c33f8b3116c6284610483f72fd12596201866b0bd62594ba385a285bf00243468a11141a06f417c86b50b36286450e84e1142e3a0c63e8f691daa3dc4a8b886910d61f3c16f94e11ebe50cc78a4a178d1a06f417c86b50b36160c51a859b0b06285c1258a3102d205bcc898c971f6a26cc7744a359cc23ec47574a1d8d1a284450681bd05f21ad42cd85930b0628747bb8f712a2e21a4a768d15110e386250ec68d142228340de82f90d6a286434681bd05f21ad42cd8a1d0cbe28d4c888a31180128d60b4816f2952325c4c48e309463197cc88953f1447177c0fa4a1d8b26160c62482ab1bd6586443494ed110e33b250cc5930b062eb458b8bdf2c3221a4a768b33110e2d9250bccf71f6234d2509c509115d28460048ebb141a32cc12480090d1a06f417c86b50b263f842c18e4d05160c14cbb8d3e941b002418748fb850623ea500ce9b09d22802504c5ff0bd20924bf5960329e2188ca9e4a019cb63a6a4b2c1db0cd6209c4b295a893f7166cbdd858092af179c4ab49f78b3616045258acd125229d4554822731ee17fc1d18ff493eb0fcc1f691b493e714649aa49ed8cd212ba400c801109527ae00489bb937613821b2c3651981175e2e285d707c1279e1758eca8f732e745cc8b69023e2d4a27cc51d03821ee427c49e5aaba277e426813101ea47fa4edc00909b5275600793129397525426d49c5890210ac26d49bba952136a4c5c0f52e1923b623388ec8ebf19243af495fa282257c98f403f862600fa3cfd5bb1315161e2c3879e92b7181cb8140138d26004a204c409135912a62f69508875f151c2544347875e0d1a16cc60705b1156624c8558876b19044ad4361876a0d824d9c6631489168e33585a30d6926c6ad3977d090126be1c7979692ef2f344bb9578935b174c2e5840a93570e2c1b541dd83ba26ac5ce84e9172126ae27384ef178d07765e88b9309ea2ef2083c10703ba597a4d3c3ed07e6464a2aac0cf01b6472a1d5c3ab0aaa327a177c2ef11c50aee4d382bb172213dc5d749a797762f1c2788b9c934b60644d284f509e63c6a4d2cf2709ee3e0a4d0c5490a8e174c2e589f28f573bc477084f31db1157ebdb81c086b7157c5e8835b1775157e2af835b0f552676927933b03024baa4cbd2fd24ce06049ae4991a3064bf40c1935c931708bc10b8293058d261ebe098389303052492348c1918245124bfd6412ede44924a6c0250169247617c8324913f227c9af4841a6822472103d7332cb2081a066c841019901061ce8040923b4c9498e91af2426002c93a4917922e060c0c0910e920b2414904894d257d2416482894d03064452482c9052435235e48e931e8387000c0e188d706ea433a4bed2a706ea4a8a1a6c34d257125ee1c986b4913b136cb36484181b6210243ec89d10f925669db895901a2479a4bcd1a123a20b4c8e1494992924cea4acc959276d0f0e07483c292eb009c4f8496f8cc257524b4c22929b9246e00484e09153246c4544967a5ee497c0c0935492cb0accacd495f84aa4c224acd2ad27a64e7c8f38955828a24da4a9d7e1111125268b4818325d524664a493229227244c99f434d92320d340c1910c806300c48e3484982b221224a6c181030e44ba481c903232d25268ac8187248122262e185d307b90b1616488890589251625f84dc928327f4164493b81f626aa49bc2d30aed21160228844926b0a4c165492580f201d4255491f8982136a48ed155030e48f248dd1872416060c88c4919869a480a48bd12b030e4812489d16d030e494a488d121030e47ea486d73920c9102687584089213053ca4d4907a49a0604973489fa5fe06049344141913e05021b7c38b06dd24160c291409207061c882490184925c7247fc53d0a7e3f52223d24d27be) (ReplayFast.packedGroup 6 0x2a9c74f8ce3187e395ca8b82450152072a553cac919a62a9c6944ac9849654fc416865d0f663bacb1781f4958f33fcc528f2c8467077c119418b9fa234b4752940703152b164379455060e3a1c75388571cd12b0e7c68fd11d4a3d9c7e286890d865714145841f0a7a198c82c4abd80be2642542ce87150a3a9a55cc31b0f552ade14595f492ab03444aa4ab38c0e212c1a9979b0c312abe02f93f495530e2c2534aa78cba074a550c1bd0592190c35a4a8589ee39a2520c6390c821ad2501cfad02de3a9a473c3930ee91eae51887748e8314948f2459f80060cdc3a0448b8b3e122cb11459f9ea23de201ac03500664442226cf1109123c1a11cc23903f9025604a844c8b3b39fc2448e74889b3b1c2458eda8897112c24584851b51112e6ca84891b3d03f607e844a82e3460428c917881fb05c407e444b82e24d6c28c9352887310e465986f1196110e637786ed195d10b62cf859d01010de60ec97e286b70d6c1bc97c686b7181c20597c70b26239a084d3af23b609949cc40fd8a3e14549ab40d58a3e49e204ac489090a3b42044d0f70112503404a842d01fa29a41ad899d01aa4fbc975816f1efe114c0d6929c81fb62bc07e899d12925cc421740fd88722f4206ac93b0365030e50182c8812b5034084842d00be0fa4225830927de4cec0a8809501fa05fa04ac083011e02548ec80d50186413c0e0444ba81a04242168a6921e6017c0b48089050a0eac124830b29e221b49e2980f0f5510b604493f486f30e3420641f39e963da42798f5482130224a068a1f02f60de41498aa12e6207cc1d88109098907cec0693f527de45a494e845303e62ec21bcd40d01125ff49fa8379076210b42624439976213dc5c9442d8c8218e41d885ef02f21acca9a978507b90de65428bcf17a22ec45b88ba316862c349f790b7217657a432f868108960a14ae54179979a033e1758a40811350340d581b126764fbc0a892eb23b2033c0e087510e4259041f4850f035e12c4975933b23b2033c0a881c10ea21c84b2083e9085a1d54829873f0e66022485d90b7253a03d41bc812f2e1a05e49f1828b2b7e1a24226958f0f6225dc9ee88470d2610e4a8d436786ce3f42552cd2f0dd634b2551c5df31b10d9e7d58f8d1d4a38e40b78366821325dc32097a52ba60c0409240fd821203f4550d43912ed051e0a38aa08e4f55ac3934aa182a649da06dc0db264246e4996927b12aa4c5254fc14f02864a4a54ec6ed0dde3e7a54dc15102864ac206ac0d5019e441254cc02529a92a5e340868316ad036e54b80db019e472254bd32101a246e254acf531c4e05cc7d046a582a61a92490c14524f5220e441848b090a346a441cd110912341a1ffc65f0cba19846cd40918bde181c48a89210122220c1ff41e186be09440f082c69527574c32194389447179c511409b81363f8a546ce5f15173c0408f8dfa8b0b2de42c28be095131a043418e1c950b5c54c069838950714f436382853052509a39bc6c70e6d29fe3778da894f746947a98a79891212147bd4a77883e1c1a17ec6eb17990bc617e82f094eb29d428a851d26b129d6a09852326b929c624291ea94df16944fd4a699d263a9a50cca191d4907e617a81f8948f291c5f14365837a10ac1b24a67ad0e02e4049840a932f0a34a72899694cb4134531d06703063fea0fcc29303f1297e921818722b52446488927c926f47a49dc93d5274224dc9574903920646ea52ed1532472061c98b455fb0f6036c2af45858b0a2f9250ecea71b8638ec7e58a1d1a5d286650c8fd094af1a3c3844a5194a248848a381852589294e9e391d325c61ca49e649f38a3a27ca16fd1fd23320b7c9244a5194a248340c1911a94a3061c0c09134948f291c5d64a4d9c0a13d47144a4b94961bc43778be494972f843768be2949328c4ba64a4796f605cc5b247cd8f9a1bbc3788f7c8f9b1f347bd4a458b96170c099860e94870dec1c093fa948327bc7b44a3f86ee0df49fd4a3d8c0e103a51dc0db01aa456a51ccfbb1d663efa51ac15f31d928c61c98616943b0b8c0f54a19823e38e250bcfe1331e3f6a1e4c5ef07912846378809a940319fcaf549f78ba62784a5d49c5a1b61494832400f92ae003a4b2c6b12a15255e2e585c32a25212e02580510819200621099368f7b05bc3a4400f8626003a2e7c5c70b9e1852371c337104d19c63308d98879359f430a42fbaa2e177c4b8886885e30bec04042df926e48ea13bd6192a2e07d2007c2df0d1a12740078a0d12ca09dc17886ed18e639e47b0865d1312384a178c68d037a0be435a8593001213847b38ed318f63a045d58f751ede54b412485e30bf2018c1788f5d28663c4a13bc00f093a1a345068965037a0be435a85930b06002427082df04ee197c376880110960f24a19907d0bba544443087ff0ce23ec4c378fa48793197c36183c90cbe17947d8951103ea3cb47e0886904926312338c65f0793314c4c48df484ef1a340de82f90d6a160c004848307922f3c7778c9d1d4a3f14124827687931a340de82f90d6a164c2c1800909c2120c1e487bc87eb108404c43c9aa5a1b0ca8683c917fe33d45988d3304921c2c3388d252866340a1e4c3f512ae50cc4e286e3192a3ecc1e48fb6938b3bf4773867f2dd5255e12586c3138a3bf477b8c5b1d8619fc277961d12ae21dc1cb8628938b)))) (q (q (ReplayFast.packedGroup 6 0x2b3e3758f11313a38223b9c4ff039a56bc567877315a22b4c32f83ab15ab62746fe4ad384961b0470c8f771daa1a24adf82090bca0fda568c68109ee215c2238873285a56fc87098b10c5e1884abb8df71a860d6417c95528ee72b4430087730cbe6274a3883cf1bda0a142f28d452a7e532417c8169072e133452085830b363ec470347738c021a041258f0f1bfe0824a5787b329e253b443d87732c392b3e125860507962b3c5698ad504ee2184a2a95bf186639044d98dfc95ab3b547b8865d07552b4e42b8873285a1c0cadf90e1316209dc6f786212aed2b3e1258ace95a33834c4e8f14959f2b3cc4e8ded1c0e26cc6104acf9bfe317c7868acd8cba2622565cd051a02047c66542d5883e0d64342886910ce53b43f798b310c658d416a85832aa2118a564d3e527c2114c94b4ac786de14e2562ce0f1e9d033e27880ce95730a2c3448861157251aa561cf131a063ce420f824b0a7a198c7f24ab990c21ffc43386c1084e2e12553c42702de13c422c80ce954737442238d3a9533046455842fb8a7a0bea544d89d1ebd2a1632f865d1cf529a67d38e29110e348250fc285309d2786794942105b123be2f2999290432084c3941f391de39a201ac1f3006a265e004863483e700d40f9496d8bc607c421a953b0b0609c486e885a922f0e8ca5995f09093166c0ed82390d75211e27b9602806b00d4415c00912ed1f0e213984f108519c612486d688b30a1432d984e819f05bc6954055884e60aa01ac035019e2f3402a8f8d1d4a3d9c20f8e391fa23e343408d2d13c256fc0de866b0f62370439b8fc480ab00d40678bcd08b237847538ce300aa20acaf182f910920aac35d95170412160c4b6886880ab338c6f08e871cf2107c32f86c11ac61f0c24a82ab091a0154c184459819e2f3422c8f8f1ed2627471d4459806a116441595e305f2211cbd286bb0b06245c2ef86711c3a346414597408ce3177c3388997100e6274a8b8e2919a621a4430953f29da51540b488632caa23ba4cbcd0b324e384a338cf631c6a0a2ca38445995121f0c22c8e1d1a323e2cadf81eb0f660b74a7686bb0b06265a22cc67108b23534c4e8d9888b30a14a388d0b1c2611647b147c3a46619b42c9868b2f461fec117977d2a6a0b74b7484e1061e619c9f78fc326fa4f7442493f70f8607c463949e19fde3f246968e3903d656fc16e87b30d7653b4af349979c3a34644438f8a922f34a471999271f81116612584470a7e08247f284590f8123be67f95bf1c09233620f96628ce3197c33848478cbe19747b048399416500a3f9c507098d00d601a847e868f245c1a34093817602d4b3d83d30bde024c1ee43ab879e55da0ffd5f51f5902460af88ee806b02445e88bb10d0200d42718b29161a2dc4b0e8873285a5fa45ad4091801202447c783ab006a138c55c84831fa2517c7b4865f083e1fcc64f961910d2219c3b787e30882043c08c88a91b86028405a80931fa2327c2f38ea703fe092426582f904c2193c3b447f39ed23f4432f86c109c6136c365850b097a3ccc3f99563193d1fce20f815510ce21843f187ef088204646e181bd1c761a24a55835506b23f2c34594cf0ca23f1c140853d0e551cf6344828b108d07fe7e88fad084e07fa35ed35525ee060c8bd41ff9f5a3a9c50195912b2d062e2cd81fe8123002401a818b0a1e136c20186bd31ba254c04846bd95720eaca2f80bb115225240af84a7062628c21ffc73d20c9062e0048ab90756062c3f9945f27ce00d428586cb09c60be4544883907fe17bc1d8943d0d7a193c52088a90596166c54c80b487ff517c24180bb115216cc07f88270d160ffa452d72920ad062e27080350a16138c241818b05f222942cd88270b662a841898d66914b1fec54483ff107363bc4cf43ff90ea21cc3f7870315963e347988fc906b20ffa0c5c4e10bde00d428583ab09c62ae4b18830f0b6e0f5cb588827107263bc4cf818b10e61c0c56548499f123d845538e9e90731a0433f8f8a8fe758c4187899c8d7b16cc1ee44478d7a213a1ffcf8d10723d9a1d5c1ab0069072e0e5885686cf5874a17946c868f485489d8185257508868be9261030e4d5a0e5d42f105900d655c80090806072c18b831304fe5f640f98035044216dc2d9815f2c62048c519882701e200a43f94221ad0e54c442481b2806b0024bb4827f29ca069c0d4816906260c5cc1c80cb09c226643fd836f150a501ca408035007e0ffc5634035919a050401a86930a9a166c48988a5088e0e144068221045a4e420e5c009157228c40e597d928be129c392815902be0d1c0f980091152141c2708a410b3603041e44347836610bca9d961e839700240e581f3979e2ec45b88b5b313a2e8a0e5cab914625f64a2f87252ed205a40048ac9068e265c0e58367075629a4c8881f28397517ca7297692fb205a40be97fd143e27f416581e503f65ccc4f081cb158527861d8974483972a8c0e54347837a5da4bca97d902d2100c26d84e1098205ec0be89e12a7617bc3fd836f068e0a4c3e396bd0c22281c33a85f715862b2c430886f158a18845638ea7150a267a1a3c16914160d1c0ff82cb05022b144308acb15872b0c71c4acb84ee545c7b04ac9957228c4bec945f0e4a28341924ac7abfa21cc564953f158e346469784f704992b262ef954d1f122a9ec4e8e328397) (ReplayFast.packedGroup 6 0x1bc01a812d0a0a07343cd84b309be1be406285b10dd639fc72e8ce9188a5864122886913661dbc75586df307d0e6e3038505127e17bc425899b2cfe10d2096c06f006a14140e6879b0a72120c25984df0df2183405e80c7018a0d542d896d302ca057c1db884b0dd604b47118c871e9e075632f8988825b0f3ca0a86c10d021e84c4e94af30163b446888c790f661ec42f2860100da26243b794a310761fbc30f865d04c209bc1cf839b08c604b40ea47a18d020f3ca0a8e1519ae37e4617841f28e2094c4d999110502354c71e8169059607ec43245b18a0a073429c884b1336160455944b385b260444cc97e52d0e22421f2c2f10d6d0bee124985684cf19dc3408e8c80df00d4037826705f63aec74d8e8f1ce2215c43994c331ee3a0217dc267006a01bc17d8d3f1f463d1c7df80cf02de2024a7894ad1c990bee17d816f151e12cc78e8d1d0746252c1f244b38d0212cc06794c510f2215a259d44d1a050bee5478f851a4a1a04b0e8873285a092ca578e2e84cf00d4037826705f612cc74e8e911ce63ae4af88655298a21acca744b389662b5434084270dd615f473744b38dd63a6217dc06f096616c43d08d1f1e3e3e8430183a305f623bc7cb490b8c56188c316984f097123be32a97e51f3a14fca6485e719151e8647795f109e22014a6294ed2b2e242c658867b2fca32b41ac88630d3e1e82485d5f1298a21aca8b959703e923be7a2865511de558c63648ef957238322d8c4b300de3ef432a85b12ac6325a2d8cfbd0caa3e1c55c8e30896712cc0b785b109ea01ec375947b298a20b4acb8bfc8b6329cc34084f30dd6513468044b380de12cc2d886eb1f0516c62d886eb1a4516c627b86812c3a21cca1690e10c421c0c2d846fd8dd63d6a2d8c6eb2ac6324a259c6eb1e4d099e01a806f0b62099c74e8e911ce657c440294c510d62814a8b8eaf104e076c2218c49066e07942ab8e6084cf16c403782671d0a39946ee86830afa108473a42678b6201bc34082670afe215c4398703187a586473b42678d022bbc7338cdd1bb2109c279899f10ee21cca5194ed298654542598e4f0b7a1fec1558209110e601c13345b180de23bc37e8f1f1f0e05bc713828b0b623d4a37ec6fd121605bc27880cf28f65314acb8a611865242e5448e308dfb3cac682816f0dfa52b470646fd82de1ed4a7894c510da1bf478a48ef80de26a450b8927049623bc3fd8551121613d45408f491c36110c32f828b2f7e3e0250bccfb1e2e3c1c700824b0cbe10841e78fe493531a0450b84f71216201c668989d1a11242e2ff824b289a587443b8873285a1c0cadf98b11352242c6f99517088638aa50bc8071c06627478449279a2e333c0b784f50516570a3b9c6811d7e593467746898682249c3f289428ae33a2c7bc433b86821c5c3f3894284a71b1c14286672c9101be2b8985f04a634fc7a38ebb1e0a3934145806f0f664382037c3990d8e092c65985e900de18a4c408271142d094ec2f85710d86094c7478e7119d6397c34084f7073237a44da8e8110ae0aac20f887710ea1f8c3f7833b1d6e250cc288337068204647568ad11ad50ceeac98ead0c52311a129c33b30be1a243808a8b0ee62b141298f9e8ee7260c27b86812c3a21cca1688773162658c3b9498399b2047c69d481b823e3e7a380c81b1e851a26c2f86891e3a347476e8e2507320a2c12590e10f661dbc5a08f9503b658846444689b0be1a2419d870110ae21dc439942d3162658c5ff8773ab7e30c2380cd031c16092c56195bf03b61ecc63581e52c5d1a267618dfb19ea215cc8f88728ae3617c3b9870119da37ac7488e731d06398434486030732260c75c857115a6219cb0c8c4895a71f8c3c7894332160cdc1a08d6d1d5e2b460de833093070e64301868915a215c6155853f06b208242b8882513063122568c6050796312456d8eae8e031c0456a870115a217945698ad90f4b1bac73f470195ae17943d28ddd1cca338473a839915be0aac1048701048a30ea56fc605079630ec56d8e888f4b179436087a507322b6466f8ddb136a215c15588770c0a0f2c61c86291cf51e965778cdd1bb2398c56f82ab04122b843d29619186d1e96340886910ce2184a7687e310de15c43d2844f133d2b8619b8341104e39aa56fc605079630dc7358adb848a26ca56bcaef1ca63944727868109ee267c43987032c3230d256ac6eb1d192b4e3758e6e95a31bac72e4acd98662b4c72042d19e060b4476a4ac78dd63822539c6eb1e351dce3b98a731a0e197c667898917e529ce3b984ff039a56bc4778f531e3e2b5c76f48ef849623bc56385e507320eac1e78a731b7d2b1e7638df10cbe262462748ef9c023c1c75e828b0cbe23ba3b9c773158e2b3469e8d15159f05cc66d4acd8dd63444c4e8cd6958f1dcc27f81cd159e2b1c66d989d1a292b1ead78ad10bca2b345638ad515b3197ca888de510c12b5627b8ccd1a1e0a2c1ac879127ca21cc188997b0c3e554a566c60507962b34c4e8be919aa2b4e12489b2959b33345f88acd1a192b46664989d19e12b3e67c989d19951dce3b984ff039a56bc5678ad115a52a661428a9895a72b4c56a8ad78cbe0eaa56acf7b0caa0eaa569cad51da92b4630184ff039a56bc125885710ee21cc375942d0e064384c5886211216558c62c4acf959e1a567a286951e29)) (q (ReplayFast.packedGroup 6 0x3e1c7748c971b723ef405481191fce2a620b6c00902da092c1068173184e37ccc1f876b28aa213c6a5420d9f063b946da8c93083e1a0408c825301523f9a050c16b0a0a0734ab380a118e23b24b068d091b2e09242f480a904e255d4427416b8a0a13441db85ed214504be1978fbc81e72494b5240a180121df47af8f5b023e3842031c06300de00d40508e731d223a0c0798e9d074613c4a14880510061f8c3f7812f1d7261444a1857902320cdc1ac8d6d055606f4c9883311cc25624757412f8f9e5e9c730812f1d5e209c0ed833703ca155c624412f9fee3122079ce8309a213fcbfe84372bda645cac083511cc205ec0de8eaf024e08c46b640a180c601bc01a800901e60a3421080a11cca3a341d184f531ee196440288030c7a1f8c3c7994d1abe04643c48801066e1a7c351812f1d12216c61d412f8cde584455540a1806a01bc031800901e60a3421082670afa13cc36189d1139a39bc32c8487041a1354c9895811ab60ecc08c80a1100261440b583a9074e1f7c3f4828705120a0c37d87eb0e9e1cd4aed818f028604ba106c4870cb213cc1068801023265346ad428d81e6099c73a857f1cc503ce0798e751d0a134427f97fd086e57b4c8b958106a2394c0bd81bd1d12049c1188d5e81e70cec36484f706ae107c2f6828d09aa1d8cac081f71d320ecc74a84870eba0aac30280f2851b13dcca6828d1d3239546b08399023261443f287df0f9e1fac2bc83590556395461e8ff72fca3a52146c4d109fe57b4b8a828c86af39dc26884ff2bda10dcc8b817b037a049c146c1cd301a0a3219dce631cce134427f97fd2bda10dcc8b958106a205ec72781bd1cd6049c1188d5a841b0e8c1ce8e4e80c701bc0318034831b0a14333984e82d7121c55890252c624392096cda31ef63d7c0968f14819f14f40f88444818b3c1c6c28f1b083a3c5a031d24500c6031468f8d271a2a0024ca68d3d019e331a062c0c5001205ac0b698f7031a6534661811f19690636210816f05320a14333984f0cee0f7a0b6c0091a46047c668416b8012340467e86770d32653465c40c59a120024ca683d880c749140b580c500c61354bd398d12b0258e40b6860304961b1c0c6816f31360e8c4028809121620eca78946d050a306c2f18dc8831b36e47da8c9707660a1408c81f10bc6028452a416d9e3e06347954063818a092c1068603067605bc00486c705a26194316828500c61c2c2ee816c86770024c5186c71f0e3ba47de994d090e0cec32c8db91f6a2a643b2853f03ca12a47dc420d818a3c7c79585ed001257fc0c6cf451b26033e33d8698818b3c547a98f5f2c7605bc06785ed101253c40628ed509aa5e9caac98d11ef6194c6d1867b143d03167af816f1e2a180c125946d018a0a142f4816dabfe306a0b5d24502da5e9c26a98d12b02092c0c6835d0f7a0e6c0b58c7f1f0264ec1ab418d873e06340b78807041a361420ec6770d3106360c68f271e4664ec631435db026118c0b78f491b2e38dc638416da48a05b21abd94d1b490636ca68d8682db107408f867709560d740b5816d02de386a0b6c24b105a1d243da8ed70e9a65346d28119031a02a463f416b8cb219dc08f841f039613dc243885702da05ac43a88730fc61fbcc709851312215e4aed98c9051e04541ab86fe86bb180412585eb0ee60d74ca68d870232213cc3898508bd73c5cc3f8ebc89570e7c231816f1e92653427b84471b2d118e41681cb29e23d2443d985c873f3c241cf8f06883b002412589a5329a107423184ab02de3e0c6da8681088d12ae125874903963e0a231d813289a3d6a20ecf271e2261fc76043df9a36330c34082850f850f6667c8d113026341c5538cba87373e0c7938c931c6e36d2062cf151ebe0e640b780c486c705bc1ce80bd2fe1083612589bd0e923c6a096c67b154d031603180bd8c3a242a037c12d018a00d403785050966073475d8ceb0c02141410682ab0a6e37a462384df0412091437c860d017a0d54137877920c508367408e5f039a3a3c20f86810d86141430497e50a6e14e47568c4709be120c331870728ee0edc106877f050235acbcd84ab03ca05940af82ca86bb1a042798752818b0e6c09680c508c6026c0b789830c020f644b9881a818b0e6c01a806f025a07341db85051096031437c860d018e14e44f8802d03522192062c09b0ae20edc282884b0c125b3c20380c7018a0d8c1ae859900520f7c545961f0a725f9424196d32e9605942f589850a0a5b3c0d496550b6e1074327830f0ed21dfa2f5ce3f023e3f5a1efc4cf2d7e53941ef45b1af0610321cdc03500de16c40e685050a6e0e6c26f45b1806a073403780350bd601dc2d845eb806a01bc2828539076e212c4ad89ce87cb06f41f2459994162192106c3b7039a182434598970a0a102c29c8407018a273c25083630e4a1664520975b041a20e2231cfbb2b1a3efa1ecce251c9a3364717839f82de26f2096c03500de04b41cf8e911d06107c32f86070a0a073429c8c490966120c4d785e72c323984434886701521dbc3f18ced088210f41228119068209846b683d91d5d0e7e096806f006a181c28281cd0a721e6c25989af09be1be406285b105a22a541cf865508c60a2cc4e81b918f9118e2f2951110d21dbc6198e19049206e4566942b0b0e0f662f583d8873f392cc4e8f7a825b) (q (ReplayFast.packedGroup 6 0x46412982570a2a14742c6914282e3015428882a108fe142c21b82311dbe29ec05481708463321c3778c8a831f006415080550a22090c12782310d861bbc34084ed0c0e17b412c8e99031e54ec674827108fe39fc12284850cce236408c896d0fca2004755876f0b5e16e4a3a825b03420c74190829b0a8509662768681050a092422386d71a45063e72e818f1d3108c600c82a10d920154288815504625ffca9d84352f5e09f413f847f2b663ca41c8856d06261752118c01905420154121829d0cf6196c2f6860709121444c8d823108fe13648bf424f8486015412786ef1926201c622424f992e32c41278c4884870a8402a85110a1610dc23f825904861b0c377868109da094c12b80a9301602541ec8e5c84af460428f917c8487142c21b83b70d92055453c96390c0e17b485185db048605c40548ed51cc2107c46c8765020e1f940f882570a7e42cc3b78ef91dfe1b54a1f417184a605c212cc0550a2211fc285966b04b21b0c377868109da31e462283d9a1d20cea12cc50b086e096463e8c5d189258e433d841f0eca1b1c1428a9903ca1c1c29f81f5095232b2150c055073e0a841d3ca9d0eb63e8a1cfc3d90dda1bbc6e842a180aa0a841ef829d0de20e9c7df42a180aa10e4285835f04a60c3c15086ed0dde13b47768f0085430154288835f2aca05a4285825308720e7c24486f105423c1428c80a922c90e7e75c8249073d0d8e76f8e911f0e0a14124855a86bf142c12983b70c0e1b2c2f789990b3e2784c0885db018e0d7c2c7998f0af6158216cc377082d0a8628580550a2211fc9f8429d9f7a0b6475c423184620a7462480a91cc10a76213828502de0d8a12cd6391e063ae47bd8cb128b602a4124828511b251dc2f48a550fbe3f640f294550be219bc3d785670616612442f418f884e553c054898d100a2024292876f0e9e18540c78271307e09642dd829d0542581a1efc6ed0dde3e7c75b868109da2a8a1eccdd50de2374a1cfcf031fc63ae49e2828514350d267de82d99ef6637ca7188d8849f109c272816f0cf6116425a41078d8e3c0c54c8ed48033015428880190c0e041c1e5800908c1041e2f797ff075a1b2c285824f05b2604406385450cd60d242f9859b0b325d7c083433b850a06820f3d59511b1006600c805503ce002419d8607073e0f643768d1c87b30f643768edc87b31804361839d0dda32241e58dab2fea3e521cfc6ed1f09079e004805500320cec0f386ed073e36da0f3c4ed0d021bb40f3839f8dda13b4340839f1cbe513467a439faa9e0d46a62818883cf34942238e9a80330154288815506a2002420180192a765ebc13f95b309b6637200cc0191f4636b47c38c8b1dbe079c2f3839d015221a431e87cf0ede0f3419b882707be3e5a00cc05507c60064272839f074e57a433088612baa1ffcb7c8e6080333a747df8c971dd209240f383d900310f8e28883091baa36e460d8d810bd202a4aa795d5100a19743e78dc90dc6585a1efc1f110b6601c12c43d983ca07c40ed8fb4874f3aec6598285049205bc18594f52ded08c61188c96873f32cc4b78c5c86a3015419dc0090a160c3c12984b30c0e002428583b70a22559419d979b049e064c2ea433b8a220edc28583510012559427097172e2a0cecc1c439b889e117494d4363b09e5bda1aed1d9253a4efc1abd3ad12aa4e5a1a8c04b00a228f219dc63903921dd435f432f9efa3f8420f86851d7637547be86c7050a0cba198c3311baa368cc598dce86631f8c46c8e831ee23ddc3428736865f199c31342e99a4e3ee41048e3085a31d1c6d6428d817202ecc12991b004e009403c80770c2e1814c0b85a885134c8c96c818322b10a1e9979863248d0a0e923932f030e457a133d15d2fbe4c9a129c6072d0e2664533423181523ba20c6c8690319088612283a30d8a0884312862b284a6172110c3a30d8a53cc2be88050c465112106c209203d079eaf493c518b90636b0c8da282db21ac33095df0b561f22067c667019d03ce2f783e280ab0154031806f006a0634079816d1d2103ce01a806f00c601540c680f31876394c2f68607323658341388e75015217a43618505039a65343cd853919c2357c26896310c02091408c8e85307e3f9c1ce9698831b14140e6956682db39847418c4900123ae46768245329a35b4b06811904e26144c8e983e81e700d4037806300aa14141f481cd0012559c2f686072c1a6534409879b0a72646c079827d11ee0e4cbc084d1090658c4428813f02da06340f380a9041a358473b8119062644420f3cc3d18723014279839d0cb20464400418d9cfe31146b48e9901520464279911a82db237472a8e51139239746ac84f30232492411092570a820ba4758405580c601bc02a8034817b0924c1f876b0ffe515443840a1873a02f40f34055814214140e680092ace17b4303960d329a14e4c8d8271090658c40c6963900aa10840b6986f100a200c3b787e308820464c438c1a80ab58e40b78da31daa3dec7a9828500aa109c33d984e831b65340048253031a19dc34c820d181a35cc1188cbc831b05ac6438d1b04623b6a0b5c42102de1a04421816b031a18046614253841a3b1c6378d07046317a41b1420d89e60c4c065416d80120b420b5c16f12e50286050816b0d8e14140e680092ace181cb06994d0a72299c138963102da) (ReplayFast.packedGroup 6 0x4ba20f4c6951ce5079e2a383d082ff30146058c1702e6300a047c08f02fd06de1f983ed2389063e881818f23710686426911f030e49d20bfd48b13ae04ec0bf4197893e1274040418f830e46520c6c18721fd05c6483933682db5ce482b416b8306459a09bd2bd23664ccc3949334825b47641ab929c82330dc45e64115a662061c8b0411187061c4a083c129024e58c409b40e1a7e2115494f40cf830a493a062c1f10bc6098205fc50f155d028e333841f2ff5018e34287308033028c00c8062815353d4adc40a38152028c00480bf1d1a028c00480a9017e36a47a781190a223e8423f80c5019e0fd47c140cf8762134c088954524c618e42918197243d031600c80a3015202fc0048fa11b521b0c7a782311e363b6c1cc85e929c251dc12487cb1f2661e4bf28f98817f028c0048019015202fc0678f1f018a3992067c5110dde36b47a98a7b2dfa3e1a05fc0a30012144423f81150152006405f86ef1e3d02fe051800901521bbc7a98e9104621b1c76f839905a217a4a7082492fca1f2cc3c8f9c8153028c05f80a9019e03840048db5084e374c340857c81c3028c06780a90012015405f8d9f01c200246be8ce71b8e5f946e5885d182d033e02a80a90dde35b46d181731aad02a6051800900aa02fc2758511003202a4287847f019e591c083828506921a040968f5b0ce231e2096c48521d20682083ce7f02da3a62067c4eb091219ec87490ed0dde05c419d812c8153028c0048055017e02a407097e502d6236420f87e50f9e063408386c30d021bbc77a8c591cba0a14067418d99ce53840fa41079df2398429e810682d7002405886c30bfe1bbc73f8ed118f23db412494e10fa21c5a054c0a300120154288847f017e02a408a818d11b21f943e7816b1df65384654416b91b21f943ea87cf0dde05ac77f418d9ee61bbc7bb40a98146002402a80bf09d61a141ac80a901c2063453c859d088e220a0c6c68509d60d640548009031a39fc3778e82831b1a142758359015200240c68f7b088e34420c6c68509d60d64054853f050a06343778c7d1a2a17a40db418d9daa111c67840e18146002402a851108fe045205fc01900aa144407084b10a1e3c64051800908fe02fc0c690e90d8a00240c7867b0dde3c5434c8e72831f3d147888e6f0d020cea070c0a300120154288801908fe02fc0c780e100be143c7848f271cce43b48748a98831f00240c6cd930dde363a070c05501460024288847f01c2045626983b12a8a18e40cb940c82235c5409384332879038600c8055014600240708ec50dde3b02070c0190146015400480bf01c223643f4879502221bbc33d841f1ce61b1c1428a990e0e4f6c29f8f3b03ca12a47a0411191b21f7c4378f450d0213b4b0e8d0081c3002478a86ef1e2102fe242844c814b214ca1440a380aa02fc0518dab0dda36b2051c0bf003201540518dd51b2202941cf87fb1b9a0d6427686811b4251643f788752c3a3312052c019017e028c6c880551afe37542ff84ed073e3064a7087cb0fa6550c1fe87231b99028e02a86ed0032015405f818d073e015407085ef1b46028cb0c8c1a8147219c3f188690ede21b46b6898f1326368c20f865f23525b6408a8111066e209c6e485df06720cfc0c782711836331c12495d704be02940f681e90146506a0c7d06f0b0e0cc20c6c019017e0154376818f00aa360460d94e10f9e06320c7c05501c31bb46c940bf80aa02fc1d380bf00aa0f7c07080bf031d06de1cc84110d8e180c125992d2e3a1f2c40894510306149a0c7c0551fc6063c35087cd11b21fa43ca88fb1c99063e02a8fe30912196c33d87cd11b21f9c42c86a705c63932070c0bf00aa1f3446c87e310ce57a421c40bf8032015428880e1031e02fca3f8e8f1a3a111c3418e24817f02fc070418f8032015407086ed09da1a040c781b7088e079c68982e70151079e02a866d06aa02a468941b780aa13b434081e705560d640db41e78cda0d540dbc0a91d01063e00c805501c21bb427686811ce2111c68140e181c23a441428fa30cc206e464541719d063a740b6c4852df9038600c805501c205b475d86930ad2181491985930cda0f2c167958f1fb60c3c65981f126f24e04379838110fe1efc2c5822d04565f120b6cfe10a7e0cba070c05501c205c40b68c7d0bce01b468a416d850a19843608485083e23643b287e30fce0794433816d03b6545c3428fd482e318141e580b103ce09da070ce8311b21f8c43395e9189102fe3768054814b06dc20a8275017e0294070416baa86538465640a991b21f84a2c401980aa00640b880a914fe36b2054c055031e090c37784ed015236d46cf816b1ad102a6288850b06be094c23f844b1afa02a48c0424380aa063c2888dd31ada12241248243061236e4213816f111e5bdc3f688031012592c3f194f106aa0c2c310824f1b020eb46d1957f087a5a1cbcc424f849202a42f4944884870a8402a8dd30bda181c0c78d6d049212244ca86c90a220edc285835f04a6256c23f8da31b021a240548dc9317a460428e9143038a0c842168610831f305c3778c1a82e3006402a818f046205c412186ef1f0613a47468285049205bc18587b5298a57e47a7424384623a447c38363050a09240b7830b09663d4cc7287b482e3015411882a10a22142c21b847f02e21bbc76d8f4f0152))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac1138009064a00644bb8267015e069cb8a86c9035254eccb081070daa03f4518847103cd099ea72976301f902be00c8227001225dc0238195034e06acb8a8141035211e4bb194e5019a02bc14e851926264c7c995833924f1089e19382ed008e5f04189827f04fa09c40d381ab032a05a400c827b2e2a099c29c84970936289450782630eee008400f8227164e0d2cbe88a57065e092441f8aab0f6616a43b78913307e1a84510432f924623c408f8930864f0bb402397c1062609fc13e81a70356065400c8327130e099c03f832f2a4a136c4578196865f0cbc08c8bcd092a659c50c869d03710cbe21c8119082a30a2193d715008d0bb6023819508950a0e066884114be01c445c84f884f71264a92417f801e5492083c90312220a0c52e8955123102be28e8525126d011e02380af2d0e00640cf8313036216dc08383e92c6218cc34784a52a4e03f421a40af808e0c6c0238019015e140c0d9804d141d02be023817f304a0c4c00c89490b6e519c05781b2841b241428f852513b105fe023827f04e20c4c13d800928ea43dc4bb94f9064e16dcad983d502e20ebc29288bf02fe0bb446f8dcb1986354c28c8683048a0832193d6310ba909ee0238313003209ec171c9bb133909ee023831300320ff44dd8948808f006402382e304f50bb637780b11aae05cc6b642e3838a07340d1819b062a1294152c309146227b214dce4d1c961bc471d420f895e11e20f9c1f3041d0a362e490a684f70a3400c80470892067c0cd831505364efc152822f0e3e4eb4975929d26fa45a42b1814501ea04c412a827a854b0a340238315277e066c0cf812c853f181c4e986148537011c0cd819f03460a340e481c5039a185c1e896270c2e173c2f7861507ba18141c889fb065e256428c8434851b006402381cd1375085655d8bcc80f7085403d8d3a842b1bbc3788d3e840b327c3758c9c83bf173ca5d407b8dda34f2023c01900f6011c2258009322e18cc08388a92d0e06cc09c8181146214dc25741818a6a29d44bb4047864a011c187813b8bda037e30a86170c0a6572023c07b064a006422481df146258c422586c90bda002436a82050a22556430a960d051a172c3028617120a037c1a6834704be29441148047052e060409d84692f9e06b4475865106965d9446e82150b5a10940a7855f0ea20df41bb8721013e4bb4b208814842b2944150821483030d1c0a08180852f11c44764181808e08a44828297309a594419388f3053e16b4212875106ee1ccc14d91f5030249ba14fd11d05a6277c39d87390f521f14176977524320a7c9834297808e08a448288dd052e16b4212875111f21ccc14dc2d302690a5e46e911d26822792102c44b0012077c5188019040a04e425742158ef625fc1328726840b112c0ef963100f606ccb43834714a200242f680190c2a173cb0689050c0a52ec28c8bcd023228741718a4c83bf01ec29c844b00f60024049c0fd12ed01ee19280190a0601ec0ef800f012658c445497632b8e02d4012820e812706c40d780190a06142428681df08d62114192800f146201ec22586c9322e56040fb89ed2c625d8cae3813f303a0a1c45480b52b66024c1028229004e1814b9985a92c7a0b9c167889f030215543508a43101a49542a7922c83e7165c10b41df80f60c940ef96ad061d077e03d80190a06063ea06897681ab060c8bf407b803214342818509064a27ac03d846d08d6119406a8fdf08821b2436a865103be1c2410b40d58032140c4f5807b08ca11b4b188a31036206bc19284450daa03541a6834704be1154482852512ed03563648a450ca20a5cbb180b480f7111430b807b32ba181401d407b8c2e11140d8844f019a06bc00c850d0a06142427180d5179a046403d834d02820d1c12f84550d460b8c0c7829b0aee47e203dcbcd0232196c24a85830bda043c30a85f70c0a287433b899f10ee21d443994ed0f1e530ca168a69054a07cc03d82e31bc1035622781b1035e0064224854301aa149429183d90e8210cc10a4455a23a25543bd41ff979a046450c849513d207fccb3444f836206bc00c850308920ff422585ed0c2a185c302995d12ee0fe406a844d8a4a148c0c092f481ab150c06d851f0d46275406a444b861e0c92222c0190883140c4dd4435979a27a450e443392aa4aaa20ec91f08f509eec50827a882b0b8c5e643fd8252049c03a978887eb269c92c414b8296053c4c0414ba65e052c90f43e98d1a041a173c2e725c5045608a924887c719e472343df844608a410e936087b3455496b8183263d0f464a6958684b308a412c4371a9525eaa1b1c87d2682534c420435fa2e6061c92b4357a9124c3c10d930286931a34284991308560cfe0d3847a8677297c28b923f030e455a19cc955236d097e12f913686635e7423e41e78aea119c0f3836a865f47b495993a3277625549ec43098c6618e423d40cfa2d2033c97542e7a4e246ac96c895525a104465e682eb14b2296c08842d188e220d2167d1bb262e49f4997895526450a864fa88fc853b49fc9929331263225548de429b830e0604898425f84be442c0c1920084bf061c0c0912684b3087489e425784ae4d4c1bf934284af0e0c1be934484874bc40c09258846343f48c7818723610856967818322a107b610b8215004a01dc064414782a2051a0b5d33902d6) (ReplayFast.packedGroup 6 0x1c3c17182b681cf41c4849400b81ce063c00185470a920b3c11382d9093227c405d81931ff2409c87890db21a6064480580d900150b6607382cf044e18fc31b83190d6d0b3e16782d900120b8e001833701ce174c2e183e10c6e18fc35b86b309be058408d85590b4228aa16cc0e704ae0a9e31b863f054d002e1be800b2075039e07382cf89320586288805481cf063c288863f0c9618dc35986b704820adc0738161138211dc02a42b7831e14e2158c00909bd08661e18614831f1444281805481a718fc31b9769306a1ada05dd04b1ff2061481340af835e022603782b70111024606980ba8113006404481ab012226ec03781bd015d05965e682eb06e5024601a847f00de1752044c1ab043201bc4ce808901d25f0c0af818e81130864b4381ab00de2674096808902ca17bc4bb80df0121059610c806f0356115c4ce409181225032096c01d02c90246224806f133a00640de8091146a52441588959025a294a15bc6c90d96136c85e4283946212b210ac21505061bc43768af085072be43778ae88433086418b828300de00640de84a50356252496e82d9056e0b3c51a98cb0bae138216cc06f00320a0c10c81ab062e4b7416382952e960b3e0b586a30baa2f3210cc06f059e25241418019037a129427084db0bde0ec41f08a3504310b3e141806f306a0c92141c06f003206f425285b72f1a60e2002c283000a5cc41ff4283ae62089a102c20520a2051481542058286053c817416580ce048a037c957062a01ba090c6ed091502ee1f782d880df01bc2e685c52a2501be0b281ab003202ec15a830d062601bc00c81bd05061944ad5860513761a42037c313003202ec15a830d037a0484a06806f0a1208120b2c1ab00320c340b285c50b9a1b2c26e9067209a060cc8d8ffa82cb0c4c0b2425f8c163ad20b2c01901760ad418684e102ca00640de8121281905960378bcd1432279c286996713d205c432a83ab1e6504860af8a31292212b205dc3130176097c16782e307b6185430285cd0c2e54ec1eb968700320c340d7831101be26ec1df8019006a143c34884bd0f0211fc02b966f028223140b8812102c90b8e19c8018859f0c9c05dc31304be02ec0d585ef2d0e006418889670b9e0f7430b86150c0a5e2c165864f09960b3a05dc0bb00320c3417142cf80320c340d78311045e0b3c1738525179a27a45014339861a1382171d763281a05e212fc2e3035e06c40d583110626097c00c830d09b5097e00c8509006a0d341a38617120a08bc292845504bd08be11789352b0d0cbe3778a10864f0064186978c840b2f3450c9967040a2a9437585e70caa280ca9f429b85361bb43778e4885db15c474042e3835622a216fc18322a509e63d3878504f10a5e3788eb8850712f426d42678dda3d0a12bd6e320ad089eb739064843317540bc420383ce1a8c9e041e78d421a7c9de41a18b6e12fcc1c4147a5f2035606a9358826f2a34782412f8c2a185c30285a8811311fc0444121889a0fe207bc147153e248499640938a8e1b2c1db9624811f0c6c18985b6808f064423d4019808e0c640238019062e5e1c30b4019826e14e402380f70242006404781370126069c0048219062260e2083c12f1d3903de00c808f008e041c07b81e6820f023c00c813703420fa400481068343023c02381e7008e057418183173241023e09b8539003204dc02381a129ca019480b868d04060d2404742038012069c10c41a180320684023820306e2276c049c13701250866346841c84070c444ce41ffa642147c98f4137835604da0f3c3110b6d04de0d1813682e301ec5528bcc826f04dc0d085b70622011a09bc1a3026d059643e82570c260d5c20b851f269a0fbc8dc4137826e00240d080190a060c3c17141378032140c023813702ca571c1814137835e011c1888019026e140c05786330c7211f400c81370a06011c0d08509133a13642fa850d202e0c5c05a8027026904de0d0968700321434281850909c61124187899d09ba0f5c0b881ff0baa1494235813683435ba402341878cfa0f8a09dc68d0cd206fc00786b6826b185c30a838d0c0a0daa083c9bb115103deb558128815f54e436d86dd09b2171ca5d4071839207144e08616808f011c00c81950356089c057807104fa09fc18985390d36125c24d826280e302bc11385ed008e06ac0ca80f7291607cc03840f789a214da038c227008e065419281ab015e559cc0685ed20fa00640d3971500121b240d4948b0aea01c429c8a3108e2079c36a853680e300642248511118a0334ab381410bda1b343bb847914ae605cb9982030c2e292446e85830432041c0e087510eaa1d5c3ac87210e661c443c288370dee1bd409d807104f203dc47c897c81ef04d407b811f0cb2196c6ae40f78d8604c409a80f701f2047c24682aa80e30a0c03881a109ea5dbc886413b918a24dcbc8835e820f237446280cd02820a749a082a106c640344af40af808e089cb8a8195015e04ec18989872902525c3b383af0986522a057c0470356089c0048195015e0c4c03f8976815f006402381ab034e089cb8a8009035206541928977015e014413382ed064e05f44fb81871462041c23885ed0d921b5426196bd096e1d7c1d78607052d061e0668141065e0cec28e852305be061c8c0432f81b6145414e432789b2041a176c047032a)) (q (ReplayFast.packedGroup 6 0x1c2a3854500ba571c09990f502ca04ec86d8003024a0444100834108220f145ca83271ff1049603c80070a8e151402e95c7026643d40b28125022204ea092c007000615145c3834117a9044603c811081a701740018337111200140698079000e151c2a2805d2b8e04cc87a8165024a044409d40d380ba001403c80072b8e04cc87a85470a8a000c1c09763066e18fc32586450c6e3dcc7b6979f0b12226c14c800714d6017483283951752034c15e82228267001cc5441258a8a151cb83411180ba001c03790b8800b017403c80070a8e151400296f102c90016002805d21e9001603c800700ba5bc417385470a8a152483290e721b60e540a880052f060e34a6b84492d525d74848821b0221001602e8079000e2f34175906521ce05441ca863f0c9604947a5847d000a2072092c079000e2f34175805d20ca439c0a890d3072a151c7b181a506b200140dd841880f362d403c8119800e172c2e198b90c29034e02e83ff2cae089a03cc53b00bb001c02e806b14890176c5a80d3312601e402e80072d520e3408c831b21bd046631f864b0249034e069807900ba001c31f864b08fe5cdc1c597310901034e069813331260174003864d064660cc16583212e7a0e7c08c41338b8618dc4ab86db0266255c02e825702aa001c3684133b12601e402e85cb0b865a1c4d6860f000e18fc32598b90dca437c092c4770069046e00398a68233001c326983305925cf408c4079b16a624c18d9893000e170c31b81250db65aa403e807931720174b76813302365f0c0b682188267001cbc688a50c690496c4980073172017403783212dda18d208dc05d2dbe167c4a2405d80ba170c2e58007312662e4307405d80ba034e2e1863712ae1b6a02ec1cd01a6046c02e85cb0c9a15142e1854b31265f8c09282c70c1e001c099807d0251049608d989301d20574be1411b823606ac29c411b80ba22942e5864d0a8a170c2a598932fc60b34092860f000e04cc03e811a824b193416680072e7a2cdc59e8b3502e62d2208dc23f000e0c0a02ec05d01a7167c005405d800e0174c4980e92f8601f4522405d8c9a624cc19831d0325002e29c84ff09bd001e0038003066e22240df804b00ba10240058125118e22d4458841121b5001e003805d0a5e070a02ec1bf0236014402680070016000c19b88bd00ba070c295888901a5070e0df800b118e002446d86ed02a9049624c8124837f06fc003863f0c6e0874c4988e90d6906fe31f86370d6e18fc31b86b3000e16945154125800e002c29689a10385039e84c909104ca402a003c0e7037e0904326856b000e019c00e8125037e594c120800701ce002c1054007837e18fc31b82410d6a001c1c980e7059e4114b2982d9040a057c4e3420580060cdc444973d138a081216cc2cf037e090407385c30016000c19b85d32ca60ce4b618a332e7a0b645a14339859e18dc07385c32f650b6682b8525215d0b3e0df863f0c6e090435a80070726128c4e34241862e06fa111c0030072419448490a4840b000c2a28d99320235da0dfc5c30b96184407397bd000d039e073800712a606fa0e1c5d30c96131415d90f0837f039c0e1800b138a06fa0e1c0070386128416740d38006151406941c381ce4264003800f20ca172c2e186110006151c2a489f121a60dd40248395001600e435890a5029e25a20c9c2cb061d039e003800f0c7e18dc111815f322a5da4091802301ce54c4120800700060cdc2e9864b0b8614a42668192801f126400740e78446001cb1882c3322a039c0af9731040a0234bb4800b0c7e151c2a4863713e25c240e1824192f6129a0e1c5470a9227c400180390ba6192c2888529134213340e182bb20d1088e31f863704461ad47218240859f002c00185450946034c4e342a792ba2b7410889be8483088c32682cb1419088e4b28006843b1ac4c5a4007800e623210dc21f043a424a10cc003066e174c2e183e11fe62e02003c2d9000e000c19b821911125bc400581be8433001c10c800904365e3486f421b8622002c46381bf0b3e4334077833a84331a4cc49831d2dda0ce20dfc0030a8a64645d140d3919622ec1a088b0800f18fc31b86b705b254dc28882410b860a9c0df853b0a72001c173821900060cdc2e983e1059e002c01c863f0a8e152426f84fb097e5e0c24881c304461a4c00382e700065b34069821b20fe404cb8f904084830904a9b433b80161a4c00190b50fea4062120c24131260c0407485c30b962a1cc6043398006415c85a90192e3e411a111d5d32dfd039e0739071044641ca003c2e700161a4c001906120be001c80742e780060df41bf90d8859f408cb95421980161a4c00183950a82418482f8007800e3faa069c00b0d26000c7f6908f211a001c80a400b81a60064326800b05f250e431f86370d6a04b4446400b81a60b3c005800f0c7e18dc18f88e70d6904ee87890db0a364192069c01901a618fc31b900281a70b9c16786b10016000c19b85d30b8608641f083390276003c27080d312190ce616782e702be0e4c00584a684330b3c0af83930c7e172c2e18637025a0862193d61f08110b9e16786b10b9619342e18019059660cc30a42e38c7e192c26b42d985f25ba2167c63f2ba60062158c4ed09de28da005c5110016126402a419387c20ac2005c18f0a62002c31f86370d6e) (q (ReplayFast.packedGroup 6 0x8f600d8065016908062f78607040254ea0fec0e90b361fecbd383b3099e08f412e838901d2166c1d997a70ff6133c11e825d0a56144401097ff06725e1402a8339025a014402582bb117607f445a425d801614e4bff818f1176233c46188b51402238a11ec0e90b360ecc3fd8483093214bc29489e102c208de26797a7299a03a42cd85830ff60b8c11c81d5046e22f446788b511c618bc12e423996c62f945dc8b9b136a2f7211bc8db117a233c46588bb116a1974175400b801614ea0fec09f0f5a10ec8f540e981d20e2430b835303fa03cc033806900d6633a074c61706a607f4079853b094612840748069319d03a630b81fd0a7612841a980f30bde0f7407489cf046e5f241a780272a6107f60fe86bb06020c8a0fec5ef0c1e185c25184a10c3209f411c8021003e04b4c67967d069e076c0fe8313154108e625084a30c2e17bc307823d0d5e633cb3e861905f2008400f82392f250c8e30b85ef0c1e0c8cbd386bb001608f40358021003e633c17c967d10920d3a191c3232aa90d5e007883c86930e4c411808086870adc2994339809a54ba0bcc3430d9a05e401a834908060ce46cc81bd0d1a1ad435b85a70b36003c07f82c486930ce417c8d9886873d9c19c994d1b310ce614c833886771a340fd433980322e8a0fad47503e90cce21583bd29750ca614c8018864f0c9c288805516fd0c9e1948edd064e3b62194ced900123b6c3778ede864f1bb476f430980de0b4203bd55909aa56ac33783b33046185c30297850722009c2d4807701690c0e268991685d714fc34288cd10c50b9e1738b5d02e62e92173c2e702e62cd4c6d8afe85cf2cf4c6d8b06814b0a1405242e396660b8c59486ed0dde2cc40048b2e85c72c7458d8b1f2d16262457d42d99d6e1bbc75d42d18346063c05796a100320be40d58325304a13844a442cf8a0a426a15fc1bd0d1a0be4ae986b5093e160212bc4970936271a120c529056d08fe30b9781064907560ea8593056e1284251861883ab0adc25184a1138e186424c85291ace160c2c085cf12b6058411f824104ae2e7c5b68b5703aa2c22110c5ff04410abe1578d3c856f0adc00584d1057e2f1c5ac8b6f023e00245e142c1b29a006215fc00b09aa0adc15f8009057a108483d815d0afa1ee215fcb7b1716291c83d8b9d0e8a1e5c5ef8bbb0a7e17ecaf88631100905960b28b66857b2dac5aa811f17510ade00c994d00150abe68a8acf19d90a865a9880b16d10386564839b01c109ee0b98c3284bf2eec5b28b9d07d62f7a12bc85710ee21cca76870310c60936a8b8bd284832e3c5c68b53313a2da211fcbbb175a2d94113d89d16f5088e34681bd0d6e0ab40fd40018002097a044c001011102be00080ae843b000416841058002041210dc00111590866000878081e30004078420b80020f4a102c0010769080e000882881ff000407f42018002607a0fdc001265107de00083b883e70004a3741e780020b020e1c0012f5d042e000810a837f000415741bb80020afa0d2c0010665064600087c6830f00042ed415180021942073c68d07c9002e00584cf056e039c5e284cf17422dbc32f8b5913122c2a073c2b701ce2f945d581870a722f945f08677175610840a8418788421e5c29c8bb90d020546282857d1735039e15b818702a214e421081910dd6140c0738505032715f45cc419189c6197c2828b9d285253144359563162d05460a88bac830f0adc0058539030e064422185030842197c2718505152e15f45b48b5316422e5414598f12c3906465bd85ef08865ac45ec88ff16662f7c2ef824b0bfa140c3628bbb0a0a245c5ce418789c62eb45b585ef08865ac45d28b23174e14f42ef86010cfe267c43b89710a0a2e320c2cacb19b905fe0de81fb155505b632a865f1ef505965a8811f170d057633b868316c102860b780a082ab009c01683bb10c905463758ba882775f3430b41338bce17945814125849a1e445cb412183ce080c9f9411b8cba372208cd5691fc104460b7882081cf19dc3408bb681270edca01840b13a610c42e8809281a718ec4db4093812616c205dd49703e5025e27182a0812b09ec0bf408d8cca2a0a002c49d000901e633b818680bb198c3c94047839a2852003c9871339001618480968007198c3bf4001b16a01740008003000a058c003811b31720e4c23781f7000a01740038171033e039a001c04700060cdc02e8888808f01748738005000600e402390f500f25c6cb988299011a40ec02286a5214a0c8cc49407980ba01e47fc90e70006409c21d90f5000e1a7cc05404780ba439c0008005000e170c02390272e365cc4370815512ee048431f864b05c611ea023c05d00f23fe400180bb00ba439c001843b00f23fe400280070c7e192c7658b7d012a061485c904b00de011a000c001316902ee1e290da80030174001833702322224288800500ba000c873837f00f23fe486d83c501b2106c3ec87d70f761c6405d80012ef2409c04396ef209502ee02e80790006439c1bf8005007202ecb3c971b01f640ecbe590b9322a0b0c8528225210102ee02e90e70006409c05d843b029a017431b80070a8e1514c8b85111d9e3b347688ed30cae177ca88886929da034c1aa988902a9034e02e90e7000a000c8698329068606440d24079ac4e001602e800500060cdc069888900f2) (ReplayFast.packedGroup 6 0x3b4c0bc86ed1da9074e00c8b7c802f005c30281d284c71bac76a425d8102185c29d827f04fa012a11acc23023e31e20f1c1d50f35040e11a81e302063d7a11acf5f03c63d7437e80530a2201545d041e385822e82081c3af1eb9029621584fb0b9e133200fc49b092e00bc00f86052b56663c13984990c2e00ec2c180a503c6040c2c241e397161bac5c441938dd62dea081cfb10dd62f62052cbd5170e3ec45f0409d8936125c01785012a76098c136401f803e029424d8497005e09cc24c81cd148e01e404e84210afa0a84a9d8263067902765b7817316b1007e0528499003e16143758a46803f10ac27d825d0936125c01784992c1a653426886e9322e5604bfe84c50c6618ecb82969706d6176404e82350902078c081801e814b126c24b802f09322f6c5bb8be30a7e17e433f8275170e029427d81932c1a653426886e917322d24ac0816907320a145ea8b130bc224020c9c49917c22ddc139865f09322d844c48b12814b12645f1867f04ea14fc5bb849b092e00bc1398bc30842073405284df0f36064a052d60d329a2e645a484f5014909d624c8be30936125c0178273164e54ec5e195eb173109ce5d684990579098e017960c81af28ec99280d7228d06260c487a68037006c191425d8036097212bc01b0691090600d824084a3006c1a1421580360cca107c01b057d07ce00d825683ab006c0ea41d380361c120d0c01b056d055600d81548187006c06140e78036039a0cbc01b032d062e00d856c825b006c21640e180360d9205bc01b05e1025600d89408113006c3d1408180360e22035c01b111901a600d88e880cf006c2c0406580360ef2023c01b008d017e00d861880a3006cc10404f8036281a026c01b13f9012e00d89ce805f006c4e3401f803600ba00ec081003700740e6801a803b006c026801d00960c7c0328095003d012e13986cd042a01ac177801b003a0c6c00c82f900ce0144027804b009a01a4070805f1522251c05b8089021101ae177801b003a006417c806700d61dd202fc2ef00360c6c00c82f900ce09cc366804f00961374bff805f0212253a034c04f009601341ae40678d1a5c04096864f0591019613986cd0429007e177801b0032007c034806b025a1dd406986bb03160b2a00ec1a3003701940338069003601ac00e8262816f01440258607076e103a00ec01d0a220bbc02a801d003605a413980510ab22c9c05b8a2114da26e42f2865f03a627e2044c2b10069007604482730dd600745e68a13006902de13986eb0113022400d81f3140a09cc0d08a2f0bca05a405b8af10caa54fc4b140b784e622bc4e18a91313a29f2044c1f3034228bc17780b71582006c028804d097e0224284850b0cda2a44527837315c507ce032806700d2006c035826283435ffc52780b71582006c0b481a1155a56dca62886b04e624c4b0c8a7c83430ec400d80b72ffe293c0d09479152209cc5028a7d313a270a0d0cac1097e083c54884eb06cd02de28882ef00aa014c5788a7d138605cc502401d8dda09ca00dc27305de0144025804d0366063c044866d156a0bbc13986cd009a012c0d9818f00ce007400d8065034202dc0f984dd04e907ce177804b009a06cc0d082d1031e0224139850b0a1201541898d6714461bb413989c3149e258c1ca8a0483430bbc026804b0366019c032806900d65ffc09682a703e663040d041f385de012c02681b3031e5ffc15385092fb2022403380650036007c18882510d7602d40f98a6f2cf90a9e177812d009a012c0d9818f0112006413986cd0a1e136c346899d001e574a13ac1231151083e0338051009a01ac28488af041d09ce02883ab0d260024336888b13fe257456e824b12520ee414c89bf073641ac1538af92fd20e7c3e0827504e61ecc0a282f329da1e9c3ce87fd10a90eae1da83ab15f10ee600c82ee876b0b0417743b38dde20aa1d7c6ed02f10eae4df89ff023e2ba21cfc9ff03d62b72180c5e1060108fe0a2823e8737257456e8209137d0e5612586c10d0e08241fb95be86ff13c4213845e86e70d64208940486e34a9c1f9919e86cf2b04224806700a2012c03584a714e229f21afc35f27650bbe1b388db00120bba1b3c8e308520734451804b06ce01340d9816900a2103445a88e311560bbc171805305d613dc45e436786e2140c28288bd116a238c028837306ce233a1b9c8a311c626d444b4371918e1bb447143678cda1bac46a43638d0e1e721afd1cd07de4ee20fbc16f32f100860108027005600b412881f6867300641714323837a27f40a8430f86de59bc359430188420e74ac542eb85161a0c1b3425f80322d2212ec49b092e1862111c00f044507de36485ed03ed01062f28040847f087c1698b38847b5d8c007945e846f28d400785b2821b114c289810c83fb003cbca4189845a1ff2085c10b2cc9055ebe7846902a1049609291d527aa0fbc9e74125824a473c1f691d0824b0fcc47240e9914e468a04cc16f01320624312862f298a5f742de85b5330103063418189298a5f742de85b50f6e186a029c5032fb5002e07485a70b4a002c24c87970a060ce4029400b83fa03a42d285a70b361fecbd3840302c2002c24184a30d521ab4100823d00a60f0cad195ab057608dc171982301820644140823f061e055c87087b329e253b443d812504bd002e11e80530015)))) (q (q (ReplayFast.packedGroup 6 0x3aeca8b8eae83af15cc5bd418388620cd2039c5830b265a3a025c313063609fc13e804b030601cc48d40f18c7608ca067c6c70e7901060b78040812750c40494071863601c204cc4e90131030627480c080e7049c18b831b04fe09f4025818300e607b420189db076203c406786bb0b360de400040cf82be16cc06740738636060c13f827d0096049c00481d70362087428584dd08061fec2f781c3075a1b3cabf807306d9087600c831b04fe09f40258127001208743fd8035010e0b8c11c81310dda089c5d6421d863609fc13e804b1236060a0ebc31b00fe006418d827f04fa012c0534183862609fc13e818306360c5c025812703ae057c2d980cf2c61075e13e8313063609fc025800703ae029a0f6c2c50b362a820ebc31b267614949f441838636503413f827d0096049c01a404b8096059e0d0853a824f0c5c13e827f032e1aec03397a32f4a1a341078403030614340938166830704e4a92414f8bde0f72098cb6516b61bb45b141198032043652580a680c30184377826681eb0b64376829681bb0a6c71c82fd1c75033e41380ce81b31bbc4bb40d582323f72034c0690a61033e162812300525f8c0bc4037ad0e067c4a48019006e4b0c06782b925c6053c16192c922660c4c0d8828925fa095428e855e806f067c4a483110362067c0d680d901aa00dc35e8247021a264206cc0cf033e298c07f815f006e03640c18471155103660cf80cf035a091c01b982d01b211740d8899081b31af44a4823704d60df41f38039028a03d40228a6301fe03748a288c101b20c9c11f846d04da26440eb971081bb0df401c814501ea01144a480dd131608fc39c826d03ae5e4201bc19f305a04c401b4183a69e060c8ba41318a2201542e38131033e033c4a48019056a06f40d885c114c614cc10e8406806f067cc1680370263067c0d68247028a03d4067894900320b0c131829903621444531853300aa03fc224868f02621cec0f6826d05a65b5a01bc19f305a067c4a480cf003206b4161824704c60514112819f019e252400c82c304c600dc0d6824701ea011415a81bd036261142888a6300aa112409887390e661af4299815f043a048c015984d147e536cb3b827283af08940eb826284e703748a2426d85be4c5a135d347030645c2131d30b0306452a123d121030649f2116c68d001e1ada0f7c00f2bc1069636584c70c820692067c553019d06660d080a682f30a54163417584761574bdc4005890200141b540a796b62dc405381790cbe2624586414d8c0e5c5c1e5981082271424058c1cd003e0942055c1d50a6d029e4cb8bce801b2f640068bc6810f2eec03bc07717721bac5db86ed176202040ea80870b260972043c07717721bac5db86ed176202040ea8bb5010e13fc29b408780ee2ee43758bb70dda2ec4043800b064e2ebc15d8b9f0bf219fc3a9408780160c9c5dc808103aa14dc27184fd173e40745d74077977600240cc8bb680c33d143788f46801b0064158800d0a9a12c403b8a47001600245f284db0bbe018203bcb7b169a0a1415884210a9a0b6c00686c50962138c58b981103ba002c5f1808717ca50ec03b83212acd021e29e947d015625ac34b872a80c324544b08b9c80831ffca2a960500810176210878880831084c5b4033b05653d4797400d801a0bc4332854d016200cc5168a2918ba39842f181f1050a092402e80872a665a041158041022e0aa4030878a810f0a140f884210b0619943b6876f0f1e1cdc43482a30cea0b7434b95e91e0653dc7824041849207c42f187110e360104130876b00c35154bf540418f0e0104056405d88420e1c1c0826c8083021c1d482ee80671534058800d05e20174288804128ee0184470803280c308ac11697c516f500ce200881f0fce24f40898665029a17841ce83410fa20f1c21081f100060e1c49980a7125a021c019881716ea51dc29e967700c21cfc3ee8247083101062a680b1068217841ce8421001a0bc4332892b125e07bc6599511008256640ba41ef98921534058827b001232c202ec66503de17840f8826300ba278c3c1426383e217847fe805d1fa107be63e8c9f04c61464621417590d2219c31e87cf0fc642b41e6950f029a07bc043838501b25462006c2b1001a09ca055d60f2bd1003621082f10cca14f4362839d0682178449c889515ee10142478817103e0e0c28987ff0fce60bc49e814d0f12021c089826b157e02ac3fc8743001a1144c21817484d70bc457b881f0fce24f40898939102e1ffcc178087068210843c48895080a0e74332848f0a260e0c24184e30bc214f436284b111c202ac440826b0d9a1bd2123c7ff305e0e7436283008157036401987db0e3a106405583f107da20cc195824700210c061f88175049220ca178c019169905362108341127a053421e42ef88420924142830b0f6a531425c42bfad0e5dfc0d942b7873a09142f49988856300645d642a7839a0682120c52b04810a8619c82a1329a33aa150c2a10dd633b2150cced0542338c15386ed19d50a9e0048ce8854333a41508511054e015417142a799d207340ea849911090a860048cea82535a3400c4127ae6203fc094812708fa01f4ab9427580322e1a139c019171509b633195470879098e62185150601074e131994d03a5098e769826d04c63b42136c26d00a6144402a8b7c84db) (q (ReplayFast.packedGroup 6 0x7c421081cd0006120c0cc403b806613442f685110042053433b803b177e07341718199088e007c2798076807717841a088130b061e34171403385820024523402180660084004968d04be00ec5d48b1316ee2f0c5f186670842092402e80a72ab219bc5ea853d1fca2d8202ec03b006600245e1802116ee5a3412f8be302ba13a4020c44705c500ee094802080670084004968d04be17d4aa284d3076218e4337943d02d200640758b1317aa0924142830b0f6618f43b794272d0a0312010c2c100122ddc160808d329a00241608ba90076097c0108bd50802205ca2a87f0804300241608033178600ec124958109a22f3403883b70cde17c42f486c90fe21ecc3b7802103ca096c02096c903b2181c0c3404184e205d49b240218f5e63341c88021069500ee0048b87065201ea019c00900666524020827504920024ca4825f050a0e742f4803b17522f8c2108667121e5f945ed403b814202f42fb82710075010601999490012006458940338962002404a8033011a05bc020830d2d26511c0fa8c590846120c1534041812a00cc046800904be0a1402087df00ba1dc462c408d80122c4a019c095001200cc5c38bd517c601ec29e8341073a178412484210d8e10040f8808d102e2dd437388328067092404a84210012653412f878700663bd204ac00905822ea203dd94d04bd01c60048b77001201c45cc8be30bfe2ea446988d1329a097c142807b170e551426986390cde50f45898bd502d2092429e81f10bc60c2c47a89010f66045c1d2863d0ede02b408e94272a665a0438d838104561c4203dc009162600245cc8be309de6534504825e80e300245cc8bc317522f8c1a898c6801b0c6c006819503bd003618a819b039a07140e4807b00121a340608019012a029c098806b001a065c0388330801b002417f85a3001a1bb45e282d71755030634682f92ba6401c0cb82570476044a03dc07b062a073418d81c50392030408c879f2a4611bc30b40c1862a066c0e6831b038a12940d182a480f7073403d89770dde1bb40848a4b01ba03d40608fba8213653400c8095057a2f0c16b8b6080f706540e68a4700320c6cca68179329a0c5418d807b02d6067c0d1810882d7653418a81cd0636138c0cf816b19e5060603586ba82f32f3450c865501ba659c4f781df193e280c17d956282d713744cc806109de139c7df86f11f79049e5ae8127058238fa093c12702f238ca093c14f1c3e049c720414f829e38fc0b581798dda39020b5c44900aa2d720a7d94d00322d72093c0530dd638f207fc6a901fd048612880fd0069019e0338616822705e4b3c409580320532047c52f03a900fe2f783e0805f0bb404d40078626023c01f831b000e057c017838f07260d4c04a814f30490256047831b007e001cbb48948811f012c18d808f031e02ba047c03f00960c6c0c0403f807e0b04418804b12ee0c6c090403f807e044c0478313062e1b2c00c831b009603c40bd817d098606f4089827d03c20b241628095034e0004321807f3256013c02a8345136100fec1283d707aa09fcad98113003206f41898317007e0b24c9586490001044e00c831b02261444090c1a103e60152089c113329a0c6c02580f1024e04844e5847e8243044c18d804b01e2048418d8313062e03f496e87f702d5048613f804b06366094ad983d5000203f4189831702422f32093d94d02260c6c02580f10c8e141a089c31b2ed2068402589772ed20c6c02580fd01e30904057400581e214240898009000a5252078c68d042a07bc0934005885614240788004843b02040b3420f8102014c12e978102cd07b600482010a5e0754241800b00a607b2100c05302c107b65d58bb91712107c0258d670c2e1cbc5eb41d784026372056d681015a09820c5c403040105360a68b4b03ae2d3459b811f1669053659e8b350cbe2cdc4c48afc81e3003c346833e800b1a3421585090096069c23d8005032a48cc19280f10315001600c81130012012c346842b0a121b2c0a681a7032a001419286af11d5062e357833a824f1a340bd95d3200e5d2c24e88230316049c48e41cf839e074418d812d0c2d0396407878f10b61a8407241d78012097a088c235187102669ca93ab04ca475a039c07305f2012c192808100d6072435d820f0f5501ce02586170b26166c2c181ef001201ac0398087013204445a78b6316be092c511853f0262002c0ea8b510f36211c5a941118b06164c0358099010e166c00481110556075c5bc89b5014e078c5b44111ab7e1ecca7894ed10da221c1268bdc81332dec5b2992717bd01ce17c85930b36160c0f78403001201cc0f68e471c8237ac7268e270bbe197412595170d0a664c4348111050218f432097a5300603fc3b44073801207bc02a80990dda164c2a886010b06087444380731f3656fc27687b6843b180441294b7285a21d4adf9885113102662c9821d0c0207bc0048099296e21d444c86ed09da389210ec1ef00a9026630081ef0dda087404c80090b2654a42888583009639147128c311c5e13b4431899f1c1621cca9d942d2aca05a441f421d801237a2088c59b0b0600240f68deb1c9a391c7208e271446545c2fe865d10d22184a7687ff28aa0444a9f856f10c60ba40b496551c1907b62cd858303da209444380731faa3f84125828b327907b6a1687032b7e) (ReplayFast.packedGroup 6 0x1804375844900da0f3c0a680731786065c5c385050965014e375805909fa023c02980a480b313f45d48053810202aa019c07d00ea127c073400b8016014c002c03302221a0c053808f05c601cc0a68005010e13b4223400580e605340198111000a045c16b80b080a7002c053808f00ee0b8a005c08f00a6002c043805901f2074cc4e8b5080b3020403280eb00b21794084865d2a22219c43080cf10de34c442b814f16a6289c5ac414f931262745834109829e62745d240eb8096359a02cc04b00a61b1c01981110d020a2c07580c100b2663c0b982e281d708742418a770161023e5bd8193011e2da40758b4f036a021c34582ab136a0b8a075c1090336029c0c9819f03aa06dc5b385e5041e064c5a781b5010e023c5b480eb02121ad42cd859316d62a1415582d52a2106de0cd80a70016064a0dac19b014e014c0c9419f8326066c04080a6811f066c05381930212067c04782ce833f066c053821d0325007e00f94ca83272ddc0c9810883372dec3768108833303442644045843e01120cbc2490bce14843d9886921c21884ab14189976e055c02a40ad8066197c05680cf96ca0a2c5d6841f0066197c3c78189019e62cc29e8bdf17b216442b2866b03ca1ad416e8951200e05320c4c0330d162f7c5b2828b3165061e04081e280cf019c0e8945e80cf07340334009aed20022033c31b02b6016e0338282807700ec02d819b1109016e01d89770a22066c53a80af02f100ee01d800d24f900ee01d92b1036a148c442897680771a4c00692b124fa148c54d868d089200ec24990530eaa574c00c805a80774ac41c192ac8013002401d402f801200ba086c0090219035600480d482ff00244e541798012292a07ac00901e90186004806082e7002411c4171801216120b5c0090e0104de004813682cb002451c415d801205c206ec00901b9055e00483a6828b00243f9413b801210e204dc009013504c60048a188253002419741278012659a08fc00911390476004850682370024a4a411980122f8208bc0091789044e0048b14822300245b1410980122de2082c00917b903ee0048b9a81f300245c440e58012336206cc0091fc5034600484e0818b002464e40c180122f5a05ec00909b902c60048baa815b219cab140a580120294c4e80dc814b11242888055313a2d82051d8e70519028600484de812b025461480a1185e080457f40a1801230cc3758c30812b002461886ed1865011602281451125023615680d28113190c35582c880f709e4179407982b2041203bc6cd0a2201dc06e828b0dda1b340b681b9087101de376824b00e6012c2c3807720de663c2ee874b2d96046a03bc0730dda01e433080190b0e1b0487087b30f62528ca76878f038e01ec03b8b6480f71bb4039801917bd01e637886ed0496355c4c78dcf2b7e17f41048687324e07ac10887b30f8208aca5194ed028a09bc1b182f301a2062203bc799050a17f412582090d0e07ac10895cd110e0d8c3e0826f21de08a417080f901a2116c1bd98d680d314dc2e7806906a50026ca6800880cb07b40d0400380062e62018c35f036e00c2001cb9d0dd6000c5cd403380662f9202ed4ad29ea5aea028c4fb164e10ac006805304a2125c00f81f3003202940be817b2ed20174321868f08e2014403280472ca201c618882ca80cb02240bf81f914910146029800d164e0c9416680470b9e5d74b28818300a1017627d800d04a2007c00c805d03e602940be877d037a125c0298b2708561b2c24089b100ca07ec00d835506c20384140804700e20c940df967480e3160c0b481bd0d960864555807100ee074c1cc80790bfe0bb408885e50f4a0f3c480407981363a0c63e816d037101de03b807900f605cc18381270f6653c431e886d15ee09dc09b407b85420aac339882510321c0c13b813715ee3ab203bc0771d563adc7d88e5c80ef0c1c3d994f110da09dc09b809b1a76104c7eb407183d21c043758e6f18d26444788405d83e6069c052404182fa006a010c0fb004100ee10285068043055c49d40158076136a004c01900060b8c01080330cee65340a68009086e5514271844701d50026001994d029a0b8c01080330cee1b24004991703ae03ac223805d03b900260108033000613543964003800600cc0048164800700840198677000606f40a680eb00820084019800300e2005426880eb023e17b40de814d0cde138c851839705c6213c3d98b41024d005600a80710042000c0de814d006619dc075807721ee0904171844701620aea03bc0210066000c075801500e206f40a686770daa010402ec4e30576073400f8534802b000c0de85ed1026160c33780eb05ce0082001c003002a1c340384015804200cc3968003004200cc33b99492b02053428886c3039e5f940cc82e3003e01dc00a8285088e13cc427810301462f0200ac6c316d62dbc58082ab056e1b4a001c021006619dc001807b329a0534171801516e62efc0468b94802b180433b85e1002a2e445828b69073a017200ac5e10c021b0c1cc801516162c04046c4f5088d005629e82450e2a00544078271027501ee181807180421cb4019405d84920a1429e86c301ca1c52001d94d00660084004800301b100ee01083b30065000e2f686d90bda05340018ba5160e2dac409858331b5000e2688511029a00ec5b98b0116de))) (q (ReplayFast.packedGroup 6 0x2adc73f4023830a07a40b5882f00461bac73781f71e79008e563816a8013008c00c800f0012047432095d30059008e00781a301e20064073803505f206c4b98807300961a4c01d804b00320a6407b80218a8603e443e807a801f003c011800d00b60082011c1cd001f00cc0c782510066063c2888055001e126c091973100460afa019c00f006624ec01b804f03660144287818b0066013c49d81b3001e00dc028850f006a609430380fb323602e446489752819014600784570d9650f43208205011d013eb43800e806f02bcb4381b2806700b400c868d080600cc0dd400f809e006401b89490572003cc6e805300a26004a1e80a500dd014e00c81bd045a00b2028c50f1579013e01b8045831e14da01bc00f006e03cc0c78068806f00340338021805a018c0c0400f809600dc00780cd051200644a482b9305a0084016804f008a051a027c153053200b4351807300f5011653280ff0c2d00ee0af8a31094d008600c800f12920ad45328037037a08040c78161036604ac010803a801f0734006802d006e003c18d804f062a0d6c05f400f82b6030c168812300320ae40ce81bd00560404028850d0d1a003c1ab88b30b260112028c0190572019c0c0404f803206f40d2831b01865e8403598ba8093190c324800f00f101164d5836b071a1ae201fc9dd040a1202016c97702ba012c06e80f500ee00fc061802d0092059405e8045002200340ab404981ba012c0ae8077007e030c07a86170b06173c00f819902d206540be9979009203f406a82f7146263b407084ac807f03d412586170b0617bca9d861500c2181402c80d502ca65e44438169296e04a404d94a910ea00fa024c027016101160b784e5073a0172020c0fd00120042013c06f004d00b609b808b0ec1009e025815d014e0914020802d004d010606e8bcd0262049c32a85e71ffd009e0ae824501ba01dc07a95bf29e221ec013804102c9009e07a8059049e009a020c1290136046c01fc0a9031100b6053816901ba05744bb812900ee03d406c82eb0a3a13bc7f8802780c254ec09b401d846244ec23980848003002c028800701e21a4c0008007097e014400586cb003e0a6417c85ef00965ac406f953b00e602b451880cf06de004c11e84a7040601540d781b1027e21f4002834700f60d32002c04b10fa211400583d7016a020c002825900f65c4cab68377239d0016292934126364c3c02292748003001c28480350a4a002c0288007097e1424285803501e21b2c00c84bd003a00143458027041a0be40d78000804f17bc005801907625cc4c8a82c30d76076c2d285a700020f841a78027005600b4091821300ea0324025803e80031aec1d886cb014600044d180e3007f147c06d401d800e014400580f1015a0062003c05100160064003801d2bc2048200ec051000e002c00c801d071600fc020832d0092039c1c5971901610106baf80408093130403e403f87160024003800b003205fc0aa814528be5c64bb58a410206024c063803e803b002402880070016006400e808900920f5c048804102fe01fc02a40418d9613040204049801600640048051000e0074065851901ce015200ec00900a2001c0058019047a014c04683d7071e02dc00e813f020604740be817b0092190c35482cb009e5984b994049801600643658223006a14942ca83bf043206a428c8115237a4d4498682250091040e32786410862081c165408d80a2001c0058019044600d4029823d001206f403e864109820be435a8393003a05640d996870a32294201fc3b1007d01f611e83b1023a05f401fc0b5007d001e4bb80fd000e55c403f831d1461001e4bb80fd00fa11fc08d842b2ec600240058019011a63b409c84810c861a3c165978b000e185a046c3b129ca00fa03ec97701fa11fc08d817d0016006421595c7037a1b2c238838b003602c402582192d8e17bc0974051838a068c028965b2cf204040a240518016006418c807c800b06f4046815080070014028800281f7164c30b40f9916e07fa04bc097114103ae9b683df271901ee114807a818b034445440a7814e04ec04580c4814b0814bd2401f8032002e05280030016007c08640e7801a033a06fc04b01bd039602583c0819f07bc05640c3831e0c22048c3bb030501260248090818313d411040b180960c92056c04b123901de0ae807701e902ae08381028097012c18d80ab03e6532a055c0070005012e003804b021902a634084ed2c39029e09d8c9e814b0034001408f83ce5e92045c6eb0975021e0f78034802327cc0084081801a016e0e481cd0636058c02d407d832a0c540d180c280db336c37680e480c70be400c40598152186a029c1fd2b8d00469ae852528210016288805100a9000e0438003148e000c58b808f015a2eb2001c003014e1bb400281788007002c029808f0022000c0b885ff0d8e1bac0998b13170e092402c88692bba2ea202cc399306e620429e8bdb2fca2f52008c6c705c60b9430080590dd6234c4688b131732179c42b81cb10e650b4c8683050746022c1d08291051e00443a1817680b30b8c340811301f6046427b885710ee21d43f78059022e1b2cc6182690162028c105848700c6181408240598d8e0e8c31480c1039a5f940b3810509060d641bf405380a6002c0b8405385c61bac047805300b2061c58940598bce) (q (ReplayFast.packedGroup 5 0x1b2c009801f001e00340018005009606f414c80410c2e00440d481a7098221f414f8141045e014c016869300e6359c0c886a90b260a4c159804d061e0244a1b85ef000e0f5c00b88d701d6147403d801c80330024009801f0006012c17c82f720ed0056004800f001a000c00a8010802f007c004800f0096035c08a814100060a6400081a9005a5ac410b869300e60a7403d8a5e8027002400780fd0019003e0d58000801b00240018005003e021c01640058012007c05680048013007c0e6800d00b600b417c8180800b00b4001c001034e011400181610142090400289990bde5aac0d08497089200640de976900ca14442ba948b0176012c02f80170c2a21f409a85830b9a0024b329761021603bc33a8023012e027c018802f055e003c074970d02864042007c039118a003c1ba83ed07f6109404c831123a1003e1fa814903821d44399803d06e1002607683c9025a5cca002c1a90003006401380e705f2000402d81808003009c00480051152012c00795ab04022414000811e801f009c1008009018a0016013802b0066012c00c802700e6001400c8299004e5a1c00482f912ce0024c0e963f0d260024143814b00f50016013820101a200ac013804b0c2e164c009801905f20024019822f0402039c01a84030b9e01cc0de82992d0e1a4c00783d7038659bc01086430c9e0acc0698049066a006c0a0808301660014075806d12f25c4c9354021804e080400c80e7006a012c30b84031ace0be40398009005600cc14c96870d260b2ca6a8025005202d403a813d036605042878021097a0642019c31f01020602013c027062a00aa013c027008a009c0b3804b0c2e160c28880332d0e00ac00480f10006094c0d9801902c2056423a8369062211a4050822f0bde0f5cad58043002e173410c80570046025c092809f006210941be83750485009e013802a806700b40048905005622a4078801914a2012c001853902c2028404e83c90c2e5aac2f7858302ea005ca4c80330046025c1f983ed031a269a019c0710c86193c0d68480805700cc01580190012003402d8a93005900ce0158019015a00b2015c019001208040c7800302c2012c006899d0b6e03940588251014210bc17a84970bde0f5cad5847508d2086c097400f80960a32004c00f00120a9c004800f031e14bc0b09731000602842f7974b0056120cb558201021e012c023809d002e18542c1842f026a59f401f83370cea008c01782af013605b405580331d0638640fb8f76806710fc3ef87e33132219cca7402f80660594af5802e80671bac01980951c5a335c2f380c0806700cc6498e990b7e2622019d5eb09ea) (ReplayFast.packedGroup 0 0xb00320004004801502fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36997 : (runProg 6 (evenMask 217) (s36997,get4 s36997 0) p36997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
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
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h64 h78 h79 h86 h95 h96 h104 h106 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z6054,(R u1 Z4 1)⟩,⟨Z914,(R (R Z4417 u93 93) u127 127),Z7055,Z914⟩,⟨Z2016,(R (R (R Z5072 u86 86) u87 87) u127 127),(R Z7805 u104 104),Z2016⟩,⟨(R u53 Z2821 53),(R Z5455 u91 91),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3890,(R Z6386 u46 46),(R u68 Z174 68)⟩,⟨Z1235,Z4592,Z7202,Z1235⟩,⟨Z2241,(R Z5158 u86 86),Z2241,Z2241⟩,⟨(R u57 Z3011 57),(R (R Z5549 u93 93) u106 106),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4149 u86 86) u106 106),(R Z6725 u104 104),(R u65 Z422 65)⟩,⟨(R u96 Z1439 96),(R (R (R Z4754 u78 78) u86 86) u93 93),Z7398,(R u96 Z1439 96)⟩,⟨Z2432,(R Z5265 u87 87),Z2432,Z2432⟩,⟨Z3325,Z5705,Z3325,Z3325⟩⟩,⟨⟨Z653,Z4289,Z6875,Z653⟩,⟨(R u4 Z1834 4),(R Z4842 u78 78),(R Z7529 u30 30),(R u4 Z1834 4)⟩,⟨Z2665,(R Z5362 u127 127),Z2665,Z2665⟩,⟨Z3546,Z5790,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z6144,(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4504,Z7079,(R u4 Z980 4)⟩,⟨(R u57 Z2089 57),(R (R Z5091 u86 86) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),(R Z5476 u91 91),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z228,(R (R Z3990 u78 78) u91 91),Z6502,Z228⟩,⟨Z1308,Z4638,Z7265,Z1308⟩,⟨Z2285,(R Z5178 u86 86),Z2285,Z2285⟩,⟨(R u64 Z3070 64),(R Z5567 u93 93),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4178 u86 86),(R Z6760 u46 46),(R Z487 u78 78)⟩,⟨(R u96 Z1646 96),(R (R Z4773 u78 78) u87 87),Z7429,(R u96 Z1646 96)⟩,⟨Z2472,(R Z5285 u87 87),Z2472,Z2472⟩,⟨Z3382,Z5725,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4329 u91 91) u106 106),(R Z6911 u104 104),(R u79 Z740 79)⟩,⟨(R u53 Z1883 53),(R (R Z4860 u78 78) u106 106),(R Z7620 u104 104),(R u53 Z1883 53)⟩,⟨Z2706,(R Z5380 u106 106),Z2706,Z2706⟩,⟨Z3581,(R Z5815 u127 127),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,Z6238,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4541,(R Z7114 u46 46),(R u68 Z1016 68)⟩,⟨(R Z2159 u46 46),(R (R Z5109 u86 86) u93 93),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2937 121),(R (R Z5498 u91 91) u127 127),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4018 u78 78),(R Z6562 u30 30),(R Z302 u15 15)⟩,⟨Z1330,(R Z4672 u127 127),Z7302,Z1330⟩,⟨Z2328,(R Z5201 u87 87),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3110 53) 57),Z5660,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4213 u87 87) u106 106),(R Z6787 u104 104),(R u4 Z548 4)⟩,⟨Z1729,(R Z4791 u78 78),Z7461,Z1729⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5313 u91 91) u93 93),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3443,(R Z5746 u127 127),Z3443,Z3443⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4366 u91 91) u127 127),Z6964,(R (R Z783 u15 15) u32 32)⟩,⟨Z1925,(R Z4878 u78 78),(R Z7695 u30 30),Z1925⟩,⟨(R u117 Z2737 117),Z5401,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,Z5838,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,Z6330,(R u4 Z158 4)⟩,⟨(R Z1101 u30 30),(R Z4568 u106 106),(R Z7160 u104 104),(R Z1101 u30 30)⟩,⟨Z2212,(R Z5139 u86 86),Z2212,Z2212⟩,⟨(R u57 Z2953 57),(R (R Z5531 u93 93) u127 127),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z358,(R (R Z4047 u78 78) u127 127),(R Z6664 u104 104),Z358⟩,⟨Z1397,(R Z4706 u127 127),Z7346,Z1397⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5226 u87 87) u93 93),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3209,Z5680,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4250 u87 87) u127 127),Z6836,(R u68 Z589 68)⟩,⟨Z1802,(R (R Z4810 u78 78) u91 91),Z7490,Z1802⟩,⟨Z2608,(R Z5332 u93 93),Z2608,Z2608⟩,⟨Z3491,(R Z5768 u106 106),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R Z4390 u93 93),Z7013,(R u65 Z854 65)⟩,⟨(R Z1973 u104 104),(R Z4901 u78 78),(R Z7749 u30 30),(R Z1973 u104 104)⟩,⟨(R u53 Z2759 53),(R (R Z5424 u91 91) u93 93),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3708,(R Z5868 u127 127),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R Z6078 u104 104),(R u1 Z13 1)⟩,⟨Z935,(R Z4473 u106 106),(R Z7062 u104 104),Z935⟩,⟨(R Z2026 u104 104),(R Z5077 u86 86),(R Z7827 u46 46),(R Z2026 u104 104)⟩,⟨(R u117 Z2844 117),(R Z5461 u91 91),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3962,Z6418,(R u1 Z186 1)⟩,⟨(R u57 Z1245 57),Z4609,Z7212,(R u57 Z1245 57)⟩,⟨Z2248,(R Z5163 u86 86),Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R Z5553 u93 93),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4157 u86 86),Z6734,(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z4759 u78 78) u86 86),(R Z7405 u104 104),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u79 Z2440 79),(R (R Z5269 u87 87) u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3337,(R Z5709 u106 106),Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4302,Z6887,(R (R Z675 u30 30) u46 46)⟩,⟨(R u68 Z1848 68),(R Z4847 u78 78),(R Z7554 u104 104),(R u68 Z1848 68)⟩,⟨Z2670,Z5366,Z2670,Z2670⟩,⟨Z3551,Z5796,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z6170,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4509 u127 127),(R Z7089 u104 104),(R u4 Z987 4)⟩,⟨(R u57 Z2099 57),(R (R Z5095 u86 86) u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2924 57),(R Z5481 u91 91),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z248,(R (R Z3995 u78 78) u93 93),(R Z6538 u30 30),Z248⟩,⟨(R Z1313 u30 30),Z4644,Z7275,(R Z1313 u30 30)⟩,⟨(R Z2291 u106 106),(R Z5184 u86 86),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3086,(R Z5572 u93 93),Z3086,Z3086⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4184 u86 86),Z6767,(R (R Z492 u78 78) u106 106)⟩,⟨(R u1 Z1663 1),(R (R Z4777 u78 78) u87 87),Z7436,(R u1 Z1663 1)⟩,⟨Z2481,(R Z5292 u87 87),Z2481,Z2481⟩,⟨Z3390,Z5730,Z3390,Z3390⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4340 u91 91),Z6927,(R u95 (R u79 Z745 79) 95)⟩,⟨(R u53 Z1891 53),(R (R Z4865 u78 78) u106 106),Z7640,(R u53 Z1891 53)⟩,⟨Z2716,Z5387,Z2716,Z2716⟩,⟨Z3586,Z5820,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,Z6262,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4546,Z7125,(R u53 Z1032 53)⟩,⟨Z2189,(R (R (R Z5114 u86 86) u93 93) u127 127),Z2189,Z2189⟩,⟨(R u121 Z2941 121),(R Z5506 u91 91),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4026 u78 78),(R Z6614 u46 46),(R Z330 u87 87)⟩,⟨Z1337,Z4685,(R Z7316 u46 46),Z1337⟩,⟨Z2345,(R (R Z5210 u87 87) u91 91),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z5664 u106 106),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4221 u87 87),Z6793,(R u4 Z557 4)⟩,⟨Z1750,(R Z4796 u78 78),Z7465,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5318 u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3454,(R Z5753 u106 106),Z3454,Z3454⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4375 u93 93),Z6977,(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1946 u46 46),(R Z4883 u78 78),Z7709,(R Z1946 u46 46)⟩,⟨(R u117 Z2741 117),(R Z5407 u127 127),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3665,Z5845,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3877,Z6338,(R u68 Z162 68)⟩,⟨Z1152,(R Z4578 u106 106),(R Z7168 u46 46),Z1152⟩,⟨Z2219,(R Z5145 u86 86),Z2219,Z2219⟩,⟨(R u121 Z2973 121),(R Z5535 u93 93),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4126 u86 86),Z6677,(R u68 Z372 68)⟩,⟨Z1409,Z4724,(R Z7357 u30 30),Z1409⟩,⟨Z2404,(R (R Z5232 u87 87) u93 93),Z2404,Z2404⟩,⟨(R Z3237 u31 31),(R Z5686 u127 127),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z599,(R Z4257 u93 93),(R (R Z6844 u30 30) u46 46),Z599⟩,⟨Z1813,(R (R Z4815 u78 78) u93 93),Z7496,Z1813⟩,⟨Z2613,(R Z5337 u93 93),Z2613,Z2613⟩,⟨Z3503,(R (R Z5773 u106 106) u127 127),Z3503,Z3503⟩⟩,⟨⟨Z871,(R Z4396 u93 93),(R Z7024 u104 104),Z871⟩,⟨Z1977,(R (R (R Z5058 u86 86) u87 87) u91 91),(R (R (R Z7755 u30 30) u46 46) u104 104),Z1977⟩,⟨(R u53 Z2763 53),(R (R Z5429 u91 91) u93 93),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3715,Z5958,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z6112,(R u1 Z18 1)⟩,⟨(R Z966 u87 87),Z4485,Z7069,(R Z966 u87 87)⟩,⟨Z2032,(R Z5081 u86 86),(R (R Z7837 u46 46) u104 104),Z2032⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z5465 u91 91) u106 106),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3978 u78 78) u86 86),(R Z6434 u46 46),(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),(R Z4620 u127 127),Z7235,(R u57 Z1254 57)⟩,⟨Z2264,(R Z5167 u86 86),Z2264,Z2264⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z5558 u93 93) u127 127),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z447,(R Z4163 u86 86),(R Z6738 u30 30),Z447⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4763 u78 78) u86 86),Z7412,(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2454,(R (R Z5274 u87 87) u106 106),Z2454,Z2454⟩,⟨Z3353,(R Z5714 u106 106),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z732 79),(R Z4310 u127 127),Z6893,(R u79 Z732 79)⟩,⟨(R u68 Z1860 68),(R Z4851 u78 78),(R Z7578 u30 30),(R u68 Z1860 68)⟩,⟨Z2694,Z5371,Z2694,Z2694⟩,⟨Z3568,Z5802,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z6194 u30 30),Z35⟩,⟨(R u68 Z1002 68),(R Z4513 u106 106),Z7095,(R u68 Z1002 68)⟩,⟨(R u121 Z2126 121),(R (R Z5100 u86 86) u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R (R Z5487 u91 91) u127 127),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z254,(R Z4004 u78 78),(R (R Z6548 u30 30) u104 104),Z254⟩,⟨Z1317,Z4652,(R Z7283 u46 46),Z1317⟩,⟨Z2295,(R (R Z5191 u86 86) u127 127),Z2295,Z2295⟩,⟨Z3098,(R Z5578 u93 93),Z3098,Z3098⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4188 u86 86) u127 127),Z6774,(R Z515 u15 15)⟩,⟨(R u65 Z1694 65),(R (R Z4782 u78 78) u87 87),Z7441,(R u65 Z1694 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5300 u87 87),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3417,Z5736,Z3417,Z3417⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4346 u91 91),Z6935,(R u95 (R u79 Z751 79) 95)⟩,⟨(R u117 Z1905 117),(R Z4869 u78 78),(R Z7667 u104 104),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z5391,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3593,Z5825,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,Z6306,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z4553 u106 106),(R Z7134 u30 30),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2195,(R Z5130 u86 86),Z2195,Z2195⟩,⟨(R u121 Z2945 121),(R (R Z5522 u93 93) u106 106),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4037 u78 78),Z6634,(R u4 Z340 4)⟩,⟨Z1344,(R Z4690 u127 127),(R Z7328 u46 46),Z1344⟩,⟨Z2377,(R (R Z5214 u87 87) u91 91),Z2377,Z2377⟩,⟨Z3201,(R Z5669 u106 106),Z3201,Z3201⟩⟩,⟨⟨(R u4 Z564 4),(R Z4230 u87 87),Z6813,(R u4 Z564 4)⟩,⟨(R Z1763 u106 106),(R (R Z4801 u78 78) u91 91),Z7471,(R Z1763 u106 106)⟩,⟨Z2579,(R Z5322 u91 91),Z2579,Z2579⟩,⟨Z3469,(R Z5759 u106 106),Z3469,Z3469⟩⟩,⟨⟨(R u96 Z804 96),(R Z4379 u93 93),(R Z6986 u104 104),(R u96 Z804 96)⟩,⟨Z1955,(R (R Z4888 u78 78) u127 127),(R Z7718 u104 104),Z1955⟩,⟨(R u117 Z2745 117),Z5415,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3677,(R Z5852 u127 127),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,Z6354,(R u68 Z166 68)⟩,⟨Z1182,(R Z4582 u106 106),(R Z7184 u46 46),Z1182⟩,⟨Z2223,(R (R Z5149 u86 86) u106 106),Z2223,Z2223⟩,⟨(R u121 Z2979 121),(R Z5540 u93 93),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4132 u86 86) u91 91),(R Z6690 u46 46),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),(R Z4728 u127 127),(R Z7377 u104 104),(R Z1419 u32 32)⟩,⟨Z2412,(R (R Z5248 u87 87) u106 106),Z2412,Z2412⟩,⟨(R u64 Z3276 64),(R Z5692 u127 127),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z618,Z4266,(R Z6859 u46 46),Z618⟩,⟨Z1817,(R (R Z4819 u78 78) u93 93),Z7509,Z1817⟩,⟨Z2639,(R Z5353 u106 106),Z2639,Z2639⟩,⟨Z3533,(R (R Z5778 u106 106) u127 127),Z3533,Z3533⟩⟩,⟨⟨Z882,(R Z4402 u93 93),Z7041,Z882⟩,⟨Z1985,(R (R (R Z5063 u86 86) u87 87) u106 106),(R Z7760 u30 30),Z1985⟩,⟨(R u117 Z2784 117),(R Z5445 u91 91),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3721,(R Z5989 u30 30),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R Z6130 u30 30),(R u65 Z23 65)⟩,⟨Z970,Z4493,Z7075,Z970⟩,⟨(R Z2055 u56 56),(R Z5086 u86 86),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R (R Z5472 u91 91) u106 106) u127 127),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3985 u78 78),(R Z6478 u46 46),(R u65 Z214 65)⟩,⟨Z1288,Z4628,(R (R Z7251 u30 30) u104 104),Z1288⟩,⟨Z2274,(R Z5172 u86 86),Z2274,Z2274⟩,⟨Z3062,(R Z5563 u93 93),Z3062,Z3062⟩⟩,⟨⟨Z459,(R Z4168 u86 86),(R Z6744 u46 46),Z459⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4768 u78 78) u87 87),Z7420,(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u64 Z2462 64),(R Z5278 u87 87),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3373,Z5718,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4314 u91 91) u93 93),Z6898,(R u79 Z736 79)⟩,⟨(R u53 Z1874 53),(R Z4856 u78 78),(R Z7594 u30 30),(R u53 Z1874 53)⟩,⟨Z2701,(R Z5375 u106 106),Z2701,Z2701⟩,⟨Z3575,Z5808,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,Z6214,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4522,(R Z7103 u46 46),(R u68 Z1010 68)⟩,⟨Z2150,(R (R (R Z5105 u86 86) u93 93) u106 106),Z2150,Z2150⟩,⟨(R u121 Z2933 121),(R Z5492 u91 91),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4010 u78 78) u106 106),(R (R Z6554 u30 30) u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨Z1326,Z4666,Z7295,Z1326⟩,⟨(R Z2320 u46 46),(R Z5197 u87 87),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3102,(R (R Z5585 u93 93) u127 127),Z3102,Z3102⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4194 u87 87) u91 91),Z6781,(R u79 Z526 79)⟩,⟨Z1720,(R Z4787 u78 78),(R Z7448 u30 30),Z1720⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z5306 u87 87) u127 127),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3427,Z5741,Z3427,Z3427⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4360 u91 91),Z6941,(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1913 117),(R Z4874 u78 78),(R Z7675 u104 104),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),(R Z5396 u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3613,(R Z5831 u127 127),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3863,(R Z6312 u30 30),(R u4 Z151 4)⟩,⟨(R Z1097 u30 30),(R Z4561 u106 106),(R Z7152 u104 104),(R Z1097 u30 30)⟩,⟨Z2202,(R Z5135 u86 86),Z2202,Z2202⟩,⟨(R u57 Z2949 57),(R Z5526 u93 93),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4042 u78 78),(R Z6654 u104 104),(R u4 Z347 4)⟩,⟨(R Z1364 u31 31),Z4701,(R Z7339 u46 46),(R Z1364 u31 31)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5220 u87 87) u91 91),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3205 u128 128),Z5673,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4245 u87 87),(R Z6825 u46 46),(R u68 Z581 68)⟩,⟨Z1782,(R (R Z4805 u78 78) u91 91),(R Z7479 u46 46),Z1782⟩,⟨Z2584,(R Z5328 u93 93),Z2584,Z2584⟩,⟨Z3473,(R Z5763 u106 106),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4384 u93 93) u106 106),(R (R Z6997 u30 30) u46 46),(R u65 Z843 65)⟩,⟨Z1969,(R (R Z4893 u78 78) u127 127),(R Z7727 u46 46),Z1969⟩,⟨(R u117 Z2751 117),(R (R Z5420 u91 91) u93 93),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3691,(R Z5861 u127 127),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,Z6370,(R u68 Z170 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4586 u106 106) u127 127),(R Z7196 u104 104),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2237,(R (R Z5154 u86 86) u106 106),Z2237,Z2237⟩,⟨(R u57 Z3001 57),(R (R Z5544 u93 93) u106 106),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4141 u86 86),Z6716,(R u1 Z402 1)⟩,⟨(R u96 Z1433 96),(R Z4732 u127 127),(R Z7388 u46 46),(R u96 Z1433 96)⟩,⟨(R Z2423 u15 15),(R (R Z5258 u87 87) u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3317,(R Z5697 u127 127),Z3317,Z3317⟩⟩,⟨⟨(R Z625 u15 15),Z4281,(R Z6869 u104 104),(R Z625 u15 15)⟩,⟨(R u4 Z1827 4),(R (R Z4824 u78 78) u93 93),(R Z7523 u30 30),(R u4 Z1827 4)⟩,⟨Z2660,Z5357,Z2660,Z2660⟩,⟨Z3539,(R Z5786 u106 106),Z3539,Z3539⟩⟩,⟨⟨Z892,(R Z4412 u93 93),Z7048,Z892⟩,⟨Z1992,(R (R Z5067 u86 86) u87 87),(R Z7797 u104 104),Z1992⟩,⟨(R u53 Z2817 53),(R Z5451 u91 91),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3729,(R Z6014 u46 46),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z6062 u30 30),(R u1 Z6 1)⟩,⟨(R Z915 u86 86),(R (R Z4418 u93 93) u127 127),Z7056,(R Z915 u86 86)⟩,⟨Z2021,(R (R Z5073 u86 86) u91 91),(R Z7812 u46 46),Z2021⟩,⟨(R u53 Z2822 53),(R Z5456 u91 91),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z175,Z3891,Z6406,Z175⟩,⟨(R u57 Z1239 57),Z4597,Z7203,(R u57 Z1239 57)⟩,⟨Z2242,(R Z5159 u86 86),Z2242,Z2242⟩,⟨(R u57 Z3012 57),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4150 u86 86) u106 106),Z6726,(R u65 Z424 65)⟩,⟨(R Z1444 u91 91),(R (R Z4756 u78 78) u86 86),Z7399,(R Z1444 u91 91)⟩,⟨(R u79 Z2434 79),(R Z5266 u87 87),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3331,(R Z5706 u127 127),Z3331,Z3331⟩⟩,⟨⟨Z654,Z4290,(R Z6878 u46 46),Z654⟩,⟨(R u4 Z1836 4),(R Z4843 u78 78),(R Z7542 u46 46),(R u4 Z1836 4)⟩,⟨Z2666,(R Z5363 u106 106),Z2666,Z2666⟩,⟨Z3547,Z5793,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z6150,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4505,Z7082,(R u4 Z982 4)⟩,⟨(R u57 Z2091 57),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2920 57),(R Z5478 u91 91),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z236,(R (R Z3992 u78 78) u91 91),Z6513,Z236⟩,⟨(R Z1310 u30 30),Z4639,(R Z7266 u104 104),(R Z1310 u30 30)⟩,⟨Z2287,(R Z5180 u86 86),Z2287,Z2287⟩,⟨(R u64 Z3071 64),(R Z5569 u93 93),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4180 u86 86),Z6761,(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1649 96),(R (R (R Z4774 u78 78) u87 87) u106 106),(R Z7430 u46 46),(R u96 Z1649 96)⟩,⟨(R u64 Z2473 64),(R Z5289 u87 87),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3385,Z5726,Z3385,Z3385⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R Z4330 u91 91) u106 106),Z6914,(R u95 (R u79 Z741 79) 95)⟩,⟨(R u53 Z1885 53),(R (R Z4861 u78 78) u106 106),(R Z7627 u46 46),(R u53 Z1885 53)⟩,⟨Z2707,(R (R Z5381 u106 106) u127 127),Z2707,Z2707⟩,⟨Z3582,(R Z5816 u127 127),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,Z6242,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4542,Z7115,Z1023⟩,⟨Z2160,(R (R Z5110 u86 86) u93 93),Z2160,Z2160⟩,⟨(R u121 Z2938 121),(R Z5500 u91 91),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4020 u78 78),Z6602,(R Z303 u15 15)⟩,⟨Z1331,Z4673,(R Z7303 u46 46),Z1331⟩,⟨Z2330,(R Z5205 u87 87),Z2330,Z2330⟩,⟨(R u57 (R u53 Z3116 53) 57),Z5661,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4214 u87 87) u106 106),Z6788,(R u4 Z551 4)⟩,⟨Z1734,(R Z4792 u78 78),(R Z7462 u104 104),Z1734⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5315 u91 91),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,Z5750,Z3446,Z3446⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4368 u91 91) u127 127),(R Z6965 u104 104),(R Z784 u32 32)⟩,⟨Z1931,(R Z4880 u78 78),(R Z7706 u104 104),Z1931⟩,⟨(R u117 Z2738 117),(R Z5402 u127 127),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,Z5840,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3874,(R Z6333 u46 46),(R u68 Z159 68)⟩,⟨(R Z1102 u30 30),(R Z4569 u106 106),(R Z7163 u46 46),(R Z1102 u30 30)⟩,⟨Z2213,(R Z5140 u86 86),Z2213,Z2213⟩,⟨(R u57 Z2954 57),(R (R Z5532 u93 93) u106 106),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4048 u78 78) u127 127),(R Z6666 u104 104),(R u68 Z361 68)⟩,⟨Z1398,(R Z4708 u127 127),(R Z7349 u46 46),Z1398⟩,⟨Z2401,(R (R Z5228 u87 87) u93 93),Z2401,Z2401⟩,⟨(R u64 Z3216 64),Z5681,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4252 u87 87) u127 127),(R Z6840 u30 30),(R u68 Z590 68)⟩,⟨Z1803,(R (R Z4811 u78 78) u91 91),(R Z7491 u30 30),Z1803⟩,⟨Z2609,(R Z5333 u93 93),Z2609,Z2609⟩,⟨Z3495,(R Z5769 u106 106),Z3495,Z3495⟩⟩,⟨⟨Z859,(R Z4392 u93 93),(R Z7018 u46 46),Z859⟩,⟨(R Z1974 u104 104),(R (R Z4902 u78 78) u127 127),(R (R Z7750 u30 30) u46 46),(R Z1974 u104 104)⟩,⟨(R u53 Z2760 53),(R (R Z5425 u91 91) u93 93),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3710,(R Z5872 u127 127),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R Z6086 u46 46),(R u1 Z14 1)⟩,⟨Z938,(R Z4474 u106 106),(R Z7064 u46 46),Z938⟩,⟨(R Z2027 u104 104),(R (R Z5078 u86 86) u106 106),Z7830,(R Z2027 u104 104)⟩,⟨(R u120 Z2892 120),(R Z5462 u91 91),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3966,Z6422,(R u1 Z193 1)⟩,⟨(R u57 Z1248 57),Z4610,Z7220,(R u57 Z1248 57)⟩,⟨Z2254,(R (R Z5164 u86 86) u127 127),Z2254,Z2254⟩,⟨(R u121 Z3027 121),(R Z5554 u93 93),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4158 u86 86),Z6735,(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z4760 u78 78) u86 86),(R Z7407 u46 46),(R Z1472 u30 30)⟩,⟨(R u79 Z2442 79),(R (R Z5270 u87 87) u106 106),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3341,(R Z5710 u106 106),Z3341,Z3341⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4305,Z6888,(R (R Z676 u30 30) u46 46)⟩,⟨(R u68 Z1853 68),(R (R Z4848 u78 78) u127 127),Z7558,(R u68 Z1853 68)⟩,⟨(R Z2691 u56 56),Z5367,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3563,Z5797,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,Z6174,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4510 u127 127),Z7090,(R u4 Z989 4)⟩,⟨(R u121 Z2121 121),(R (R Z5096 u86 86) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R Z5482 u91 91),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z249,(R (R Z3996 u78 78) u93 93),(R Z6542 u30 30),Z249⟩,⟨(R Z1314 u30 30),(R Z4646 u127 127),(R Z7278 u104 104),(R Z1314 u30 30)⟩,⟨(R Z2292 u106 106),(R Z5185 u86 86),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3088,(R Z5574 u93 93),Z3088,Z3088⟩⟩,⟨⟨Z493,(R (R Z4185 u86 86) u127 127),Z6768,Z493⟩,⟨Z1680,(R (R Z4778 u78 78) u87 87),(R Z7438 u104 104),Z1680⟩,⟨Z2484,(R Z5295 u87 87),Z2484,Z2484⟩,⟨Z3399,(R Z5731 u127 127),Z3399,Z3399⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R Z4341 u91 91),(R Z6928 u46 46),(R u95 (R u79 Z747 79) 95)⟩,⟨Z1893,(R (R Z4866 u78 78) u106 106),(R (R Z7646 u30 30) u104 104),Z1893⟩,⟨(R u53 Z2722 53),Z5388,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3587,Z5821,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R Z6278 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),Z4548,(R Z7129 u30 30),(R u53 Z1038 53)⟩,⟨Z2190,(R Z5127 u86 86),Z2190,Z2190⟩,⟨(R u121 Z2942 121),(R (R Z5507 u91 91) u127 127),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,(R Z4028 u78 78),Z6618,Z334⟩,⟨Z1338,Z4686,Z7317,Z1338⟩,⟨Z2346,(R (R Z5211 u87 87) u91 91),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z5665 u106 106),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4222 u87 87),(R Z6802 u46 46),(R u4 Z560 4)⟩,⟨(R Z1760 u106 106),(R Z4797 u78 78),(R Z7468 u104 104),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5319 u91 91),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3455,(R Z5754 u106 106),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z793 79),(R Z4376 u93 93),(R Z6978 u46 46),(R u79 Z793 79)⟩,⟨(R Z1948 u46 46),(R Z4884 u78 78),(R Z7712 u104 104),(R Z1948 u46 46)⟩,⟨(R u117 Z2742 117),Z5409,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3671,(R Z5846 u127 127),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3878,Z6340,(R u68 Z163 68)⟩,⟨(R Z1153 u31 31),(R Z4579 u106 106),Z7173,(R Z1153 u31 31)⟩,⟨Z2220,(R Z5146 u86 86),Z2220,Z2220⟩,⟨(R u121 Z2974 121),(R Z5536 u93 93),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4128 u86 86),Z6678,(R u68 Z377 68)⟩,⟨Z1410,(R Z4725 u127 127),(R (R Z7358 u30 30) u46 46),Z1410⟩,⟨Z2406,(R (R Z5233 u87 87) u93 93),Z2406,Z2406⟩,⟨(R u64 Z3265 64),Z5687,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z605,(R Z4258 u93 93),(R Z6845 u30 30),Z605⟩,⟨Z1814,(R (R (R Z4816 u78 78) u93 93) u106 106),Z7498,Z1814⟩,⟨Z2623,(R Z5338 u93 93),Z2623,Z2623⟩,⟨Z3527,(R Z5774 u106 106),Z3527,Z3527⟩⟩,⟨⟨Z875,(R Z4397 u93 93),Z7028,Z875⟩,⟨Z1981,(R (R (R Z5059 u86 86) u87 87) u93 93),(R (R Z7756 u30 30) u104 104),Z1981⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3716,Z5970,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z6114,(R u65 Z20 65)⟩,⟨(R Z967 u91 91),Z4489,Z7070,(R Z967 u91 91)⟩,⟨Z2034,(R Z5082 u86 86),(R Z7843 u46 46),Z2034⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z5466 u91 91) u106 106),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3980 u78 78) u86 86),Z6450,(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z4621,Z7243,(R u121 Z1270 121)⟩,⟨Z2267,(R Z5169 u86 86),Z2267,Z2267⟩,⟨Z3052,(R Z5559 u93 93),Z3052,Z3052⟩⟩,⟨⟨Z450,(R Z4165 u86 86),Z6740,Z450⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4765 u78 78) u86 86),(R Z7417 u104 104),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2459,(R (R Z5275 u87 87) u106 106),Z2459,Z2459⟩,⟨Z3355,(R Z5715 u106 106),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z733 79),(R Z4311 u127 127),Z6894,(R u79 Z733 79)⟩,⟨(R u68 Z1864 68),(R Z4852 u78 78),Z7585,(R u68 Z1864 68)⟩,⟨(R u120 Z2697 120),(R Z5372 u127 127),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3569,Z5804,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R Z6196 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4514 u106 106),Z7096,(R u68 Z1004 68)⟩,⟨(R u121 Z2128 121),(R (R (R Z5101 u86 86) u91 91) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),(R Z5488 u91 91),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z258,(R Z4006 u78 78),(R Z6549 u30 30),Z258⟩,⟨Z1319,Z4653,(R Z7287 u46 46),Z1319⟩,⟨(R Z2316 u46 46),(R (R Z5192 u86 86) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3099 u128 128),(R Z5579 u93 93),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z517,(R Z4190 u87 87),(R Z6775 u46 46),Z517⟩,⟨(R u65 Z1698 65),(R (R (R Z4783 u78 78) u87 87) u127 127),(R Z7445 u30 30),(R u65 Z1698 65)⟩,⟨(R Z2502 u104 104),(R Z5301 u87 87),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3422,(R Z5737 u127 127),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z753 79),(R Z4349 u91 91),(R Z6936 u30 30),(R u79 Z753 79)⟩,⟨(R u117 Z1907 117),(R Z4870 u78 78),Z7670,(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z5392,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3594,Z5826,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3860,Z6308,(R u4 Z148 4)⟩,⟨Z1082,(R Z4557 u106 106),(R Z7135 u30 30),Z1082⟩,⟨Z2196,(R Z5131 u86 86),Z2196,Z2196⟩,⟨Z2946,(R Z5523 u93 93),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),(R Z4039 u78 78),(R Z6638 u46 46),(R u4 Z341 4)⟩,⟨Z1349,(R Z4692 u127 127),Z7329,Z1349⟩,⟨Z2382,(R (R Z5215 u87 87) u91 91),Z2382,Z2382⟩,⟨Z3202,(R Z5670 u106 106),Z3202,Z3202⟩⟩,⟨⟨(R u4 Z566 4),(R Z4233 u87 87),(R Z6814 u46 46),(R u4 Z566 4)⟩,⟨(R Z1764 u106 106),(R (R Z4802 u78 78) u91 91),(R Z7474 u104 104),(R Z1764 u106 106)⟩,⟨Z2581,(R Z5324 u91 91),Z2581,Z2581⟩,⟨Z3470,(R (R Z5760 u106 106) u127 127),Z3470,Z3470⟩⟩,⟨⟨Z811,(R Z4380 u93 93),(R Z6988 u46 46),Z811⟩,⟨Z1957,(R Z4889 u78 78),(R (R Z7719 u46 46) u104 104),Z1957⟩,⟨(R u117 Z2747 117),(R Z5416 u127 127),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3680,Z5855,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,Z6358,(R u68 Z167 68)⟩,⟨Z1183,(R Z4583 u106 106),Z7188,Z1183⟩,⟨Z2224,(R (R Z5150 u86 86) u106 106),Z2224,Z2224⟩,⟨(R u121 Z2981 121),(R (R Z5541 u93 93) u127 127),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4133 u86 86) u93 93),(R Z6692 u46 46),(R u1 Z392 1)⟩,⟨(R Z1420 u32 32),(R Z4729 u127 127),Z7380,(R Z1420 u32 32)⟩,⟨Z2413,(R Z5255 u87 87),Z2413,Z2413⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z5693,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨Z619,Z4270,Z6860,Z619⟩,⟨Z1818,(R (R Z4820 u78 78) u93 93),(R Z7512 u30 30),Z1818⟩,⟨Z2645,Z5354,Z2645,Z2645⟩,⟨Z3534,(R Z5780 u106 106),Z3534,Z3534⟩⟩,⟨⟨Z885,(R Z4404 u93 93),Z7042,Z885⟩,⟨Z1986,(R (R Z5064 u86 86) u87 87),(R Z7761 u30 30),Z1986⟩,⟨(R u117 Z2785 117),(R Z5446 u91 91),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3725,(R Z5990 u30 30),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R Z6132 u30 30),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4494,(R Z7076 u104 104),(R u4 Z973 4)⟩,⟨(R Z2056 u56 56),(R (R Z5087 u86 86) u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2914 57),(R Z5473 u91 91),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3986 u78 78),(R Z6493 u30 30),(R u65 Z218 65)⟩,⟨Z1290,Z4629,(R Z7252 u30 30),Z1290⟩,⟨Z2275,(R Z5175 u86 86),Z2275,Z2275⟩,⟨(R u64 Z3063 64),(R Z5564 u93 93),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z461,(R Z4169 u86 86),Z6745,Z461⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R (R Z4769 u78 78) u87 87) u91 91),Z7423,(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2463,(R Z5282 u87 87),Z2463,Z2463⟩,⟨Z3375,Z5722,Z3375,Z3375⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4322 u91 91),Z6903,(R u95 (R u79 Z737 79) 95)⟩,⟨(R u53 Z1877 53),(R Z4857 u78 78),Z7609,(R u53 Z1877 53)⟩,⟨(R u120 Z2703 120),(R Z5376 u106 106),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3577,Z5809,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3808,(R Z6218 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4529,Z7104,(R u68 Z1012 68)⟩,⟨Z2151,(R (R Z5106 u86 86) u93 93),Z2151,Z2151⟩,⟨(R u121 Z2934 121),(R (R Z5493 u91 91) u127 127),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4012 u78 78) u106 106),(R (R Z6555 u30 30) u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1327,Z4668,Z7296,Z1327⟩,⟨Z2321,(R (R Z5198 u87 87) u106 106),Z2321,Z2321⟩,⟨(R Z3103 u128 128),(R (R Z5586 u93 93) u127 127),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4197 u87 87) u93 93),Z6782,(R u79 Z532 79)⟩,⟨Z1723,(R Z4788 u78 78),(R (R Z7449 u30 30) u46 46),Z1723⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5310 u87 87),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3428,(R Z5742 u127 127),Z3428,Z3428⟩⟩,⟨⟨(R Z780 u15 15),(R Z4361 u91 91),(R Z6942 u46 46),(R Z780 u15 15)⟩,⟨(R u117 Z1914 117),(R (R Z4875 u78 78) u127 127),(R Z7682 u46 46),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z5397,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,Z5835,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3864,Z6318,(R u4 Z152 4)⟩,⟨(R Z1098 u30 30),(R Z4563 u106 106),Z7155,(R Z1098 u30 30)⟩,⟨Z2204,(R Z5136 u86 86),Z2204,Z2204⟩,⟨(R u57 Z2950 57),(R Z5527 u93 93),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4044 u78 78),(R (R Z6658 u46 46) u104 104),(R u4 Z351 4)⟩,⟨(R Z1367 u31 31),Z4702,Z7340,(R Z1367 u31 31)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R (R Z5221 u87 87) u91 91) u127 127),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3206 u128 128),Z5677,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4246 u87 87),Z6826,(R u68 Z583 68)⟩,⟨Z1787,(R (R Z4806 u78 78) u91 91),Z7480,Z1787⟩,⟨Z2585,(R Z5329 u93 93),Z2585,Z2585⟩,⟨Z3475,(R Z5765 u106 106),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z845 65),(R Z4385 u93 93),(R Z6998 u30 30),(R u65 Z845 65)⟩,⟨Z1970,(R Z4895 u78 78),(R Z7743 u30 30),Z1970⟩,⟨(R u117 Z2752 117),(R (R (R Z5421 u91 91) u93 93) u106 106),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3692,(R Z5862 u127 127),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,Z6372,(R u68 Z171 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4587 u106 106) u127 127),Z7197,(R (R Z1208 u32 32) u56 56)⟩,⟨Z2238,(R (R Z5155 u86 86) u106 106),Z2238,Z2238⟩,⟨(R u57 Z3002 57),(R (R Z5545 u93 93) u106 106),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u86 86),Z6719,(R u65 Z415 65)⟩,⟨Z1435,(R (R (R Z4751 u78 78) u86 86) u87 87),Z7389,Z1435⟩,⟨Z2428,(R Z5259 u87 87),Z2428,Z2428⟩,⟨Z3319,Z5699,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z638 79),Z4282,(R (R Z6870 u46 46) u104 104),(R u79 Z638 79)⟩,⟨(R u4 Z1828 4),(R (R (R Z4825 u78 78) u93 93) u127 127),(R Z7524 u30 30),(R u4 Z1828 4)⟩,⟨Z2661,Z5358,Z2661,Z2661⟩,⟨Z3540,(R (R Z5787 u106 106) u127 127),Z3540,Z3540⟩⟩,⟨⟨Z899,(R Z4413 u93 93),(R Z7049 u46 46),Z899⟩,⟨Z1995,(R (R Z5068 u86 86) u87 87),(R Z7799 u46 46),Z1995⟩,⟨(R u53 Z2818 53),(R Z5452 u91 91),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3730,(R Z6016 u46 46),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R Z6064 u30 30),(R u1 Z9 1)⟩,⟨(R Z916 u86 86),(R (R Z4420 u93 93) u127 127),Z7057,(R Z916 u86 86)⟩,⟨Z2022,(R (R Z5074 u86 86) u93 93),(R (R Z7819 u46 46) u104 104),Z2022⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z5457 u91 91),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3892,(R Z6410 u30 30),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z4598,Z7208,(R u57 Z1242 57)⟩,⟨Z2243,(R Z5160 u86 86),Z2243,Z2243⟩,⟨(R u57 Z3013 57),(R Z5551 u93 93),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4152 u86 86) u106 106),(R Z6727 u46 46),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z4757 u78 78) u86 86),(R Z7401 u30 30),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u79 Z2436 79),(R (R Z5267 u87 87) u127 127),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3333,(R Z5707 u127 127),Z3333,Z3333⟩⟩,⟨⟨Z657,Z4294,Z6884,Z657⟩,⟨(R u4 Z1837 4),(R Z4844 u78 78),Z7543,(R u4 Z1837 4)⟩,⟨Z2668,Z5364,Z2668,Z2668⟩,⟨Z3548,Z5794,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R Z6153 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4506,(R Z7085 u30 30),(R u4 Z984 4)⟩,⟨(R u57 Z2093 57),(R (R Z5093 u86 86) u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2921 57),(R Z5479 u91 91),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z242,(R (R Z3993 u78 78) u93 93),(R Z6518 u46 46),Z242⟩,⟨(R Z1311 u30 30),Z4641,Z7269,(R Z1311 u30 30)⟩,⟨(R Z2289 u106 106),(R Z5181 u86 86),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R Z5570 u93 93),Z3072,Z3072⟩⟩,⟨⟨(R Z490 u106 106),(R Z4181 u86 86),Z6764,(R Z490 u106 106)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4775 u78 78) u87 87),Z7431,(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2474 64),(R Z5290 u87 87),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3386,Z5727,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z742 79),(R Z4333 u91 91),Z6917,(R u79 Z742 79)⟩,⟨(R u53 Z1887 53),(R (R Z4862 u78 78) u106 106),(R Z7637 u104 104),(R u53 Z1887 53)⟩,⟨(R u120 Z2709 120),Z5382,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3583,Z5817,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,Z6250,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4544,(R Z7118 u30 30),(R u53 Z1027 53)⟩,⟨(R Z2161 u46 46),(R (R Z5112 u86 86) u93 93),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2939 121),(R Z5501 u91 91),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4021 u78 78),(R Z6606 u104 104),(R u79 Z316 79)⟩,⟨Z1335,Z4674,Z7304,Z1335⟩,⟨Z2342,(R Z5206 u87 87),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z5662 u127 127),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4217 u87 87),(R Z6789 u46 46),(R u4 Z554 4)⟩,⟨Z1741,(R Z4793 u78 78),Z7463,Z1741⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5316 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3451,(R Z5751 u127 127),Z3451,Z3451⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4373 u93 93),Z6975,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1937,(R Z4881 u78 78),Z7707,Z1937⟩,⟨(R u117 Z2739 117),Z5403,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,Z5841,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,(R Z6334 u46 46),(R u68 Z160 68)⟩,⟨Z1135,(R Z4570 u106 106),Z7164,Z1135⟩,⟨Z2216,(R Z5141 u86 86),Z2216,Z2216⟩,⟨(R u57 Z2955 57),(R Z5533 u93 93),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4122 u86 86) u87 87),(R Z6673 u46 46),(R u68 Z366 68)⟩,⟨Z1403,Z4721,Z7350,Z1403⟩,⟨Z2402,(R (R Z5229 u87 87) u93 93),Z2402,Z2402⟩,⟨(R u64 Z3219 64),Z5684,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4254 u91 91),(R (R Z6842 u30 30) u104 104),(R u68 Z592 68)⟩,⟨Z1805,(R (R (R Z4812 u78 78) u91 91) u127 127),Z7493,Z1805⟩,⟨Z2610,(R Z5334 u93 93),Z2610,Z2610⟩,⟨Z3498,(R Z5771 u106 106),Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z4393 u93 93),(R Z7022 u104 104),Z864⟩,⟨Z1975,(R (R Z4903 u78 78) u127 127),(R Z7751 u30 30),Z1975⟩,⟨(R u53 Z2761 53),(R (R Z5426 u91 91) u93 93),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3712,Z5954,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z6092,(R u1 Z15 1)⟩,⟨Z947,Z4481,Z7065,Z947⟩,⟨(R Z2028 u104 104),(R Z5079 u86 86),(R (R Z7833 u46 46) u104 104),(R Z2028 u104 104)⟩,⟨(R u120 Z2898 120),(R (R Z5463 u91 91) u127 127),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3970 u127 127),(R Z6426 u104 104),(R u65 Z202 65)⟩,⟨(R u57 Z1250 57),Z4613,Z7224,(R u57 Z1250 57)⟩,⟨Z2256,(R Z5165 u86 86),Z2256,Z2256⟩,⟨(R u121 Z3028 121),(R Z5556 u93 93),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z436,(R Z4161 u86 86),Z6736,Z436⟩,⟨(R u96 Z1539 96),(R (R Z4761 u78 78) u86 86),Z7408,(R u96 Z1539 96)⟩,⟨(R u79 Z2445 79),(R (R Z5271 u87 87) u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3351,(R Z5711 u106 106),Z3351,Z3351⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4306,Z6889,(R (R Z677 u30 30) u46 46)⟩,⟨(R u68 Z1854 68),(R (R Z4849 u78 78) u106 106),(R Z7572 u104 104),(R u68 Z1854 68)⟩,⟨(R Z2692 u56 56),Z5368,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3564,Z5800,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,Z6176,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4511 u127 127),(R Z7091 u46 46),(R u4 Z990 4)⟩,⟨(R u121 Z2123 121),(R (R Z5097 u86 86) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R Z5485 u91 91),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z250,(R Z4001 u78 78),(R Z6544 u30 30),Z250⟩,⟨Z1315,(R Z4648 u127 127),(R (R Z7279 u46 46) u104 104),Z1315⟩,⟨Z2293,(R (R Z5186 u86 86) u127 127),Z2293,Z2293⟩,⟨Z3092,(R Z5575 u93 93),Z3092,Z3092⟩⟩,⟨⟨Z509,(R (R Z4186 u86 86) u127 127),(R Z6769 u30 30),Z509⟩,⟨(R u65 Z1689 65),(R (R Z4779 u78 78) u87 87),Z7439,(R u65 Z1689 65)⟩,⟨Z2487,(R Z5296 u87 87),Z2487,Z2487⟩,⟨Z3412,Z5732,Z3412,Z3412⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z4343 u91 91),Z6929,(R u95 (R u79 Z748 79) 95)⟩,⟨(R u117 Z1900 117),(R (R (R Z4867 u78 78) u106 106) u127 127),(R (R Z7648 u30 30) u46 46),(R u117 Z1900 117)⟩,⟨(R u53 Z2723 53),(R Z5389 u127 127),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3589,(R Z5822 u127 127),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R Z6280 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4549 u127 127),(R (R Z7131 u30 30) u104 104),(R u53 Z1041 53)⟩,⟨Z2193,(R (R Z5128 u86 86) u106 106),Z2193,Z2193⟩,⟨(R u121 Z2943 121),(R (R Z5508 u91 91) u127 127),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4029 u78 78),Z6622,(R u4 Z335 4)⟩,⟨Z1339,Z4688,Z7321,Z1339⟩,⟨Z2347,(R (R (R Z5212 u87 87) u91 91) u106 106),Z2347,Z2347⟩,⟨Z3158,(R Z5666 u106 106),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z561 4),(R Z4224 u87 87),Z6803,(R u4 Z561 4)⟩,⟨Z1761,(R (R Z4798 u78 78) u127 127),Z7469,Z1761⟩,⟨Z2560,(R Z5320 u91 91),Z2560,Z2560⟩,⟨Z3456,(R Z5755 u106 106),Z3456,Z3456⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4377 u93 93),Z6979,(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1949 u46 46),(R Z4886 u78 78),(R Z7714 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),Z5410,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3674,Z5850,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3879,Z6350,(R u68 Z164 68)⟩,⟨(R Z1154 u31 31),(R Z4580 u106 106),Z7177,(R Z1154 u31 31)⟩,⟨Z2221,(R (R Z5147 u86 86) u127 127),Z2221,Z2221⟩,⟨(R u121 Z2976 121),(R Z5537 u93 93),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4129 u86 86) u91 91),Z6679,(R Z384 u104 104)⟩,⟨(R Z1415 u32 32),(R Z4726 u127 127),Z7370,(R Z1415 u32 32)⟩,⟨Z2407,(R (R (R Z5234 u87 87) u93 93) u127 127),Z2407,Z2407⟩,⟨(R u64 Z3267 64),Z5690,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z607,(R Z4260 u93 93),(R Z6846 u30 30),Z607⟩,⟨Z1815,(R (R Z4817 u78 78) u93 93),(R Z7506 u104 104),Z1815⟩,⟨Z2634,(R (R Z5339 u93 93) u127 127),Z2634,Z2634⟩,⟨Z3530,(R Z5776 u106 106),Z3530,Z3530⟩⟩,⟨⟨Z877,(R Z4398 u93 93),(R Z7031 u46 46),Z877⟩,⟨Z1982,(R (R Z5061 u86 86) u87 87),(R (R Z7757 u30 30) u104 104),Z1982⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z5443 u91 91),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3718,Z5978,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z6118,(R u65 Z21 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4490,Z7071,(R (R Z968 u87 87) u91 91)⟩,⟨Z2039,(R Z5083 u86 86),Z2039,Z2039⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R Z5470 u91 91) u106 106),(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3982 u78 78) u87 87),Z6462,(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z4625,Z7245,(R u121 Z1271 121)⟩,⟨Z2268,(R Z5170 u86 86),Z2268,Z2268⟩,⟨(R u64 Z3057 64),(R Z5560 u93 93),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z453,(R Z4166 u86 86),(R Z6742 u104 104),Z453⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4766 u78 78) u86 86),Z7418,(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u64 Z2460 64),(R (R (R Z5276 u87 87) u106 106) u127 127),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3357,(R (R Z5716 u106 106) u127 127),Z3357,Z3357⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4312 u127 127),Z6896,(R u95 (R u79 Z734 79) 95)⟩,⟨(R Z1865 u104 104),(R Z4853 u78 78),(R (R Z7591 u30 30) u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2698 120),(R Z5373 u106 106),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3570,Z5805,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,Z6202,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4517,Z7100,(R u68 Z1006 68)⟩,⟨Z2140,(R (R Z5103 u86 86) u93 93),Z2140,Z2140⟩,⟨(R u121 Z2931 121),(R Z5489 u91 91),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4008 u78 78),(R Z6550 u30 30),(R (R Z275 u78 78) u86 86)⟩,⟨Z1320,Z4656,Z7290,Z1320⟩,⟨(R Z2318 u46 46),(R (R Z5193 u87 87) u91 91),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3100 u128 128),(R (R Z5580 u93 93) u127 127),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4192 u87 87),Z6776,(R Z518 u15 15)⟩,⟨Z1706,(R (R Z4784 u78 78) u91 91),(R Z7446 u30 30),Z1706⟩,⟨(R Z2503 u128 128),(R (R Z5302 u87 87) u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3424,Z5738,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z4350 u91 91),Z6939,Z758⟩,⟨(R u117 Z1909 117),(R Z4871 u78 78),(R Z7673 u104 104),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z5394,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3595,(R Z5827 u127 127),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3861,(R Z6309 u30 30),(R u4 Z149 4)⟩,⟨Z1088,(R Z4558 u106 106),(R Z7148 u46 46),Z1088⟩,⟨Z2198,(R Z5132 u86 86),Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R Z5524 u93 93),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4040 u78 78),Z6642,(R u4 Z345 4)⟩,⟨Z1355,Z4697,Z7332,Z1355⟩,⟨Z2388,(R (R Z5216 u87 87) u91 91),Z2388,Z2388⟩,⟨Z3203,(R (R Z5671 u106 106) u127 127),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z574 68),(R Z4241 u87 87),(R Z6823 u104 104),(R u68 Z574 68)⟩,⟨Z1765,(R (R (R Z4803 u78 78) u91 91) u106 106),(R (R Z7475 u46 46) u104 104),Z1765⟩,⟨Z2582,(R Z5325 u91 91),Z2582,Z2582⟩,⟨Z3471,(R Z5761 u106 106),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4381 u93 93) u106 106),Z6989,(R u1 Z814 1)⟩,⟨Z1959,(R Z4891 u78 78),(R Z7720 u104 104),Z1959⟩,⟨(R u117 Z2748 117),(R Z5417 u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3684,(R Z5856 u127 127),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R Z6362 u30 30),(R u68 Z168 68)⟩,⟨Z1185,(R Z4584 u106 106),Z7190,Z1185⟩,⟨Z2225,(R (R Z5151 u86 86) u106 106),Z2225,Z2225⟩,⟨Z2999,(R (R Z5542 u93 93) u106 106),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4134 u86 86) u93 93),(R Z6694 u46 46),(R u1 Z398 1)⟩,⟨(R u96 Z1431 96),(R Z4730 u127 127),(R Z7383 u104 104),(R u96 Z1431 96)⟩,⟨Z2415,(R Z5256 u87 87),Z2415,Z2415⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z5695,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4273 u106 106),(R Z6865 u46 46),(R Z620 u15 15)⟩,⟨(R u4 Z1822 4),(R (R Z4821 u78 78) u93 93),(R Z7518 u46 46),(R u4 Z1822 4)⟩,⟨Z2649,Z5355,Z2649,Z2649⟩,⟨Z3536,(R Z5781 u106 106),Z3536,Z3536⟩⟩,⟨⟨Z887,(R Z4409 u93 93),Z7046,Z887⟩,⟨Z1987,(R (R Z5065 u86 86) u87 87),(R (R Z7763 u30 30) u46 46),Z1987⟩,⟨(R u117 Z2787 117),(R Z5447 u91 91),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3726,Z5998,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,Z6138,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4501,Z7077,(R u4 Z976 4)⟩,⟨Z2083,(R (R (R Z5088 u86 86) u91 91) u93 93),Z2083,Z2083⟩,⟨(R u57 Z2916 57),(R Z5474 u91 91),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3987 u78 78),(R Z6494 u30 30),(R u65 Z219 65)⟩,⟨Z1296,Z4632,(R (R Z7253 u30 30) u46 46),Z1296⟩,⟨Z2276,(R Z5176 u86 86),Z2276,Z2276⟩,⟨(R u64 Z3065 64),(R (R Z5565 u93 93) u127 127),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z462,(R Z4170 u86 86),Z6749,Z462⟩,⟨(R u96 Z1643 96),(R (R (R Z4770 u78 78) u87 87) u93 93),Z7427,(R u96 Z1643 96)⟩,⟨(R u64 Z2464 64),(R Z5283 u87 87),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3376,Z5723,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z738 79),(R Z4325 u91 91),Z6904,(R u79 Z738 79)⟩,⟨(R u53 Z1879 53),(R (R Z4858 u78 78) u127 127),Z7615,(R u53 Z1879 53)⟩,⟨(R u120 Z2704 120),(R Z5377 u106 106),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3578,(R Z5810 u127 127),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3809,Z6222,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4530,(R Z7112 u104 104),(R u68 Z1013 68)⟩,⟨(R Z2157 u46 46),(R (R Z5107 u86 86) u93 93),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2935 121),(R Z5496 u91 91),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z281,(R Z4016 u78 78),(R (R Z6556 u30 30) u46 46),Z281⟩,⟨Z1328,(R Z4670 u127 127),(R Z7297 u30 30),Z1328⟩,⟨Z2322,(R Z5199 u87 87),Z2322,Z2322⟩,⟨(R Z3104 u128 128),Z5654,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4198 u87 87) u93 93),(R Z6783 u30 30),(R Z543 u91 91)⟩,⟨Z1724,(R (R Z4789 u78 78) u106 106),(R Z7450 u30 30),Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5311 u87 87) u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,Z5744,Z3430,Z3430⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4362 u91 91),Z6943,(R (R Z781 u15 15) u32 32)⟩,⟨(R u117 Z1917 117),(R Z4876 u78 78),(R Z7692 u30 30),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z5398,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3629,(R Z5836 u127 127),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,Z6320,(R u4 Z154 4)⟩,⟨Z1099,(R Z4565 u106 106),(R Z7158 u104 104),Z1099⟩,⟨Z2207,(R (R Z5137 u86 86) u127 127),Z2207,Z2207⟩,⟨(R u57 Z2951 57),(R Z5529 u93 93),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4045 u78 78) u127 127),(R (R Z6660 u46 46) u104 104),(R u4 Z352 4)⟩,⟨Z1394,Z4704,(R Z7343 u30 30),Z1394⟩,⟨(R Z2398 u78 78),(R (R Z5224 u87 87) u93 93),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3207 u128 128),Z5678,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4248 u87 87),(R Z6829 u30 30),(R u68 Z586 68)⟩,⟨Z1797,(R (R Z4807 u78 78) u91 91),(R Z7483 u46 46),Z1797⟩,⟨Z2602,(R (R Z5330 u93 93) u106 106),Z2602,Z2602⟩,⟨Z3488,(R Z5766 u106 106),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),(R Z4388 u93 93),Z7009,(R u65 Z849 65)⟩,⟨(R Z1971 u104 104),(R Z4896 u78 78),(R (R Z7744 u30 30) u46 46),(R Z1971 u104 104)⟩,⟨Z2753,(R (R Z5422 u91 91) u93 93),Z2753,Z2753⟩,⟨Z3696,Z5866,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3887,Z6376,(R u68 Z172 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z4588 u106 106) u127 127),(R Z7198 u46 46),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2239,(R (R (R Z5156 u86 86) u106 106) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3003 57),(R (R Z5546 u93 93) u106 106),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4143 u86 86),Z6720,(R u65 Z418 65)⟩,⟨Z1436,(R (R Z4752 u78 78) u86 86),(R Z7392 u46 46),Z1436⟩,⟨Z2429,(R Z5260 u87 87),Z2429,Z2429⟩,⟨Z3321,Z5700,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z640 79),Z4284,(R Z6871 u104 104),(R u79 Z640 79)⟩,⟨(R u4 Z1831 4),(R (R Z4839 u78 78) u106 106),(R (R Z7527 u30 30) u46 46),(R u4 Z1831 4)⟩,⟨Z2662,Z5360,Z2662,Z2662⟩,⟨Z3542,(R (R Z5788 u106 106) u127 127),Z3542,Z3542⟩⟩,⟨⟨(R Z911 u86 86),(R Z4414 u93 93),Z7050,(R Z911 u86 86)⟩,⟨Z1998,(R (R Z5070 u86 86) u87 87),Z7800,Z1998⟩,⟨(R u53 Z2819 53),(R (R Z5453 u91 91) u127 127),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3732,Z6042,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z6070,(R u1 Z12 1)⟩,⟨Z917,Z4470,(R Z7058 u30 30),Z917⟩,⟨(R Z2024 u104 104),(R Z5076 u86 86),Z7824,(R Z2024 u104 104)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z5458 u91 91),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3915 u91 91),(R Z6412 u30 30),(R u1 Z180 1)⟩,⟨(R u57 Z1244 57),Z4600,(R Z7209 u104 104),(R u57 Z1244 57)⟩,⟨Z2245,(R Z5162 u86 86),Z2245,Z2245⟩,⟨(R u57 Z3014 57),(R Z5552 u93 93),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4153 u86 86),Z6733,(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R (R Z4758 u78 78) u86 86) u106 106),Z7404,(R (R Z1470 u30 30) u31 31)⟩,⟨Z2438,(R (R Z5268 u87 87) u106 106),Z2438,Z2438⟩,⟨Z3335,(R Z5708 u106 106),Z3335,Z3335⟩⟩,⟨⟨Z663,Z4301,Z6886,Z663⟩,⟨(R u4 Z1838 4),(R Z4846 u78 78),Z7549,(R u4 Z1838 4)⟩,⟨Z2669,Z5365,Z2669,Z2669⟩,⟨Z3550,(R Z5795 u127 127),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R Z6154 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4508,Z7087,(R u4 Z986 4)⟩,⟨(R u57 Z2095 57),(R (R Z5094 u86 86) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R (R Z5480 u91 91) u127 127),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z244,(R (R Z3994 u78 78) u93 93),(R Z6520 u46 46),Z244⟩,⟨Z1312,Z4642,(R Z7272 u104 104),Z1312⟩,⟨(R Z2290 u106 106),(R (R Z5182 u86 86) u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3076,(R (R Z5571 u93 93) u127 127),Z3076,Z3076⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4182 u86 86),Z6766,(R (R Z491 u78 78) u106 106)⟩,⟨Z1659,(R (R Z4776 u78 78) u87 87),(R Z7434 u30 30),Z1659⟩,⟨(R Z2476 u46 46),(R (R Z5291 u87 87) u127 127),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3388,Z5729,Z3388,Z3388⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4337 u91 91),Z6921,(R u95 (R u79 Z743 79) 95)⟩,⟨(R u53 Z1888 53),(R (R Z4863 u78 78) u106 106),(R Z7639 u46 46),(R u53 Z1888 53)⟩,⟨(R u120 Z2710 120),Z5383,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3585,Z5818,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R Z6254 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),Z4545,(R Z7124 u46 46),(R u53 Z1030 53)⟩,⟨(R Z2162 u46 46),(R (R Z5113 u86 86) u93 93),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z5502 u91 91) u127 127),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4024 u78 78),Z6610,(R u79 Z322 79)⟩,⟨Z1336,Z4681,Z7307,Z1336⟩,⟨Z2344,(R (R Z5207 u87 87) u127 127),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z5663 u106 106),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4220 u87 87),Z6790,(R u4 Z555 4)⟩,⟨Z1744,(R Z4794 u78 78),(R Z7464 u46 46),Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5317 u91 91) u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3452,(R Z5752 u127 127),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z791 79),(R Z4374 u93 93),(R Z6976 u104 104),(R u79 Z791 79)⟩,⟨(R Z1945 u46 46),(R (R Z4882 u78 78) u127 127),(R Z7708 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2740 117),Z5405,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,(R Z5842 u127 127),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3876,(R Z6336 u46 46),(R u68 Z161 68)⟩,⟨(R Z1151 u31 31),(R Z4577 u106 106),(R Z7167 u46 46),(R Z1151 u31 31)⟩,⟨Z2217,(R Z5142 u86 86),Z2217,Z2217⟩,⟨(R u57 Z2956 57),(R Z5534 u93 93),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4125 u86 86),(R Z6674 u46 46),(R u68 Z371 68)⟩,⟨Z1404,Z4722,(R (R Z7356 u30 30) u104 104),Z1404⟩,⟨Z2403,(R (R Z5230 u87 87) u93 93),Z2403,Z2403⟩,⟨Z3228,Z5685,Z3228,Z3228⟩⟩,⟨⟨Z595,(R Z4256 u91 91),(R Z6843 u30 30),Z595⟩,⟨Z1808,(R (R Z4814 u78 78) u93 93),(R Z7495 u104 104),Z1808⟩,⟨Z2611,(R Z5335 u93 93),Z2611,Z2611⟩,⟨Z3501,(R Z5772 u106 106),Z3501,Z3501⟩⟩,⟨⟨Z869,(R Z4394 u93 93),(R (R Z7023 u46 46) u104 104),Z869⟩,⟨(R Z1976 u104 104),(R (R Z5057 u86 86) u87 87),(R (R Z7754 u30 30) u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2762 53),(R (R Z5428 u91 91) u93 93),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3713,Z5957,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,Z6110,(R u1 Z16 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z4482,Z7068,(R (R Z964 u87 87) u91 91)⟩,⟨Z2029,(R Z5080 u86 86),(R Z7834 u104 104),Z2029⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R Z5464 u91 91) u106 106),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3977 u78 78) u86 86),Z6430,(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),Z4616,(R Z7232 u104 104),(R u57 Z1253 57)⟩,⟨Z2258,(R Z5166 u86 86),Z2258,Z2258⟩,⟨(R u121 Z3039 121),(R Z5557 u93 93),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z440,(R Z4162 u86 86),Z6737,Z440⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R Z4762 u78 78) u86 86),Z7411,(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨(R Z2448 u127 127),(R (R Z5272 u87 87) u106 106),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3352,(R Z5712 u106 106),Z3352,Z3352⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4309 u127 127),Z6890,(R (R Z678 u30 30) u46 46)⟩,⟨(R u68 Z1859 68),(R Z4850 u78 78),Z7575,(R u68 Z1859 68)⟩,⟨(R u120 Z2693 120),Z5370,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3566,(R Z5801 u127 127),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z6190,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4512 u127 127),Z7092,(R u68 Z999 68)⟩,⟨(R u121 Z2125 121),(R (R Z5099 u86 86) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z5486 u91 91),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z251,(R Z4002 u78 78),(R (R Z6546 u30 30) u104 104),Z251⟩,⟨Z1316,Z4650,(R Z7280 u104 104),Z1316⟩,⟨(R Z2294 u106 106),(R Z5190 u86 86),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3094,(R (R Z5576 u93 93) u127 127),Z3094,Z3094⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4187 u86 86) u127 127),(R Z6773 u104 104),(R Z514 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z4781 u78 78) u87 87),(R Z7440 u46 46),(R u65 Z1692 65)⟩,⟨Z2493,(R (R Z5297 u87 87) u127 127),Z2493,Z2493⟩,⟨Z3413,Z5735,Z3413,Z3413⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4345 u91 91),Z6934,(R u95 (R u79 Z750 79) 95)⟩,⟨(R u117 Z1903 117),(R Z4868 u78 78),(R Z7649 u30 30),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),Z5390,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3591,Z5823,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,Z6300,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4552 u127 127),(R (R Z7133 u30 30) u46 46),(R u53 Z1043 53)⟩,⟨Z2194,(R Z5129 u86 86),Z2194,Z2194⟩,⟨(R u121 Z2944 121),(R Z5521 u93 93),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4032 u78 78),(R Z6630 u104 104),(R u4 Z339 4)⟩,⟨Z1340,(R Z4689 u127 127),Z7327,Z1340⟩,⟨Z2376,(R (R Z5213 u87 87) u91 91),Z2376,Z2376⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z5667 u106 106),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4228 u87 87),Z6810,(R u4 Z563 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z7470 u46 46),(R Z1762 u106 106)⟩,⟨Z2576,(R Z5321 u91 91),Z2576,Z2576⟩,⟨Z3458,(R Z5758 u106 106),Z3458,Z3458⟩⟩,⟨⟨(R u96 Z803 96),(R Z4378 u93 93),Z6985,(R u96 Z803 96)⟩,⟨(R Z1950 u46 46),(R Z4887 u78 78),Z7715,(R Z1950 u46 46)⟩,⟨(R u117 Z2744 117),(R Z5411 u127 127),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3675,(R Z5851 u127 127),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,Z6351,(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),(R Z4581 u106 106),Z7181,(R Z1155 u31 31)⟩,⟨Z2222,(R (R Z5148 u86 86) u106 106),Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R Z5539 u93 93),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z387,(R (R Z4130 u86 86) u91 91),Z6681,Z387⟩,⟨Z1418,(R Z4727 u127 127),Z7374,Z1418⟩,⟨Z2409,(R Z5247 u87 87),Z2409,Z2409⟩,⟨(R u64 Z3270 64),Z5691,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z609,Z4265,(R Z6857 u104 104),Z609⟩,⟨Z1816,(R (R Z4818 u78 78) u93 93),(R Z7508 u46 46),Z1816⟩,⟨Z2635,Z5352,Z2635,Z2635⟩,⟨Z3531,(R Z5777 u106 106),Z3531,Z3531⟩⟩,⟨⟨Z879,(R Z4400 u93 93),Z7038,Z879⟩,⟨Z1984,(R (R Z5062 u86 86) u87 87),(R (R Z7759 u30 30) u46 46),Z1984⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z5444 u91 91) u106 106),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3719,Z5982,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R Z6129 u30 30),(R u65 Z22 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4491,(R Z7072 u30 30),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2053 u56 56),(R Z5085 u86 86),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R Z5471 u91 91) u106 106),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3984 u78 78) u87 87),(R Z6470 u104 104),(R u65 Z213 65)⟩,⟨(R (R Z1282 u91 91) u93 93),Z4626,(R Z7250 u30 30),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2273,(R (R Z5171 u86 86) u127 127),Z2273,Z2273⟩,⟨Z3061,(R Z5561 u93 93),Z3061,Z3061⟩⟩,⟨⟨Z456,(R Z4167 u86 86),Z6743,Z456⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R (R Z4767 u78 78) u86 86) u127 127),(R Z7419 u46 46),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2461,(R Z5277 u87 87),Z2461,Z2461⟩,⟨Z3359,Z5717,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4313 u91 91) u93 93),(R Z6897 u46 46),(R u79 Z735 79)⟩,⟨Z1871,(R Z4854 u78 78),(R (R Z7593 u30 30) u46 46),Z1871⟩,⟨(R u120 Z2699 120),(R Z5374 u106 106),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3574,(R Z5806 u127 127),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3805,Z6206,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4520,(R Z7101 u104 104),(R u68 Z1008 68)⟩,⟨Z2145,(R (R Z5104 u86 86) u93 93),Z2145,Z2145⟩,⟨(R u121 Z2932 121),(R Z5491 u91 91),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4009 u78 78) u106 106),(R (R Z6553 u30 30) u46 46),(R Z277 u86 86)⟩,⟨Z1322,Z4665,Z7294,Z1322⟩,⟨(R Z2319 u46 46),(R (R Z5194 u87 87) u93 93),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3101 u128 128),(R Z5584 u93 93),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z523,(R (R Z4193 u87 87) u91 91),Z6780,Z523⟩,⟨Z1712,(R (R Z4785 u78 78) u93 93),(R (R Z7447 u30 30) u104 104),Z1712⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5305 u87 87),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3425,Z5740,Z3425,Z3425⟩⟩,⟨⟨Z773,(R Z4358 u91 91),(R Z6940 u104 104),Z773⟩,⟨(R u117 Z1911 117),(R Z4873 u78 78),(R (R Z7674 u46 46) u104 104),(R u117 Z1911 117)⟩,⟨(R u53 Z2729 53),Z5395,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3596,Z5830,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3862,(R Z6310 u30 30),(R u4 Z150 4)⟩,⟨Z1095,(R Z4559 u106 106),Z7149,Z1095⟩,⟨Z2200,(R Z5133 u86 86),Z2200,Z2200⟩,⟨(R u57 Z2948 57),(R Z5525 u93 93),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4041 u78 78),Z6644,(R u4 Z346 4)⟩,⟨(R Z1363 u31 31),Z4698,(R Z7337 u104 104),(R Z1363 u31 31)⟩,⟨(R Z2395 u106 106),(R (R Z5219 u87 87) u91 91),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3204,Z5672,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z577 68),(R Z4242 u87 87),Z6824,(R u68 Z577 68)⟩,⟨Z1776,(R (R Z4804 u78 78) u91 91),(R Z7476 u104 104),Z1776⟩,⟨Z2583,(R (R Z5326 u91 91) u127 127),Z2583,Z2583⟩,⟨Z3472,(R Z5762 u106 106),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4382 u93 93) u106 106),(R (R Z6995 u30 30) u104 104),(R u65 Z840 65)⟩,⟨Z1968,(R Z4892 u78 78),Z7724,Z1968⟩,⟨(R u117 Z2749 117),(R (R Z5419 u91 91) u93 93),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3690,Z5860,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R Z6364 u30 30),(R u68 Z169 68)⟩,⟨(R Z1205 u56 56),(R (R Z4585 u106 106) u127 127),Z7191,(R Z1205 u56 56)⟩,⟨Z2236,(R (R Z5152 u86 86) u106 106),Z2236,Z2236⟩,⟨(R u57 Z3000 57),(R (R Z5543 u93 93) u106 106),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4136 u86 86) u93 93),Z6701,(R u1 Z401 1)⟩,⟨(R u96 Z1432 96),(R Z4731 u127 127),(R (R Z7384 u46 46) u104 104),(R u96 Z1432 96)⟩,⟨Z2418,(R (R Z5257 u87 87) u127 127),Z2418,Z2418⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z5696,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4274 u106 106),Z6866,(R Z621 u15 15)⟩,⟨(R u4 Z1825 4),(R (R Z4823 u78 78) u93 93),Z7519,(R u4 Z1825 4)⟩,⟨Z2658,Z5356,Z2658,Z2658⟩,⟨Z3538,(R (R Z5782 u106 106) u127 127),Z3538,Z3538⟩⟩,⟨⟨Z888,(R Z4410 u93 93),(R Z7047 u104 104),Z888⟩,⟨Z1990,(R (R Z5066 u86 86) u87 87),(R (R Z7764 u30 30) u46 46),Z1990⟩,⟨Z2806,(R Z5449 u91 91),Z2806,Z2806⟩,⟨Z3727,(R Z6006 u104 104),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,Z6140,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4502,(R Z7078 u46 46),(R u4 Z978 4)⟩,⟨(R u57 Z2086 57),(R (R Z5090 u86 86) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),(R Z5475 u91 91),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z225,(R Z3988 u78 78),(R Z6496 u30 30),Z225⟩,⟨Z1302,Z4637,(R Z7254 u30 30),Z1302⟩,⟨Z2278,(R (R Z5177 u86 86) u127 127),Z2278,Z2278⟩,⟨(R u64 Z3069 64),(R Z5566 u93 93),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z464,(R Z4177 u86 86),Z6752,Z464⟩,⟨(R u96 Z1644 96),(R (R Z4772 u78 78) u87 87),(R Z7428 u104 104),(R u96 Z1644 96)⟩,⟨(R u64 Z2471 64),(R (R Z5284 u87 87) u127 127),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3380,(R Z5724 u127 127),Z3380,Z3380⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z4328 u91 91),Z6910,(R u95 (R u79 Z739 79) 95)⟩,⟨(R u53 Z1881 53),(R (R Z4859 u78 78) u106 106),(R (R Z7619 u46 46) u104 104),(R u53 Z1881 53)⟩,⟨(R u120 Z2705 120),(R Z5379 u106 106),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3579,Z5814,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,Z6224,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4533,Z7113,(R u68 Z1015 68)⟩,⟨(R Z2158 u46 46),(R (R Z5108 u86 86) u93 93),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2936 121),(R Z5497 u91 91),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z291,(R Z4017 u78 78),(R Z6560 u30 30),Z291⟩,⟨Z1329,(R Z4671 u127 127),(R Z7301 u104 104),Z1329⟩,⟨Z2325,(R Z5200 u87 87),Z2325,Z2325⟩,⟨Z3105,Z5655,Z3105,Z3105⟩⟩,⟨⟨Z546,(R Z4206 u87 87),Z6785,Z546⟩,⟨Z1726,(R Z4790 u78 78),(R Z7451 u30 30),Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5312 u87 87) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,Z5745,Z3441,Z3441⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4364 u91 91),Z6952,(R (R Z782 u15 15) u32 32)⟩,⟨Z1924,(R Z4877 u78 78),(R (R Z7693 u30 30) u46 46),Z1924⟩,⟨(R u53 Z2736 53),Z5400,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R Z5837 u127 127),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3868,(R Z6326 u104 104),(R u4 Z156 4)⟩,⟨(R Z1100 u30 30),(R Z4566 u106 106),(R (R Z7159 u46 46) u104 104),(R Z1100 u30 30)⟩,⟨Z2210,(R (R Z5138 u86 86) u106 106),Z2210,Z2210⟩,⟨(R u57 Z2952 57),(R Z5530 u93 93),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4046 u78 78) u127 127),(R Z6662 u104 104),(R u4 Z353 4)⟩,⟨Z1396,(R Z4705 u127 127),Z7345,Z1396⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R (R Z5225 u87 87) u93 93) u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),(R Z5679 u127 127),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4249 u87 87) u127 127),(R Z6835 u46 46),(R u68 Z587 68)⟩,⟨Z1799,(R (R Z4808 u78 78) u91 91),(R Z7484 u46 46),Z1799⟩,⟨Z2607,(R Z5331 u93 93),Z2607,Z2607⟩,⟨Z3489,(R (R Z5767 u106 106) u127 127),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R Z4389 u93 93),(R Z7010 u104 104),(R u65 Z851 65)⟩,⟨(R Z1972 u104 104),(R (R Z4897 u78 78) u127 127),(R (R Z7748 u30 30) u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2758 53),(R (R Z5423 u91 91) u93 93),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3707,(R Z5867 u127 127),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3889,Z6382,(R u68 Z173 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4589,Z7199,(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2240,(R Z5157 u86 86),Z2240,Z2240⟩,⟨(R u57 Z3010 57),(R (R Z5548 u93 93) u106 106),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4146 u86 86),Z6724,(R u65 Z421 65)⟩,⟨(R u96 Z1438 96),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z7393 u46 46),(R u96 Z1438 96)⟩,⟨(R u79 Z2431 79),(R Z5261 u87 87),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3323,(R Z5701 u127 127),Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4285,(R Z6874 u46 46),(R (R Z650 u78 78) u93 93)⟩,⟨(R u4 Z1833 4),(R Z4840 u78 78),(R Z7528 u30 30),(R u4 Z1833 4)⟩,⟨Z2663,Z5361,Z2663,Z2663⟩,⟨Z3545,Z5789,Z3545,Z3545⟩⟩,⟨⟨(R Z913 u86 86),(R Z4416 u93 93),Z7053,(R Z913 u86 86)⟩,⟨Z2014,(R (R Z5071 u86 86) u87 87),(R Z7803 u104 104),Z2014⟩,⟨(R u53 Z2820 53),(R (R Z5454 u91 91) u106 106),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3733,Z6044,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36997 ok36997)

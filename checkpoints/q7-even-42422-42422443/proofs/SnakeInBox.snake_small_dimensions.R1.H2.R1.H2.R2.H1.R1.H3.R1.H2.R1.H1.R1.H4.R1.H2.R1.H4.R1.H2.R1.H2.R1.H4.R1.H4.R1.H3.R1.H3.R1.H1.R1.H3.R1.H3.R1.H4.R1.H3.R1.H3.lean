import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s22284 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139647037456412) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 7896044228741662457902) (lf 15503532199) (lf 15503532199)) (node (lf 6107521091) (lf 7674566191972782178324) (lf 6107521091) (lf 6107521091)) (lf 17114734831)) (node (node (lf 10403045515) (lf 1080981567373705302) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 1135024762163773526) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448521) (lf 8560226081394077073430) (lf 14027448521) (lf 14027448521)) (lf 16712016089)) (node (node (lf 12013756563) (lf 1144009971319816220) (lf 12013756563) (lf 12013756563)) (node (lf 16577405079) (lf 5903633720499123699724) (lf 16577405079) (lf 16577405079)) (node (lf 1777865) (lf 8117504229121800667168) (lf 1777865) (lf 1777865)) (lf 3178785)) (node (node (lf 51129237069837) (lf 1144008871808172062) (lf 51129237069837) (lf 51129237069837)) (node (lf 140200551866543) (lf 7305586271203111387150) (lf 140200551866543) (lf 140200551866543)) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 1597579) (lf 138546786844679) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 9372080992216517935150) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 8191237155624174780436) (lf 114912724082829) (lf 114912724082829)) (lf 16175194321)) (node (node (lf 918828891447050372) (lf 1135033558861054054) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 9372081028500401651824) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 8191102050933888303130) (lf 14430134467) (lf 14430134467)) (lf 14093884496544902529086)) (node (node (lf 10256777027746147745798) (lf 1080966172666970140) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 7231817308207136849932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810637) (lf 8117396151526836600880) (lf 1810637) (lf 1810637)) (lf 3522881)) (node (node (lf 18144022421519) (lf 918836583665713182) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624713411) (lf 6789122473134578204686) (lf 13624713411) (lf 13624713411)) (lf 16712081641) (lf 3375485))) (node (node (node (lf 581639) (lf 963865983540641799) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 7896125300132025040954) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 7674539171474529533974) (lf 44535523106831) (lf 44535523106831)) (lf 2023603)) (node (node (lf 1187857) (lf 102258473943068) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1130504672277626912) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587207) (lf 8191327230915257237530) (lf 48934106587207) (lf 48934106587207)) (lf 139654890193136)) (node (node (lf 10268893333) (lf 1117005965339246620) (lf 10268893333) (lf 10268893333)) (node (lf 1126002723126591642) (lf 8191102043237306908684) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587351) (lf 8191246182614638837816) (lf 17114587351) (lf 17114587351)) (lf 3490127)) (node (node (lf 86441664369572614550798358) (lf 1144031961552699422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 56630687948871) (lf 7674674275065304383502) (lf 56630687948871) (lf 56630687948871)) (lf 1958059) (lf 94560953008133))) (node (node (node (lf 1646725) (lf 1135009369000722439) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 9298086866831360507980) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606491791) (lf 8191102048734865047574) (lf 131406606491791) (lf 131406606491791)) (lf 16712130775)) (node (node (lf 11879456909) (lf 94564040146972) (lf 11879456909) (lf 11879456909)) (node (lf 3825639445) (lf 5903597691702104670220) (lf 3825639445) (lf 3825639445)) (node (lf 8191327264458147414166) (lf 7969822190140798730272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 50029859659787) (lf 1135033558256893980) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389042221) (lf 8191345237617185357836) (lf 8389042221) (lf 8389042221)) (node (lf 1777825) (lf 8560226107782356140102) (lf 1777825) (lf 1777825)) (lf 3440987)) (node (node (lf 88253503491431971867082756) (lf 8486340038001930223660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 8191029990041315360788) (lf 5973286981) (lf 5973286981)) (lf 1941709) (lf 6040027141)))) (node (node (node (node (lf 286727) (lf 102263507337246) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 9298077843139431333934) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 8560009907512451268628) (lf 13758980235) (lf 13758980235)) (lf 16040911055)) (node (node (lf 13624369291) (lf 1135024762902249558) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221927) (lf 9298239994716249522262) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 8560280124589605617686) (lf 16174948557) (lf 16174948557)) (lf 1024123)) (node (node (lf 83417800140907063963435012) (lf 963869282075574300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819161239) (lf 7010438364923710062604) (lf 12819161239) (lf 12819161239)) (node (lf 52233044189211) (lf 8191327234213792120864) (lf 52233044189211) (lf 52233044189211)) (lf 3162407)) (node (node (lf 51129505521685) (lf 963865983540641822) (lf 51129505521685) (lf 51129505521685)) (node (lf 516145) (lf 8191029986742780477454) (lf 516145) (lf 516145)) (lf 1108016365787996358) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 139647037456414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 9150503893848021368884) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 8191291198819703324692) (lf 130306155323533) (lf 130306155323533)) (lf 16175177905)) (node (node (lf 43433863667727) (lf 1135039055815114759) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 1130524462279262222) (lf 7583703087) (lf 7583703087)) (node (lf 14832787653) (lf 8191147086930162090010) (lf 14832787653) (lf 14832787653)) (lf 17114783967)) (node (node (lf 963853893275631750) (lf 927853678659469340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622825) (lf 8117261023746805940236) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938767) (lf 8560145030894435418160) (lf 52232909938767) (lf 52232909938767)) (lf 3260741)) (node (node (lf 52229017165839) (lf 1144016568389681182) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161633475) (lf 7969714093854136991758) (lf 14161633475) (lf 14161633475)) (lf 909421) (lf 3473789))) (node (node (node (lf 1630343) (lf 98962086723591) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 927843783860142138) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 6493974572352735019030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 137455463973042)) (node (node (lf 5435957263) (lf 6040043548) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 1130524463487221792) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 6494001599448057430048) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 10805780629) (lf 1035945568885194780) (lf 10805780629) (lf 10805780629)) (node (lf 483357) (lf 8191147079233580695564) (lf 483357) (lf 483357)) (node (lf 14967087321) (lf 8191291221909447508030) (lf 14967087321) (lf 14967087321)) (lf 3342673)) (node (node (lf 1318945) (lf 1135033558256893982) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 8191246159524894654478) (lf 127007486173379) (lf 127007486173379)) (lf 1126030764565676202) (lf 95666571690012))) (node (node (node (lf 1384601) (lf 927853682350473292) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 9298276018015710412876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 8560081966206000955414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2089207)) (node (node (lf 7674638256168252850316) (lf 1135001672419213340) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 5534689831825006821388) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 7969849211738563002400) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 10403070090) (lf 1144046255204073500) (lf 10403070090) (lf 10403070090)) (node (lf 4228341807) (lf 5903624714399380570126) (lf 4228341807) (lf 4228341807)) (node (lf 15906709701) (lf 8191345269503022563398) (lf 15906709701) (lf 15906709701)) (lf 3342685)) (node (node (lf 99517413531813) (lf 9371909854331165917228) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 6789095454835348815892) (lf 7047159881) (lf 7047159881)) (lf 15906480301) (lf 126450682527749)))) (node (node (node (node (lf 548883) (lf 117656804573214) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 9298122879135705120814) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 8560081965106489327636) (lf 1679437) (lf 1679437)) (lf 16040714415)) (node (node (lf 80999653353768227677749252) (lf 138546787336197) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 1135039055815114842) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855378520966094717072) (lf 7010483408616565243930) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2072827)) (node (node (lf 12147925139) (lf 1116991671687872540) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287270054) (lf 7969669056758351577100) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584816600607743361050) (lf 8191210142822503530532) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359023)) (node (node (lf 1946329101) (lf 837768490630152222) (lf 1946329101) (lf 1946329101)) (node (lf 4228259873) (lf 6789095451536813932558) (lf 4228259873) (lf 4228259873)) (lf 66528037642343) (lf 3424627))) (node (node (node (lf 565253) (lf 94566926204972) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1116991671688183860) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 8191345242015231868948) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 958547)) (node (node (lf 113809185431691) (lf 1144050653720461432) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524526737) (lf 1130525562327777302) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564237461) (lf 8117423161029972967450) (lf 14564237461) (lf 14564237461)) (lf 17114587327)) (node (node (lf 3825410071) (lf 1080976068271767580) (lf 3825410071) (lf 3825410071)) (node (lf 1116994424494424216) (lf 7010483400919983849484) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909873183) (lf 8191327243009885143088) (lf 52232909873183) (lf 52232909873183)) (lf 3342663)) (node (node (lf 52228882915351) (lf 963883575726948382) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459208065542299652) (lf 8191093037137563779086) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 614443) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 1144013270325116980) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 9298122885732774887482) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609573945543) (lf 7305631311597431685142) (lf 122609573945543) (lf 122609573945543)) (lf 2023543)) (node (node (lf 3288604689) (lf 138546786844700) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1130525564609478712) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 7674638256163890004000) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 14563942553) (lf 1144031961552699420) (lf 14563942553) (lf 14563942553)) (node (lf 8389091373) (lf 8191183108030599725068) (lf 8389091373) (lf 8389091373)) (node (lf 1827025) (lf 7674737355146901635140) (lf 1827025) (lf 1827025)) (lf 3490135)) (node (node (lf 10625473221738958618640) (lf 1144052852273938462) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466154191170060422) (lf 8560289127390813863950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584194605) (lf 102258473926661))) (node (node (node (lf 1138699) (lf 1080976068271767559) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9371909873022863589454) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 8117396137233185439766) (lf 62127843418129) (lf 62127843418129)) (lf 2039929)) (node (node (lf 1812127763) (lf 918829986595848220) (lf 1812127763) (lf 1812127763)) (node (lf 99517749035156) (lf 6789068428839538032652) (lf 99517749035156) (lf 99517749035156)) (node (lf 12691900403601495359512) (lf 7969876233336327274528) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162391)) (node (node (lf 18143888236565) (lf 837764092583575582) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341871) (lf 8117234003248553295886) (lf 8523341871) (lf 8523341871)) (node (lf 15839592644) (lf 8560280156475442823248) (lf 15839592644) (lf 15839592644)) (lf 3359079)) (node (node (lf 1368103) (lf 9298239971626505338924) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8117261028144852451348) (lf 15638012103) (lf 15638012103)) (lf 7584210991) (lf 131950455947292)))) (node (node (node (node (lf 1138823) (lf 126450682544135) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 9150666020136072118318) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 8117396136133673811988) (lf 51132458639373) (lf 51132458639373)) (lf 13577312605488510992464)) (node (node (lf 112711552835723) (lf 139646903238746) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 9298240003512342544486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 8117288053041151606810) (lf 6107586579) (lf 6107586579)) (lf 14020088513050675347548)) (node (node (lf 47830836387863) (lf 927843783054671900) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989973884518550) (lf 5903651734897633214476) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 51133398229021) (lf 8191210143922015158310) (lf 51133398229021) (lf 51133398229021)) (lf 3391803)) (node (node (lf 18144022454295) (lf 1080962874132037662) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825606689) (lf 8117261024846317568014) (lf 3825606689) (lf 3825606689)) (lf 15638257865) (lf 3424633))) (node (node (node (lf 1613957) (lf 1116987273641295877) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 9298239976024551850036) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 6493947550754970746902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 927820697673220230) (lf 1144052852877934716) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833321) (lf 1130524463084568602) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761350267028) (lf 8191246166121964421146) (lf 118761350267028) (lf 118761350267028)) (lf 2089201)) (node (node (lf 5972893717) (lf 963883575726948380) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 7969714092754625363980) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418591) (lf 7674701319752812838968) (lf 69825364418591) (lf 69825364418591)) (lf 3359055)) (node (node (lf 34636696838159) (lf 1144027563506122782) (lf 34636696838159) (lf 34636696838159)) (node (lf 1679557) (lf 7674638246268285353998) (lf 1679557) (lf 1679557)) (lf 1941707) (lf 3539327))) (node (node (node (lf 1646727) (lf 102263507599418) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 9298239979323086733370) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 8191075027137100775446) (lf 113813078204559) (lf 113813078204559)) (lf 8523800679)) (node (node (lf 10805715087) (lf 837764092583575580) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 1130525566756962392) (lf 1466515) (lf 1466515)) (node (lf 135804653068487) (lf 7010591498306157215776) (lf 135804653068487) (lf 135804653068487)) (lf 3244301)) (node (node (lf 17044376608787) (lf 138546787336220) (lf 17044376608787) (lf 17044376608787)) (node (lf 1024053) (lf 8117504218126684389388) (lf 1024053) (lf 1024053)) (node (lf 1810641) (lf 8191327254005001420868) (lf 1810641) (lf 1810641)) (lf 3277145)) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 7305586274501646270484) (lf 5436416071) (lf 5436416071)) (lf 1974509) (lf 112159112134684))) (node (node (node (lf 9597722763) (lf 1144026464464650316) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 9150666037728258162766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396716465226540187664) (lf 8191237156723686408214) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 13872496543863466033208)) (node (node (lf 14161191059) (lf 1035923578652311580) (lf 14161191059) (lf 14161191059)) (node (lf 12819308711) (lf 7969660049559096819724) (lf 12819308711) (lf 12819308711)) (node (lf 16711885015) (lf 8117459193125526880288) (lf 16711885015) (lf 16711885015)) (lf 3277083)) (node (node (lf 15944730714125) (lf 1035922479140667422) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 5903633721598635327502) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 8560289170271767347292) (lf 1892455) (lf 1892455)) (lf 3506535)) (node (node (lf 10846892702916925472774) (lf 810743596478529582) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 6789122476433113088020) (lf 1663051) (lf 1663051)) (lf 8523735119) (lf 138547391594524))))) (node (node (node (node (node (lf 155653) (lf 94566925828126) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 9297996778346138517550) (lf 11745419427) (lf 11745419427)) (node (lf 6107521035) (lf 7969714097152671875092) (lf 6107521035) (lf 6107521035)) (lf 16175194319)) (node (node (lf 11476787339) (lf 1117010364258517078) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 1144031961552732246) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948559) (lf 8117540252421261557782) (lf 16174948559) (lf 16174948559)) (lf 16712016057)) (node (node (lf 14161240211) (lf 837768490630152220) (lf 14161240211) (lf 14161240211)) (node (lf 12819259559) (lf 6124994649384040972300) (lf 12819259559) (lf 12819259559)) (node (lf 2040025) (lf 8191291205416773091360) (lf 2040025) (lf 2040025)) (lf 3211553)) (node (node (lf 6241361947) (lf 837765192095219742) (lf 6241361947) (lf 6241361947)) (node (lf 17114325167) (lf 7674521152677973508110) (lf 17114325167) (lf 17114325167)) (lf 135805324288199) (lf 3375473))) (node (node (node (lf 1335443) (lf 138547525812254) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 7600896326860307644468) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 7674737328758622568468) (lf 112713566560397) (lf 112713566560397)) (lf 16175194289)) (node (node (lf 918828891648401540) (lf 1117024657037197317) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695688749) (lf 9372081032898448162936) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 6789194537325686030362) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902398014)) (node (node (lf 10256777031044749778950) (lf 1116994970222805020) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416622761) (lf 7305604284502109274124) (lf 12416622761) (lf 12416622761)) (node (lf 2072797) (lf 8191183127821809025072) (lf 2072797) (lf 2072797)) (lf 3547567)) (node (node (lf 34636831121431) (lf 927843783054671902) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161584323) (lf 7010483402019495477262) (lf 14161584323) (lf 14161584323)) (lf 16712016073) (lf 3391869))) (node (node (node (lf 1171591) (lf 95666437832750) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 918836584605384762) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 8117261029244364079126) (lf 52232238784527) (lf 52232238784527)) (lf 2056403)) (node (node (lf 1140973581) (lf 112155286552604) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328720) (lf 1130507970812559392) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 8191345245313766752282) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 10805780631) (lf 1135020364117164060) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 6789194529629104635916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587343) (lf 8191327247407931654200) (lf 17114587343) (lf 17114587343)) (lf 3178833)) (node (node (lf 86441664369572614550798350) (lf 136347495645214) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 98530627489893313900199942) (lf 8191183109130111352846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056395) (lf 94566925828124))) (node (node (node (lf 1253521) (lf 1135009369739460666) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 9298122895628379537484) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 7010555464011580047382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2040055)) (node (node (lf 14026940557) (lf 1035922479140667420) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 7674485122781442850828) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 8117396142730743578656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 50031738740763) (lf 1144040757645852700) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389042205) (lf 8560280119092047478796) (lf 8389042205) (lf 8389042205)) (node (lf 1712289) (lf 8117540278809540624454) (lf 1712289) (lf 1712289)) (lf 3473755)) (node (node (lf 99517413499043) (lf 9297996777246626889772) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 8559964871516177481748) (lf 7047028805) (lf 7047028805)) (lf 1941677) (lf 8926216220)))) (node (node (node (node (lf 548871) (lf 102258473943047) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 927837186790375470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 7674638249566820237332) (lf 13893198019) (lf 13893198019)) (lf 16040911023)) (node (node (lf 7453250302387237781643) (lf 1144031962022789206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 9298276023513268551766) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 8560289131788860375062) (lf 14027432081) (lf 14027432081)) (lf 1040507)) (node (node (lf 10182728842672787832836) (lf 98962086723612) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577454231) (lf 7231799293808627335180) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825608357357961290) (lf 8191345248612301635616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227943)) (node (node (lf 2214830093) (lf 95663551791134) (lf 2214830093) (lf 2214830093)) (node (lf 516129) (lf 8559964868217642598414) (lf 516129) (lf 516129)) (lf 1108016365787996326) (lf 3482023))) (node (node (node (lf 106501) (lf 810742499852582956) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 927840485325258804) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 8560226080294565445652) (lf 121509793800333) (lf 121509793800333)) (lf 16175145137)) (node (node (lf 81604190059559036492267526) (lf 1135039056553410672) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703085) (lf 1130525561790906382) (lf 7583703085) (lf 7583703085)) (node (lf 14832787605) (lf 7010591495007622332442) (lf 14832787605) (lf 14832787605)) (lf 17114783935)) (node (node (lf 1253401) (lf 963882476215304220) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8191048000041778364428) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 7674737344151785357360) (lf 69825364451415) (lf 69825364451415)) (lf 3342661)) (node (node (lf 52231030448159) (lf 112156226453534) (lf 52231030448159) (lf 52231030448159)) (node (lf 945866985711370435) (lf 8117288046444081840142) (lf 945866985711370435) (lf 945866985711370435)) (lf 893003) (lf 3506557))) (node (node (node (lf 204807) (lf 98965106933812) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 9298086856935755857978) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 6789122477532624715798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389599349)) (node (node (lf 2214731789) (lf 126450682544156) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1130525562998865952) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 8191102054232423186464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707)) (node (node (lf 12416393365) (lf 1080981565829988380) (lf 12416393365) (lf 12416393365)) (node (lf 1024059) (lf 7010591487311040937996) (lf 1024059) (lf 1024059)) (node (lf 1827037) (lf 8191327250706466537534) (lf 1827037) (lf 1827037)) (lf 3408215)) (node (node (lf 2214846493) (lf 1117024657037197342) (lf 2214846493) (lf 2214846493)) (node (lf 127008023109831) (lf 8191291195521168441358) (lf 127008023109831) (lf 127008023109831)) (lf 1941613) (lf 98959536390149))) (node (node (node (lf 1646745) (lf 963882479369502796) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907596) (lf 9372081008709192351820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125265038) (lf 7010591492808599076886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577781975)) (node (node (lf 1204243) (lf 1144008871808172060) (lf 1204243) (lf 1204243)) (node (lf 101167217918116) (lf 5682263784414951669772) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526426882121) (lf 8117423164328507850784) (lf 66526426882121) (lf 66526426882121)) (lf 3227925)) (node (node (lf 12483518610) (lf 1135043453861691420) (lf 12483518610) (lf 12483518610)) (node (lf 4228341791) (lf 6493920524759159963662) (lf 4228341791) (lf 4228341791)) (node (lf 15906709669) (lf 8191327260602071187536) (lf 15906709669) (lf 15906709669)) (lf 3162463)) (node (node (lf 11611218085) (lf 1135001672419590188) (lf 11611218085) (lf 11611218085)) (node (lf 13490512069) (lf 7010456383720266088468) (lf 13490512069) (lf 13490512069)) (lf 7584211047) (lf 126452897726492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926216222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 9371909855430677545006) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 7010591491709087449108) (lf 51132727140421) (lf 51132727140421)) (lf 9372026984762097385646)) (node (node (lf 81000833945388945089052676) (lf 138547391594586) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 1135043453861691482) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 7305631313796454940698) (lf 1728595) (lf 1728595)) (lf 2089211)) (node (node (lf 12147957909) (lf 1135006070465789980) (lf 12147957909) (lf 12147957909)) (node (lf 1107989974287270038) (lf 8117243009348296425484) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825607806998102042) (lf 8191147093527231856678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440943)) (node (node (lf 51129237020685) (lf 918833285130780702) (lf 51129237020685) (lf 51129237020685)) (node (lf 466993) (lf 7010456380421731205134) (lf 466993) (lf 466993)) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 1155205) (lf 1035922479140667397) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 1135006070466101300) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 8560280123490093989908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974947)) (node (node (lf 113811198713999) (lf 1144052852273938437) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849709) (lf 1130491477735243802) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832672917) (lf 8191210137324945391642) (lf 14832672917) (lf 14832672917)) (lf 9408965512754617893054)) (node (node (lf 5972893719) (lf 1117004865827602460) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 7231844329804901122060) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 8191345257408394657840) (lf 69825364451359) (lf 69825364451359)) (lf 3375437)) (node (node (lf 34636696870927) (lf 113255738097694) (lf 34636696870927) (lf 34636696870927)) (node (lf 13758931139) (lf 6789194530728616263694) (lf 13758931139) (lf 13758931139)) (lf 109412288176133264657432618) (lf 3441023))) (node (node (node (lf 1187975) (lf 1144013269854748679) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1135009369000984634) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 7674566193072293806102) (lf 114912858267791) (lf 114912858267791)) (lf 8523817079)) (node (node (lf 5436088337) (lf 139646432690204) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1130525565012131902) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 8117360113933724549152) (lf 122609976631495) (lf 122609976631495)) (lf 3260681)) (node (node (lf 14564139161) (lf 126450683035676) (lf 14564139161) (lf 14564139161)) (node (lf 8389091357) (lf 8117423153333391573004) (lf 8389091357) (lf 8389091357)) (node (lf 1826977) (lf 7969930296323065118788) (lf 1826977) (lf 1826977)) (lf 3178841)) (node (node (lf 10805772432) (lf 783720899202629676) (lf 10805772432) (lf 10805772432)) (node (lf 8486466157489772093574) (lf 5903633724897170210836) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8389501005) (lf 102258473926663))) (node (node (node (lf 1006739467) (lf 1117004866700378188) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 1135020364117262414) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226540220488) (lf 8191183113528157863958) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 66527500640313)) (node (node (lf 10134659219) (lf 927837185984806940) (lf 10134659219) (lf 10134659219)) (node (lf 101167217803412) (lf 7010429357724455305228) (lf 101167217803412) (lf 101167217803412)) (node (lf 12691900403601495359512) (lf 8191237162221244547104) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3211543)) (node (node (lf 18143888236557) (lf 927836086473162782) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341855) (lf 8191020979543525720078) (lf 8523341855) (lf 8523341855)) (node (lf 15839592612) (lf 8560289163674697580624) (lf 15839592612) (lf 15839592612)) (lf 3408231)) (node (node (lf 25841275035683) (lf 9372026947921477763116) (lf 25841275035683) (lf 25841275035683)) (node (lf 14027399365) (lf 8191048004439824875540) (lf 14027399365) (lf 14027399365)) (lf 8523735143) (lf 136347495137285)))) (node (node (node (node (lf 1204359) (lf 131950455947294) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 9298239972726016966702) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 8191183112428646236180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510992432)) (node (node (lf 112711552868493) (lf 139646433181703) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 9298276032309361573990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761491) (lf 8191075029336124031002) (lf 1761491) (lf 1761491)) (lf 139105000063196)) (node (node (lf 47830836371475) (lf 963872580610506780) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 6493947545257412608012) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 8191246172719034187814) (lf 68725718605853) (lf 68725718605853)) (lf 3506491)) (node (node (lf 18144022454287) (lf 1116991671687872542) (lf 18144022454287) (lf 18144022454287)) (node (lf 1441185969377509408) (lf 8191048001141289992206) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 15638257833) (lf 3449251))) (node (node (node (lf 122887) (lf 1135001673023848492) (lf 122887) (lf 122887)) (node (lf 3154468875) (lf 9298276004821570879540) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898083468) (lf 6789095455934860443670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 111830139851395718072385586)) (node (node (lf 7600842263877932630150) (lf 94560953024540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030833297) (lf 999883786316136474) (lf 132503030833297) (lf 132503030833297)) (node (lf 120960373522580) (lf 8117504225823265783834) (lf 120960373522580) (lf 120960373522580)) (lf 2072825)) (node (node (lf 3825475609) (lf 113255738097692) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 8117288045344570212364) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364353055) (lf 7969849224932702535736) (lf 69825364353055) (lf 69825364353055)) (lf 3408207)) (node (node (lf 52228882882575) (lf 117653784674334) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 8191147080333092323342) (lf 1630279) (lf 1630279)) (lf 1941675) (lf 2013495301))) (node (node (node (lf 1187973) (lf 102260621656071) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 9298276008120105762874) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439694991) (lf 8560009908611962896406) (lf 122609439694991) (lf 122609439694991)) (lf 8523800663)) (node (node (lf 11879456911) (lf 918828887084204060) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 1130525567025397852) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 7231952427191074488352) (lf 122609976533143) (lf 122609976533143)) (lf 3260685)) (node (node (lf 32437673631771) (lf 139646433181724) (lf 32437673631771) (lf 32437673631771)) (node (lf 368669) (lf 8191291194421656813580) (lf 368669) (lf 368669)) (node (lf 14832771233) (lf 8560262135479863541828) (lf 14832771233) (lf 14832771233)) (lf 3342681)) (node (node (lf 11476967587) (lf 9150395803058917769260) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 7674521155976508391444) (lf 5973286983) (lf 5973286983)) (lf 16175177933) (lf 112159246352412))) (node (node (node (lf 10403029131) (lf 1135020364117164037) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 9298239990318203011150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 8117459187627968741398) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16712130793)) (node (node (lf 10403111059) (lf 1080959575597105180) (lf 10403111059) (lf 10403111059)) (node (lf 12819308695) (lf 8117234002149041668108) (lf 12819308695) (lf 12819308695)) (node (lf 14564384921) (lf 8191246169420499304480) (lf 14564384921) (lf 14564384921)) (lf 3408159)) (node (node (lf 1946378261) (lf 1080958476085461022) (lf 1946378261) (lf 1946378261)) (node (lf 69823216607263) (lf 6493929531958414721038) (lf 69823216607263) (lf 69823216607263)) (lf 108203214782563847118798918) (lf 3359083)) (node (node (lf 10847144907794593103878) (lf 9150395804158429397038) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 7010483405318030360596) (lf 5302231115) (lf 5302231115)) (lf 8523735087) (lf 138547525812252))))) (node (node (node (node (node (lf 286725) (lf 94567060045854) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 9371783754641110941742) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 8117288049742616723476) (lf 13893214411) (lf 13893214411)) (lf 16175194287)) (node (node (lf 13624270987) (lf 1135024762163740677) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 9298194958719975735382) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448465) (lf 8191327228716233981974) (lf 14027448465) (lf 14027448465)) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 918833285130780700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259543) (lf 6493929530858903093260) (lf 12819259543) (lf 12819259543)) (node (lf 1777817) (lf 8560226086891635212320) (lf 1777817) (lf 1777817)) (lf 3244321)) (node (node (lf 18143888187405) (lf 918829986595848222) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 7969669057857863204878) (lf 139650796044462) (lf 139650796044462)) (lf 128108608413863) (lf 3408241))) (node (node (node (lf 1597587) (lf 139646903238686) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 9150422829054728552500) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 8560181044298291658772) (lf 121509793849485) (lf 121509793849485)) (lf 16175177961)) (node (node (lf 1171471) (lf 1135039055815114757) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 1130488178395004942) (lf 3288719401) (lf 3288719401)) (node (lf 14564352197) (lf 7010555466210603302938) (lf 14564352197) (lf 14564352197)) (lf 14093884496544365527102)) (node (node (lf 14429659287) (lf 1135009369000722460) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 7674539165976971395084) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 8117423173124600873008) (lf 16980353229) (lf 16980353229)) (lf 3195205)) (node (node (lf 52229017165847) (lf 963872580610506782) (lf 52229017165847) (lf 52229017165847)) (node (lf 13624729795) (lf 7231844330904412749838) (lf 13624729795) (lf 13624729795)) (lf 16712016041) (lf 3416479))) (node (node (node (lf 1237127) (lf 837768495663366196) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 9298077849736501100602) (lf 11611234443) (lf 11611234443)) (node (lf 52232104534031) (lf 8191048005539336503318) (lf 52232104534031) (lf 52232104534031)) (lf 2056371)) (node (node (lf 2214731791) (lf 113254932398108) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026295952) (lf 1130517866417356832) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775720983) (lf 8560289133987883630618) (lf 52232775720983) (lf 52232775720983)) (lf 3416479)) (node (node (lf 12416393367) (lf 1144027563506122780) (lf 12416393367) (lf 12416393367)) (node (lf 483381) (lf 7674638245168773726220) (lf 483381) (lf 483381)) (node (lf 140202699579599) (lf 8191237178713918963774) (lf 140202699579599) (lf 140202699579599)) (lf 3211601)) (node (node (lf 86441664369572614550765582) (lf 138546787336222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 8117423154432903200782) (lf 118211393167559) (lf 118211393167559)) (lf 2056363) (lf 94567060045852))) (node (node (node (lf 1384593) (lf 1144016568860000314) (lf 1384593) (lf 1384593)) (node (lf 792728653582860428) (lf 1144026463994593356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8191291231262545068174) (lf 8117360108436166410262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114783975)) (node (node (lf 11879587985) (lf 1080958476085461020) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 8117206980551277395980) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 8191183119025716002848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326223)) (node (node (lf 85231410240267290920763402) (lf 1117024657037197340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8388976669) (lf 5534689832924518449166) (lf 8388976669) (lf 8388976669)) (node (lf 999920078052524192) (lf 8191327255104513048646) (lf 999920078052524192) (lf 999920078052524192)) (lf 3490139)) (node (node (lf 11611185315) (lf 7896125292435443646508) (lf 11611185315) (lf 11611185315)) (node (lf 5973352521) (lf 5903651739295679725588) (lf 5973352521) (lf 5973352521)) (lf 16980484301) (lf 6040027143)))) (node (node (node (node (lf 155659) (lf 117656670355486) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 9298086850338686091310) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 8117360107336654782484) (lf 13893197963) (lf 13893197963)) (lf 17114718415)) (node (node (lf 1155085) (lf 1144031962157006934) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 9372081014206750490710) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 6493974574551758274586) (lf 16174948553) (lf 16174948553)) (lf 1007707)) (node (node (lf 10182836929063844724740) (lf 1035926877187244060) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577257623) (lf 7305586270103599759372) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357961242) (lf 8560280130087163756576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162411)) (node (node (lf 51129505521677) (lf 1135002771930857502) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228325425) (lf 5903651735997144842254) (lf 4228325425) (lf 4228325425)) (lf 1108016365720617126) (lf 3506545))) (node (node (node (lf 172037) (lf 918828887084204039) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 9298086853637220974644) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 8117540251321749930004) (lf 130305886822541) (lf 130305886822541)) (lf 8892402629997261095088)) (node (node (lf 81605370651179753903570950) (lf 1135043453861691397) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703081) (lf 1130488178931875862) (lf 7583703081) (lf 7583703081)) (node (lf 14161584277) (lf 8117396139432208695322) (lf 14161584277) (lf 14161584277)) (lf 17114718431)) (node (node (lf 1677910037) (lf 112156226453532) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280873) (lf 6493974566855176880140) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909938719) (lf 8191246178216592326704) (lf 52232909938719) (lf 52232909938719)) (lf 3227975)) (node (node (lf 17044242358287) (lf 1135019264605519902) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 8191075022739054264334) (lf 1613893) (lf 1613893)) (lf 909387) (lf 3359103))) (node (node (node (lf 598033) (lf 1135006071070359604) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 8855401027962940342330) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 7010483406417541988374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121131061)) (node (node (lf 3288473613) (lf 131948911771676) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 1130525563401519142) (lf 1482931) (lf 1482931)) (node (lf 103367511432038389123694614) (lf 8560036935707285307424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178761)) (node (node (lf 14563877013) (lf 1117010363385823260) (lf 14563877013) (lf 14563877013)) (node (lf 3959857181) (lf 7674674273965792755724) (lf 3959857181) (lf 3959857181)) (node (lf 14967087265) (lf 8191345265104976052286) (lf 14967087265) (lf 14967087265)) (lf 3424599)) (node (node (lf 2214846489) (lf 1135039055815114782) (lf 2214846489) (lf 2214846489)) (node (lf 7896134315035445444742) (lf 8191327224318187470862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389533805) (lf 98964972404764))) (node (node (node (lf 1646761) (lf 112159112249420) (lf 1646761) (lf 1646761)) (node (lf 1062944631225090188) (lf 963883575995449422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 7674674279463350894614) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 1543675923) (lf 810743593928343580) (lf 1543675923) (lf 1543675923)) (node (lf 101167217918100) (lf 5903624713299868942348) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426882073) (lf 8191210140623480274976) (lf 66526426882073) (lf 66526426882073)) (lf 3277077)) (node (node (lf 12483518602) (lf 1144050653250650140) (lf 12483518602) (lf 12483518602)) (node (lf 8523341883) (lf 7010429358823966933006) (lf 8523341883) (lf 8523341883)) (node (lf 15637979301) (lf 8560262142076933308496) (lf 15637979301) (lf 15637979301)) (lf 3277151)) (node (node (lf 12148121765) (lf 1144008871808548908) (lf 12148121765) (lf 12148121765)) (node (lf 14027399367) (lf 7674539170375017906196) (lf 14027399367) (lf 14027399367)) (lf 8523751535) (lf 131948911755269)))) (node (node (node (node (lf 1138821) (lf 6040043527) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 1135002771931217966) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 7674674278363839266836) (lf 44535388872717) (lf 44535388872717)) (lf 1974385)) (node (node (lf 81000834017453136398098436) (lf 138547525812314) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131404458745999) (lf 1144052852273938522) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 7674566195271317061658) (lf 6107619411) (lf 6107619411)) (lf 2056379)) (node (node (lf 810731505810817156) (lf 1144013269854748700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675349635222) (lf 8191029985643268849676) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810525) (lf 8560081975002093977638) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 6241361941) (lf 927840484519739422) (lf 6241361941) (lf 6241361941)) (node (lf 466977) (lf 7305604285601620901902) (lf 466977) (lf 466977)) (lf 16175145191) (lf 3375481))) (node (node (node (lf 1220741) (lf 1080958477495304236) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 9150620987438333214772) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 8560289130689348747284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974931)) (node (node (lf 113811198697611) (lf 1144052852743716988) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849705) (lf 1130494776270176282) (lf 132503030849705) (lf 132503030849705)) (node (lf 120960776290500) (lf 7674737332057157451802) (lf 120960776290500) (lf 120960776290500)) (lf 2089213)) (node (node (lf 2214797333) (lf 1135019264605519900) (lf 2214797333) (lf 2214797333)) (node (lf 4228341787) (lf 7305631306099873546252) (lf 4228341787) (lf 4228341787)) (node (lf 69825364418639) (lf 7231979461982978293816) (lf 69825364418639) (lf 69825364418639)) (lf 3391821)) (node (node (lf 52228882915343) (lf 1117005965339246622) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758931139) (lf 7010555459613533536270) (lf 13758931139) (lf 13758931139)) (lf 1958125) (lf 3473791))) (node (node (node (lf 1253511) (lf 963872580610506759) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 9298194943326812946490) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 7969714098252183502870) (lf 131405666967695) (lf 131405666967695)) (lf 8121147495)) (node (node (lf 5436219409) (lf 783720896249823260) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 1130524466708447312) (lf 1532083) (lf 1532083)) (node (lf 122609976631447) (lf 8191147090228696973344) (lf 122609976631447) (lf 122609976631447)) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 131948912263196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 434221) (lf 8191210129628363997196) (lf 434221) (lf 434221)) (node (lf 14832836817) (lf 8191291225207982391364) (lf 14832836817) (lf 14832836817)) (lf 3211609)) (node (node (lf 2886000675) (lf 9297942734051098345516) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 6789077440436839301140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389500973) (lf 102263641554972))) (node (node (node (lf 1812045835) (lf 1135019264605519877) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 1144027563506221134) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 8117423158830949711894) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 963865983540641820) (lf 10403094675) (lf 10403094675)) (node (lf 12819308723) (lf 7231790286609372577804) (lf 12819308723) (lf 12819308723)) (node (lf 1549304248486395928) (lf 7674737335355692335136) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3227927)) (node (node (lf 2214830107) (lf 963864884028997662) (lf 2214830107) (lf 2214830107)) (node (lf 34638576082975) (lf 8559955861018387841038) (lf 34638576082975) (lf 34638576082975)) (node (lf 15570862244) (lf 8191345279398627213400) (lf 15570862244) (lf 15570862244)) (lf 3424615)) (node (node (lf 56628003282983) (lf 6862999539014284247086) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 8559982885914686996500) (lf 15638012101) (lf 15638012101)) (lf 7449927759) (lf 136348502523932)))) (node (node (node (node (lf 1204363) (lf 138546786844677) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 9372026949020989390894) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 8117423157731438084116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13577312605488510795824)) (node (node (lf 774698310208405636) (lf 139647037456474) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 9298276037806919712880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728707) (lf 8560009910810986151962) (lf 1728707) (lf 1728707)) (lf 2089087)) (node (node (lf 10256524826167014998022) (lf 102260621656092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8120639541) (lf 6789095450437302304780) (lf 8120639541) (lf 8120639541)) (node (lf 68725718491165) (lf 7010591507102250238000) (lf 68725718491165) (lf 68725718491165)) (lf 3522875)) (node (node (lf 34636831121435) (lf 1135006070465789982) (lf 34636831121435) (lf 34636831121435)) (node (lf 4765294659) (lf 8559982882616152113166) (lf 4765294659) (lf 4765294659)) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 188423) (lf 1135001673158066220) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 9372062981116543303732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 7010456384819777716246) (lf 1695823) (lf 1695823)) (lf 2056439)) (node (node (lf 927837190414786694) (lf 95660598870044) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 1130525562596212762) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776175764) (lf 8191291202118238208026) (lf 120960776175764) (lf 120960776175764)) (lf 2072817)) (node (node (lf 5972959257) (lf 1035941170838618140) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 8191075021639542636556) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913288357382577569822) (lf 8117423177522647384120) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440975)) (node (node (lf 52231030431767) (lf 1035945568885194782) (lf 52231030431767) (lf 52231030431767)) (node (lf 56630687899719) (lf 8560081961807954444302) (lf 56630687899719) (lf 56630687899719)) (lf 2056431) (lf 2013495303))) (node (node (node (lf 1253509) (lf 1135009369000722437) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 9372080998813587701818) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439662223) (lf 8191093041535610290198) (lf 122609439662223) (lf 122609439662223)) (lf 7986798679)) (node (node (lf 14026940559) (lf 927836086473162780) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 5534662810227242549260) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 7305739403486046912544) (lf 135804653068439) (lf 135804653068439)) (lf 3326221)) (node (node (lf 50029859676187) (lf 1080990361923141660) (lf 50029859676187) (lf 50029859676187)) (node (lf 1024045) (lf 8117540246923703418892) (lf 1024045) (lf 1024045)) (node (lf 1810593) (lf 8191345268403510935620) (lf 1810593) (lf 1810593)) (lf 3359067)) (node (node (lf 11476983971) (lf 9297969755648862617644) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 7969669061156398088212) (lf 7047028807) (lf 7047028807)) (lf 16175177901) (lf 117653515763717))) (node (node (node (lf 11476770955) (lf 117656670388310) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 9298276019115222040654) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 8191246163922941165590) (lf 14027448525) (lf 14027448525)) (lf 16712130777)) (node (node (lf 12013723795) (lf 1116988373152940060) (lf 12013723795) (lf 12013723795)) (node (lf 16577454265) (lf 8191020978444014092300) (lf 16577454265) (lf 16577454265)) (node (lf 16711885015) (lf 8560181050895361425440) (lf 16711885015) (lf 16711885015)) (lf 3490079)) (node (node (lf 51129237069845) (lf 1116987273641295902) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 6789077437138304417806) (lf 12819325103) (lf 12819325103)) (lf 108203214782563847118798886) (lf 3391851)) (node (node (lf 11745435815) (lf 9297969756748374245422) (lf 11745435815) (lf 11745435815)) (node (lf 6107537483) (lf 7231844334202947633172) (lf 6107537483) (lf 6107537483)) (lf 7449731119) (lf 139646432673797))))) (node (node (node (node (node (lf 90119) (lf 98959536406535) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 918829987535618094) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 8191075026037589147668) (lf 13758980291) (lf 13758980291)) (lf 17114718439)) (node (node (lf 11476885643) (lf 1135024762768031830) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 9150666042126304673878) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 8191345243114743496726) (lf 14027432137) (lf 14027432137)) (lf 1121531562716496056)) (node (node (lf 1220629) (lf 927840484519739420) (lf 1220629) (lf 1220629)) (node (lf 12013854871) (lf 6789077436038792790028) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 8117540257918819696672) (lf 16711884953) (lf 16711884953)) (lf 3260709)) (node (node (lf 2214830101) (lf 927837185984806942) (lf 2214830101) (lf 2214830101)) (node (lf 516153) (lf 8117243010447808053262) (lf 516153) (lf 516153)) (lf 131407143297191) (lf 3441009))) (node (node (node (lf 1597603) (lf 139646432690183) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 9297996781644673400884) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 8117504222524730900500) (lf 114912724033677) (lf 114912724033677)) (lf 16175177937)) (node (node (lf 25840603766799) (lf 1135039056419192944) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 1130507969604599822) (lf 3288719377) (lf 3288719377)) (node (lf 14564352149) (lf 8117360110635189665818) (lf 14564352149) (lf 14564352149)) (lf 115457101795695841518534718)) (node (node (lf 14429642899) (lf 1144016568389681180) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 7969687071156861091852) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 8191210149419573297200) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 34636831121423) (lf 1135009369000722462) (lf 34636831121423) (lf 34636831121423)) (node (lf 14161600707) (lf 7674566188674247294990) (lf 14161600707) (lf 14161600707)) (lf 9150666052579047833768) (lf 3441021))) (node (node (node (lf 1368199) (lf 963869285229969460) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 7896134307331279798330) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 8559982887014198624278) (lf 52232104501263) (lf 52232104501263)) (lf 1728691)) (node (node (lf 3288473615) (lf 117653515780124) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 1130522264463933472) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 8191093047033168429088) (lf 48934106488855) (lf 48934106488855)) (lf 3514795)) (node (node (lf 14563877015) (lf 117653784674332) (lf 14563877015) (lf 14563877015)) (node (lf 483373) (lf 8117360102938608271372) (lf 483373) (lf 483373)) (node (lf 139652943757518) (lf 8191246185913173721150) (lf 139652943757518) (lf 139652943757518)) (lf 3244369)) (node (node (lf 86441664369572064459407374) (lf 139646433181726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 118211393151171) (lf 8191210130727875624974) (lf 118211393151171) (lf 118211393151171)) (lf 1663147) (lf 95666437472284))) (node (node (node (lf 1646737) (lf 1144016568389681159) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907620) (lf 9298239989218691383372) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781587041621250719886) (lf 8191147084731138834454) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114783959)) (node (node (lf 14027071633) (lf 1116987273641295900) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 8190993956846249820172) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 7674701306558673305632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178773)) (node (node (lf 102264984453258) (lf 1135039055815114780) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 5682263785514463297550) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 8560262136579375169606) (lf 843875) (lf 843875)) (lf 3539291)) (node (node (lf 12148056227) (lf 963864884297777196) (lf 12148056227) (lf 12148056227)) (node (lf 7047094345) (lf 6493947549655459119124) (lf 7047094345) (lf 7047094345)) (lf 16980484269) (lf 9060433948)))) (node (node (node (node (lf 548875) (lf 117653515780103) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 9371873826633658515502) (lf 3288670247) (lf 3288670247)) (node (lf 927853687049044106) (lf 8191147083631627206676) (lf 927853687049044106) (lf 927853687049044106)) (lf 17114718383)) (node (node (lf 42334217805837) (lf 136348368306266) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904783) (lf 1117024657037197402) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948497) (lf 6789122479731647971354) (lf 16174948497) (lf 16174948497)) (lf 1007675)) (node (node (lf 10182836931263069331460) (lf 1080962874132037660) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 855785096216887446) (lf 7674521151578461880332) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584825608357357895706) (lf 8560289137286418513952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260715)) (node (node (lf 6241394717) (lf 1144009971319816222) (lf 6241394717) (lf 6241394717)) (node (lf 4228325409) (lf 6493947546356924235790) (lf 4228325409) (lf 4228325409)) (lf 1908841) (lf 3391859))) (node (node (node (lf 303109) (lf 963864884028997637) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 9298122882434240004148) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 8191327227616722354196) (lf 130306960629901) (lf 130306960629901)) (lf 974965)) (node (node (lf 81605370723237347941498886) (lf 1135043454465704056) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524526761) (lf 1130507970141470742) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836757) (lf 8191183115727181119514) (lf 14832836757) (lf 14832836757)) (lf 17114718399)) (node (node (lf 2214797335) (lf 1035940071326973980) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280857) (lf 6789122472035066576908) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451407) (lf 8191291214212866113584) (lf 69825364451407) (lf 69825364451407)) (lf 3260743)) (node (node (lf 34636696870935) (lf 1144026463994478622) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953832472922519257092) (lf 8560009904213916385294) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 909355) (lf 3383707))) (node (node (node (lf 598041) (lf 1135006071204577332) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 9150548933142830039098) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 7231844335302459260950) (lf 114912858300559) (lf 114912858300559)) (lf 8389566517)) (node (node (lf 5435957261) (lf 136347495153692) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1130531061630828592) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 7010555469509138186272) (lf 119311441748119) (lf 119311441748119)) (lf 3211529)) (node (node (lf 12416458905) (lf 1135024762163740700) (lf 12416458905) (lf 12416458905)) (node (lf 8389091381) (lf 8117396131735627300876) (lf 8389091381) (lf 8389091381)) (node (lf 1827033) (lf 8560289153779092930622) (lf 1827033) (lf 1827033)) (lf 3473751)) (node (node (lf 2214846481) (lf 1135043453861691422) (lf 2214846481) (lf 2214846481)) (node (lf 8486430125394151096454) (lf 8191345238716696985614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194637) (lf 98965106622492))) (node (node (node (lf 7379454317793767374980) (lf 1080976069681348684) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693858444) (lf 9298122896727891165262) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843434573) (lf 7969822184643240591382) (lf 62127843434573) (lf 62127843434573)) (lf 2023639)) (node (node (lf 1812111379) (lf 837765192095219740) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 6493920523659648335884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549287205854838808) (lf 7674728328156437577760) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3326229)) (node (node (lf 102264984453258) (lf 1144052852273938460) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228243487) (lf 7674512145478718750734) (lf 4228243487) (lf 4228243487)) (node (lf 15906414757) (lf 8191345275000580702288) (lf 15906414757) (lf 15906414757)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 9150666019036560490540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 7969687075554907602964) (lf 14564270279) (lf 14564270279)) (lf 7584211023) (lf 131948911755271)))) (node (node (node (node (lf 1204357) (lf 9060433950) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1144009971320176686) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 7969822183543728963604) (lf 51132727140365) (lf 51132727140365)) (lf 62129454063665)) (node (node (lf 95117487743115) (lf 139646433181701) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 9150666050922397696102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 7969714100451206758426) (lf 6107586627) (lf 6107586627)) (lf 2072701)) (node (node (lf 1237015) (lf 918836583665713180) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 8559964867118130970636) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725718605901) (lf 8191183122324250886182) (lf 68725718605901) (lf 68725718605901)) (lf 3277113)) (node (node (lf 6241361933) (lf 98962086723614) (lf 6241361933) (lf 6241361933)) (node (lf 401441) (lf 7674539167076483022862) (lf 401441) (lf 401441)) (lf 16712016103) (lf 3408249))) (node (node (node (lf 1351813) (lf 1080958476085460999) (lf 1351813) (lf 1351813)) (node (lf 3154468899) (lf 9298194940028278063156) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898132620) (lf 5903651740395191353366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974899)) (node (node (lf 783705509597364358) (lf 1144052852273938439) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030849681) (lf 1130507970409906202) (lf 132503030849681) (lf 132503030849681)) (node (lf 120960776290452) (lf 8117459189826991996954) (lf 120960776290452) (lf 120960776290452)) (lf 2089209)) (node (node (lf 3825410069) (lf 1144026463994478620) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 7674566187574735667212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232641437727) (lf 7305766438277950718008) (lf 52232641437727) (lf 52232641437727)) (lf 3457357)) (node (node (lf 52231030431771) (lf 1135020364117164062) (lf 52231030431771) (lf 52231030431771)) (node (lf 1614019) (lf 7305703364793423233038) (lf 1614019) (lf 1614019)) (lf 2056429) (lf 3506559))) (node (node (node (lf 1384583) (lf 102260621656069) (lf 1384583) (lf 1384583)) (node (lf 3288702989) (lf 9150666026733141884986) (lf 3288702989) (lf 3288702989)) (node (lf 122609439695047) (lf 8117288050842128351254) (lf 122609439695047) (lf 122609439695047)) (lf 8121147479)) (node (node (lf 9731956877) (lf 810742494416699420) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 1130525566220091472) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 8560081971703559094304) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 1269787) (lf 136347495645212) (lf 1269787) (lf 1269787)) (node (lf 434205) (lf 8191237151226128269324) (lf 434205) (lf 434205)) (node (lf 1810649) (lf 8560226106682844512324) (lf 1810649) (lf 1810649)) (lf 3227993)) (node (node (lf 3422871587) (lf 9371729710346070769708) (lf 3422871587) (lf 3422871587)) (node (lf 4899528773) (lf 7010438369321756573716) (lf 4899528773) (lf 4899528773)) (lf 7315497005) (lf 112155286536197))) (node (node (node (lf 1812062219) (lf 1135019265209892940) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 9298194954321929224270) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540220432) (lf 8191210135125922136086) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 13872496543863466164280)) (node (node (lf 12013707411) (lf 95663551791132) (lf 12013707411) (lf 12013707411)) (node (lf 12416606359) (lf 7674512144379207122956) (lf 12416606359) (lf 12416606359)) (node (lf 1777879) (lf 7969885240535582031904) (lf 1777879) (lf 1777879)) (lf 3277079)) (node (node (lf 51129505521691) (lf 94564040146974) (lf 51129505521691) (lf 51129505521691)) (node (lf 69823216705583) (lf 5682272792713718054926) (lf 69823216705583) (lf 69823216705583)) (node (lf 15839297700) (lf 8560289168072744091736) (lf 15839297700) (lf 15839297700)) (lf 3457383)) (node (node (lf 56628003266595) (lf 7600869301964008489006) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638143177) (lf 6493974571253223391252) (lf 15638143177) (lf 15638143177)) (lf 7449927727) (lf 138546786828293)))) (node (node (node (node (lf 1335435) (lf 138547391594526) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 9298276001523035996206) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939107644646129676) (lf 8191210134026410508308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175194345)) (node (node (lf 918813498284261508) (lf 1135033558256893957) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 9372063014101892137072) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8191093043734633545754) (lf 1728659) (lf 1728659)) (lf 14093884496544902529118)) (node (node (lf 84023517438318590189256710) (lf 1035930175722176540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639529) (lf 7010456379322219577356) (lf 8120639529) (lf 8120639529)) (node (lf 1567303803656044572) (lf 7674674293757002055728) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3350935)) (node (node (lf 52229017165851) (lf 1144013269854748702) (lf 52229017165851) (lf 52229017165851)) (node (lf 13356277955) (lf 6493974567954688507918) (lf 13356277955) (lf 13356277955)) (lf 136904835915977) (lf 3219847))) (node (node (node (lf 319495) (lf 963865986695086126) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 9372080995515052818484) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784583) (lf 7305604289999667413014) (lf 52232238784583) (lf 52232238784583)) (lf 2023635)) (node (node (lf 927837190347636870) (lf 98959536406556) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026328744) (lf 1130494776672829472) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 8117540254620284813338) (lf 1761367) (lf 1761367)) (lf 2040049)) (node (node (lf 5973155865) (lf 1080977167783411740) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078618) (lf 8560009903114404757516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967038159) (lf 8191210153817619808312) (lf 14967038159) (lf 14967038159)) (lf 3457359)) (node (node (lf 52231030431759) (lf 1135024762163740702) (lf 52231030431759) (lf 52231030431759)) (node (lf 47834057990211) (lf 7010591488410552565774) (lf 47834057990211) (lf 47834057990211)) (lf 1958091) (lf 9059942428))) (node (node (node (lf 1384581) (lf 1135009369605242938) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 927853679464792140) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 8117315072439892623382) (lf 131405532684431) (lf 131405532684431)) (lf 16712130791)) (node (node (lf 10805715085) (lf 963864884028997660) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 5682236762817187397644) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7674674284960909033504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162383)) (node (node (lf 50031738724379) (lf 1117019159478976540) (lf 50031738724379) (lf 50031738724379)) (node (lf 1024029) (lf 8191327223218675843084) (lf 1024029) (lf 1024029)) (node (lf 1777873) (lf 7969930297422576746566) (lf 1777873) (lf 1777873)) (lf 3391835)) (node (node (lf 801734203301724323) (lf 7896044227642150830124) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 5436416069) (lf 8117243013746342936596) (lf 5436416069) (lf 5436416069)) (lf 2072813) (lf 117656804573212))) (node (node (node (lf 13624254603) (lf 117656804606038) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 9372081009808703979598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595533) (lf 8191291199919214952470) (lf 132505178595533) (lf 132505178595533)) (lf 16712130745)) (node (node (lf 14161207443) (lf 1135002771930857500) (lf 14161207443) (lf 14161207443)) (node (lf 12416508055) (lf 5682272791614206427148) (lf 12416508055) (lf 12416508055)) (node (lf 14564384921) (lf 7969930276531855818784) (lf 14564384921) (lf 14564384921)) (lf 3522847)) (node (node (lf 1946378253) (lf 1135001672419213342) (lf 1946378253) (lf 1946378253)) (node (lf 17114325179) (lf 7010438366023221690382) (lf 17114325179) (lf 17114325179)) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 127005338443943) (lf 9371756733043346669614) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 7305631310497920057364) (lf 6107553867) (lf 6107553867)) (lf 16175194343) (lf 139646903238684))))))
set_option maxRecDepth 524288 in
private def p22284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e46f94db38d2a36ca6d2c0351b49082e023820a87a301241e843cf80920f3a1e6c04907990f4e02483d28d671a4c3594d7d8d2635f21a1c6950685028601980a0813f00cc04f4115806a045205dc043017502fe02180be8253011409440bd808602f205bc043016d02e602180b8814700cc05141ef806e07ba19fc695067d0d0634a83408d371a4434d4e9980863a72736c6891d3116862ec85a08d87177473640138d86004a756c0b701063aae04285c89d533aa415482ab13a93aa650d82a113e13a9e1e883a70c913a965808bd302f230da751c24f049a1924750c4a1094600a274fc5f30af93a7606e844f010a02e274dc24906fa0a6a73bc2091ced3a66346868f14a53a5e29c8a6e9d2b1984301859d1c713a2602484e086570cac7444e93893612e2748c171030a2ca2747c6031d1b10142344e8b9ca6008c07d820b06313a26194806e9d0f30045b4844117fd3a1664c8c57035a2eaa741c019003605a273fc035007239fa740ce6710a139fe28184bc9cfb0d7c3e64e7b991a2fdc0bc8b2c9cf3180c241846a9cef167432f8e649ceb07c414f827a9ce71254295850c8e7f1e2c39f4e718a561a7a737c3551075217e1a3885e9cdb00cc01b82b3047e09a2735c5c704d939a6019803704d9399e01a8037059a399a388c7af0e21399e19382ee9cab3954028428385060a2c1a14e658bfe162a731c85f068a21323bac7750f361cf2730c2d5062116862d085709cbf13e426f4e5d8a0612e272dc6930d2a0a2c1c24e598be615ea368c7930da20142722c4791c8a0142142c28504151e3e3a986f18f3a1bc231dc7a50f1e18ea382c1d10e0a1bd272bc7550dd31e7c3744e559c9e1b3a6dac0ed023d1b5e6da86d69ca70114023831893bb0d5c1ad89dc8f231e6c3c8863a891f123c03747578f261d5a382c7930e09390e7298e431501394e295853514e539463a28e4f8f3e1b5a726c0e700dd392e32184b69b7701446dd87589c93148421b4e459c8a1b42723c7571c8b1e4c3a346d380a21b4c3c0875909e905b627c84e282d705b400e816a9c8714bc5374e41856638fe302829a9c7b0c6418880fb028a04a23bec2dd05b6101a3a6c79b0e9916ce2f7846f0b661df422447418ede1d0271dc7230e391dde3c587769c730f2c2c447398f5e1ce26e7c5671b9d0cf6124869505aa0cf271bc6590be61a7a71ac0db017138ce1e0857a9bef1eb46fb4e3182ee06245f54d7b9af638be11583309c5b11fc2334e2b880a10c2714c3f500dd389e6dd80509c4b08a42d3477d8efa1e9439d475d89ee1d72365c5ed0d95388e2f6869e8eff1dfc2d947a38d12196c35146c58d8a1e8a710c46f0c39378e34683fd0ba6378a70fc3b908611b2e34687ad0d9637da70ec2bf19511d7624d84e28d971d7434f86cb0c5e1e8434c4e1b8f5e1d726fbc68d0a1e14342d68df68d4b1a2c3524e19879635fa70bc5f90d491eb634487ad0f621b2c36287a10ebe143c28685ab0c621a6270ac0fb02d1360e34a8d828587127424f8028857f0b0c03282be9c271a541bf8d7c9c231a541bf86b289cf13dc270c4e70c7e1382707c6030b913836206840b0051382e34586991b821a8634586590be61a822bfc5670afd382630483cb0cd61632703c4051bcd1dee112821f0ae51d96365877b0b651b1e36387649c0b174c28b8e038a5e1a2c70186990f421b2c3ae87ad0e41380e29783ff0bf21a2c31786310d3e364c2854e018f4a1d7a203c409080e00a219ec37d0679364e6c9875e9bff00940b443a981120ea408180289bfb0aac30d4dfb86b624426fccdd30f6537de31a869e9beb1a5416a83429be7196c29a869e8e6f1e2c39b4df18c3637be3d187a50f0937b66c087829bd7126c2724de98ba2374430d87110f5e1e0a6f3c5e91b5537961fe868b1bc71ec4362875f0f5a1b2c3d085170d3218c42854de18bda377e34586a09bbb0aac30e4ddb8bbe15ca6ecc6950679375e124829a9bab178c6d54dc19b821eb26e9c79b0ee9374611982a304f5373e1e0857e9b9b09b407082c49b971a9c6df827a9b9316cc3b1878b0efd1a7e345869e9b8f1d743d787329b8b333c63181991949370e3ae8dc18f5e1e8238ac78b0e2936fe38a878b0f6936f605f80bd003a018c0944dbb8f021b4a6dcc2d90c9203fc1894581873e0f3a144c0470b020a241054db78dd236d63cf870281f303e407b86489b670b3c19e4db18cde04a26d7c2cd062536b601a82cd05b204526bfc66d1afd33de6d68cf707b233fa6d6c3db07ca33d22c3c035029601ba22bc5870b91114602483a5080a0f321eac3d508ae0f4c1e88451073e10c222bc3eb07da10c21eac45707a936ae34a82430b9136a630484050b913336107821b1999369e023822300dd369607a81149b47136426986489b43053c0e94d9f80920fc40374d9d8d62343a6cdc10302d1366634986650c910ba607a82e90229365e04e809f0bd2099a04ec0330139121e243806e9b2b0dd405481c29b271b143d84d918cde1922390c68b0bf20ffc34f86350a151b2636487209b1f058c19b4d8d85aa19226c5c1ed1b130ee42bb4d878d2a0b5419e47198f4a1c626c2c68b0eba1d7c36586c50f421ec434c85a90d3d1b7e36f879d0e85360e16a833e9b031ebc3d64d7f8c1608242c643d5874a0f526bec6690d6535ee0318069058d) (q (ReplayFast.packedGroup 6 0x162a214c5b90b8e099a210c5e70d350c5e21084290b910c3e18b8641061d3e2e2528648820304043244f8981da042a7c3c10b0de61e227c2c2cd0c910b9e17381149f070c0417b86489f033d1c0854f7f8cde138a7bec0ef02f2042a3b6c6e30ed93dee03d809e9ef3021c0b44f6f85b200a223bc4770dc13d8603c80d7017137c66f886989d8b38347a94e498cc60c42714c0391c5111ce1f280d31c8910d6301847f080a11cc23485db08c63d84316822f086a392406b8d9f029e3dbc7624f778a563bb27bac2c309713dbe21585649ec3180c23f840508e611a42ed8f6c88e7176c23f860308e618b47b6847f0c06101423385db08e63d8417e82f91cc911ce20285db08fe180c7b784671ec211fc20286031ede119c31583c90b0616142394f7380ee02b237ac0d301922e7a23bc6f5023911ce23f84050c06119c02486b10bb610d423983850d2a0bd42e4824f049a0b0c324447388fe101430184670092176c21a82990496091c2e2802905b2127c324404d88e6013423b4f718cda16327b7c043045e0bec358847f0bb6101421a86031ede1a542e286430c8a0e142a582f9016602d421883f50b0e15b41da81df005205ac0824f6f8b92020c14780b701ae152c21b4f6d81b60a2c72d8d8e9ed70a2c05b4f698cb21a846fc87809ecf01e405b4f6587d636f27b1c75b0f653d862a5853f07a93d7e1a2835506ae23627aec28b01b60af24ecc35d06960d644ec4435807200cc21a4d918d2a0b546c84f5b848637d27a1c2d51e853d6606f80a29eaf036405e4f558c12081c2c646f38dd21bca7a9c6090b913d4603d81689e9f02040b44f4d835a2e8a7a5c2d506253d2616a837f067d3d1e36d86ec9e8b018c1624f4386fa3d0612483429e7f0ff420f4f3d8f1e0482278ce2709e13cee32986a289e31d642784ea39d46376279cc65b0d453cde1b985a89e6b03ec09447af8f5e082c00f81689e670dbc1198f0a9e630c9c79345a98f6e1eac35286a30b5218bc34c4dc18ca6370231bc7670d8e38ec3db86369b2f17ec6cb4e398c1219ac71c4f2f8b620cda796c37b0d4518de1bc86a50d4616bc31b83369e570dec794c5fb0d493c9e16682ec8f2319543c8437586ea08e43474f25859a0c9c1754f23847e09aa14dc23f05353c8611f85c89e3f183c1c086b29e3b07b41784f1b87fe17f42264f19854a0e6a78bcd930a1d3c5670685c89b831a646e086a29dbb182476e4f1383da15ca788c2cf067d3c3e3d686a29e1b163c2c54f0b815217f413e4f098b8e09aa783c3ff015217f42254f0583863c0e37f87669e03126c25b4d69898e35a277fc3b309693bf616782ec9df732140d08bcc9df31ba43674ef783da3bd62f185769de70b3c3244ef186e61a8a777c6c70f6e1a8a776c6530c963b62775c083017d3ba61218db29dcf0934772c24f05853b8e03e809c9dc3078c1334edf8a32143a76ec3cb08c53b6e2cb8e8a9db3361428585ab0b5a1a646e0869e9daf360428585ad0d3d3b562c783bb0b113b4e27486749da3182c2c44ecf873e0f32766c6070cca0fbc1fb85889d97126c25a4ec99c02142a763c3af0e560142762c52108611e5639787949d87020405b47978d8a1e5a760c24306811de611785a68ea30ffc24a87730ef238043a087510a2611340d684cc9d7f148c25b4ebd8296045275dcc93098e325a75cc081017d3ade07c81149d6b1484759c3b9093613dc25a4e1f88fa10142f085211c3d3ac62f08e1e9d5f020471a4ead810202e274fc47d080a118a748c5d30d313a2e2f083b90ae139ce3258dc38ba6145c7298dc30d31396606e80bc9ca7125428b8e3d87fa142a719c3ff0a1537a611c83369bcb08b42d34dd18e9a132a6e5c0db017911962df84649b7b0e7c1e84db58232046c00986cc8b670fec2d94d978d16372a6c7c0431d591ebe16c8e8a8f4b394c71e479f854637a23cec0331b2d1e6e32e8e328f3317346f243d580920f52390c52f0e411a3e3478d8e8f27159c74f478b83123a42141c69505051e2601e8db48f03159c72c4285808e0a123bfc68b1ce51dc62f88dd08edf01146de42e982960ba22bdc07b1b350426016810883c3159c2bd402f805e07821d7c031075d02460158090812700ac049409580560252090c03d0241047e01e811e824700f4091411d807a0472086c02d021902ae01d80aa815f00ec05740ad807602b20fcc03f03f107ee01f81fa821f00b408743b180620ec2085c02d02150f0e02083c28d471a2c351457d8ace15f239ac7a50e691cbe3d78770847b1e0411e47298f021ca2383c7810e0d1b6e3c086da8dc71e04371472d8f021cba393c7930e4d1c2e3c9870a8deb1e4c37a46eb8f261baa391c7930e591bfe39186fe8ea31dbc3a846fd8ede1bf23b5c78b0efd1da63c587888eb71e6c3cc471f8e3e1da2395c71f0e551d2638f875a8e631c7c3a447258e3e1cc2387c79f0e491b563ce86d480271e74009470d8f3a1daa384c79d0e1108f6387823c8dab1c3411e40518daa0142367c6cf00a11b3636680508e3b1c743918e9d8f721a9a3afc7b10f4a1d7c2894e178d16385a19bc68f066d1a6634486988d4f1a2c353450f8d1a143a289c68d0a25142e346850a8a1b1a3428645118d1a144271ac0431c693a3e23f8e8e9c8308fc7204db1808a36c2144c2210511160602485809be7) (ReplayFast.packedGroup 6 0x3f62801c02d02720f947ec5001828e3cd2462c8c5119214bc4694fff81ae02727fec03301be01ba227c44f08aa1722359c60d0d653fee2a28f1e9ff3116422f85c89fef01a403585850b4d3fd609780f103321c1408e40ff89aa03fc0944ff388ba0f327f8c20b003e02da7f7c49b09f212e27c3c12d01da06c40be8f868de71bcc0854fed831236de0e88db702153fae0c3817515d53f96133826d01c2027a724c0db058a0a2c1438e489fb703b408e4fd99c4e1bb40854f6781ae3d9a7ebc0cb00ea02427e6c0db05160b127e3c01900a6027a7dfc07901753b6637b811e9c23019403183309b7701ac03683309203050c0e948fb823e1e3e3c784ee91e3050447846d78dae074247cc4950a191f363e687cf00dd23de2f686531bbd23d66dd84ee8eb31cb43ac48f38bc615c2478c0f302291ca6394875891db07640f748d581c2027245ec2db049a37623ccc577045215c2300c67f0c910e1e06c8ec2869f3ef447b834f11f61e647ec8901117a0dcc1c388f50cb614e435187b106ba23542ee82431c023f6c24a8dc31db223c428a848906b223b4167834102ae144c1fc83ff086e23cc04c809b016e3a3a2f2c4950a250e1e1c388f10bca23da1c3c34f11f63f6c1c388f31c2223e430089011f7623fc7e38dd30f660d743508fbf11a93f1e1c388f31fb60d3c47d86030906101423183bb0c02240470888f91d1e176c35f88fd0ca61a543c0858f0c5a3a5606d8d8e8bcb1804480834f11f60e1c4798fbb11fe3f6c3cc85d30a2e1a643d3875b0bca23e47f28e0a8bcb126c74a43878c0224047dd88ff1f8e23e432c849b0bca3f343d9875b069e23ec3cc86bf11fa0e1c33b858f1d1623c46f188f69f3f08bc0a78f9e9f8f126c1a788fb0cd618044808fbb11fe3f6c27b84e31f9a1ec43628fd70a2a1a5432484b7059e0b747e34fd78f321a642e985951fad3a563cc8e951c723ed447e858f09d2194c33a4e11880a11fc76e46019fb60d3c47d86010cce38427f4c2cf1fcf1a547f04fe586e622f27edcfdb1b1a23d27f1c4b9085612da7f0c49b0c913f7e33183129fbb144c36387b71be53f6e7dd88ff097e149c1a788fb0f3223dc24a8dc311e2176c7ec89010a8e196c76c851507723eb27ecc34f0d7223ea7ebce8b11e11e6e2b3879a9fab050c094434f9f7623fc1a7890106ba0d6446a88ed1fa7090c1bf8db29f8b19947e247978d321e5c33a4fd18c1a150c7084fcf8cd2175275ec1e10cea0eec27484de9d673344673838d19bd3a8e1dd846d08c51f263068d7c8f8f1cbc3d044338f521da430c434f91ee0d3c7dd88ff0b9a1e6475186990a2e23c4202843311f218246f3835d11a910ce2f68fbb11fe0d3c3cc85cd1d461a6475988f51ce21ecc3ad865b0a2e23c423e84050a2a1f1c3e48fcf077212d4219849f1ea23b92751c5ed0f8e1f2434a87a11b0239c447a8ebd0c8e18fc7e888f90d420d9c7514fd18bda3eec47f87a11b0239c447a8ebd0c7e1f243e384a3069e1ea429f87690b9a0f2c71c858f0c3211b476e8f551c193af61a785ed0f42360473888f50a7e13dc7da8ebd11f13ed61e5866b09bd3af67da8e369d673eec47f85150a2e3acc4784e718cb639c21a7cfbb11fe23cc75e88f7093623d46f98e05069e23c27e6cdf31b2223d27e5c6630ba93ea62f1826a9d7b3eec47f85cd11e617942f687990d2a3f2c47c86591c6e1ed43d987b10e7e1da43ad86c50d3214547e784b7096a3ea47e6858f0b2223f4343864901f20b3c75e4fcf8f3213a428188fd0b2219d27e6cfa90b2223f433083b911ea23c41e0846f07f611227d4cfa90c313f2e33685d49f5311bc7d44fc988da163c30c4fc7828204522f2c52f11ed14962f285250d353f161bf8f9a9b1b126c6c845d58d2a36321c3c3870b9a174c2ea88fb11e2235435f88fd063a362c47643878f320d741c3835911aa382c47688f70a2e362c4784fbf86da23bc1218fbe9f870b4c07c82f09f8319dc3ad87869f7f0d9c6c34dfd8ba237f27d3cf631bbd1e663e387c90f3223c42f08fbb11fe192c32788fd11da140c29083b9096a15dc25e849f03ce3e9a3ccc7991f7b23fc7ddc5df0a461a6a3ccc79911ed3ee62cb86869f6f0f046f985350f6a1cfc22447998c9623f43cc86bf11f51e6632588fd0f321adc48047998c5e17b43cc8fb58a6622f27d9c6930cd23e127d8c58f053e186a7d7c3b90b413d4e3368648869f1ec470087c70f92124c323849b11ea23dc29a83ff0a26055c1a788ed1dca362c7a94ee58c8e3e847728340869f0d3c1b088ef1d8223527d6c47d1c55362e2f48d8a9f4f044c2038fa69f5707b42f182669f530ee447847998f321a7a7d3c5e1086210e42b880e30b4a168c0374fa58c7e1a1a6d7c663064e36ba7a9c8ef06a22352789c5e31e2511461e883cd08a23d4a07ec0ff01fa19227d1c07901ae027404f8f61016e3e4620286111f211c96008800d088202b41e187250dc936c60a08db11b5a192221dc01f01b2080c05b442f887616e42194425885e10942e44fa185b609341a04f9f8d060cc2235c0ef02e2042a232c46508d53e76020803d18f93e6e30386b29f330ebc395c72b0db93d160348f449f2f0fc41e94e8d8c1a3a327cac63f096d3e4e2da85bf086d3e462f48f209f1f1c240fc46858d0a169a6f8c5cd1be13e36336860b0412))) (q (ReplayFast.packedGroup 6 0x195433b50e982ae10b616a842ca1cf16444e3508586fe4212872c24320d5438e386853ca1c30e3c6694e658cda39921dac027076a420286ec5ef21b9437e3368209062943762378618995b05c46564f0d8e2a1da413d861b091707c478642d185a2122a86dc6070cca162a852c60d21491d461e087510f3543662a186b2a1af343c5d781bb18b5122e120848a9cd716e473550a5880a429286ac037006609926bec60f070635f2869c15b02c62562868c349068e23a2865c0212195433e23e90cd880a10da865c02502dd43264d3834712fd431e7088da0a18b072c05485310385430e66a8c8d03623122860c22b057942fe62a81bb1751103e20b847a87430e8420750bd939a0aa44c650bb9756315c0dd8d0aa17341b46728c4b03762e82836d06d18e606a45be50b797a6301c0dd8b68a16b2cf457081bb160142ce1ab899ca163090c1678340a15f066463550ad87fe144a710c5ef1c4142ae0d48b7aa153164430d50a79946348c2848d20a14b11f423450a386b625fa850c2491be9427e3068e12885b0dfc1a185c11c25108e211842d0b913d061c08f40a13b3d14844509b87fa1442846c2431f813f967f2807b04d9411607080a2943b41141a049f393e628740c4908ca13317c430d50978b2e425632f858a9bff00846ff5093991a05fc596509180a21cc423a508f80ce01ac0e9508d943a05f46464a1d97ce05dc5fb49f399a630340b88ca693af28744eb89f28e5f1cbc3c1508b828e04a2844c0e503a5287615582a11439275e15489d69c6b0a5c71a829ca10f1e642d385708ef71dec10550859b0e17046be508381b60b1a840c5770f3207ba83fc7770afd1e8e1b985390f4541f61b985330d4541ee20285db1d1e3ffc21b4ee186e614cc3524ec99ce212542958ec90f6139d603d80a08ecb37f43b287829ccb17fc3168e751cc9078e1208ee083bf0b340f181de862308248378319062200940a28128a0f309246d9424781060d020efc2470406077a4e3c5f1138d122e0f181de890f122c2434f0f8a66058c28b8f0e9bef14cc28d815d1bed41de2ee90758486099a839c0231f4141c61218d86a0df35fc7c6906187e20f3281fc5fb0a7602a481f86a69f830b541a04023803e008c0b44ea79f82186a247c01f04823f92246c48d091d36d601e8db48c77159c31d4db7826a36da008c0cf002111ce09e84728ea314c43a84db180923a9a2d9c5cf0b650ec61ef83b0938f17344e34477835a11da382c0f10e091db603b876c8e1f032c387472581921c92079c0f31b613ede2fc8fb68f3f17c43cf472787d21c9a541c0451505401e06490068d0b08bc342501781c2418200bc111002d05060a090169ff7199c7fd4fd782e63f5a3cdc5f50f353d563368f548deb035437a47938cb21e4a3c4c12d0f111e0632c8780850b088414242e9806a0ba2477c34f11dd417e06b905e9fff01e47ff4fbf81ae3efa7cdc6651f353b3e1f58ece8b030fac2c0506d834206945e1506b86fe361a779c2d31de541a61598f229e0f14c478350678cd20402832c52f0a1d418e6c986a6a0c3089c12f82c68d9b0f9406a86cc8e57038c05143b1819e10541d8872b012912b62568648a0bf01e47b08611016d1d66261905f0eb213ba82fc4c3087e0f0a82ec06d00ce0b1282dc06d00ce1844755c60305890a4e12582931d554166301862d20af16e4234505589fa1382829c61108cd042e077813902fa042a7ccc5dd0c591c9e09f8f98875f00c439386d100160eba828c0e120753b0e06d8ec28dbf1b7c23a40878112021c2e4504f8112103a779c2d10051393630184050bb6172220dc5d307fa145c20d4a8382863932394c3df08261ca41d74a758d2a3bca538c2d105a638324e3c2a90c35270653889c1137214a44e34a7194ea29c42988a8294eb14dc2968a74a00b05240e94477a00a03c423b504d8be209f2825c5670bd61d92824c5971f19411e2ef869aa08b16ec34d50438cde139281fd03f0385410606c8eaca07f1bf43db503d81be40ee03d809ca0732f346b584411ac93e262ff85888de703b43794723825a3e22008c011087e1c8a16cc2d9020940de1e6900b07a104060818100a06b105c0c9903380e640ca6c4c5e11b1140ce0618092a06309742e4502f862e027a36bc6d7012540b61f7806ea00f01dc8034f998ce613d27bac3ed08a60f3233ec67d01f909be20a8f99201d099613285bb04dd005e00e801b002e008c7ba4f538046082c3c7c2d91ea51ca639484ee82a7054c80941218f1e0482815c1791fd940a61f883d0a04f23cc0f7502581be027a811c0df0139408618082ec8edb03242218509015a1db429e500f819e10540494fed80ea024a7edc135034a3fb22a2c6670a8a1aca391c7470e8a1c8c727900f07b20f0a382c12f03321c1408f46f3825a1bcc7ed501f81fa04a280ec3050616192280dc3ef07993fb60768feca03301e406b809ea02f03cc094501585fa0bd432450118452367a387ce4f0e1e4042414c829104a01ba7c3c4c91f0d404e1178330a02310640c683af201f003c049479d80f61e723b9c017003601ba00ac015003201ba008c3d9087e11d2006c011001a10647cc80928c7718ec3b9857ea01b198432f83d0a01718242c5446b826a11aa804c07d00fe1722476c21f11d9401e22080aca00b06b47b94fd9805a) (q (ReplayFast.packedGroup 6 0x74a785c0d920093c1e112820a85330a641c24edf87fe46b22bec65d0af93afe24d84f71d7d38b63028e9a81cb03948604d95a3721ec254fce371bf244c254ec66f1fd12a5e2da905686c30d841b287cc951f12547bb44338ba6192c2c884331d211e5e3258796950f180c0248043080a38b253cc3fb1f6d295e2fc91709433181c33290fe93df068467c84411a0116762ce9104939700dc808448f8bc6079424749658bd23eb2451c4010a251d9e1bd903e8e37027c05185dd2011119e024902c884f1014213839f08cd08ee0a28f34846f08dc54e8523047508de4b2823713962a3c6fb86c7151e272c11b85330f6e0dcc797427f87fa3b7a11bca9f21c2295c1bf823684f309fc2d782788bfb0dac2988d9507fe08e40b18513072e3c2c3b143bf8cb61c6a140c5171d2108ee4b2842106b627ba11bc6690d3a228c86c8f1f231e29e43b18767150e1c5439f87770dfe42b452b82d5237607c46e78a9704123e6c50c85270bfa272c54780a906de3c1c13f8f1b05020a9c15283d9077e08c411d82371b6a43c41a151bba31e19a416a87a51e91463e33490d90d3a15046be90e114ae272c8c7842ca37338047d851b783362f1a797c6a50d461a8470b85fb0cb62a5c53c8a191c322a1a19bc52b092a1c6c79783370f6216bc3534f1f9e3e295c870ca9f215b1ad41a58a9c9e3f2a7c86c8f1f21c2055c85689cb231f286453c836f01523ae45e38531151d438621690ad1396463c5474f1f9e3e4384856c5270a8243645438a8f14f2125485651b58d4237e43c951b38cb614e43534dcf8cba373a8d8c6590d4d46be1038f70a35b14c428751ab81b60b123b2c5d10ec90e962c6858b074a4182832c3b70975373e2fa8dce9f630ffc8324eef8ed23ec26f4ceef0a1d1c762fd83710d4d0dde31c863506ee1c746f451a986f214ec353515ba2b6249c1af8a5ca34f00dc01a82ee891717c42e686990f521c541518771091637c28d2c34911a1468e24a81630a25467e2a08d7c86eb467c1ba51a18a8635f28cfc6390a2536560b183ff1b2a1bec70087190a2618e46f450698bba41a275ec6551d7946766848f571799466e2af85611a053b5e70d8ed6878f0f1c231519986e23ca28cbc65b129946561a58922a32703847bd45a98d8e16a28c8c37f0a89365e32d8d968e2f14bc70b47078e0e1c5a3a7c74f0999463e0ae8964a31b17b435247518cba1d4252aca551d2143d62968e528f2f19542e685910f2d1f1e2e690f50f8e1a628c5c0d9016d46262fc852f0d3d418e29590630efd45de1ff9176a18b0dbc86251878c1a118a8c2c3ef07a1460e1548e20a2fb19843434def9e8e1c8a52acdef2231278607d808102dd247e8be8a550a46247c1ad842113c146061b9917f8a76385a8bec35f123d45ee1dc842f0f32121a8bcc31d0c9a19da8bbc5f91d9145d62f68ec8a2e7198c34351718ca61a7a0eec1dd062905b624d816c9ec73d8c7384eab86e6249a74ac0db1d2a3aac05e516f82923692244c5db091218b28b6cb2f03262fe2218c40508fe10c28b5c0a11cea093c1a051698c4640223acc3db0eb1459e2968dc28f571b1c3d55165892a14a47194f3f8a323cfa130c605047e0acc130826aa2c703b47ec516187fa1daa6edcddb11da162a1dac5e1076943461a590d08edb06d43b6472587b21c928afc53f2295448e2ec9122a2631964898468587ee1a126cfcd9f00de010c232515d8b2a3a2a790c6651e41177e2ef91169c43173c710515b86920d2c4b7515986920d144894f2f8e32380479751578c06119a8aac5ed0c31448e2ff91229da73a2c1dc858f1da612d278ac6031e2923ee09988fa9f633c4c7d88faa9e5f3cbc2894b5396a6065c0c78b3096a733ac0c58b528bcf1a442f34e3b8a722a0238dce3b0f721c6c36384950a561a9c2d68512a2a7138c3358580a2a3160425c514f8b8e0a628a6c5910f35452e24d914989ee3ed28a3c15f2137146484d51458bf214bc3535143847e0a621a6c34d13f9098680c829884b3096413085c89f53090c7d445e78c22179a2c4c5ff0cd616542c4507f8b9a1a6276ac3fb0c323b54224474fa0fe1d3a8a0c59103c144fe3298e22a27b1dfc89dcd931ce144e62f68e70a21f19b4887502580f640926e8cdd10f6544de2e0826aa26b177413451338bba09aa898c5f30afd3dbe16b8f6e9e171c54785512f8ca6449a896c037006a0bc2893c371224d1eae3d58e909e670a84799512b8c0611fc3164ddd8ba23772894c52b1dde1dfa893c5fb1bbd444623f9111224144960e5815b192141ee23f907aa247165431651218bb611fc866511f978a31d40d08ceaa23b064458c4f218c0e16222f3c5e71e41446e1549098a2330aa42f8861ca22f00e401b8576a22b199c26f511381b2363a1b4c369131d1e462b38790a2233ffc233510f8c121622886c663064e1a1a690cd251a41442e1f386d0a21305e459d510787ce11d2882c65f0b11440e3208686a20306b45e750ff808e01242c650fd8b8e09a27c7c1d71f1e1b32854c5eb215101b6036820aa1f7199c2a08f1ea1c3055c7a14f0b86de3c2a692d0e11a4943e6728847491fb35f447e50f783b2082a87ac5eb0b2219542be50f3a1e615742ac8d02a1e735bc2b18d0aa1e3055c0e346d780ea032c0b986d6a1df0e341cc8ceaa1db03bc08450eb8b22) (ReplayFast.packedGroup 6 0x11427c866109c91dd663e844118fd1d066968cfb07323502230c47d1d3e119482f8f9288b7118422d85c881ff051407f8f828e5b1d043c64705859a177a361c25702fe3cba2ffc4c90e09177e3378fe087870d641ae88d6815b1b8c39680ad001e0f0a2e5c4530171168624d86611cbd115e03380650b4d0e2632b85ef078216440f0877508910d8629a853b13750a3633f8100850b00b40158aec84ef17bc3b4873f08de3b52125c3fb0bde112208fc133023d022e12580b50115021618982850629017e018841507be3b1a02dc54307990056146805f0bbe0d6400a8e6e80732ef469482771a2900ce2238d2a802b016c00a8033007101863348fd0806700cc02fc5df1cfa2132019c5df00661ae4414405d8cd20dfc7304037830a05c458d403585aa0c62019c5df006a1fe401a805d002a016c02f82c5006600dc132835b107501761b0808500ba016c02f806106b60a343e6436186aa021601a86bd10761774734828d0486398a01cc05f0b4100d601a803300720e2425e882500720e240428e7f06c217b401b88730c96205c4284389810a14841af87d8810b02141b085ed071220b422b87e306ca20c21c4c389006a00e443e82810c96193c44188470bfe44b2042c0850f4236041b085ed002a0e242e5882d107e44bc44145cb8f42360400a8843225e223a042c7a11b02005401a80391fde397473f84930a2a0214421887d0cb6449a042c7a11c360ff4042850a86c30d842e545ff8c8e39721b0c5ff051a0d84361882a86c30a3402e805b00be01841b045ff851a0d2c2ee8e6904860d64422459d8bfe16722e5c35d002a016c02f88350b430b1486a45758bda186a2b5c5ed1bf9115e01b80391de900563e188030ad600e422b80351fde221c32d80150f6a1da401b85a10aea15dc2f6858f0b96178c30d82ab1075005602f805d00b6018400a84570ad638dc34f88a10bda39dc453480388ae399c19e89d9047e178c73447c388ae148c73f45a1807216844534293807a3eda042c69d00ba016c02f8061010a0a4c29c887c8d870d8c3e1445788ae0d7436144578d86177c42f85df11260e2440883fd08ae221c24a856b0a56194c7a181570a261b1c3db907d103d1b0e2ef8457102215ac34e881310061b0c36048038ca620ec32582810f42360483e8802902700dc01c85770bc620c222bc8110ad600d401c84570a46223c45788130582220a409c82d0bda204c11b4457902215ac22b88830bbe204c45782370bda223c416c3fd0a2e3b22408c035006600e4408882d10e520462b580370072017c03088370bbe15d440988770b1e169c408886f0c9617b4428851510da2a3c701886b22be21a2428c653006a00e425e845709d221ac33a8f6310d91ffe7a182d51c32082433687a48ad715ac3ff8879106f00d40198039105b148425e88258abe10ba3ffc5df0ad62264416856b0ffe22c445a864b104a017402d805f00c20ff428b82810f4e1e843ad8e1b106e18d400a850a906f00d401c86750cee13a418d84b90c8e2142416c56b10530d6445a4825806e00e440bc58f0ae9204e01b80390bb215da3ffc56b1cfe148c3ff88b506c63a02408c5cb222d20366018b3902f2325a404c1b5035a31623f7cbad03622de22b5c56b0a9635f22b5c56b1af91dce32384ba8ad700d401c854f0979139e1a59158892318fc25d416f99223d3462640bb980a442464c408f8276305a00ac5271afa023c0378773002a02ec0b783890525115e01a803909ee12f21c4c03500720b0627b8e9285270214299852d111505be2938d7d11320a4c409833306f205bc40987e303a64492149c85902d23d0a05dc08f00de149c6be837d0176216444c88130a7221f4149834b11250a4e01a8ebe851b0b3489640bb86fa023c03785271afa02ec2998809010a00d475f834b103d02ee1be80350a4e35f441288650a5a222c75f834b1169023e2938d7d008a0124047889d105214b4273888c811f0124022852709ce023c29c853310fd023e408852b102d021641488130a562032041d033088243e2036c06d0bc201b42ec803b17123e740418c7f01ba1242041c0851916020c0474085851a02ec58a808500da00ec5c4803f18c208942b4856b18f2317420a882d04aa319c06d82c0811f0a3405d8b15106e21c404787ee851b178c03640bb80da178c01d8fff1711021601f8c6100762e241488c77050e0e24633406d80762e2403680d918b2036c633803f18c2021417c839918e5021601d8b8900da036462c80db18ce0e4463b406d80762e2401f8c611f3a2ac4146806d08be363a041d0f10c2e319a036c0bb0042007c041808508ae01b41e7428d80762e2401f8c611f3a2ac414682931ff202e2878c615007e318401d8b89050e08848d5449187da114c2484a0586e60dac50250e1894e192212dc25b1dc543061ac892491f7131407881b111f538a61178e289c8f0f9423a8e4709dd42b635890d91ec1415e20b9032a07f03c40d788faa05b03c447d4587845e161a808c1491fd3039c0e94fb7825a458a7d6c0df20093dde09984c711e9297e7bb8a610a36297a7bbc5190a3a29ca3a9c1431e69048e27787530de2048a797c075019a024204ac41701293c7e06f8da08e0f03646d046cf81de3c7a190c0cf0d9d00be1908707005d3c7e09a810890a3469c4284f1b80d2)))) (q (q (ReplayFast.packedGroup 6 0x322a51bc1a903422f82517c139025a3152516c12f027a2f72511c1a1034e2f5a33ec67d025128760d18b6c8faf105c3eb4a0198120a4c62d44318bb610c24ecc9d90db127ae321863d0286054427149df834e066c41d8ab693b30874885461388ca184a4dec18b1fd526ee7af8903068e235a4d2c17b02fe2bb2404cc3d192206845c947f98ff206cc0ce81af16f11fe60b7819b03322dfa223c7ef101206640cf8b8887af2bfc5918aeb15be2c8459583d7088e1fe24d0cae1167a2cd45768b0116322cbc223813708ed1fbe4d088090fdd26865c68c370376326a4c8cdef0121001e1ef800692e3163c79043b3876600a245ac66d1f09143624a852d0a1922c62f185c883df03d47a8410d826203b4170810c83b7076c0f748af827204f409f8bf8915b007405b40f381e60502215c42b1ef5229e07e8fd49147194c77848098336202241ac83511bd22865c78c8d034230e244fcbeb1922061458f489999d630740b88cb09127045c742819903422e62448ccaf17e60b8c64f488f82ee05c4618488b82f205cc5fd488787ca13d2441c0db00dd21f643e8b6115fa05f4595487d90fa330c0c98bf290fb05e40c08c3090f70114023830e90f3011c112806e90ef133c18a48758322062c603485d890a12040374839918a14cc29d893a906714ac297893882db19840b6482f8bda05923fecc4503422e6a3fbc50b07fa143448b815d13410a3e1478e990b911e461678a1c8983194c8bc421b843623d20f0c6571ba61d6c3c881e1098219d23f9c0f502d11fb6305824906fa08247a187ff1c6a020414e47dd8cde19b47b2425d81c60974804902e8faf033c81547cb86823e8416e886a8b67159c1e085b28cb3196c32c8d8d13791f062f185728df30b34175468d8be646c2118c2310d1a1be429887c08df31a3411886f90f831ad44e446f98d1a08c4293852d0f961be4709860d0d6a29da37cc91f0df20d143e047cb8d6a2a123e0c6b5146d1be634987048d1b08c4293868d0b820d2c835891e8d1b384c1a5891e8463149c34686f9046214b43038e1309170d2c1af88c0846328647cd848b04611cce0898154891738241e591490946081c18484e11086157c76e42318d72181c7098d7d0e660d2c50082a90c0e384c35b8a4f0c9635f450085f10b9a3e6c1b38a190cd21a4c70f8a410502145c3d4848b1be23c344ef858f0462162c10383030bc6192424f88468e670d2c52646f98d1a149c37c852d0d6a181c7098733229629441a28a2e8e671ad43038e130d261ccc1a4915f129d1cce3828a508df3149c3038e130d6a46944d3468d8a4e181c70986930d1a1be435a89b7134e14a41a289bf0e0a267237cc5270c0e1a34709852d0a621a4c35a8a6f14960d143828a2c8d1b149c3038e130d261a3429685310696291c382835914451a3629386071c261be434685290696268a37cc5270c0e384c349834b0e0a0d644c8468d86962692318c21f21ed0a8e151909888cf1a348b0441f85860eaa11ec7dd06ca20ba0b2c3fd1d9100063fb87f3000220ca001c5d3083d0006233800106b20d7c001400583ca10e425a400386ba1f043e58d8b0fad000634485d307fa107c39987ed2096174c20f87331b02145c39b87a906960d7483f862f06be0ff470d86310a22142c00086b70ff900060028003000214cc8938165047a1be23f6c35f0d7e1fb2419c7f706be1f82412c46f10491fce3fb835f0fe51fde3fb86bb10e620e41ad87f28fef22b441984670d6e22cc35f88a5112217cc01580311c3e21d42e787f71e7e1ccc6c08ee1103920ce43d885d110a20cc35b86bf116622946f987b50e6e21dc745887490bb217435f88a490bb119c43d86b71166196442e87b50e6e21dc75a887490ef00ac01883fb0b9e11bc20e485da3122242419c58f10f6119c419881c8f371e6c6fc8df290671adc45983731ed20f044428d8d10ba0d243fb47e9a29e414a20fc02b00620ff428b841e88cf1fa41ad883308ce227c439c523084121c62f18243216207b46c58fe488cf0d7c3f44015802a119a437c01522f521b600a8d9e90d7005478a4869802a3dba243c015090d123600a848c90cb0054541485f802a29c242cc0151de5214600a8ee6909b00547724847802a3b12422c0151d410ea600a83a886570054195477d802a1df2421c0151c19101e00a840685870054161483f802a369a014c015005101be00a806e90771a540b548378bf6207a418c8310a3a14641508a14906b237447188e10bea22ea418c51d0a3227aa16dc0150c8a0b7416d82431e2920ae3078607041520a609984c70882391a3a9c75301e7126c07948258ba6295219bc65b066d207e32d906284c3177413043af8c060eba125c46f0495205e35490ac874b16fc1d243778bf60dda3a8c5f9235117d62fa87508f8f192c3e3400f825a003a2e5c0dd0b951b3e0b886ce81171034045481381b63daa3ffc37d0ffd204624b88a289cb126c272406d807a01b21d7c40522210c461bc8f0e821319b4188409382ba431202fd0ef1a49003e0768108800f10541d786d90126001c007805e9007097c82847f9837604b407684c9015a3b623f1d0c906960d744b843c386be0f0a14dc3830c1e0a6a21cc0150772127c1618407013210e23eccdad21c11f360cd8b868f87126c27c84b68f1b147474844e58092) (q (ReplayFast.packedGroup 6 0x169c3328095829a03e417390e0812336b46cc407d80fa062c0c78b6280fb2cfc0cb8d0c801f1a4c30a85050a0207442f18a77001e01f450c86071f363c842cd8adf0e1a02441358265048a2f6a048c5e32012026c24782c3012901f600785010bc6185484383b900fa4064135823f1dd501f628085e30c2a421c1dc800f0122025c22b8681013e01f413340978a02178c30a9087077202447e3850503a201cc24784a50ae607ac0378097012b0b6417040918a0a07442b080730a02178c30a90870772003c53b855f0d3a1abc1358265047e1a040f681eb00220cc42848997144501ce34981290cd203f2007c50114ee178c0e885610abe141412986930d3a1854076800f0cca28643038f9b1e42166c2c6806f1106030407086af10de123c17c89d906063e2c6cc80730586034403887031c9e1ba404883d71fea11ac574400f8bc6094c34e86151bca3c4c2b98e2f202e089c4ec86af11062d1400780d10e06393c3748b21150a02545274b2197ba288e4658591119d03b64d08f9b1bca3c4c7178a22817304a400e80b880231abc0088bc1072e03b20e8c5010a0a1a4c0e8807b14ee2c843328a191e42166c080806f05c2026c2474b218bc601ec28086930c2a421c1dc8fc7091e419c17045b58b6a061c0c78c3293233ecc70845b59812065468641d183a20e841878dd502d50e862dc8f088023343c59f8d051a1a004467e430f8b6a44da0e8c5050d2607443328a190c0e178c080808705c221bc24742e1858626420e8c5010d2618546f28f130bc6421c7458573091e089c1878259010e0e82007c6af17d6074459082e1001d1abe5fa8b6d15da065c602430f8a0a38bc357882b20020c3a5fed19512d52fd60c58187031e2bea5b6c19503222cea4eccb6d13b12f6e2b68b6a977b091443443ef87de0f4a541c179166d26860a38ade930b053475b407397b61fbc4d0807302f2064c64c47898bd210da284c5610abe14243f78985177903360628a830f1203345d7c61713e52dd60c98b2c819b28040668d0d03262cfa5a6cb4d071a0e646764b4d9a4e0e3c66a4991a0ca00a23b6c37f1e95098e13190308deb16e487e441f883e00a21c5ceb3072a0e2c69c46818d022ff2379c69d0dea1bcc30b89911b6e30cc5fa8c350eda2dd24c8c69d1b3a343464e876d175d1bce37a8b4d1b6e2ef21d8c1371fb101ce03986f313222c041d88c528023316c20b801097fb0fdc7124af5805a00c40158af496d7421c0f284bb14320b0a076cc1101da31a2066c789018b031406649d996d62f4c0988bf8812b1c8c04a42859086118a0e8c9d905090046264801081a32f740e840c581a20312066c0c501aa033459b4beb850a30025e0cbc10332067c6454bc1988e069466249d38362314a4cbc44713a6265c3fcc6170ff12e7623283ef16f12026040846882df20240b749c397822e9a4cbca411739261e6be8f668a131fbc8cd8d0119be32542848997063a270a3fcc7f90332067c63f49858552261c237898497c706a45bb49b5872a0e5c68f497392e626cc4da899505560c748534993935a0d644c94bbd991a2e7c669876d19a92e96668839319bd2de6306840b88d2119420583d08ff332f40d28c4082df05bc3fc8b8d037230da500cb7918011e26500826e8de330e40cf8c668dcf06640d181a5196503b639180ed0dce36dc37880d30f1234ac2648d2e96db04d45b64a8398a63004680919b19ea3e1c64a4a01940233d46298c0115063412500c61714020f6467e4b7997ee185c6044ae1807a2e92142cae1180a0a145b48bd315da2fe45de8c0895c303240698b6893b311b406189d90e461bb436d8b7915c2338c597905717412de66868baf20ae2cfa4ecc46d018627645bc4bdd872a41b25ebcbbf03462df21cec39d194a06e461c439d836606b4631407380e62ff41ce8bfe974b00ec5bc408f915e023a137cbf71992335c1098bd680e730045768bfd16d201cc1ef826e96d704dc09a812d1895274e4e986b116d52cce37686db205526466278b3313222e92007cc01166e003c4c88c529107010c4414b458182030c021806e90131fe440481a703462dda570c3e7043a0a4a062c0c50196034c5a240c5965a033c66840c3818a030c06780c915c1030e59b80c3174d031606580d3018a2b8a28fc5090a3d2f6e6008b69180a301c3b68be497af334466b8c4907ce0a4a5e0cc530376340a4ecc03b005a2c0462d8c57189640d409b89d8977b415c1f3803d0262087472a4b6f834206945dd400f805a2e845d38b79175e04dc01e800f043a0f9c77c4b6d827604bc5ea4b6b888e22825a6cbe7181a302c5b5876d181d288e349812915be19a46dc4a1d944628745b24b39844e08ac1774b35973e31240dd8cd493a71fe445043f585560aa44e943cf87ea0e7c2cb83ce964730045ed81a116dd2c8660a8b4d178226446364b1f9432079c1614a2f826a28ba386c5a7143201ba380c3d91acd0fae02483eb00dd17fe0d08c408a7b2f6c5f68c27185204bc0cc85090bfe0744611870114ee1c3421e853c949f2f8c6198a4f186a2fd4097819914ee14240e8843d21c61c0256fc69302521aac07e4095962e02546444a85985635c46b98fdb19012a0e1ee829294ef3b3c1e68a71874e12ea52ac03d1eed293e61a8bf517c617fc612499180e62642520c1a90342) (ReplayFast.packedGroup 6 0x24ec29a89468a5325444ad85291289179e7b08f6720323ffc20285e68b6b37846f6857482a7054c2da8fa2883310645ab841316b5106620b84191aa91a066878cd50c2e340a158cc8d193a185c64a415382a60ac40bb818d16550ac664d818116790abe15882af00dd15de2bb8681180a05d45f84681831e060c5f24577832a061c2bb45ff8bfe1a0464d817d180d1a06447818917e517fe6618c3102e2342a2dacacb15b605dc55e415396c2330c0b98d0a80fb09440a9861700f9166e0ba818f15710946378818f04a10e8682886ae817702ec1d0859b1632064c5f2459b830205f457641eb83d61f022b9cb7115ca05e45cc40738ae601cc0cf81a5188515ce64c8c570362342a284cb19160206c459e409f813e435a25dcbc10a1112962e685cf1269123e59a8b6f2156319a04bc09702e605c4578445988b22fb43868c9488b31164386817315ed11665418c0087ef2c8c4e1818507ed08b611690c2885329d40b543f7961e068457143a5a1a223641ae8924806f00dc73d43a18f1602ec0bb818d15d50c0e45f835911a10bd62f4826a83a3074417a819b0bfd0bd65cb819917050bc649a846f1285082e105851d041614644e242d98516372a128c197166d08be1178250844f03dc113422f845e15cc600422f845e094216bc8a105ae066c0cc8b7a85af2e7c0d68c4883a3314c5d381ad192902ee0e880ba84a332ec61381711a0108be0c4817717d9033621488930f9a3a12058cc2716b205e465d407399860664643401182ea2e62007c00f094e053418186ab1b5a01ca007c00f04a200443068e1302d501ce3498648802b05a44218808801f094400786150de601cc00a40918b0a0c5200ac00f074a0044128855f019a155c28185050a02158430686930c2a00541d083030d5635f40489013045e1de480a82f510da0fdc1784091808611640488647062a21e410380b10585024602184bb0c920b642b482d71b1e211c058809088b3169c22c82250c8e0c52181c01104a21f2200ac01104a2157c28087c90d5600543068693202a0be417a84a521b636c423185b90ae1005600882510ac2157c1d2800f019a03ac3e486ab0a0a14042ab860d0d260054021848f21b60c0c10382011b320b0c058806e891f116432382ed1375116625d864905b23d9416b8284802b03a42328b9d002a080486d43a58022094484f43a18a0a03a42328b9d0b360052170cc5703722eaa128c543002107762028eb082a7054c0c785b482a72cb40cb8cd281db03b40c3818b15dd03b6596819117ed03367ff860d08d23a3420680a0813f290422c8b8a8123094416b81dc8023004404f81ef013e053425380910c2a054c04f814d0a9e050400780111ffe1854281855f014602847ac904508ae00741d086b5074a045204fc0ed0aae153c2af800f05c219947cd80cd1b12027c75842e181da18540a9ce8b0d023622076c6b50ac214142ab854f001e00447ff85030abe39d405090450042007480d908b05c23e6c79080cd02a6123c076899285c3028c03290451cea3ffc30a845707420b841d2c7e3059e45aa170c993066203b64b9846f01d909be0c18197163103de0ba818f05c1004600884a71f6603da105c9ad0a3626aa008c01101ee153c7cd8557019b181c3328ecd14ee3c842c682f90749004630a85030abe158407b800f07de153c0398f270de6185434285570d5e153c0628d7d210a0c8c16682f102d6004451181e707ae082c1378ccd01991c0e1a4835f06b6278a1d2c2f305da15b43b940d181a21c0c0c6818915dd03de34987f9029a045407b866921c1027e47683a4806f027c01b817315dd1fe62b08557001e1abc2a79085137500ce0198bb88e1b05c40c28b248e072d1c0c28c0c8df30f0c474835512251bce6be82be8767101c1d9841e8de334040c58b588b6b062c5a3457782f632622b9c17d192914f642c82ec83c7078c421450998b6343c0d88c9c891f2f743f74459834a2f42214c89318850f5e5e087f904590e864cb87ee85cf0e4469e42e587220e645a5422d8de206940cc8ca883a31e2c5f8817315f5003e2ab800e80e7051c03940eb937a269488e8be4813f00dc5f34097963a06145f4409586920d7c4d3400f8d26003c306855f0a02153c04b84a7096202544b28fc720322de423486651b32217c4c24095812e129c349809f0cca366404a898505ca1be204fc00f012e14142a784a70a02157c5bc81d1230e0f440128fb30229025e007854f045a025c4c390a4812f08b400786b50a9e140c280855f0ac2183430a8fc720322de423486651f3616e4206809f018203842148bdb2016076417c8843134203ac349869d1e2604047a4809705ce265c6db86f30a79025e04b80ec845b153c280855f0a0a003c1eb81d1230e08b43328f65092108b630a85050a02140c0e89187074208b4132856d1396178c0588b6a845b08b444143a183a2010c306869307410fde0588b1e874323cc1db88b1177a3e2a0e8c45903a20e821ebc00f0a9e140c280855f0c1a18545bc84690cca28647cd85b9081a39ac5ed900b03b20be442182c306121db40b582d885cf1fbc27388c085c3062c5944227967605fc64c41d1a30e119473582271105003e281800e81db26d45d240d199a62dd45fb4097975e16d2007c54f0d26185400784b10bc623cc3cc857707ee))) (q (ReplayFast.packedGroup 6 0x13768ab8583205226ea08fc6f7023d135626e84d514e92d161fe8de8967f0f9459f4b3396ba2ccc65f4b438c3e189480441a3968606bc0d18c8e9687312c0ce8c3a967731345848173187921a64348b3b174206b46254b3b833606645be48bf80c61c0679a876c803f007c00c801d048a21aa18bc3e707ca1c02097c317025e22fc67045839376160c8ab4b278cde0c52406c2c3101919e63298fa70cf10f3e7f783cf0b41061660f818519d92c761218ee2901b0ee425c443f887e20320b8cbd902e230fa257c49b095d28be2c28f06915f30c40c88b608b4b23c40b644778bb61a54204824f11050ec6221847685cb0ec41728b2e876305d40c58b1c85cb05fc647426f85ca2d0a113c5a507610246048917281ef089c07b826e87c732440be8bfa876328bc1d8813317a504de09b8b3b1ada0f8c6a948798c2e11ea22bc8790b0a115a21fc43f15f205cc5f7443f830a05c459343e1887e33fc1f08cee887f0f941ef8cf0826f0f945a2408f811e22bc09b4317827a0c5a09bc13719c104ee221843f176d04de09b813b18052d161ef83e71ab52cfe1ed83e11aa12cee1f083e91aad00c60168031184127761e189dc944f0d5c51348f58936454488a44af91e212bc271442587ca23d212dc0e104b6109259ac1491d6d108e21184bc944f0d241af8a26966705e46164b318c0e199413b4af38c0e199457949f58b1e3a2a1a9ce8b1f9207721a6c34d06c60d4c4fa4b2d82e22dc2381c4950e051d7e24a875e964b127c7a94b1b8ed215d2088c01f022106365928b2d031a05dc58d4b2d994e05cc5a34b25991a334c0c08b2c96432c84592818902ee2fa2592ccad18312c866478ce302fa2fe2578cc1303123362516ca2d1832338c0c28b4e945b45b40c4818d15e120fe5168c8e8bef424c0ba818b16350c6618c83131b7620fa03fc6031ffe3a3c03f44678ace17dc23343c986be2c82013c02707a10a1642e8284856f19b4887900b07920ada591c359145516a62d48fb096430d5c51f40058a0614846c483b9000911e63988478842b08e410a47958f2a43aa2c9c5930dbd29c6301871b203229c210ac2a90b9e085258fc64b0ce913ce3ab84f283cb362476981e508712c063b48e20840b182c102858c887317a421c4af384ee1d8a575c4c5098631ea088c5e115d50416088810495df182484a4aed893a3bfa575c3b921011b7e06486df1ee509de2e7827695c70b2c19b4adf892a451a37ad0190de92a1632f8fb8812f025c54249c38192424244fc51902c920de1b888369117227c4458b3102e22bca378c9c30de12a165fc8b2f02f2323a43ac875167a061c57e4a8385aa3f7a538c5c308d126868c28f6514e1264e4c989a119d921ee4da8c91037a30da340c87b0d010ec62d28a2f1805031e10c80c7076129de7e58a4f85aa293a43cc3f11fee21e2527c851068514f677e90cb0a7916fe2df89e3035e2e22520c77913c526964d28ba0945b28b41c8838f194528b66528399195516fe0d989e28b7316e42df862c944701e47b3820300512816020803b1791264e4d0899293c72f1c65981ad18ed1f366618c87035e1f324eccd4b190a06bc66043b39f4237d412783b293a7198c7c249cb826604e409f8bd48b97172c0108f7493870e5c1ca8d22937b26f40ce91b6937b32cc0d38b9a934326843738c45035630f24ddc5bb0b8218b24dac1b1036e31324d2cc8f0366336233fc67f028a407a4d0c19d033231da4cbca3716e50b860c58b1285770aec170911e8e57065460143178266265a071c0e3062e1caa4cbc13f189504be09d812f18dd0c5e77183169327326c0d78c58930f12541ff8fdc930b2ec462e81a1198d260e8918f6492e718fc25a46f38de6061c61849658b9a174447448ed8cf6192246ac591123d0f761ee8d5e917f04c462a43f3867a0d3a1f6d16911a90eae1f983ed075522c63258dc0869b23fc1a68a028e0717b489d8512865f315c67c84c71a0d0cb6197832c874b1c0c1d246f18de23352120c241005122867c191728c4f0ffc3af914485c7307c69f82e31a211886310862691271774707407f9ffe0284395807f08d1223e04c83b285cf0b9c6038b3d02f2326a173c2e717e605cc57e42e7830a05c4595405f80be0b9c6714883886e18842e4486f990e440466146278c4e1722436d1230b010b9e02f82e71a4121a661d8b910342323a15dc2bb034606845e242bb98ea069c5c342b7840e00a215ac2b5056e01ba15cc2b9057601ba42fc36d06e2260a419c5db22550cb6196806e8d971734365478ba1761e2c64381a1179d1f260da8ba2873b0e743e447fd98a206b464947ef8fde2e540d08c3e8fdf066c0cc8b80888f111c3f787fd034a2f8a3e0c7c115962acc0db8ac2901303ec7a8468190d20c4a158c2b10d02185c4e941358c9637c2003c0cf000d020e1ec8082811f04d4047444782ae111a3fcc13d110d0a8e2e882a286c314bc1b047e38a8642923b6c6690ed9169609a8a2c83d716940f542158be23c32041c0cf010500be10a802e886717ac21947cd98ea32c40d88d4c8f932ed45bd81af171d1f063e0819f03562ada3e0cad3033a2af23c5c1a503522e1a3bcc36f14091dce1b58eaa8e1b033c59946f39a1606546034419883235bc5b084151ab91bc61c98ce48d0b2d346918d3f07223392294c5291066) (q (ReplayFast.packedGroup 6 0x192c83f87a90ed21f843f2816112a6181c0f08e1305830d2c48e41e18c0e1994293854304ee24ea001c5150d821a4c25580031186123c0f08429118d07863de87bb0c9641fc3d487691ce608c40b0d0e703c1000e28a864b20fe1e8470d869300060584160842912550b0629684950a1a0d2c87487f682c3150c2a0845880071454349854b0852192c83f87a11c3643d43d4873700060ff425782c10a2205840b183e1046112be287834b02ae10b448d44ab8d2624cc467854b093a10a44a6449d8a5a370c327891106ba3bdc473449792ae192c83f87a11b02232489f88f705620de46c6891c891f149c2a08e73118d116649491651255043e018835f021e1b04349854b0852271454081cb0cd235f450a836f0692294c1bf86b319da14dc539410f86be145422c89cf135a1b04349810f091e10a44df448f892a123c84d8adf02ae10b44d3448f8b9e1d8c3b48d7d131a0d6c88d897f0b1e23ca087c9ad07fa149c2a18541136e2d5c08789be88b30d7c0ae86c10d26072c2a584590852298c2968c9b02d635f41bf8a0906de33b222cc35f0d82152c349841508521162238c795072911660e586691afa28441b7834914a20dfc359845919cd10560e5815d0a5a33cc6818c9b082a2cf42bd91931ef6264437841e18c9641fc3d3875b0f521da42e686890bd616443cb87c7086642a487581e109da08447c744298cce1d740798e9287c3192c83f87a70eb61ea43b487a10b9a1a243cb87c70866439c85490eb20960d7409f803f0422075436a86cc872b195459d42c18c6a125c118864b20fe1e9c3ad87a90eee1e5c2198b3b21d604fc3ac4217954629a429983fd0a1e1b1c31b87b714b638dc7958a9b0fda287a106c0f5058106ae32084af1d25059629986ca821f45941c4876316622722062c0f51e9d00c601880c51d26043c4aa893112ce23344a5852d1ca61b1c3db87a30d6e25a2087c0c51d261454087835f152227345448a6707ee057432d83fd06e637a209bc5331bee1b1c79b410f8d6e0d7c55040c589561adc06289551262259c46689690a66152c7028de3127e38dc3d1895d1f6a252a062c4ab1f960d7c1a48a58812305745a240318d6e00c425586710a9602442d085a50cc21d741dd8a75085203cc2e18327221a163c062810f026e231446088d31dba0db47b488ca826f170c3e0836722b614ec2998f6912763b744a9410f95960e5456840c581e62b243e08309013e03140cf815b02ba2b0455f83e1158e2b14521885b10ae04fc10884710da503160e58ab2813f072c56540918956145404f848f07ae061404885ed1f9600da04fc4ab1f962b240b581410a96111c331901903560e141458a27074a3e142db8f22812306142f6834b045500de48e891702ca246a018ce5d093e191c3218e93006e152c35b848f07ae00c4062816b1ef2008c6cd857b0102030c04f8fa5011e02440948dd902d6123c1eb837d1e8a1bc2048c48f07ae0614252806d14de42e42c785ed0ce202447ef8465167e0d9c5b186d30f6a086458d409f806219c4341867f026e027c113806d14de1b4c27a820d042e1d543748985204e0b7c0878293932e42da062ce93091e0f5c0628fa50b1e213414943d785622544296895a856314cc29c8946852712940c285ed012e1a943da87690aea0a7c378422b92b224d40b2894e818b190c74986830cfe04dc2238fa3018a0ac457a89930f5621ec3b981a51879031625d820d045608b41eb80c50c2e314c1498a00891f232446188d1118e234c295862e830b25bc49b895112b6370c32789151dee03b61ae88ea806f397401b86b70a963a4c076835f14d62a5454681cb02ba14b46798d03193610542bd8b3c81db0d7c4e840379cba3a4c2a5803706be123c2f68b6b07ee127c094884d0af603b41b98184891f3cc451340ed86fa3d1443a8fa901da14cc1fa43f78a6638ea01bc5ed1d260d7c5b58037221a289c7d283290c8e3a4c4288af51b3615ec04083f7013e185c2478dd9093a18fc17c87c906fa417481b40378c7e191c3218e930d0602447ef83150f9200dc14884468f93366c2bd808110ea11943e44af58562293a01bc4471f462bd401b4b6b938a26fc44f89ac967717ac8a04a6f94de42fc0d481a5170929be77d8d08937b406422382fb1e4d0ac625d84471f9a08b41eb82b090830c248a183848f9314ec74b46e793261eac43d86e7187906ae4c9887b0dce06ac59d44f18ca6465a22cca6308de29ba21fc1ab10f505c60b8843f036e06ac0df8b8c887f05c44de8c9b03662eb20b8c171087e1f24648443f833e06a45c94171937a33b204bc77306da2302048c67b0d06024201bc097087e0b9c0478671062a111c1128e49006e130c2628ea502e202461f880911b6100de22c83e5018a00dc10c84f1055221025b1c6a51bbe196c463853b127106160c28b5496af26dc23789ac969f0d7c8594a23869624624dac3df169d21e61f388788e0714ac38140058bd200123e5c043144516fe0ab85be8f57067c4da42db8bba0b6a317c5171bc6388c31783fd0c6a1eac285474f8d2a1f2a32ec65d0e9d20a6064882894ab0f6c52a43a1874215da5a7c415019e403c728847a959302543f4c8d105d70d2c460422984520baa38dc6110fd1096e070825b0e35166e2cd8ac903062aca5a3c4ab2029160e0b58f791b65) (ReplayFast.packedGroup 6 0x34c2124037802e005428a915b006e24d44ac894f0a56125471e86c70f6e1afc89c8966806f005400b915b0a2a1afc1a589210bda00da048ccb31a92307c6768d4b08d6395c3fc4017800612a400a8515002e0a5c6c8809f012208ac2fd810e8123027c27882b10121027e050809e821f3d0c1a74091821e1ec4351869f06ce17ec850834e802f055c00184a9002a145400b8d910121085e465853312a50246050809f042e1ec471b85d50cda024210bc09f1c02043c1688958821f1b147008217021e192c748420d87ca13d472b872281430f5c15888d2813f25444b7893712b639cc4b640959f36151447a407f9672420a00ac015000612a403f8fb3144d01fe00184a91f9e005600a8095000612a4259801500fe2d3c1678ee914ea0bf4176407f813e0056106854b000612cc254801502d601fc05082b30c0a3e6412d9019088e05c4184914284b70284159823f0bba09a2050c3850ef2096a03fc0eb014201fc822866f10da137a00ac003095212cc2a58015211a0ad2134c56d04d10ad66c880a101d5005600184a90966152c106830f0bba090c00a860505663e642b68266802b0834001854b096612a418785dd1bfe1afc00a904f1b56188c6c8841509660ad4215806500c621c419886f0802b090c34a86031126005408086030fba39e47618f990ada1bd2187cd911cea0ad643a835f03c50a5e00b8002841b000c1af820d0d82072c254816b03562acc4e98a26841b083400141e387ee078a12dc1712032222a106c6c1002f12a47e5400380061ae400b41ab82ba434c5294185834e31aa050ce75014102464af88a31195005e00b8003012206144b786bf12d6194c49a895907fa1454468853306e637a48698d8d1249061604880030a961afc00b81851b1a126c28a80970146078428a85d3116220e42e9864b093614543018fb5041a06ac299895306e6382a0d5c64b0a2a3a443d3875b0f521ddc2e988cb0356382a051c93312ae233c12d85d306e614cc7da8de3014506168ad8d8d0123000c35f80170a2a02444b7893512b2253c278822b092a0ff429591770bf617cc285894311fe258436387b70d460db43ff89248123000c35f80170a2a02440c24031821e174c458803104970db448e4031869600c20c2c18505620ad2048c6bf030a0a5c325810f1d221e8470d8d810562295c048824a85630ac4463852b1191024632585d31d2222c43d083711b020d3c3ff8e370121061646983d703090bc68698d950ea10b9612d80971162174c0f042db86b2245215ad15b012e0a5c45885d3021d0a5e4998957129a1274467410f821e24b212dc93312ae38144a0424b927624e47398928842f24cc4ab8e531299028e34688b112bd0246465894912a643d44974017802e02445648a9d169d024600b824b0a2a0d7c1a48357052e0dcc10b86530146294c52285330121028e001824b002e0d7c1ab82970a2a1a542a5825b0e0a0cf4519853301450a5e8ad8a9d147d096e34a8603041a0b6c38289dc8357126c29f8fb50c060d9c1b681ab10be247c2f9866f0eba137c75e812507760f142c782b5226207c44dd829683570cfc16781aa842f2a4c0ae8216842b14cc10a420d841a0052051c15d04b6194c0518edf0d8e1edc79682f084b7057453e8a1f1dbe3c0c04942158ca6192c6c28df6814729cc5308a0d02ba0ff478b8f2c8143406405080a3088e00740318128813f0d7c8514017802e10540018215002e027c16d8ac922b60d7c1fb41e3951a14b454a409f8bba05ac011883b0486105400f886b1b360b9200bc2150006152c00b809f211a289c5648459203205c422381411379027e2ee816b1bfe413c6d58623061e15ec0f784b8802f000c10a85dd0a96180c20f82db144e2b2400b809f08b2406412d81e308d11166173906902820e144c942db85b63b0220fc603002a127c172c0f5097108561d280030a96085420f84150c0601fc4ee9073109a005c1678a7510860d0419f82fd08d216ec1728f6d072617da214c9bf0a56271220fc003042a1a5421489dd20e6213400b82cf068222d42dd85c7049e107c7cb85708853000c2a582150d2a180c03f82e713ba41cc00b82cf10860d0419f8469168e16ec7b686f0842b1a5410a441593820d7c72143e194da14e44d942158bb2085430f8570802b008c00a421580461764840808704290e56166831485e3228c50f42d18a1e1dfc1fe8a6284971afc0014215802e05a20f0c34b122d05861a5891a821f24dc547892a8063246c5478926800700c40018237021e2a444b389cd14ce0ff40b08aa10d26152c20a8429151105864e6815d0a2a14cc28786c70f6e228c4e6410f8062000c11b85150c960d7c4aa8931119a043c349816105021e8470d90f50852252a0b0c5270a8239cc4a5410f846e25a42998a8f1c0a3bb46f1894b127e124c71b853f1f6a2572001c0310a2a043c252800311a225644b589350d821a4c0b081e10852253a0f0c3fd0a5a125428587630ec21cfc3bb87690eb607844a1824b229a43741dd897112c107863b487770c1a07844b086651f360d9c6be8e1311fe085449241e18cae17ac2c8857d072a45e46fe81f10776244c47482d1230e005c4214161926a0ff429385430a82250c178894f071245945798960800714540018957125a125c4ad869302c2251c2a0842882c3))))) (q (q (q (ReplayFast.packedGroup 6 0xb0a014c019005100e600c806e8037192c2e686990f4e1d6c3d487690eee159c2f585910f8e1e5c32a90a921d6006c10e8619027e0fe4366876b0e1209cc0ea81f8803717ac2c88b3b1d46186200cce8300aa014c0e98019003600e41af88228033148c00d84a3103600e4029801900ae108404e82c7100a0aac0c6401b80b2128c0298049008e006c00c8043008a015c24785a709ca12fc0b2854b0aa20cbc0b3816f070a1084163871b0a8d0cbe02c854b02ca123c01c805500a6006c00c8e830ba5059602c854f00b2152c27285a7091e00e4024804502ca22e40e5832f0a3622720b2c5a50b4e128c360805909ca123c29380390092006c00c8043008a17b432d869f0f621edc70086fd02d205bc1b385f7070222540ae8164870300e46fb83630702212a2fbc1cb00711696251803906be22aa272cfbb0b4e16947dd85a70946139436045d388421e4404e81150175169e2478019003605a4021804500b21ac40b745a580b2149c2518039110221fc446888902ba146c365459d962a06b45734059891e010c02280588a6306e462244ffa1c20bb2251c4a306be00e2251c6bd0072128c1a4886289473a0c35e803906ae213c858835b1079119e64281ad17990e5632d9128858b08cc23342bd8b4a34b201cc48f058a00e43ea837d0f7e0e5474182bc872b00e43ea82d504863a0c1a0403986660d1c3e280390ff6108400d8019008601143df81670a96111a15ec7c500a6010c022805705d60af415082d68703011c0228663064e0e52162c7bf008601142478e8302dd00e62518e8300721fc43df83590f9e014c02a81d30086011402b90b10f8a0b1c15582d68073010c01c80450f7e123c02cce83088d00e624787bf1d06010c022816f06ce015400d80390fbe153c2a58f0106960d7408a87d521621f1201cc4bf0a4e00e440080490fce151c54387db0ba643d428b86c711621edc3fa868d0b3a1faa01cc0390d721fc201cc6b70fea192c50c87eb0caa164402b861500b2169c2f585cd00a6011c021804507020bac16282a906b23a9c01c86ab0f9e0c6c1ca438186ba1f1402380430c1e08fc14e838109470d2c3ea42858a7614c454a42259c723824112866b0c1243fc7aa9149094613fc142442b9c723824112842b024a217411545a5977611046974511815214422c2cbfd06be0d2452d457d854223922b8c2a905d5101620285e90b9115361668fe08a8b139c2a245498bf646ca2a2c545144e24922a2ca2706b20d2c4814511a3061cb42f783fb08de112a287c23f056641a47b08e3e85a31534168427f9462144451285451222266c299815d0a1e1ec47008df704fe28ec2928a288a8b28f42888a251bf643944ed451186922442287c99b1e5638dc4fd87ed14691436270849b22a63b2a285ce19042d1026204801d04820264441421d8432087430d45078192033c5c68f611631022e804808a89f71d8c3da872089f316943e144df8a0e19f225dd0151f060a5204fc153013d06a622380f3035112e61fe870287e320e4462895b0a622512013c3f1145e161401344b3827213ba257c1931f0240d200fc5dd003d12ae092866f09f6138a254c7751711127634e86c087ef0fdc29689ae892f0d6c1aa83c31225123e02a805303a511ae27c917c88b3105c36b443f9f0a0b3443b437582c614c41ff837480b7150402d40018a9a1524000442b808a3a2220fcb3d165606745aa43cf893613dc20f88a101e60f3a20fc49b0b4213dc022841f0b7a12d42c08a8505fe425a20fc55d02bd0ade8878049056d105649583f714c60d6c4f2842107ee148c53143f786be24aa1f0c15f0ac90bae17588ee878f188c2e443c58cb639c429584951ba10c76326831d0cf10d861ff8702869f0d14493409f813e17fa188c081061f1e2c0cb818f21690bc60a48f0085cb0b941af88ee802b146c00a42eb86963ef2172c34b06923ef2120c245048106a60d48c0716d206d45f241a983522dcc0cd8bf2835306a40cf8b66815b032422080ac85a315240af42b58c0611a2158c50302bd0a5e301840a852b264c21f86e68147270405189c106c214ac29989b084d317746d5425b90860f1c014422b8c123b747da83cb235e128c42141658a5a3aec0e0415f8a460002069c49b2229028e1b083e0813f050422340959cb20a5414740018ab20002048c533011f14bc4db403782ba057c4d340318b9a4552000c5210001005e0af89a2802b05740b240038bda17cc54c400180021a4c00184b3095200542a08667012a40743ae4015800612a40008015002e00c401b8925068a3ecc489403782c20b04175852d03c239cc8ca40318d6e000200bc00309523f3c000c015000614542548017000200c401b915b011e24d44ac896b124a0ff4329836d11a214cc8698de8811f145405180970c96023c49685d31162382c41c8fb512a5023e04b834b122e23042e98533116100de28a85270a7e456c172895912d624944a188d10ca60bc2018c001002e005428a915b006224d44ac894f12d62494295849506da38f46c98f3a806313c4050803112ae24cc46783111245000600b8003095212cc00a8037097e152c0b6915b011e24941b6895902d623442998000811f12fc0b5809700021fa429982c0800319c404883850612407417d9049159a2b445658ad915ae023c000803f0422) (q (ReplayFast.packedGroup 6 0xfec33282770ec615044ac82d1129e169413d441d8456103429383fb0bde173c2a082d1083a1ea43d0873f0ed2386c22486190776163c2c88f21129243d44a9441d8c960fec14089470712254c1a5827b8fda14f2136c2d101a6149c288840c81a73eec206822b04da10744b5865504f60eec1e0894f09ee034a20ec2d1045610347dd826d0d261074235894d0cce13dc24d84e301e60c0c780446b8a6e144447e441d8d3a173c2c8865504f643741dd83c10f0e1d6c58f84e906ba034c2ff88de84f7173c2c88b3b0e5e4372136c26d1f8a257c4b0864b08d6209428b895284db13c4235826d06962582136c6930cca181c7cd8367055208e41fd85ef0b9e38843c287830e6a1c4413d84e7074a07c42f18ef703da16341d6839f1f861074120826c89e32494491853d0c960bac41285171239137e7c6890c88031554200446f91c209f44ad440d881a092a235cd7d05d510361ae88dd0b9e10344a2834b21ca2462215c769087d10362f6827d042e0d641a588dd0f6a241c48c82431ddd0f2e2c78f1284571034237822b128a0f2c35b842a881b11bc49d846f081a24e43d08e1b079643d4168440d88de08ac4a283cb0cce150427b8303093610342ad422b844a0f2c237822b085725043258281127508ae23783cb04560d64483422b88de0f2c11589390cc2126c206ca7514450f2e237824b9f76250a115c46f0bda20b449d42258f421b146c0822a842f0894125821707e508962fb86a1042e17b435282eb0d3a142c1f84217844a085c8cc869d07e10896893865b06e223dc13e894d11be174c35d890906b2253a10bc5ed08d60dc435088f72332149c1128216845710ac1e584df04561e142f682d106e63b84350840d05d644642e785cd0a9510361688539087a3634206442b8796137c11587850bda10ac21f82d106e64604350893c89bf17b48cc918d0d3e0bac1b987ed0cb110ae2e685cf09e214bc2a543cb8bda0f2c215836d04561e1426f843f0b9e173427887170a9724b4291c52512b113c64948525128510fe30c91190a4510ae21f89188797092c2f6846b0bda025c35285270d4223dc4a9822592ae08941e5842b20a9092e2f681610cb6092a04bc69d012d137e350893d0e2e254a235cee105a108ae2f682d106e6460477091b3128e24ec2f682d106e61a9429386a108da085c112822a888b140c886424ba272092c6ef427d85a211147dd827d06ba253a13ec3730bda46cc1ae87b50e2a3eec1b9844504fa163c30d825312d60d1c278892508d6137c886849689bf1a5426f446b85aa198c18a8a8303e20df43b882ea888b09f42c7861b055617b422282d106e616d435087b50f721da43648ddd08da0d747dd896b128611ac18d839b039214fc2a545b58c3609f42c784450ba20d7435d85b48ba3250471c895e8b6b250c71c8960888b1114175857585a246046df8f32888b111413e858f0d7611ac278c253064e125a222c61b068e0cf4491427d8ba20aac2ba87831b0209f421fd18105a109f62fb827d0ba20aac2ba87831b020d1c2da918d0d42196c206850b12321fb449e440d82c224e43ff894884fb094c2e882ab0aea13c430d87831b020bac1b891270f3e07c438885ed046609f48cc868b0c661d94222840d06ba194430a82bf06aa17ac7048597120e2b3c8868327087d17ae35086bb12c113c63c18d8105d6449c32d87690bd5103620684f11c12250230dcfbb0c35190612983a48c37185434e86710d8113161f284c50245064e0c987228bff253c4a8835912120d2c7e9891a8bef0dcc16845eb8f6a237c175912709e20d7435d894e8ba721c40b0c5d302c2253a2e9c91b10e60d1c46f45a78d7625bc1a58d8d124d156e28688f11e0110062ad815e8027100420180128b4b14b48d145879c3e028a2c2c49f05ba19222a6c9030a9a246a29ec6b50d6e14f42c385848a7b467c35b86b514b6294435a8587124a1ae452c89a703961694525846f1afa14f42a8816b035632522d2c6b5124a269c2a1816b14a606ac18185190a5a330a2c3cd7d0c961ae430785270d52150c2a085a7149a169452385870f51169e2938e7306be24722d2c78d1235161e2e7876904ee235486e42e585ca3eec5014369893640740b6415382a617fc08381a886670ccc3bc836887c7226471883e2881b23dc350895e848b091420685c88757015c1d54567859a0504810901e8ab319bc7c2426d811a09b22a5c4fd07c111c62e6864b229a0f046e984710f0e0e4c854453d8aa635f2291c58f1f1a0baa112c3cb044913961f283e91ac103762e085bb01ba363a168cfbb05a22342251cf3101e636ba245c54b060715642ae855707c10b46168835d11750b46245869710e20c0a00cc01905a1102600c840883cb00640f243e180320f82000c0190001090600c824084b7006412d422b803208aa0afc01902bd0ac600c82b0891f00644064005803200121d9c0190765123600c8a4e890f006453b4439803214f2203c019111d0cb600c832c8573006415c42af80320aba1d4c01910b90e0600c874e865f0064714432b803210e2163c0190b0d0b0e00c886a843b006424341f9803212320eac01910b1059e00c8ffc82cb0064428406f8032213202cc019108d015e00c884480ab00641d4405380320caa024c0190ef9011e00c8842808b006420340438032) (ReplayFast.packedGroup 6 0xe1c1008c7105d20994808835f13aa154c17e869b0d6a321c3ae8a97014508060a49089072631920f3c39318e104d620a85390a5626aa050c3850c22437c18a805908150276050809d150102861af80a0813b21cc04e835b0141027604e81350a6614e44f3413593da14b44f4409d930225dc295897480b30a447f84045808a23ac02c86b911c9016602c8e1f11b9016602288eb0d6a23a421e80591d16163c41a8045087a3b6c13688e680b30114475849b0d6a23a41ac8fb30091011602c80450a660b42022c13511ca148429288e912ca3a2c2c7804511ce387c76d88dd11c61e6c75a88de808b3a2c2c78d89077217b4329913f0c961ed43d987690eb6186433a8ed308da13a424f8eb1085e12f4022809d03ce045209ac1350a4a23a209ac521077210c446e8faf11ce194c8ae88e31d16163c02c81350c96295c3cd87b311be1d6c24d8ed2826b149c297907b11b90166470835d0a45012602480590d7a243c11585251209016602c804387e6242c02489070086245409a83ff0bf23b246c68908826b04d4489890b0a2e241402189150092241c1b887170f6a1da4100890f13ea271a100c049120e242c021891506e204d448987170f661d6c28b89050a2a1afc13f86530c960d740f288d6826b010c48a8049120e04d428a84210aea235a09ac043122a0dc40248907121613ec38b87150f6238047d88157211a0b4479988d68093122c09a890b0092089428b8e1f1209012610089030092243c02189150bda242c325827f1c3e2414317882d0a4e242413b816c844b01244878043122a089483f4201869604d682389128093012430186bd122604d44828e0700b104d609a86bf04fd04d64858043122a194c32582810f42360483e82d08093235c35e835d1225010e02186b704fd010e02186b9121d010e021890905a20124296890a80931ad44898043121201244858e73120a0c0c1e140498d6a244c245804312121a4c483822b08e224141ae890d11ae199430381350d620d2c4818de7117a01241958648826b1ad4489890700862424238890d0c0e0d2c70989028087010c2a0848b09ee156a021c6b90d6a242c10089051226145c487869d0696240c7fd82eb0be20aa435b827f008604d2100c6b512264644481830306a2235a02cc4e71205010e13f858f0b22010c26f82ea8087163c48a827f0b22243433286070b161a4c13882530bc608041038e8b11e60edc482822b00b2091412080430f1d094e13f8591121a163c48a86650c0e235c6ed8252895724d41158966892f3c142f2446f8b1a41842c5446b85d615c42be4455a02a3c9a1f6c62907d900460588010889f02c42b9408b810e022a129c253092d0bc60a882f088970dcc42f42158a360852221c0d510f105360a687d887b70f6c27240dd8b8a037221fc6950b0910ce24d84aa885704e40bd90ec8847171c26e425d9c96108a063c03b018d038e12e80e2883b190c323863f0936229c18943038bd21a4c3f18fa30a860c0c867401781622ae42cd85530ac62aa456d81b50b8616f434a846915aa110c00b89b283ab07547f040b1816210747d185e70d2a06ae1af8037835600da20ec0b115723e8a20dc4f70a1910361438dca851f115414780dd089d0ab625f902c816303dc78580b0806f00dc4e240b1855a02c40bf8afa81630ab40bc80bb07f62c4c2b08b330272154c2b1887d016206c426243fb81b22402156cbf103222ca2032c0651e3509d61388275070e2e1a065d0c70cc62cd2056c3d90159001e20b80cb000e1c3c3a282ad08f50f3e0838f00875b3de46ec419d833a0b42190c139005a0f9419041118e1a3df204ec0630226044404e4389983e2fcc0d78be085eb28745fd42db93c60abe15781b503622dfa157cb93037630f213dc9a5033a069c5c842778cc2126c3e18a7511e107a6157823f0bd20bd4133809b03d200e202cc77b164a0162136c26d01da0f0c34b83a504e73ecc1bf81651b0d09b633886970456185413686c106963f4c6c5891684db1a5c16d84e706b24394481422b8b9e08ac20685ef1f76034c136827304ee25b44ad864b0a2e0a0421987a90856258a13bce0506b211bc1a5890b10e22472139c5ef0b9e25bc4b589590ca646243da87690c32164421f896084db122c1398fbb01a609b44b7822b04ee09ec33083cf0eb909ee1d682d112a2256c20d8dc721e909de139850305a23eec069826d12de10341158ecb12a214a44ad90f50a2e1d8c8798397160109ce13680d30b4e151a136cfbb081a0fec11585cf04da198424d82731c0a0d644858a75058109ce139852f12b109ce33085030bde085c3da873f0ed2112422591550776163c2d08deb22fa15442a982d101fe0bec4ef8ac484db3eec206822b04f609cc4a78df314f21ed44b087690cbe09dc305826c84f7034c2944273881a08ac3318e05128e38146f98a790f6a254c3b480310b1e17bc1fd873f08920eec768826da3060baa069c6b704da3eec4b580d30a4e1034115827305d615044a683890e76380413d43898a4e0fec2f7844907760f046bf895e84e709cc2a0894c84e71a2429383fb0bde173c1c4895f0b660f04224873d0e72374c3c18dcf04e618721c4c5270cca181c13b876304f7394c4ab426d81a63eec206822b04da0bac20e852707f609ec4b083890a82253a13dc60f0a4e))) (q (ReplayFast.packedGroup 6 0x6c007806112d6259c4ac90d30b2214b42fa805b128501861a5801a801f1ad435c848b000e058400d834b12ce003c4b082d112b2434c24a823100b612ac4a185fd05d6017e576906e80b7001c0b586b909161ad42a18d7d19860bac0f082a90606387200dc00702c20b4433486b909161ad435b8925124624843258657001e006c48f860700b62464069891715da41bc23782eb03e202a41b782a904f21c4c3ad81e50749016e00386b5124a1adc491864b05a224748b3891706060e9200dc0070d6a249435b89230d121f4c35c89210fa211c448c835d0a86183446c801b06060782003c37f000e0c6c3b682d5067e03ec1d6400d8b7e0b6c2988b9a800f001c2a99084800f42140038f4306fe018402d8cd900ce2e84356800704920a741368c4b0372003202dc0670d5a0dfc0038249053a153c030805b00be09b40aa405f80ce0dfc2a0806102820614006c2730d6a003202dc0610a821c02003c5510a9e019c030827306fe1ae424586b500be001c006cb4f05a1001e2a0800719c62e8466f8cd919c203240dc83e518963cd40a0806b02562fe44048a2d165e105c2578083001a337402d8cda800f15040c28f35028201ac0958f451012001c0d383911765001e5df8d3d1a7234ec5788d1d07ca2d2c20b8083000e34dc69a805b873e016a02fc06700c20dfc02f89a504f632ac0cd8bbe80bf150435485430a9e0184139837f0d72122c35a869305a22c8475b8f4500be0cfc16e8647041612d476783b280cf01841bf848b040e088c2a785510a86150440b876f1d7202fc05e8dcb020204bc01080671fe60e2c02f883f0296068a111c2c10859081e6be8f4321f601842a188bf1d59068e6478c4b19ba336467b8ce1098e40fa0a5c45904dd04060d18cab215e3362030c2730d6e384416a8061020202f47568f4082030b541bf833f04e61adc35c90e51af60dfc84286ad1bae15042a7806105aa19a4708823b0f4a0c64111814b05861ebc10386690d263b3c7908569010e3f3c08083a300510b0e24584bc858335f40308eb884c30b3c07982ee830b2f5c0d08184847306c40da8b86846b2f0c0d68c7283c3078411c896f12b224d41fe89250a2a0b440b5853302c60de431b85e50a26253c24986350c720ddc27b86a305d61ec438c868f046a23a416085510a7e12ac30282b30bba098431681f10412163c8da896085832af478080f31efd08e60f08959126a0ff44928e6d0d261ae44b384ab094a150c168816b02c60b0417585f104720d14024870502c214b42d28abb1b910b0635c91a109550786160851703c10a7e2678558834b069457f408b8c22022a149c6010cc623b434342658c3e18942e4422980720b1c114424f8d2a0b0c127802883f32c9c1918325007103960a790891f7603920f6c34500910396072814f05d201241d2829303da037c13240e58d3a025c07281c90ca60c6c19e82eb224e1ee4364839b05420aa414f81f908d621cc4b341f98d7a23a41218f1f22650396325835d06b2012443882cf0d3a025c34a814f0392194c18d833d06460bac07291270f661ee43ad86c90cee0e6c2c7846b03f216e44dd85d90682172416881570c061d9c46e42e9868a4302149cf13065e3bda04bc293012e1dcc1684097812e0d9c83c4097812e0cf4149c2eb06de0b4204bc049012e0d3a13fc35704fd09de1688b4f14ea2b22034c55d00d205240a8829300d20b442b1827716b205240ab844f02862c4c09582e90aa62d82174c0c9076109de2b1806902ae050c0a482d104ee05f457b83e50aa623ec43e429396ba2be40be82d080d30a4c0d880690ac6154c5ad4069852606bc0d880f1035a00f42ae8157029e05240a880690aa62bf443e8b5f16a22b9c5aa82af1692086406a9002852715740a1814f02920544095806915d22c4458382771626042c37686ef0e921c7c1498553162a06dc28f8b090e4e0f3c58b82af160a08642b18b0f110e19c4582802d08da0f9420980d509662c2c71384c3007e2c34581898308ad0a4e56e855305250abe72d8f5d1f9a0a2c2ee8e94852706b40da8b1484ef2c4c0be8ae881cf28840548a7e81970abc0de81bf036e2dda02ec05d01ce423c03281672112032a08ac50d0145032e2ae80cb0d7a0452065d0470d8101762a9827700ca032c0b580231c2620ac02e42778d6a154c13b4281973206ec6214277885a289a073c6b701cd04564ee8fa9144d039e35d866301ce045421f8a2681cf032c0e9827701ce03642b0855d0aa61afc8b9883b0cc604045428dff211e05ac0b48f790baa022425e85690f8610742e483d106fa184a13bc55d144e158403784b68197157406542758ef20ccc4d440cb8aa609d40e980e701b2423c032816706620a04065869104ed0a0643e86bb144e0b5419f82f9085a1a548478f9f0c020da4051846515de0e9c1e842778d2a289a13ac16b21120194198908f02ce1aec7d489dc84db0c246c341d984863f041218fa9204a41c406f81d302a23c7c0f789010672076418a863f1fc507663ce807b03b2123a129c92d126e24a41b08930848b0d640244211843208446894135826a0fdc5324241a16e28dc5b281a50525089632484a70d0d08060f1842913a106460c8818b17be315c0f3c20102924224632827503ce0be462f420182d60cf40a4908918ca07bc589825705d6) (q (ReplayFast.packedGroup 6 0x4867dd899c823f3eec53340e79f7626b206bcfbb148903367dd897e815f3eec4f840ad8a1202b40cf81a4815b2c540cc8b2a811b0f9c1f483dc80f33d9c0fe80d70072080c7b0905f00f204a43e580470756096a03dc0071f761f040b88fa3011a107c03d8f1105be0a5407980eb0ee633b46598c1f0d9e1bb436d86411fad02367dd82950f8203cc03d8f11011a128c7938145060212ec1d285670942075400f806a811b001c3e081711f460a5407980eb07e101ee3e081711f460a5407980eb1f76012427386f91eb64302038c2fb02823c9a014cfbb035500462458cc280033eec0148185000205ac41d81570052066c0aa40018aa2154c008807100f600040c18c9480f7153c2a9801100e2060c64b40019f7612fc2a980290022000403d808d07ca02b461b8133024502b60c18070811b166c079407b9f76154c000857680e33eec00880290aa2154c2a785410a7e000429380b1175634046838c9907ca01c462b84db19f211044d981a3136d01c67dd80110aa600042a88d010a9e341c1f28c9900520ab2008cfbb005215442a9854f000212fc0c7801702ea00442bb8cbb197e03cc6218071196e1364269827680e302b4392811e80533eec000853f005206247b0855301ed00a67dd8189005215442a9854f0a7e00042cd8071031e166c03d84d909a63eec7c28f43144d01ee7dd859b097e01ec5c68c93192a325c283844114be10444148e47186e04e40798be480f7166c03d849b208501ee0be815d02b603cc7438f431491017e7a7805781ea1aba014cfbb0a7e00a402b807b00be20ec1af849b0ab20d5c4fe407b9f76282c28d8a0c80bf3eec02b80290aa2154c29f80010306063c07b859b0aee32547b080f3171a110402f84d909a601ec53a8fbb05aa3b044ee407b9f7615641a6405f814a1fbc3fe40579f76154c29f800100be005c02b8071819a03cc2bb40579f7600042a98017011a3eec01181570002154c29f805f02b2005c01485410a4e0aec1b380710d5e01ec02b80af0186039c1b189ff0b5227e2073cfbb01ce28546ca8e1681873eec506836313ed02be80a843880e33eec0b58553000214fc02f82bb0672056400b80290aa2153c2a084bf03de03d4061825102d201c40908d0718ae0f940998da313de282c5068a0f015e085427986e08243068417040299f76154c29f80010052017c0908159975605640c3818b16e207bc57241599756005c0668b9901e62cb2090cfbb0a7e0004014805f0aa602a4090815702b605740668a73149213541b18a2a82433eec00080290aa604840c48c9882433eec0008029002e14fc02f85530a9e068478080f3019a0aec0f781911625005e41d8016811b03cc40486ae80533eec2a885530a9e14fc0008527097e00a41b381771e561edc37e808d031e06e40908157101207bc0e182270152029c52f84111c8e1caa090cfbb0a7e06e47b0818f0a4e00042a98551005205dc79587b70dfa02341b3854f097e048405480a714be10440c181c1192e04cc72341219e561edc37e8367171a07145d4815902660f9409041b99f76154c00080f7031336340b5408d831e0d9c5628189011a2cdc0dc822f01e607420dcc1ef032a3002046c08d04a106260528f610386060459b41779f76150429f835f14fe05dc7dd8a950df6024a0bbcfbb0a822a5429f8a7f1c021c641ba8a5d0d2a1c141e440299f76154c0008189005205dc1b783e282ef05ac7dd8553000241c41d040299f7614fc0c48dcb0aa61504000817702de20ec0b580231bfe03d401480871f760afc0358f451dd2198475b40878c4618a4043417781e61a540bb41899f76154c2a08001031205dc34a80f30d5e20246c1417782d602fc1f180f3156e05dc56141899f7614fc2a981ed06f615442a78001097e081c0b78b5303de0bd4016818915c206e2103cf611d7203da0f6cfbb0aa2154c2a78541097e07b445988b7037107b62a085510aa6153c25f851b1136225c0dcc1cb06de333c6268ce719d20a9415381330849069e16a837d0625068e0648441200e1b7c4dc86e50c5e11e20cdc5410a7e149c28d87ad03361b2c71b836306ca068c4cc89950d7e295c13f41a3859e368c43889790b1225ea0cdc36306ca267c4388980830b0d7c4e241559f760d246c689a6826f146c09b414b9f760e9207ec0fd211504ee6608c2f02f22d7a097c5d70589011602288da812b0a3c04a4101867a05aa07dc3c704d5034e02a87f308a902fe2258274817b12f44b98b34813b14e4299809c81230d6c13e408f811e0a14539809114fd023e4e2808f13a100ce15e813b0065027e34a82d5068216ec2e085c71b1e11a2035c0070d81019e168806706b625f2033c06710e6273a033c615000e1a5c360406186f2058c571405f9d7202c202dc34905a1006e1a481ec801f21f42a980ba800f001c1a4800e800f003c33480070d72122c35a86b70036296c52c805b05ca14f41c18d7d148a4364293854f0a82292c528803714a60ffc2f287630eee453402f891e80b7003c00386b50036269c0e586b914b2122c349827106de0aa402d80610e0a289a030ca51134e05ac01b8a530a5a027c84e8ca880b7001c35a85530d6205ac01b8c9080370d7c007c669000e1ad4349800f097e006c49283590a99006e00786930e0a07b2007c2d1000e1ae435a86b702c2) (ReplayFast.packedGroup 6 0x2d4665401d87f601b2004c03f008a08e40048ca1003a00bc68c828b1a2600f405ac03f00da02ce1cc82fb1a2d00f601f8009003a02cc1398cca803b00fc004801d1a3201146508239005f0cd402181ec803b08e40038384801301b41848239008a01b417f830d0d6600240a0802f05e600f4104801c807b01b40a08113007a226c42980b510cd00f601e803f0082049448f885510b617cc24a865c824b0de465982e302c62122089c26d007e0104405826b101e2054413880710320b2c32784950cb617cc31d40b582c6224203cc03f0082209c54f8818805f01e4059821f00da011411c82ff001200bc3428143211e00e203cc06d008a08e40048141003b3d9c00e80d9115a3f52017c14101b60a1c4568f671faa0076173801a801301b414c84d108a6117c17f830d003a049403c811322961acc11c82a304b602d43188f07017e00240258d271a7e352c5aa8d111a9e0954339802f169a3c2c17142a38532114c21d806d09a20f8214cc1130082351c03682ff1a820e346964281807e010448f8a9f10cd09ce480806c8473011411c84531b06010401f8d1b061201b211cc04504e6036411c4273808a00fc13980b521420a444098ccb072e344a139c06d008a360c04f82fb01b61bc211ccf43013d0116022806c82632784036412d826204b460d422382b60dc40bb42218b7a171414c420b808607120ccc0070331081606f8a7083d3146c16041e585a20d240c541e1806e0b420edc3c10311073610582d0835706ac1684067824e010c03380e7033208bc16885ef0357227c0cf40679d16010c30a81cd00ce049c0cc82a514ae1ed43b481ab0b1e362c2b580cc839b010c0cc822f039a049a0d5c5210086066411782a5024e06ac0e6cedb031227d43cd41ab845e196c30a806714ae1ed43d987770ed21d6c8a68189024219347458d890bc20ee43cc81e51da6163c2cc81db019a42041da86430c7e114415182050429049e0218222808b020470a404386be001c1ac812700860b44438835f03560d7447088e711d6194c299907d1bc601120d5c35f06b2049c02182cd0d2a0cf433183271e623c9427f917301e60c542cb863082c3073408c81c0824f0d7c00d4113881a036c143822122963fc204dcfad1e4d00c643782390501006e003809b0226081c018819106da006c0b082d10a723cec3d88e01068e0d140e280491b16068c0ea83fd0b49006e018812702963c4c00d41278b1e026c089866f040e0644329803106da01ac3158595034a1a843d9875b22f20124166814b1e3a3eac77b85c50959044e04d8031000e122c35f81910342044c14e812702c214fc0f081d505a205ac0b185331985049e04d80070322068c0f0882f03a9044e04d800703221afc0d0827d000a071206bc0070589026e1a580318062001c4934031858e198c16380310d7e2482018c273006224640938161035637cc3da876906b209f402488d9059a00c411580d7035617340938161058e140c343809b0b1e247c88d82ed0b3e0bac08981e884e706ac1638359064e0122093c031058e1afc490822b1d6a035a04dc2c7000e249c35f892104fa23640d58359009200c448c83cb0f3500c616386b7124e09cc0b082d10a720b74847806503561afc490835900920b3413e88d90aa6122c16d8031123a05ac31780d715da17a48668461024e026c80688a71f223e8c6d080a114810b7616d82c70d6e249c0d5803107c21afc2938921123a18bc70f80d685b7140c1634273858e1adc493803103561afc490853f09fa0f8433084bf06b224741688533091618bc2a6812701ad00c616386b7124e06ac2368483090a1204490827302c213f43308359042e01243da832d0ed21a1c2c7803084e70b1c35b8927090624842f681ab08fa09cc48b42c7800e249c168891d1246194c0d5864b0a6641f41ae87b31bc623643ad82c701ad0b4e30a806a84e720b448e41eb8486178c0f58dcd20e908de47081c50a2e0112101c94d06be080a033c067046d023618b808d07b635b2122c37d05d503b60c880ed032209144388272858f14840f242c5848a0642161c191048a25b4161844512d90b0e33d8a7504e5035e06b835f122d041616981048583256c0aac35f02a9049e2db85c31c963eb48088436804b00946418aeb190d00960128d750992358a012caeb1ad10076012801d024e1a0209ac13504010af6281857b096d0aee1248eea855b00ec4e1408f9f76023a0f0cfbb03c108067dd8200854f3eec37c42a59f76390a01bcfbb006d0a767dd84aa851f3eec2a242859f761272001cfbb000509fe7dd83c883c73eec0f1427b9f76129213ccfbb13b9082e7dd820a84ef3eec41842759f76297a139cfbb22b509c67dd90bc84df3eec754426d9f7639b2135cfbb104109467dd881c80d73eec035423b9f762292118cfbb13f908be7dd89be844f3eec44242239f7626da10acfbb1319081e7dd896a84073eec54541fd9f76273a0f6cfbb10c107567dd8958838b3eec47441b99f76253a0d5cfbb124906967dd896083473eec49a41a19f76259a0cfcfbb1389066e7dd8a3883333eec4e841919f7625ba0c5cfbb134d06267dd89c8830f3eec4e641859f762a220c1cfbb14f505de7dd8a1a82eb3eec535415b9f762a820accfbb14b105567dd8a94828b3eec54841299f762a62091cfbb1151)))) (q (q (ReplayFast.packedGroup 6 0x39e2808505039d033614a803680bb050c02e40ab82a2017203bc0010a8d016e13e81c4808b011420340178a36005a01bc043006e016c0c5869502621c14090406784321b4201bc199019a055c01b85fb042a3d0c0f0403781ce049c117803703b6039c01b83bb000e019a01bc00701ce08bc01b81fd02c613ac27684e903320a940938df30f6238040cf84951c6614541ff85470f721b243d9874d0f6a1cfc066865304d609442668449089a03c408e846d00ee032437b85650dc6389c0e480ab06e20c7c78c41638332039c093822f033e001c1e283bb07820624033c0670cda046c0f640e79c3e039c0cc81ab045d03361178007019a1ed43d887691c02067c10088f90bca14542d585ad07fa0ffc073812706a60ee40d0413186ae0b42066c199006e07f432980cd031604c471b869f031217ec3f68214819b04c40cc803703fa194c0664131800e0802066c36d0d4500de0f28d8d006d024611381d8806f001c0cf8199045e080432d8495026245dc76b81270f06024406685b10b5616b41fe8e71227a039c3da81570bd21c5408c82d1006e1a5416a82431e860d0c6d4821502c60d9c0c4911b2232164c82640cd826208bc0cf819922ea0462048c0cd0332024408c4131839a001c0988e1f00cd000e10280028477399400141eb8c2a07aa11cc50f0005021e043800281f703ec00142278c2a4272111c61504a5087e13280028427093c00142098c2a0a72101d135000507fe13480028027004c00141fb852e000a0fcc2b5000501fe30a807e803f007c00141f79686000a0fac423000507ce899800283e311dc00141ed9f12000a0eec3ed0005075e71f800283a3188400141cf8572000a0e5c833000506862188002833b0e04001419b9c5a000a0c3c61513ad06168348002830712240014177875e000a0b9d1210005058e30a827082c341dc001415b9c9a000a0acd059000505167cc800282633ebc00141298c2a3d12092c4350005048e30a826e823f3904001411b8b2a000a08cc6bf0005044e31580028213188c00141058c0a000a07fc603000503ae2ee80028173176c00140b58bb2000a059c615057d02be1598002814f11fc00140a58906000a04ecd8d000e029404e8a16814b00fc003898b013b0274299852b131102764c7852d1425024e6338ca9035a2eea03cc52f0c4d01ae16681f8802717a400940618d2a0982025c23d044d011624f8104807f1a7404e403d84f20a9a017c37b0a9100860048a048027008420440038086000c3378013059a3f9c03c401383360d5c0d04003807a051401781a10006145428c811f007e11f40ee4003830e0dcc0098157030a20dc40f81770fda000a01fc01302ae06140c1800702b614d44c38144807b05ac009c013005f001c0ad4013830a004c29c818680270514030804b030a196c0c38045014a004c1dd8d7f012605dc0f8871d007a1d7a009c187008a01840c2804b005e1ec470085e507fa00f40f88013012500f61fe811f07f216c40258609007a061c022869d00d60e1401f8de704dd01ae7a1820902b22ad41a38f91015d00be01e8f390309004e0358185092a196c26584cd0232046c08b8579007a01141df804b087a08ec091811f08fa02cc02687470e861c2c05380130bca1b1c3db871d0d4e05dc0fd85af1e86075c3478158802708ec09185b1002607cc0eb81770d1e00ba053c3e50cb60ab423980a7092e1bfc2d68e9c816702cc02540a5828a01140358185092a012c21e803d0cb608ec091812900061a343da87b10f6e1ddc70086fd0bca05841fe811f08fa029426684cb0f0215fc08b821307d2029c65a80b3997a11742a981d0814f0ab423981c2814b05140228185007a04a434687b11c0217941fe811f080620443da8777014e02944fa8792814f3d0c03cc07902b102960c283bd007a1a343db86fd047605dc0fa81f7014a36d405381cf0385029601e81c103960682049c6091ee101ae01e81850cb61d2c3a68e010f661c7435381770b5a3d0c2f2815902c6061a030c03d030a061c0358141012605640b18061156e32cc19b819b059203fc176406b830e00f403581590d2a0b547a183430b76170412182bf04de3714889839c80d70614030819b1b5e01aa025c1830096061a049c487050900f634e836d007901e61a481a0809706142fc85350cb60dcc35387b11c02012c0ac80790b4a051203cc3ff0289012e2fc81850a6a196c1b986a70f6e1bf47a181770342024c0a2404582ba0682020c6530cb6080a01fc1771b2e061201ec223005f3d0c0ac401d8d863d1c215400b9f4603ac2458f0b1f46031407b4009803a01b417f801d00121034036800b1eae0c24342400b807a0074004840d00da002c025804105221a1406c9041028602e400385630aba12fc1048f4300f20a041b58d471a92353401787291a8900f600e8009081a01b4052803d1a620bfc6a1838d0732352c148919c807b007403682ff00da002400e803d081a01042b08740807b13441f78309060e04243b7402f8b0207fc1f5401d801200747ab803f0012007475c8ca1007e332c004801d1f7e2d040b98dcb1a26067401f806d0166346200ec01d007a00fc665802f1a3200247b08b41026232840b9819c807b00fc665803f005e3464004806d071e0e4468b8d1305ee3abc141402f807e00741458d13007e) (q (ReplayFast.packedGroup 6 0x26d47f68d590dba1cc423d804d009e0f6421e8d651d9e143408880f3185d00b6032908f006e059c7d1814308cd00460be8181185e3eb45af400f8ac2002a004c00b00b200242b08cc08013016400b800b00e600242b18cbd0192033c5cd8fa31655002603d803b001601640168009001e05247d6901100ce2cac65e80510e620b4c2078010801f01ec0058059005a00245f9800f0da613d43aa86e900ce050c0a78c45021a32ba033c059001600dc84481d31952036410c820f195e328417c82ff0019003e02c807b0076002c016800700ca423c04790891fd2074c0b38ca9197a03645cd8b2b0012122c007801101da039482b8caf00ce1b62047c4e90012050c0a78c45195e19cc245856305a6331478084bd197a044c65482191c8a295421e8ecf197101ee02c8017027204cc5f980f3188901ce02c800b07ca158c65e403b8016016401680090ce215842b18119198232f41f280731952035430b8cc50d0632bc09f82190da500b6016802b17e63eb45954009807600245cd407380b2002c2b18cbd0ac233040088671211204ac0a18149188a2fcc0ca820c80e3001c01b807b07ad01660058065211e005c01b805901e60fec43285610916001c038805d07ae0fc423284d7096d01c6245800b0ac2016400b806f8e0a01ae005801701e63e54453405980161574038806f00160194847803700e60364003808f07ae0fc4035915f00b1023e00580d903a6001c05882f100f700dc100803f03d101ce0388073059a005c01b85df07ae421400d4073806e00c403882cd002e177c01f8073000e007a039c0070b0d01c6147803700e200f40018f4300e606ec0058119044e02741548c3880e7002c08c8227013a0aa45c74071851e0b547a1800b01b2091c05b406f80de360c147406f801600dc00687071e163c9a00bc073157a01c403786930c8a18f434a800b006e423c032807b00c627ac0a1814f0146078c01f80a10582100400b407b8d2a0a3c32180372112074c06c80c3154a06ec556407380de1a540144071801600dc0388ad3157a06cc0d78aab07f62ac2038c00b006e01c40db81b503622abc1fd8aa680e3002c01b8ab7037a06fc55683fb1549002e005848b0b36002c037c6950035002e039815f006e002c0d481071e0201cc0af8037001606a4083844702e212dc038806f051d01ce01b800b02e2111c039828f0a0600e2039c147053e0c2c80f4039800600f2005c00b09ee002c01c80f302be0f8427084530835002e005803900f6129c03f803d14ea19a401b803901e6002c03d807f1f4612c42af8557085e01cc06983d7046e10641ae81a280ff140c001407b80160f842e580a91f8101861be85708017002c00d4039807201840af8f0080c313dc01ccfa3006e00e4147806100f60334056800b00fe08b47d48257046e122c039407f85b20a2c06d809e80f700e4147803700f60c141a082430079018601c828f0b9602a41a082d5051d00e67d1848b0176006c16790b100721594047811900fe037433f8061096e039c04a848c81cf15bc25e40dd9f4602ec01b8073045a0aac11b408f891600e42b28e991f4602ec00d84b702ca0b4c0e8403989163e8c05d801b059e00e407e8f430cda0c2c4d0808f068500e62458fa301761414280801b216200dc0568073046e00e406d8257045900e605d801b216200dc0398237019a0b3c01c8b39045a0a8412240cb82720442061cfb3203a0c2411040ab983e2fcc0d98b72811f17042e3808f1dd502a62e085c705760924047c0dd08c50036065800c810f046400140139c56151a001c00320e20df41b38007006e021c846815701ce09fc009808f0a6614ec5914013810e001c838837d0006423475c836702ae039c13f8077006e004c70b87b70dfa02ac05481c70386045c0e4818f09161e2a055c11d06c604dc4fc4013810e001c838837d000642341b3815701ce09fc0618f290f6e1bf40038003010e41c41b3837d211a055c07380771d720b4c2458109002603ac6ff803704861a5482780fb101240943c54013800e122c1698003010e41c41b3837d211a055c073807704861a54009816901ea1bcc05588ae8213001c24582d30006021c838836706fa42340ab80e700ee3ae401b82430d2a06540cb818f04ea0704009811702d203d41208afd015702ac0ec810904b9039e01b82eb07e203b402480e70086081a073c12701ce194c79587b70dfa1ec470087b30eb602a43b381c7027a13041f480790086075203cc3ff00f2179427784991e79049e2fd831c81cf010c12540bd832a1e2a001c2d30005007e0aa851b0a3205d2001c2430d2a000c00f801905aa153c1a081691b3603d425b400385a6029400180ff0179034e01b81530402147409a40bd87c2039c0694003810e41c41be82d304861a540ad848b014a03fc075911300061584093820302b215b405e4127a0e20df416986950ac203fc0759113211e007c0899089029210cc24580a503f60adc090c49f096d04761ab823081c708ac111841481a741c4245907304863f0434a80eb02c2090c0f980e3028a15b40ff80550d2a0ce4324824303e607bc248408784860b4c04381f301a63bf485882431b661a542bd901481a7021c169824303e607bc858408785a642c434a8109010e07fc1218db321621a5401180d281e31a5417d80f31df9) (ReplayFast.packedGroup 6 0x32c40c78c90801b0024006848b0aa6166a006c00f0c223d0c147800d03be0024169848b0aa6198c7988f2501ee03e40238262801f3d0c147800d001e01dc004400f8d260e0c25182d2801b00240068239070601da006c00d020a06140578f43051e08fc01b800f03ae450c17c809b10d20e4c16b400f801a06147a1828f03be002422e8045203100360c28f43001a003c7b0400d815e0a6c006400f847e03ac00483fb08b600642cd4003800605aa005c5bd05120892002c043000a00c4103400580860754002824b000e064432980370026071400e91450f6a1c540058f3305d5001601b8043000e06441b98005005a055c007804303aa006c01b80070322004c0e280a50a7e00640dc8039007616ec12482eb005e1ed438a803f034a04bc00881a2807f010c003819105d617ec002811b047500ee00d8005005a055c05a819c8073010c00d8013038a08cc087402d8072010c0ea803b008606e400280ff000e064432980370a66006c34a8013005a0e543d885151c0217941fe81a3017205cc0d080a702b63ffc0ee8427049a07d421f821280772a7400d40398086004c0e283550091004e009801a8063001408c4013800a021a008c3d502ed002e19e801a800b010c00d80070322016c438803d00220a3c00180d7008606e4018803b0486001c0ea8005007e013401c85e90132099c2a8848b051e1a547e088090a8e004c0b48da90ada0a343188663001500e60d1803909710136001825f03d500fe19e828e800b0a3c00180d7006200ec00281d904be0cf40f54005842e1ed43b4828f00060f84236800522320fca002c00504f500ee03f828e80630a3c0018503051e41cc008828f0006035c02181b90076122c12180070d2a0b5419e8d87068204a40ab803f065240540ea803100aa12e43c481a2807f0a3c121801100060b541a0803b067a04a479a8663150a0212008c0110916010c27c853f1d6a082201cc1571f8100c610e83a901c500b6778803680430064010802b857a1aba010c019107603cc08c854f004207bc074807d0d0600ac32380170e66168c114402b907623b433d8f8506720a3a010c01910763e8c02f401784f20a3c0018021002e00ea010c01903de0af200bc28f000e01dc00c833b0672008c34a82790006005c202847d20b618247c980e11012014c3318084802f178c1478017000e01dc00c833b0d2a3f9440185530d5e03d46d28169011604a200bc28f010e09e2006c105015e210408f400ba2060c52004c00f05a6002c0b680070011002e006800b006e005c02e804901ae14cc1ac81d4802f002c00b848b0ac201ba007c01700161584245800f01e63c04035400f801a0084007848b002e00dc018870500e1003e003800b01b2074c0a88f0b0012122c78040098012003c00640218232004601c828e801f00dc1eb803f02ba0552006c00b001a050c00b80f3211e01940b38021001600240078017001a03cc0a19089211e01940b3802b002200b40308f4305d60a84043820a802300445a4402d8036002c006801701e6423c0a1806502ce0082015c00b001a005c079802b005a3e8c010402d8056002c006801701e6002401b80ab02fa00b40d9855d1a9900b60158009006e005c00680f3015605f4005855d179d00ae0068009001600dc245802b1a9a06cc1fd8bce8057002c2b18017001a03cc0078009003a307c6a4810b0dda1b6c00d87d716aa0b5406f8b1d068500760038096801b001c0168097003a013c6938c77006e002400b800d1f4600ac036800f00163c2c383804d071234fc3e6819304321ba41908050809f00dc004801d002e00347d1802b001e002c8448149071201343e6810b0dda1b6c3eb804f035e01462b18d48809f158c63f404d8aba002a016c0370012007400b800d1f4600ac00581791e160e22015cb15035e2d5200ec00f0012005c005806500563e8c06c8f0b0e0e0abc0e9806902fe00b40088257003a082c16f803b9f520a3a008c48b0ac60042016cc1b0726303a015c009001600dc015817b02fe00b2015c00b0aba003c004800b006e00c42b1803b0b3a01341f280cf082e3fb436c86dd0e621bac23d810b05a600ac33881492112024c221804f027e04cc11a86831915013e20b80cf1fda1b643ab8886809b2f2c0d68c7e8077003c0048017001600dc06f8fad1b42272c015823502161bbc3a487270ac600ec0d68bcb17a2221c338801b05a6000c0fb90228077042c377874901de2e2463f83e5110e031c338801b01260b4c00181dc805b16747d6802b96e606b45f040218aba21f2008cc0f1a6634bc20b80ca801f001c00585610012005c005802d001e00ec079813a801f005c007848b002205b407987c28023002c00b8009005a2d7c0088d6b019e122c6ba84171fda1b7439886d9001e0464338908f004200ac02691070b2e35da026c3bb091610f42f783cd1d9e0e9c21782c3082a0f14496402b801e002c00b8009005a2d7c6b28083179a1c1c54240218016005c004802d16be35ac067802b00ca423c01b804d08ea10f41e9802120720fec78587071eae2764642812d1a860a4415782110da101361ec83df1aca36f46ac40118ac6002a007c00b0022003c2b18d6a8077002400b800b006e00b4642813b035a3c2c5e640118016002400b800f09160b4c6ba8011005a2d7c03a80cf082e))) (q (ReplayFast.packedGroup 4 0xb5434a8037001200640008141000605bc00682d30a9e077403b916b05aa1a540ad81770342072c092824d145e1f7418a400d8016002400c80f6801700dc41d800b0916003400780f503de03cc1888168801f00dc00786af101202f4120400f80063ffc357400d82d6122c2b0800d07f60204062870723163e540d3400d801a158c001903d02d6122c169800b001e00440b4808903f2005c00980f100b9005e4578195032e2bf2009c561000e122c0058114802320ec001810308aa00f2007c00d0ac205ac24582d51bb204847bc400d81ea45bc2c185610ac620ec169800b01ea3de40b48089043e45bc382908f1bfe07e41e6808d02d6001c24580f3022a0524844819b000640f40f89005018207240ab803706ce003413a801f22fe00cc81c84a900821d9c3d882770266281c7008078801b15842b1808d00da079c6ba8d331af2009402581330435002e0b5800700ee008c6ff80190002154400182d30aa6002c35780f5016a084a005c0ff1bfe20ec7ff8e7520a2202474d815b02ee060c19d81f5004e00d2001c00d000600340b5833d00160244043400b801a05ac281815f0cc6003441d803720e20b547e5857b1b3641cc3578089010203cc18780170aa23c94193802104b2002c18a400d800e42340068385017e0024014848b0aa6) (q (ReplayFast.packedGroup 3 0xc545428f068007000c0058f310079000600582b1000e000c004800101023ffc02b81688013040400340018016001c0018037000200240f7830f0aa20464059800b000e198c0b582d5001220ec0a683e1052605940108d868013002c01580068003001c41d80f3001e000c0058007107603cc08c80b300023cd4031903b01a20d7c0914007801200640058003001a001c08c80110d2a3d0c059801501e6004c4f94015800602cc01b801305ae3ffc0c64013800600dc0918187002a0fd2008c003029500362a980088017002c00485530016002400c85770006052c00580090032000c0068fff01ed00360058f43000e) (ReplayFast.packedGroup 1 0xa002c3318007107605ac16a800100061d4c8b7814d1b5e0c9c886802306fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22284 : (runProg 6 (evenMask 217) (s22284,get4 s22284 0) p22284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s22284 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4048 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z952 91),Z5226,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1888 53),Z7076,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z212 65),Z4608,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,(R Z5794 u109 109),Z1155,Z1155⟩,⟨(R u112 Z2061 112),Z7281,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z430 65),(R Z4783 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1377 91),Z6749,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7475,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3469⟩,⟨⟨Z661,(R Z4920 u79 79),Z661,Z661⟩,⟨Z1594,Z6910,Z1594,Z1594⟩,Z2646,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4115 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z5312,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z7149,Z1954,Z1954⟩,(R u128 Z2893 128)⟩,⟨⟨(R Z279 u78 78),Z4702,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1184 32),Z5871,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),Z7329,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z517 u27 27),(R Z4822 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1418 u27 27),Z6771,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7639,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3619⟩,⟨⟨Z710,(R Z4967 u79 79),Z710,Z710⟩,⟨(R u65 Z1692 65),Z6935,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u114 Z2703 114),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4219,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z5523,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z7182,Z1984,Z1984⟩,(R u121 Z2938 121)⟩,⟨⟨Z334,(R (R Z4737 u78 78) u79 79),Z334,Z334⟩,⟨Z1231,Z6308,Z1231,Z1231⟩,⟨Z2191,Z7389,Z2191,Z2191⟩,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u68 Z574 68),(R Z4856 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1498 u94 94),Z6815,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2433 112),Z7715,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3686⟩,⟨⟨Z728,(R Z5028 u79 79),Z728,Z728⟩,⟨Z1782,Z6986,Z1782,Z1782⟩,(R u117 Z2745 117),(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4415,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z5661,Z1115,Z1115⟩,⟨Z2023,Z7224,Z2023,Z2023⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4760 u78 78) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1300 30),Z6716,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2237,Z7439,Z2237,Z2237⟩,Z3385⟩,⟨⟨Z614,(R Z4896 u78 78),Z614,Z614⟩,⟨(R u30 Z1518 30),Z6878,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7821,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3737⟩,⟨⟨Z885,Z5110,Z885,Z885⟩,⟨(R u4 Z1833 4),Z7050,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 (R u114 Z2785 114) 117),(R (R Z4017 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4066 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z961 91),Z5256,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1907 117),Z7080,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z219 65),Z4616,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1162,Z5812,Z1162,Z1162⟩,⟨(R u112 Z2070 112),Z7288,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z461,(R Z4790 u78 78),Z461,Z461⟩,⟨(R u91 Z1384 91),Z6755,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2299,Z7480,Z2299,Z2299⟩,Z3498⟩,⟨⟨Z665,(R Z4928 u79 79),Z665,Z665⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6914,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R Z2660 u113 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5360,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z7160,Z1966,Z1966⟩,(R u128 Z2900 128)⟩,⟨⟨Z301,Z4715,Z301,Z301⟩,⟨(R u32 Z1191 32),Z6088,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2167 106),Z7340,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u128 Z3243 128)⟩,⟨⟨(R Z541 u79 79),(R Z4838 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1429 91),Z6775,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,Z7658,Z2412,Z2412⟩,Z3637⟩,⟨⟨Z714,(R Z4978 u79 79),Z714,Z714⟩,⟨(R u65 Z1703 65),Z6941,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2721 53),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4283 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5534 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,Z7190,Z1998,Z1998⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z6336,Z1235,Z1235⟩,⟨Z2207,Z7411,Z2207,Z2207⟩,Z3339⟩,⟨⟨(R u68 Z583 68),(R Z4871 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z6826,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u112 Z2481 112),Z7784,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3696⟩,⟨⟨Z758,(R Z5049 u79 79),Z758,Z758⟩,⟨Z1803,Z7019,Z1803,Z1803⟩,(R u117 (R Z2752 u113 113) 117),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4470,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z5705,Z1125,Z1125⟩,⟨Z2027,Z7236,Z2027,Z2027⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z384,(R Z4766 u78 78),Z384,Z384⟩,⟨Z1328,Z6731,Z1328,Z1328⟩,⟨Z2242,Z7456,Z2242,Z2242⟩,Z3413⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4900 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1555 32),Z6886,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u114 Z2598 114),Z7827,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3749⟩,⟨⟨Z901,Z5164,Z901,Z901⟩,⟨(R u4 Z1838 4),Z7057,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2789 117),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4088 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z5283,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z7116,Z1924,Z1924⟩,(R u117 Z2848 117)⟩,⟨⟨Z249,(R Z4641 u109 109),Z249,Z249⟩,⟨Z1172,(R Z5833 u109 109),Z1172,Z1172⟩,⟨Z2079,Z7298,Z2079,Z2079⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u106 Z476 106),(R Z4796 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1389 91),Z6759,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2320,Z7536,Z2320,Z2320⟩,Z3536⟩,⟨⟨(R u30 Z669 30),(R Z4938 u79 79),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1614 32),Z6921,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2671,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4158 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5394 u109 109),Z1023,Z1023⟩,⟨Z1971,Z7167,Z1971,Z1971⟩,(R u57 Z2917 57)⟩,⟨⟨Z311,Z4726,Z311,Z311⟩,⟨Z1211,Z6224,Z1211,Z1211⟩,⟨(R u106 Z2177 106),Z7366,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u4 Z554 4),(R Z4845 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1446 u96 96),Z6784,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2416,Z7679,Z2416,Z2416⟩,Z3651⟩,⟨⟨Z718,(R Z5003 u79 79),Z718,Z718⟩,⟨(R (R Z1738 u42 42) u50 50),Z6956,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,(R u53 Z2735 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4310,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z5557,Z1070,Z1070⟩,⟨Z2008,Z7195,Z2008,Z2008⟩,Z2999⟩,⟨⟨(R u4 Z351 4),(R (R Z4749 u78 78) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z6524,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z7428,Z2224,Z2224⟩,Z3353⟩,⟨⟨(R u68 Z590 68),(R Z4875 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1509 30),Z6836,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7797,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3722⟩,⟨⟨(R Z780 u48 48),(R Z5056 u79 79),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1815,Z7034,Z1815,Z1815⟩,(R u53 Z2757 53),(R Z3993 u78 78)⟩⟩,⟨⟨⟨Z175,Z4499,Z175,Z175⟩,⟨Z1129,Z5724,Z1129,Z1129⟩,⟨Z2046,Z7244,Z2046,Z2046⟩,Z3052⟩,⟨⟨(R u1 Z398 1),(R Z4772 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6737,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2266 u42 42),Z7463,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3422⟩,⟨⟨Z653,(R Z4907 u79 79),Z653,Z653⟩,⟨(R u32 Z1562 32),Z6897,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7838,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3784⟩,⟨⟨Z917,Z5188,Z917,Z917⟩,⟨(R u68 Z1854 68),Z7064,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2810 53),(R Z4036 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4103 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5307,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,Z7124,Z1942,Z1942⟩,(R Z2880 u64 64)⟩,⟨⟨Z264,(R Z4646 u109 109),Z264,Z264⟩,⟨Z1178,Z5864,Z1178,Z1178⟩,⟨(R u57 Z2102 57),Z7303,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3179 u64 64)⟩,⟨⟨Z500,(R Z4815 u78 78),Z500,Z500⟩,⟨(R u91 Z1393 91),Z6764,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2357,Z7602,Z2357,Z2357⟩,Z3591⟩,⟨⟨Z706,(R Z4948 u79 79),Z706,Z706⟩,⟨(R u32 Z1623 32),Z6928,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u114 Z2695 114),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4177,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z5413,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,Z7176,Z1975,Z1975⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z329 u79 79),Z4732,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1221,Z6280,Z1221,Z1221⟩,⟨(R (R u106 Z2186 106) u122 122),Z7380,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u4 Z561 4),(R Z4850 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,Z6788,Z1485,Z1485⟩,⟨Z2420,Z7699,Z2420,Z2420⟩,Z3680⟩,⟨⟨Z722,(R Z5011 u79 79),Z722,Z722⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6976,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,(R u117 Z2740 117),Z3886⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4390 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,Z5582,Z1103,Z1103⟩,⟨Z2016,Z7199,Z2016,Z2016⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z365 68),(R Z4754 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6680,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2232,Z7435,Z2232,Z2232⟩,Z3375⟩,⟨⟨Z600,(R (R Z4881 u78 78) u109 109),Z600,Z600⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6870,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7809,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3729⟩,⟨⟨(R u65 Z840 65),Z5074,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z7046,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 (R u114 Z2780 114) 117),(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4510,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1150,Z5747,Z1150,Z1150⟩,⟨(R Z2055 u48 48),Z7269,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4779 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),Z6743,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2271 106),Z7470,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3446⟩,⟨⟨Z657,(R Z4916 u79 79),Z657,Z657⟩,⟨Z1569,Z6902,Z1569,Z1569⟩,⟨Z2613,Z7849,Z2613,Z2613⟩,Z3791⟩,⟨⟨(R Z938 u27 27),(R Z5200 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,Z7071,Z1871,Z1871⟩,(R u53 Z2820 53),(R Z4042 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4050 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z954 91),Z5233,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1891 53),Z7077,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u65 Z213 65),Z4610,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R Z5795 u109 109),Z1158,Z1158⟩,⟨(R u112 Z2064 112),Z7283,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z431 65),(R Z4785 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1378 91),Z6751,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7476,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3470⟩,⟨⟨(R u30 Z662 30),(R Z4923 u79 79),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u91 Z1597 91),Z6911,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2647,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5329,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,Z7152,Z1957,Z1957⟩,(R u128 Z2894 128)⟩,⟨⟨(R Z280 u78 78),Z4709,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1186,Z5872,Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z7332,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z518 u27 27),(R Z4823 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1422 91),Z6772,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7640,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3620⟩,⟨⟨Z711,(R Z4968 u79 79),Z711,Z711⟩,⟨(R u65 Z1694 65),Z6937,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u114 Z2706 114),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4222 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5524 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,Z7184,Z1986,Z1986⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z4739 u78 78) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1232 u96 96),Z6316,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2194,Z7392,Z2194,Z2194⟩,Z3317⟩,⟨⟨(R u68 Z577 68),(R Z4857 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z6818,Z1499,Z1499⟩,⟨(R u112 Z2435 112),Z7724,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3689⟩,⟨⟨Z729,(R (R Z5033 u79 79) u109 109),Z729,Z729⟩,⟨Z1787,Z6989,Z1787,Z1787⟩,(R u117 Z2749 117),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4416,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,Z5678,Z1121,Z1121⟩,⟨Z2024,Z7229,Z2024,Z2024⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z373 68),(R Z4763 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z6725,Z1302,Z1302⟩,⟨Z2238,Z7440,Z2238,Z2238⟩,Z3386⟩,⟨⟨Z615,(R Z4897 u78 78),Z615,Z615⟩,⟨(R u30 Z1519 30),Z6879,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7823,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3738⟩,⟨⟨Z895,Z5113,Z895,Z895⟩,⟨(R u4 Z1834 4),Z7051,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 (R u114 Z2786 114) 117),(R (R Z4018 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4067 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R Z5260 u109 109),Z966,Z966⟩,⟨(R u117 Z1909 117),Z7112,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2845 117)⟩,⟨⟨Z225,Z4618,Z225,Z225⟩,⟨Z1163,Z5814,Z1163,Z1163⟩,⟨(R u112 Z2071 112),Z7290,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z462 u42 42),(R (R Z4791 u78 78) u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1386 91),Z6756,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2316,Z7483,Z2316,Z2316⟩,Z3501⟩,⟨⟨(R u30 Z666 30),(R (R Z4929 u79 79) u109 109),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6915,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R Z2661 u113 113),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4126,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5365 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z7161,Z1968,Z1968⟩,(R u128 Z2903 128)⟩,⟨⟨Z302,Z4716,Z302,Z302⟩,⟨(R u32 Z1197 32),Z6092,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2169 106),Z7344,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u128 Z3244 128)⟩,⟨⟨Z546,(R Z4840 u78 78),Z546,Z546⟩,⟨(R u91 Z1430 91),Z6776,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2413,Z7667,Z2413,Z2413⟩,Z3641⟩,⟨⟨Z715,(R (R Z4994 u79 79) u109 109),Z715,Z715⟩,⟨(R Z1706 u113 113),Z6942,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2724 53),Z3878⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4284 u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),Z5540,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2001,Z7191,Z2001,Z2001⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4746 u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z6340,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z7420,Z2210,Z2210⟩,Z3341⟩,⟨⟨(R u68 Z586 68),(R Z4872 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6830,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z7788,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3718⟩,⟨⟨(R u32 Z761 32),(R Z5051 u79 79),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1808,Z7024,Z1808,Z1808⟩,Z2753,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4478,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1126 u94 94),Z5707,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2028,Z7239,Z2028,Z2028⟩,(R u121 Z3039 121)⟩,⟨⟨Z387,(R Z4767 u78 78),Z387,Z387⟩,⟨(R (R Z1336 u94 94) u122 122),Z6732,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2250,Z7457,Z2250,Z2250⟩,Z3415⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4901 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1556 32),Z6889,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u114 Z2599 114),Z7834,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3750⟩,⟨⟨(R u114 Z903 114),(R Z5170 u109 109),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u68 Z1848 68),Z7059,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2807 53),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4090 u79 79) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z5284,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1935,Z7119,Z1935,Z1935⟩,Z2857⟩,⟨⟨Z250,(R Z4642 u109 109),Z250,Z250⟩,⟨Z1174,(R Z5835 u109 109),Z1174,Z1174⟩,⟨Z2083,Z7300,Z2083,Z2083⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u106 Z482 106),(R Z4797 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1390 91),Z6760,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2321,Z7575,Z2321,Z2321⟩,Z3539⟩,⟨⟨Z670,(R Z4940 u79 79),Z670,Z670⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6923,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,Z2672,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4169,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5395 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,Z7168,Z1972,Z1972⟩,(R u57 Z2920 57)⟩,⟨⟨Z317,Z4729,Z317,Z317⟩,⟨Z1212,Z6236,Z1212,Z1212⟩,⟨(R u106 Z2180 106),Z7367,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3263⟩,⟨⟨(R u4 Z555 4),(R Z4846 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,Z6785,Z1447,Z1447⟩,⟨Z2417,Z7682,Z2417,Z2417⟩,Z3671⟩,⟨⟨Z719,(R (R Z5004 u79 79) u109 109),Z719,Z719⟩,⟨(R u106 Z1743 106),Z6971,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2736 53),Z3883⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4311,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R Z5564 u109 109),Z1076,Z1076⟩,⟨Z2010,Z7196,Z2010,Z2010⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4750 u78 78) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z6592,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,Z7430,Z2226,Z2226⟩,Z3355⟩,⟨⟨(R u68 Z592 68),(R (R Z4878 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1510 30),Z6852,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7803,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3725⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5065 u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1816,Z7038,Z1816,Z1816⟩,(R u53 Z2761 53),(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4502,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,(R Z5730 u109 109),Z1130,Z1130⟩,⟨(R Z2051 u48 48),Z7245,(R Z2051 u48 48),(R Z2051 u48 48)⟩,Z3072⟩,⟨⟨(R u65 Z415 65),(R Z4773 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6739,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2267 u48 48),Z7465,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3424⟩,⟨⟨Z654,(R Z4910 u79 79),Z654,Z654⟩,⟨(R u32 Z1563 32),Z6898,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7840,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3786⟩,⟨⟨Z918,Z5189,Z918,Z918⟩,⟨(R u68 Z1857 68),Z7065,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2817 53),(R Z4037 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5308,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,Z7125,Z1945,Z1945⟩,(R Z2881 u64 64)⟩,⟨⟨Z270,(R Z4647 u109 109),Z270,Z270⟩,⟨Z1179,Z5866,Z1179,Z1179⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7304,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z506,(R Z4817 u78 78),Z506,Z506⟩,⟨Z1394,Z6767,Z1394,Z1394⟩,⟨Z2358,Z7615,Z2358,Z2358⟩,Z3595⟩,⟨⟨Z707,(R Z4949 u79 79),Z707,Z707⟩,⟨(R (R u32 Z1631 32) u64 64),Z6929,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u114 Z2696 114),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4182,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),Z5415,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1976,Z7177,Z1976,Z1976⟩,(R u57 Z2929 57)⟩,⟨⟨Z330,(R (R Z4733 u78 78) u79 79),Z330,Z330⟩,⟨Z1224,Z6281,Z1224,Z1224⟩,⟨(R (R u106 Z2187 106) u122 122),Z7384,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z4851 u78 78) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,Z6789,Z1487,Z1487⟩,⟨Z2421,Z7700,Z2421,Z2421⟩,Z3682⟩,⟨⟨Z723,(R (R Z5021 u79 79) u109 109),Z723,Z723⟩,⟨Z1765,Z6979,Z1765,Z1765⟩,(R u117 Z2741 117),(R (R Z3973 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4391 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,Z5584,Z1105,Z1105⟩,⟨Z2018,Z7200,Z2018,Z2018⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z366 68),(R Z4756 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z6692,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z7436,Z2233,Z2233⟩,Z3376⟩,⟨⟨Z602,(R (R Z4882 u78 78) u109 109),Z602,Z602⟩,⟨(R u32 (R u30 Z1514 30) 32),Z6871,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u112 Z2495 112),Z7810,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3732⟩,⟨⟨(R u65 Z843 65),Z5085,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z7047,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2782 117),(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4545,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,Z5748,Z1151,Z1151⟩,⟨(R Z2056 u48 48),Z7274,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u65 Z424 65),(R Z4780 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),Z6744,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2272 106),Z7471,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3462⟩,⟨⟨(R u30 Z658 30),(R Z4917 u79 79),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1573,Z6905,Z1573,Z1573⟩,Z2634,Z3801⟩,⟨⟨(R Z943 u27 27),Z5205,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u53 Z1874 53),Z7073,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2821 53),(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4052 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,Z5234,Z956,Z956⟩,⟨(R u117 Z1900 117),Z7078,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z214 65),Z4613,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,Z5809,Z1160,Z1160⟩,⟨(R u112 Z2065 112),Z7284,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3098⟩,⟨⟨Z436,(R Z4787 u78 78),Z436,Z436⟩,⟨(R u91 Z1379 91),Z6752,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7477,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3471⟩,⟨⟨Z663,(R Z4925 u79 79),Z663,Z663⟩,⟨(R (R Z1603 u79 79) u96 96),Z6912,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2649,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5337,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,Z7156,Z1959,Z1959⟩,(R u128 Z2896 128)⟩,⟨⟨Z281,Z4713,Z281,Z281⟩,⟨(R u32 Z1187 32),Z6040,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2164 106),Z7334,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u91 Z529 91),(R Z4824 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1423 91),Z6773,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2391 106),Z7656,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3633⟩,⟨⟨Z712,(R Z4970 u79 79),Z712,Z712⟩,⟨(R u65 Z1698 65),Z6938,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u114 Z2707 114),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4258,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z5530,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1992,Z7185,Z1992,Z1992⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z4740 u78 78) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1233 u96 96),Z6328,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2196,Z7395,Z2196,Z2196⟩,Z3331⟩,⟨⟨(R u68 Z580 68),(R Z4858 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6823,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2444,Z7773,Z2444,Z2444⟩,Z3690⟩,⟨⟨Z730,(R (R Z5034 u79 79) u109 109),Z730,Z730⟩,⟨Z1796,Z7005,Z1796,Z1796⟩,(R u117 Z2750 117),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4418,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1123 u94 94),(R Z5686 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2025,Z7234,Z2025,Z2025⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z377 68),(R Z4764 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,Z6727,Z1317,Z1317⟩,⟨Z2239,Z7441,Z2239,Z2239⟩,Z3390⟩,⟨⟨Z620,(R Z4898 u78 78),Z620,Z620⟩,⟨(R u30 Z1520 30),Z6884,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 Z2502 112),Z7824,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3739⟩,⟨⟨(R u114 Z897 114),Z5129,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1836 4),Z7053,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2787 117),(R (R Z4019 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4086 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5266,Z970,Z970⟩,⟨(R u117 Z1913 117),Z7114,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2846 117)⟩,⟨⟨Z228,Z4620,Z228,Z228⟩,⟨Z1167,Z5816,Z1167,Z1167⟩,⟨(R u112 Z2073 112),Z7295,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z464 u42 42),(R Z4794 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1387 91),Z6757,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2318,Z7484,Z2318,Z2318⟩,Z3517⟩,⟨⟨Z667,(R Z4935 u79 79),Z667,Z667⟩,⟨(R u32 Z1611 32),Z6917,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2665 u113 113),Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4143,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z5371,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,Z7163,Z1969,Z1969⟩,Z2908⟩,⟨⟨Z303,Z4721,Z303,Z303⟩,⟨(R u32 Z1200 32),Z6172,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2171 106),Z7349,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z4841 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1435,Z6781,Z1435,Z1435⟩,⟨Z2414,Z7670,Z2414,Z2414⟩,Z3645⟩,⟨⟨Z716,(R Z5000 u79 79),Z716,Z716⟩,⟨Z1712,Z6943,Z1712,Z1712⟩,(R u53 Z2728 53),Z3880⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4306,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5555,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,Z7193,Z2003,Z2003⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4747 u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6440,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2215,Z7421,Z2215,Z2215⟩,Z3351⟩,⟨⟨(R u68 Z587 68),(R Z4873 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1506 30),Z6833,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u112 Z2484 112),Z7791,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3719⟩,⟨⟨(R u32 Z764 32),(R Z5052 u79 79),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1813,Z7028,Z1813,Z1813⟩,(R u53 Z2755 53),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4482 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1127 u94 94),(R Z5717 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z7242,Z2030,Z2030⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z389 1),(R Z4768 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6733,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2252,Z7458,Z2252,Z2252⟩,Z3417⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4902 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1557 32),Z6892,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u114 Z2602 114),Z7835,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3754⟩,⟨⟨(R u114 Z908 114),(R Z5171 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u68 Z1851 68),Z7062,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2808 53),(R Z4033 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4091 u79 79) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5290 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z7122,Z1937,Z1937⟩,Z2859⟩,⟨⟨Z254,(R Z4644 u109 109),Z254,Z254⟩,⟨Z1175,(R Z5837 u109 109),Z1175,Z1175⟩,⟨(R u57 Z2095 57),Z7301,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z487 u78 78),(R Z4798 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1391 91),Z6761,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z7576,Z2348,Z2348⟩,Z3540⟩,⟨⟨(R u30 Z671 30),(R Z4941 u79 79),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6925,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,(R u114 Z2693 114),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4174,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z5409,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,Z7170,Z1973,Z1973⟩,(R u57 Z2921 57)⟩,⟨⟨Z323,Z4730,Z323,Z323⟩,⟨Z1215,Z6244,Z1215,Z1215⟩,⟨(R (R u106 Z2183 106) u122 122),Z7377,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u4 Z557 4),(R Z4847 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1450 30),Z6786,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2418,Z7697,Z2418,Z2418⟩,Z3672⟩,⟨⟨Z720,(R Z5009 u79 79),Z720,Z720⟩,⟨(R u114 Z1744 114),Z6973,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u117 Z2737 117),Z3884⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4387,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5579,Z1088,Z1088⟩,⟨Z2013,Z7197,Z2013,Z2013⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z353 4),(R Z4751 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6660,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2228,Z7431,Z2228,Z2228⟩,Z3359⟩,⟨⟨Z595,(R (R Z4879 u78 78) u109 109),Z595,Z595⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6853,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 Z2491 112),Z7805,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3726⟩,⟨⟨(R u1 Z823 1),Z5071,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z7042,Z1817,Z1817⟩,(R u53 Z2762 53),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4505,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R Z5731 u109 109),Z1135,Z1135⟩,⟨(R Z2052 u48 48),Z7261,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4775 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1368 91),Z6740,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7468,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3425⟩,⟨⟨(R u30 Z655 30),(R Z4912 u79 79),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1567,Z6899,Z1567,Z1567⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7843,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3787⟩,⟨⟨Z924,Z5194,Z924,Z924⟩,⟨(R u68 Z1860 68),Z7066,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2818 53),(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4113 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z5309,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1947,Z7141,Z1947,Z1947⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z275 u78 78),(R Z4648 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,Z5869,Z1181,Z1181⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7305,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3211⟩,⟨⟨(R Z514 u27 27),(R (R Z4818 u78 78) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1407 32),Z6768,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2368,Z7634,Z2368,Z2368⟩,Z3596⟩,⟨⟨Z708,(R Z4950 u79 79),Z708,Z708⟩,⟨(R u1 Z1663 1),Z6930,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2697,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4184,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1044,Z5416,Z1044,Z1044⟩,⟨Z1977,Z7179,Z1977,Z1977⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z332 u79 79),(R (R Z4734 u78 78) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),Z6284,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 Z2188 106) u122 122),Z7385,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u4 Z564 4),(R Z4854 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1495 u94 94),Z6790,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2425 u48 48),Z7701,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3683⟩,⟨⟨Z724,(R Z5024 u79 79),Z724,Z724⟩,⟨Z1773,Z6980,Z1773,Z1773⟩,(R u117 Z2743 117),(R (R Z3975 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4413,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,Z5586,Z1108,Z1108⟩,⟨Z2021,Z7212,Z2021,Z2021⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z367 68),(R Z4757 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z6714,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z7437,Z2234,Z2234⟩,Z3380⟩,⟨⟨Z603,(R Z4894 u78 78),Z603,Z603⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6874,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7812,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3733⟩,⟨⟨(R u65 Z849 65),Z5086,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),Z7048,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2783 117),(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4590 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,Z5750,Z1153,Z1153⟩,⟨(R u112 Z2058 112),Z7275,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u65 Z427 65),(R Z4781 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1374 91),Z6745,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 Z2274 112),Z7472,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3465⟩,⟨⟨Z659,(R Z4918 u79 79),Z659,Z659⟩,⟨(R u91 Z1590 91),Z6906,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2635,Z3803⟩,⟨⟨(R u91 Z948 91),Z5206,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1879 53),Z7074,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2822 53),(R Z4045 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4059 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z958 91),(R Z5250 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1903 117),Z7079,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z218 65),Z4614,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,Z5811,Z1161,Z1161⟩,⟨(R u112 Z2067 112),Z7287,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3102 u122 122)⟩,⟨⟨Z440,(R Z4788 u78 78),Z440,Z440⟩,⟨(R u91 Z1381 91),Z6753,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2284 106),Z7479,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3493⟩,⟨⟨(R u30 Z664 30),(R Z4926 u79 79),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6913,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,Z2658,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4119 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z5338,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,Z7159,Z1963,Z1963⟩,(R u128 Z2899 128)⟩,⟨⟨Z289,Z4714,Z289,Z289⟩,⟨(R u32 Z1190 32),Z6068,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2166 106),Z7339,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3237⟩,⟨⟨(R u91 Z535 91),(R Z4825 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1424 91),Z6774,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z7657,Z2401,Z2401⟩,Z3635⟩,⟨⟨Z713,(R Z4977 u79 79),Z713,Z713⟩,⟨(R u65 Z1700 65),Z6940,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2717,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4278,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),Z5533,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,Z7186,Z1995,Z1995⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4742 u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),Z6332,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,Z7408,Z2198,Z2198⟩,Z3337⟩,⟨⟨(R u68 Z581 68),(R (R Z4868 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6825,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z7779,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3691⟩,⟨⟨Z731,(R (R Z5035 u79 79) u109 109),Z731,Z731⟩,⟨Z1802,Z7006,Z1802,Z1802⟩,(R u117 Z2751 117),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4419,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1124 u94 94),Z5703,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2026,Z7235,Z2026,Z2026⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z378 68),(R Z4765 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,Z6728,Z1322,Z1322⟩,⟨Z2240,Z7455,Z2240,Z2240⟩,Z3412⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4899 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1553,Z6885,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7825,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3741⟩,⟨⟨(R u114 Z899 114),(R Z5157 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1837 4),Z7056,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2788 117),(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4087 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z5267,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1919 u109 109),Z7115,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2847 117)⟩,⟨⟨Z248,(R Z4638 u109 109),Z248,Z248⟩,⟨Z1169,(R Z5832 u109 109),Z1169,Z1169⟩,⟨(R u112 Z2076 112),Z7296,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z466 u42 42),(R Z4795 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1388 91),Z6758,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2319,Z7486,Z2319,Z2319⟩,Z3522⟩,⟨⟨(R u30 Z668 30),(R Z4936 u79 79),(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u32 Z1612 32),Z6920,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2666,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4153,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z5388,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z7164,Z1970,Z1970⟩,(R u57 Z2914 57)⟩,⟨⟨Z304,Z4722,Z304,Z304⟩,⟨Z1209,Z6200,Z1209,Z1209⟩,⟨(R u106 Z2175 106),Z7350,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u4 Z551 4),(R Z4844 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1436,Z6782,Z1436,Z1436⟩,⟨Z2415,Z7675,Z2415,Z2415⟩,Z3647⟩,⟨⟨Z717,(R Z5001 u79 79),Z717,Z717⟩,⟨(R Z1734 u42 42),Z6944,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2729 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4308,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),Z5556,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,Z7194,Z2007,Z2007⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4748 u78 78) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z6488,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z7425,Z2219,Z2219⟩,Z3352⟩,⟨⟨(R u68 Z589 68),(R Z4874 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1507 30),Z6835,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7794,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3721⟩,⟨⟨(R u32 Z766 32),(R Z5054 u79 79),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1814,Z7031,Z1814,Z1814⟩,(R u53 Z2756 53),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4498,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u94 94),Z5723,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2033,Z7243,Z2033,Z2033⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u1 Z392 1),(R Z4770 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u122 122),Z6736,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7462,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3420⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4903 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1561 32),Z6895,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u114 Z2605 114),Z7837,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3763⟩,⟨⟨Z911,Z5187,Z911,Z911⟩,⟨(R u68 Z1853 68),Z7063,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2809 53),(R Z4035 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4092 u79 79) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5291 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1939,Z7123,Z1939,Z1939⟩,Z2878⟩,⟨⟨Z257,(R Z4645 u109 109),Z257,Z257⟩,⟨Z1177,Z5863,Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z7302,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3158⟩,⟨⟨Z493,(R Z4814 u78 78),Z493,Z493⟩,⟨(R u91 Z1392 91),Z6762,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z7585,Z2356,Z2356⟩,Z3585⟩,⟨⟨(R u30 Z672 30),(R (R Z4944 u79 79) u109 109),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6926,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u114 Z2694 114),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4175,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1036 53),Z5410,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1974,Z7173,Z1974,Z1974⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z328 u79 79),Z4731,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1218,Z6260,Z1218,Z1218⟩,⟨(R (R u106 Z2185 106) u122 122),Z7379,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u4 Z560 4),(R Z4848 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z6787,Z1473,Z1473⟩,⟨Z2419,Z7698,Z2419,Z2419⟩,Z3675⟩,⟨⟨Z721,(R Z5010 u79 79),Z721,Z721⟩,⟨(R u114 (R u106 Z1746 106) 114),Z6975,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,(R u117 Z2739 117),Z3885⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4389 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u30 Z1090 30),Z5581,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2014,Z7198,Z2014,Z2014⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z361 68),(R Z4752 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6664,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2230,Z7432,Z2230,Z2230⟩,Z3373⟩,⟨⟨Z599,(R (R Z4880 u78 78) u109 109),Z599,Z599⟩,⟨(R u32 (R u30 Z1512 30) 32),Z6860,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7806,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3727⟩,⟨⟨(R u1 Z825 1),Z5072,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1822 4),Z7044,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2763 53),(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4506,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,Z5745,Z1146,Z1146⟩,⟨(R Z2054 u48 48),Z7262,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4776 u78 78) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1370 91),Z6742,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7469,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3427⟩,⟨⟨Z656,(R (R Z4913 u79 79) u109 109),Z656,Z656⟩,⟨Z1568,Z6901,Z1568,Z1568⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7846,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3789⟩,⟨⟨Z930,Z5197,Z930,Z930⟩,⟨(R u68 Z1864 68),Z7070,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2819 53),(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4114 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5310,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1949,Z7142,Z1949,Z1949⟩,(R u128 Z2890 128)⟩,⟨⟨(R Z276 u78 78),Z4701,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,Z5870,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7317,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3232 u64 64)⟩,⟨⟨Z515,(R Z4821 u78 78),Z515,Z515⟩,⟨(R u32 Z1412 32),Z6770,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2370 u42 42) u48 48),Z7637,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3613⟩,⟨⟨Z709,(R Z4951 u79 79),Z709,Z709⟩,⟨(R u65 Z1689 65),Z6934,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2700,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4218,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),Z5417,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1982,Z7181,Z1982,Z1982⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z333 u79 79),(R (R Z4735 u78 78) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1230 u96 96),Z6300,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,Z7388,Z2189,Z2189⟩,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R u4 Z566 4),(R Z4855 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1496 u94 94),Z6791,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2432 112),Z7702,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3684⟩,⟨⟨Z725,(R Z5027 u79 79),Z725,Z725⟩,⟨Z1776,Z6983,Z1776,Z1776⟩,(R u117 Z2744 117),(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4414,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z5655 u109 109),Z1114,Z1114⟩,⟨Z2022,Z7223,Z2022,Z2022⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z371 68),(R Z4759 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,Z6715,Z1288,Z1288⟩,⟨Z2236,Z7438,Z2236,Z2236⟩,Z3382⟩,⟨⟨Z609,(R Z4895 u78 78),Z609,Z609⟩,⟨(R u32 (R u30 Z1516 30) 32),Z6875,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7818,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3735⟩,⟨⟨(R Z859 u113 113),Z5106,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1831 4),Z7049,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 (R u114 Z2784 114) 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4592 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1154,Z5752,Z1154,Z1154⟩,⟨Z2059,Z7280,Z2059,Z2059⟩,(R u128 Z3085 128)⟩,⟨⟨(R u65 Z428 65),(R Z4782 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),Z6748,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2275 112),Z7474,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3467⟩,⟨⟨(R u30 Z660 30),(R Z4919 u79 79),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u91 Z1592 91),Z6908,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2639,Z3806⟩,⟨⟨Z950,Z5207,Z950,Z950⟩,⟨(R u53 Z1885 53),Z7075,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2833 117),(R Z4046 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22284 ok22284)

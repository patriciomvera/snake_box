import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38316 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9445881521099197104318) (lf 7674674279463350894614) (lf 90117)) (node (lf 10805821584) (lf 954875280114745420) (lf 10805821584) (lf 10805821584)) (node (lf 4228358201) (lf 95663954509870) (lf 4228358201) (lf 4228358201)) (node (lf 8389238813) (lf 124805308383252) (lf 8389238813) (lf 8389238813))) (node (node (lf 1138699) (lf 3424567) (lf 140750240350270) (lf 1138699)) (node (lf 3959808043) (lf 927837185984806940) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 125351037190198) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 1022421580158320678) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 3514795) (lf 8191327250706466537534) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 1144031961552699420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297862) (lf 1026932871938129996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 6493893502061884063756) (lf 7449927759) (lf 7449927759))) (node (node (lf 50029859659795) (lf 125351036682247) (lf 50029859659795) (lf 50029859659795)) (node (lf 33539064487963) (lf 9298185920734395400222) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441748167) (lf 1144031961552781398) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 891800696679612430) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597575) (lf 3293449) (lf 936836693758705690) (lf 1597575)) (node (lf 11611185315) (lf 1135023663256404052) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 927837187193028654) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451407) (lf 1022420479572934678) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 42333143965709) (lf 3473729) (lf 7010591500505180471332) (lf 42333143965709)) (node (lf 33538124849165) (lf 125351036895260) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 139646433427510) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 1022435874480783408) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 1135033558256893980) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 963883575995449422) (lf 14027448521) (lf 14027448521)) (node (lf 17248936145) (lf 1153006176397639692) (lf 17248936145) (lf 17248936145))) (node (node (lf 33537051025421) (lf 783720902088310828) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 1144008871808253996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191327264458147414166) (lf 1135032458745249888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 720658413683654676) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 122887) (lf 3277077) (lf 7969849208440028119066) (lf 122887)) (node (lf 783718705347707014) (lf 1144040758115811430) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8412670170696942895236) (lf 1144009971320225838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338137) (lf 1022424877887946778) (lf 6510338137) (lf 6510338137))) (node (node (lf 43432789811215) (lf 3178833) (lf 7305757426680649449520) (lf 43432789811215)) (node (lf 103915460010125) (lf 927853678659469340) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 963872582892437562) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 1022424880169648188) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546408279848181766) (lf 3441021) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685041813) (lf 1026907583170396190) (lf 12685041813) (lf 12685041813)) (node (lf 963886882651390098) (lf 1144027563506466894) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1153052362329948336) (lf 6936768482219049484300) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 52228882882575) (lf 918829990421299246) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091067) (lf 954857685043019820) (lf 16980091067) (lf 16980091067)) (node (lf 103972048137830297584074776) (lf 1022395190134030348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 140748226986004) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1106053) (lf 3309861) (lf 140749300826160) (lf 1106053)) (node (lf 11342766245) (lf 783720896249823260) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1026932871938015286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644037) (lf 124808529707088) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7600842271574581174406) (lf 3359067) (lf 1153024871048380472) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 113257751363612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 9372080998813587701818) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 1022431477910601798) (lf 7315693613) (lf 7315693613))) (node (node (lf 5973155865) (lf 3624108037) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 954849988461625374) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098997070630109380) (lf 1144030862041153620) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056439) (lf 5534689832924518449166) (lf 2056439) (lf 2056439))) (node (node (lf 105014032031887) (lf 8926462006) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 1026915279752134700) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510305309) (lf 1022435872064864268) (lf 6510305309) (lf 6510305309)) (node (lf 14093884496544902529118) (lf 1153040261795479572) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 286731) (lf 3162371) (lf 8191201127926667378710) (lf 286731)) (node (lf 11208532131) (lf 954876379626373198) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010416) (lf 7527109347266800336942) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332690034767) (lf 1022424877485293588) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 5033385995) (lf 3277113) (lf 999907979665588294) (lf 5033385995)) (node (lf 11611234443) (lf 95663954444316) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 139646433181750) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 1130517866820010022) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1204243) (lf 3457381) (lf 1153035866970128452) (lf 1204243)) (node (lf 8781505959783715618958) (lf 8053800988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 1026932871938179148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 720657313635139596) (lf 7449731119) (lf 7449731119))) (node (node (lf 85232590831888008332066826) (lf 9060679708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550600218) (lf 7822203208151649861676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110881943) (lf 125351037239386) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072821) (lf 140748226936846) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335443) (lf 3244301) (lf 7010510430214329516058) (lf 1335443)) (node (lf 15369314469) (lf 9060483162) (lf 15369314469) (lf 15369314469)) (node (lf 97926090784102505085681668) (lf 954858784957300782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364418591) (lf 1022431474689376278) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 1153018272770555942) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 139646432886812) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 918836586618650682) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 140754334122032) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 1144052852273938460) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 963883578008715342) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15906709713) (lf 846764700271607820) (lf 15906709713) (lf 15906709713))) (node (node (lf 1946329101) (lf 954857687928700972) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 7896044227642150830124) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1144040757645852768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7010456383720266088468) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1171591) (lf 3211543) (lf 936838893184614436) (lf 1171591)) (node (lf 1035923583015338118) (lf 1144052852743716988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 9371981913024715604014) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457315920) (lf 1130525562596212762) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81605370723237347941498886) (lf 3342673) (lf 8560136023695180660784) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 112156629106716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 1035930175722438714) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 1022424880303865918) (lf 1958115) (lf 1958115))) (node (node (lf 118208171532435) (lf 3359103) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416491669) (lf 837756398149779486) (lf 12416491669) (lf 12416491669)) (node (lf 5973385285) (lf 8486466160781729382484) (lf 5973385285) (lf 5973385285)) (node (lf 958547) (lf 7010591487311040937996) (lf 958547) (lf 958547))) (node (node (lf 88521357615247) (lf 95666437832750) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 963864884297777196) (lf 1564735) (lf 1564735)) (node (lf 119311374647496) (lf 124805308317708) (lf 119311374647496) (lf 119311374647496)) (node (lf 2089211) (lf 6936768486617095995412) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646727) (lf 3260711) (lf 936849888300892216) (lf 1646727)) (node (lf 11879653541) (lf 927836086473162780) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 113255738097718) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 127558583844968) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288473615) (lf 3490139) (lf 8191327247407931654200) (lf 3288473615)) (node (lf 97318524510351) (lf 116554273030172) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945543) (lf 927853681478058060) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941733) (lf 1022435876628267088) (lf 1941733) (lf 1941733))) (node (node (lf 14563877015) (lf 102263507337244) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 963857187716382750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 9371981933915436531796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056419) (lf 6789068429939049660430) (lf 2056419) (lf 2056419))) (node (node (lf 122606218043535) (lf 139646432886789) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638307647519) (lf 9298185928430976794668) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389353549) (lf 1022399588314824718) (lf 8389353549) (lf 8389353549)) (node (lf 115457101795695841518534718) (lf 846764700942696470) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 1153030366324899862) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 113258623926350) (lf 12013887651) (lf 12013887651)) (node (lf 175925887434800) (lf 837765196256067630) (lf 175925887434800) (lf 175925887434800)) (node (lf 69825498701911) (lf 1022439171136667668) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13624254603) (lf 3440955) (lf 140751448309840) (lf 13624254603)) (node (lf 12550758563) (lf 1144009971319816220) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 138546787385398) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 1022418282294476848) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 3457383) (lf 1153043563685855302) (lf 10134659219)) (node (lf 3288719405) (lf 126450683084828) (lf 3288719405) (lf 3288719405)) (node (lf 12396644407632502292552) (lf 1144026463994642508) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958063) (lf 7231790286609372577804) (lf 1958063) (lf 1958063))) (node (node (lf 86871821664394) (lf 139646903238684) (lf 86871821664394) (lf 86871821664394)) (node (lf 105016045559963) (lf 9297942734051098345516) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631495) (lf 139646433230938) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543)))) (node (node (node (lf 106501) (lf 3211535) (lf 6936804518712649908250) (lf 106501)) (node (lf 56628540203047) (lf 139647037456474) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 963865985822670894) (lf 125907840311491) (lf 125907840311491)) (node (lf 122609976598687) (lf 1044959918186889238) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 112711552868493) (lf 3342661) (lf 7010609516003201613862) (lf 112711552868493)) (node (lf 95119232770189) (lf 963872580610506780) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 9371873833230728282170) (lf 5436448781) (lf 5436448781)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971))) (node (node (lf 14295408787) (lf 3449251) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 783713200205316126) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 1026933971449757774) (lf 6107619411) (lf 6107619411)) (node (lf 15906513073) (lf 936836692819181580) (lf 15906513073) (lf 15906513073))) (node (node (lf 1302559) (lf 1026915281966759980) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 8486340038001930223660) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287348809) (lf 9298194966416557129828) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 828750302298963988) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 139271) (lf 3326231) (lf 936839992696242214) (lf 139271)) (node (lf 3825541159) (lf 837756396002066460) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 954865381221548086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 124806382223408) (lf 1892579) (lf 1892579))) (node (node (lf 113811198713999) (lf 3424599) (lf 1153029268558086192) (lf 113811198713999)) (node (lf 8707709974640019669132) (lf 1135019264605519900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1026922976333529146) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 1044959920871243838) (lf 1859787) (lf 1859787))) (node (node (lf 963857191877664902) (lf 3473791) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16443023509) (lf 9371783745845017919518) (lf 16443023509) (lf 16443023509)) (node (lf 102762974708232082422267924) (lf 1035944469373599828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811091) (lf 7674701295563557027852) (lf 811091) (lf 811091))) (node (node (lf 105014166282391) (lf 1144009971924451374) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341883) (lf 9298122878036193493036) (lf 8523341883) (lf 8523341883)) (node (lf 119311374549144) (lf 1022413881831981068) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224719037) (lf 7010591491709087449108) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1646725) (lf 3457325) (lf 855787294031331388) (lf 1646725)) (node (lf 15637815465) (lf 1026915279751708700) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 116554675683382) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1022418281489170468) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 3244381) (lf 7969885255928744820796) (lf 5436219409)) (node (lf 105015240155279) (lf 116556286296092) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945487) (lf 8412670172889455689804) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484325) (lf 1022439175700070488) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416458905) (lf 113258757996572) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 86869472395294) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 117654187360342) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 1153003977508569102) (lf 1859763) (lf 1859763))) (node (node (lf 8191075032088930599054) (lf 918836587491065914) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866543) (lf 9371981911925203976236) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389402709) (lf 1022421578547707918) (lf 8389402709) (lf 8389402709)) (node (lf 141304358887615) (lf 999887088273571862) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 828750302701617178) (lf 1597573)) (node (lf 10773096719422698307588) (lf 116557158809684) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13356277955) (lf 918829989548884014) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701855) (lf 124805308399638) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 11476885643) (lf 3350935) (lf 140752387833950) (lf 11476885643)) (node (lf 33538393350187) (lf 116553870131228) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107553867) (lf 126451891093558) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738601) (lf 1022421580829409328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 125352379449372) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396644407632502259728) (lf 1144026463994839116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718415) (lf 720660612170072076) (lf 17114718415) (lf 17114718415))) (node (node (lf 837756402512576650) (lf 86870479028254) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 94564442882092) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976533143) (lf 138546787582042) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 1153025967741452302) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1155205) (lf 3326223) (lf 1153022670011826202) (lf 1155205)) (node (lf 88859811120685952419553286) (lf 1035953267681312868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377215173) (lf 1135002771931217966) (lf 125908377215173) (lf 125908377215173)) (node (lf 122609909481630) (lf 1022408385213284378) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 918828891447050372) (lf 3260743) (lf 6936804530807277813808) (lf 918828891447050372)) (node (lf 130304007577765) (lf 1035930175722176540) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9371900854828492554298) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 1044959920468590648) (lf 811083) (lf 811083))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685090995) (lf 9371729702649489375262) (lf 12685090995) (lf 12685090995)) (node (lf 14295916739) (lf 1035941170838765646) (lf 14295916739) (lf 14295916739)) (node (lf 17248690353) (lf 140748226920460) (lf 17248690353) (lf 17248690353))) (node (node (lf 34636696870927) (lf 1144008872278605868) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107757) (lf 918828888023990316) (lf 8389107757) (lf 8389107757)) (node (lf 53332287332377) (lf 9372081021903331885156) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872496543863466033208) (lf 936836693356052500) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 335897) (lf 3490077) (lf 891809493980594224) (lf 335897)) (node (lf 7046766629) (lf 86867861291036) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 102262634922038) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 124807321747518) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 113811198828687) (lf 3211609) (lf 1153040263674527792) (lf 113811198828687)) (node (lf 26941189316623) (lf 113255738097692) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 1144016568389992506) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 1022435875822960708) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 94560953008133) (lf 3825410071) (lf 3825410071)) (node (lf 1098979476094877844) (lf 927828390697353246) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 134704738771141) (lf 1026937269984690260) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023669) (lf 1153029266142167052) (lf 2023669) (lf 2023669))) (node (node (lf 122608365609119) (lf 116557158711350) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 1035922479141044268) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825607806998102042) (lf 1130507969470382092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975676) (lf 1153024868632461332) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1384601) (lf 3522863) (lf 140750106132540) (lf 1384601)) (node (lf 3154485291) (lf 1144008871808172060) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 1035945568885194806) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 1044959919126413348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940559) (lf 3318163) (lf 8191327249606954909756) (lf 14026940559)) (node (lf 96218744414351) (lf 117654187327516) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 9371900864724097204300) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484269) (lf 140754334498910) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269787) (lf 9060433948) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 1035914782559698974) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151174) (lf 1026938369496318038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 792721504877281294) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140077751713934) (lf 1026922978548154426) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650796044462) (lf 837765192095285294) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389402653) (lf 1130517865209397262) (lf 8389402653) (lf 8389402653)) (node (lf 140203773386943) (lf 1153012774138593302) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 7010609507207108591638) (lf 90119)) (node (lf 88521290481808) (lf 112159246467148) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228358193) (lf 95665565122606) (lf 4228358193) (lf 4228358193)) (node (lf 12839366270349736509468) (lf 1022407285298987028) (lf 12839366270349736509468) (lf 12839366270349736509468))) (node (node (lf 1006739467) (lf 3473719) (lf 936856485370658884) (lf 1006739467)) (node (lf 11745468587) (lf 954858784151683100) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 126450683035702) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 1022424878693253158) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 3375461) (lf 1153040264614051902) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 6443188252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191291231262545068174) (lf 112158239834188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 7010402336126691033100) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 126452897726492) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 1144001175227400222) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748119) (lf 8486529212276024311894) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 936836692953399310) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1204363) (lf 3326217) (lf 972865490777735194) (lf 1204363)) (node (lf 125905692565667) (lf 1144030862511161428) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 9298086850338686091310) (lf 14161633475) (lf 14161633475)) (node (lf 52232909873183) (lf 1022421579084578838) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 42334217805837) (lf 3522881) (lf 7969822192339821985828) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 126450682740764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 1144052852273938486) (lf 13893198019) (lf 13893198019)) (node (lf 15638257833) (lf 1022439173015715888) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1144040757645852700) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 963883576398102606) (lf 14027448465) (lf 14027448465)) (node (lf 17248936113) (lf 747685508469276684) (lf 17248936113) (lf 17248936113))) (node (node (lf 1946378253) (lf 94566925910060) (lf 1946378253) (lf 1946378253)) (node (lf 9224227824150619963546) (lf 7527109346167288709164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061571222) (lf 1144039658134208608) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 720660612706942996) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 188423) (lf 3293461) (lf 8191210137324945391642) (lf 188423)) (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9298185929530488422446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338129) (lf 1022425977399590938) (lf 6510338129) (lf 6510338129))) (node (node (lf 43433863553039) (lf 3211601) (lf 7674692308155511570480) (lf 43433863553039)) (node (lf 130304812884133) (lf 954875276826345500) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9298122885732774887482) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 1022439173821022268) (lf 1941731) (lf 1941731))) (node (node (lf 87421443301523) (lf 3473789) (lf 87421443301523) (lf 87421443301523)) (node (lf 12013838485) (lf 86869472100382) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 963886874530332756) (lf 1744981) (lf 1744981)) (node (lf 1153052362061512880) (lf 7010555458514021908492) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 52231030431767) (lf 927837189676056622) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100906021037) (lf 954857685445673004) (lf 139100906021037) (lf 139100906021037)) (node (lf 103972048137830297449857048) (lf 1022398488668962828) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007707) (lf 6494001592850987663380) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187975) (lf 3162407) (lf 846777895753318456) (lf 1187975)) (node (lf 11879653543) (lf 94561624227868) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 112158239719478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 124809066578008) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842271574514024582) (lf 3391835) (lf 7674701319752812838968) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 1135020364117164060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 7822347340931912024140) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268893333) (lf 3624108039) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 954849988864278558) (lf 31339772698647) (lf 31339772698647)) (node (lf 972894631594852500) (lf 9298185950421209350228) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023651) (lf 720657313769357326) (lf 2023651) (lf 2023651))) (node (node (lf 122606218076303) (lf 138546787041285) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216705591) (lf 94566053838892) (lf 69823216705591) (lf 69823216705591)) (node (lf 6107603021) (lf 1022439170599796748) (lf 6107603021) (lf 6107603021)) (node (lf 14093884496544902529086) (lf 1153043560330412052) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 1153024868766679062) (lf 548875)) (node (lf 11476967587) (lf 963883579015348302) (lf 11476967587) (lf 11476967587)) (node (lf 175926021685304) (lf 7896044228741662457902) (lf 175926021685304) (lf 175926021685304)) (node (lf 69825498701915) (lf 1022425976996937748) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 9597722763) (lf 3309881) (lf 972891879459455056) (lf 9597722763)) (node (lf 11745452195) (lf 1026916379263352860) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 125351037239350) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 1022435873809694758) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1543675923) (lf 3359079) (lf 1153035867104346182) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 138546787336220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1035940071327137868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958119) (lf 6051198665889813790732) (lf 1958119) (lf 1958119))) (node (node (lf 102815008776339) (lf 138546786828293) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178115550791936065562) (lf 7895990184446622285868) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415303) (lf 126450683084890) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 6936723447322287325198) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597587) (lf 3260685) (lf 6936768489915630878746) (lf 1597587)) (node (lf 15369347237) (lf 8926462042) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 954858786567913518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364353055) (lf 1130517865746268182) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 81000834017453136196747268) (lf 3227973) (lf 6936804525309719674918) (lf 81000834017453136196747268)) (node (lf 103915728511147) (lf 918836583665713180) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996941) (lf 9298077849736501100602) (lf 5167996941) (lf 5167996941)) (node (lf 909421) (lf 1022420481854636088) (lf 909421) (lf 909421))) (node (node (lf 10182981044251920580612) (lf 3375481) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959840803) (lf 6862963501421172195358) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 9298122896727891165262) (lf 1728595) (lf 1728595)) (node (lf 15906709681) (lf 855771899526365196) (lf 15906709681) (lf 15906709681))) (node (node (lf 4093878293) (lf 963864887183458348) (lf 4093878293) (lf 4093878293)) (node (lf 4094124077) (lf 837764094731173932) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 138546787582048) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 8191048004439824875540) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3227927) (lf 828753601639153702) (lf 1237127)) (node (lf 1384489) (lf 1144052852877934716) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1135002771931463726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491))) (node (node (lf 81605370723245044590043142) (lf 3490133) (lf 1153024870511509552) (lf 81605370723245044590043142)) (node (lf 8707709976289488486564) (lf 1026932871938015260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 102262635184186) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056431) (lf 1022431477373730878) (lf 2056431) (lf 2056431))) (node (node (lf 711652314142883974) (lf 3383707) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16443187365) (lf 837756398552432670) (lf 16443187365) (lf 16443187365)) (node (lf 5973385237) (lf 963886876543598676) (lf 5973385237) (lf 5973385237)) (node (lf 958515) (lf 7969822179145682452492) (lf 958515) (lf 958515))) (node (node (lf 105014166282395) (lf 95666437881902) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341815) (lf 963864884700430380) (lf 4228341815) (lf 4228341815)) (node (lf 977398781112287384) (lf 137999447851020) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2056379) (lf 7010555462912068419604) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187973) (lf 3309863) (lf 972878685319921720) (lf 1187973)) (node (lf 12416524453) (lf 954857684640038940) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 113256140750902) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 17181728928) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957263) (lf 3539291) (lf 1153040264211398712) (lf 5435957263)) (node (lf 105015240155303) (lf 116554675683356) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 9298086866831360507980) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072813) (lf 1022439175163199568) (lf 2072813) (lf 2072813))) (node (node (lf 10805780629) (lf 102263641554972) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 963857188119035934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070629994644) (lf 1135023662652391508) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056403) (lf 7010429358823966933006) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592727) (lf 139646903238710) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216672815) (lf 9371972904725949218860) (lf 69823216672815) (lf 69823216672815)) (node (lf 6107537437) (lf 124805308334094) (lf 6107537437) (lf 6107537437)) (node (lf 141304358953183) (lf 855771900197453846) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1153040261929697302) (lf 1138821)) (node (lf 8338730055520019054755) (lf 113258758144078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 9297996778346138517550) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 1044959918052671508) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 10403045515) (lf 3473723) (lf 999917875270238296) (lf 10403045515)) (node (lf 12550758539) (lf 102258474139676) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 139646433230902) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 1022420481317765168) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 3539303) (lf 1153043564356943952) (lf 10403094675)) (node (lf 3288719401) (lf 8053850140) (lf 3288719401) (lf 3288719401)) (node (lf 101553310987325458780586000) (lf 9371972922318135263308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 8191020978444014092300) (lf 17114718439) (lf 17114718439))) (node (node (lf 102265185853586) (lf 139647037456412) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399648939) (lf 9371729710346070769708) (lf 103916399648939) (lf 103916399648939)) (node (lf 122609976631447) (lf 1135032458745249882) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 7010609502809062080526) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 172037) (lf 3244303) (lf 7010591495007622332442) (lf 172037)) (node (lf 88858040197222780681601030) (lf 126452897726560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182403) (lf 9298122879135705120814) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699579551) (lf 140752723296278) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 774698310208405636) (lf 3162439) (lf 1153024869840420902) (lf 774698310208405636)) (node (lf 103915460059277) (lf 102260621656092) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 954865381624414266) (lf 5167947789) (lf 5167947789)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411))) (node (node (lf 14295441557) (lf 3473785) (lf 14295441557) (lf 14295441557)) (node (lf 1466515) (lf 6862972508620426952734) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 113257751461966) (lf 6107586627) (lf 6107586627)) (node (lf 17248886993) (lf 972865489838211084) (lf 17248886993) (lf 17248886993))) (node (node (lf 17044242358287) (lf 1035922481221517356) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 837764096744439852) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526963769431) (lf 9371981942711529554020) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 846764700808478740) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204817) (lf 3162395) (lf 972868789715271718) (lf 204817)) (node (lf 7046766631) (lf 918821190502694940) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 963872580610506806) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859779) (lf 124806919094328) (lf 1859779) (lf 1859779))) (node (node (lf 96217938911371) (lf 3473751) (lf 1153030368069730352) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 1144026463994478620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 1035930175722487866) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859755) (lf 140752723623998) (lf 1859755) (lf 1859755))) (node (node (lf 963857191810515078) (lf 3506559) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 846777896962130068) (lf 918821191442595870) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 119311307530437) (lf 116556286345300) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 7969849200743446724620) (lf 811059) (lf 811059))) (node (node (lf 122606352326807) (lf 102263507337270) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228309039) (lf 9371909854331165917228) (lf 4228309039) (lf 4228309039)) (node (lf 119311240331416) (lf 1022418279878557708) (lf 119311240331416) (lf 119311240331416)) (node (lf 141304224653501) (lf 7231952420594004721684) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1253521) (lf 3408175) (lf 936852087324147772) (lf 1253521)) (node (lf 15637881001) (lf 1035922479140667420) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 1144030862041055286) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 1022424878559035428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956877) (lf 3342685) (lf 8191246184813662093372) (lf 9731956877)) (node (lf 131404458762415) (lf 1135023662652096540) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967695) (lf 8486457149184428113996) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 1044959922616074328) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942553) (lf 116553869918213) (lf 14563942553) (lf 14563942553)) (node (lf 3825655849) (lf 1134993975838195742) (lf 3825655849) (lf 3825655849)) (node (lf 52232775720983) (lf 117655797973078) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 720660612304289806) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843104918) (lf 954865384510095418) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 1135001672419835948) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510256157) (lf 1022424877082640398) (lf 6510256157) (lf 6510256157)) (node (lf 141304358756543) (lf 140748227002390) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 846764701211131930) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1026937272199315540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 9298077843139431333934) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 1022408384944848918) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13624369291) (lf 3375425) (lf 140753058922600) (lf 13624369291)) (node (lf 33538393350181) (lf 117653515976732) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 1135033558256894006) (lf 6107521091) (lf 6107521091)) (node (lf 13282128667113555558440) (lf 1022424879364341808) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 1135032458745249820) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 9372081008709192351820) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 6789095450437302304780) (lf 17114718383) (lf 17114718383))) (node (node (lf 15944730714125) (lf 86870479077406) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 1026915279751790636) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068439) (lf 139646433427546) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 1153030365788028942) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1220741) (lf 3178773) (lf 7010609509406131847194) (lf 1220741)) (node (lf 96218610196643) (lf 125353252028516) (lf 96218610196643) (lf 96218610196643)) (node (lf 125908377247941) (lf 1144009971320176686) (lf 125908377247941) (lf 125908377247941)) (node (lf 139652943757470) (lf 1022413882771505178) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 918828891648401540) (lf 3293511) (lf 1153022671488221232) (lf 918828891648401540)) (node (lf 103915728511117) (lf 102262634922012) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 963872580879171642) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 140752723574840) (lf 811051) (lf 811051))) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416606373) (lf 837756396002263070) (lf 12416606373) (lf 12416606373)) (node (lf 14295916691) (lf 113257751511118) (lf 14295916691) (lf 14295916691)) (node (lf 1153052362330144976) (lf 1153011673955860492) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 52228882915343) (lf 95666437537838) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107741) (lf 918828888426643500) (lf 8389107741) (lf 8389107741)) (node (lf 66526426865737) (lf 1135033558257041510) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543862660726840) (lf 972865490375082004) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 598041) (lf 3178789) (lf 936845490254381104) (lf 598041)) (node (lf 3825606697) (lf 86869471903772) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1144016568389681206) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280644) (lf 138001461280830) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 6420178585566483398790) (lf 3227993) (lf 1153043562209460272) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 113256140750876) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104501263) (lf 9371972912422530613306) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 1022439174357893188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893719) (lf 94567060045852) (lf 5972893719) (lf 5972893719)) (node (lf 1098981675118133396) (lf 927828391100006430) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 119311307415701) (lf 1035944469373648980) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007267) (lf 8191291194421656813580) (lf 2007267) (lf 2007267))) (node (node (lf 87421577519247) (lf 8926216246) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 94566053789740) (lf 8523341871) (lf 8523341871)) (node (lf 6510305365) (lf 1022424876948422668) (lf 6510305365) (lf 6510305365)) (node (lf 1153060609606910140) (lf 7674701299961603538964) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1646745) (lf 3309873) (lf 936853186835775550) (lf 1646745)) (node (lf 3020251171) (lf 95661135872028) (lf 3020251171) (lf 3020251171)) (node (lf 7047094345) (lf 117655797940278) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288199) (lf 1022413883576811558) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715085) (lf 3342687) (lf 1153040264479834172) (lf 10805715085)) (node (lf 105015105904783) (lf 1035945568885194780) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 963882476483821644) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 140753059471464) (lf 15906480301) (lf 15906480301))) (node (node (lf 32437673631771) (lf 9060483100) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511308765289750265880) (lf 86869472444446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511432038939215151126) (lf 1035945568885276758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 828750301896310798) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521290481808) (lf 102263507845178) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044446) (lf 918829986595913774) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389304397) (lf 1022439170734014478) (lf 8389304397) (lf 8389304397)) (node (lf 9445881521099734106334) (lf 6936768487716607623190) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 548871) (lf 17249067261) (lf 7305757412386998288406) (lf 548871)) (node (lf 10805772432) (lf 112159246516300) (lf 10805772432) (lf 10805772432)) (node (lf 4228325425) (lf 1135002771930923054) (lf 4228325425) (lf 4228325425)) (node (lf 1826911) (lf 1022413882368851988) (lf 1826911) (lf 1826911))) (node (node (lf 1812045835) (lf 3522871) (lf 972885282389688388) (lf 1812045835)) (node (lf 11611234467) (lf 963865983540641820) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 8053801014) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 1022425978204897318) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027202705) (lf 3391845) (lf 1153043563148984382) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 125351037190172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 1135019264605634636) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 1152999579327774732) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738707987) (lf 8053293061) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 9372080983420424912926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881991) (lf 9298185951520720978006) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 972865489972428814) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 3178765) (lf 999887088542007322) (lf 1335435)) (node (lf 15369281699) (lf 117656804606038) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 7896161322331974303790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451359) (lf 1022424877619511318) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 1153024869706203172) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 8053506076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 918836584605384762) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 1044959919931719728) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 138546787581980) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432137) (lf 8412679181188222074958) (lf 14027432137) (lf 14027432137)) (node (lf 16040730801) (lf 792721504743063564) (lf 16040730801) (lf 16040730801))) (node (node (lf 4093878299) (lf 837764097616855084) (lf 4093878299) (lf 4093878299)) (node (lf 9224218816401005428890) (lf 7600896322462261133356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076770979996205891734) (lf 126451891093600) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 6789095454835348815892) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 319495) (lf 3326229) (lf 1153025968546758682) (lf 319495)) (node (lf 1035920284480454790) (lf 138547391594616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 9371972905825460846638) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 1022431474957811738) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81604190059559036492267526) (lf 3244369) (lf 7969840213335401267248) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 963882476215304220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697860) (lf 9371909862027747311674) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941707) (lf 1044959920737026108) (lf 1941707) (lf 1941707))) (node (node (lf 118207768879251) (lf 3506557) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685090981) (lf 1144001175226859550) (lf 12685090981) (lf 12685090981)) (node (lf 48933972369477) (lf 963886874932985940) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153051262549885104) (lf 1153018271025725452) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 52231030431759) (lf 954858787440328750) (lf 52231030431759) (lf 52231030431759)) (node (lf 16980091053) (lf 9298113870836938735660) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 1022399588180606988) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007675) (lf 7010510426915794632724) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253511) (lf 3211559) (lf 882806692772347960) (lf 1253511)) (node (lf 12416524455) (lf 837764092583575580) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 1135019264605519926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229124) (lf 124809469231198) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187857) (lf 3440987) (lf 7969849224932702535736) (lf 1187857)) (node (lf 97318524510375) (lf 1144027563506122780) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945547) (lf 927853679464792140) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389500973) (lf 1022439174492110918) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780631) (lf 9060139036) (lf 10805780631) (lf 10805780631)) (node (lf 30239992635415) (lf 9298113863140357341214) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070630109332) (lf 9371972926716181774420) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023635) (lf 6124985643284297842702) (lf 2023635) (lf 2023635))) (node (node (lf 122608365592731) (lf 138547391594550) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638576082975) (lf 1135001672419639340) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389353557) (lf 1044959917515800588) (lf 8389353557) (lf 8389353557)) (node (lf 14093884496544902398014) (lf 720660612841160726) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 286739) (lf 3260675) (lf 7674701301061115166742) (lf 286739)) (node (lf 11476983971) (lf 113258623877198) (lf 11476983971) (lf 11476983971)) (node (lf 175926021685296) (lf 837765194242801710) (lf 175926021685296) (lf 175926021685296)) (node (lf 53332690034719) (lf 1022431474555158548) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 10403029131) (lf 3359035) (lf 999913477223727184) (lf 10403029131)) (node (lf 12550791339) (lf 95665565057052) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 126450683084854) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 1044959919260631078) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 3408231) (lf 8191327255104513048646) (lf 1812111379)) (node (lf 1450033) (lf 139646433181724) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 112158239883340) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 6789068428839538032652) (lf 2089199) (lf 2089199))) (node (node (lf 102815008776331) (lf 138546786828295) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124557991190806554) (lf 783720899605282860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441649815) (lf 8053850202) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 1153012773601722382) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597603) (lf 3326221) (lf 7010555466210603302938) (lf 1597603)) (node (lf 8412490009117514285188) (lf 9060679770) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904068) (lf 9371900848231422787630) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 105784551419033653416149022) (lf 1022435872735952918) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017453136398098436) (lf 3260741) (lf 7674674288259443916838) (lf 81000834017453136398098436)) (node (lf 97318390292621) (lf 927843783054671900) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 927843783860142138) (lf 5436448837) (lf 5436448837)) (node (lf 893027) (lf 1022421581366280248) (lf 893027) (lf 893027))) (node (node (lf 10182981046451145187332) (lf 3408249) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3959840787) (lf 774706003366477854) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 9371909873022863589454) (lf 5839167571) (lf 5839167571)) (node (lf 17248919761) (lf 882793497290637324) (lf 17248919761) (lf 17248919761))) (node (node (lf 4093878285) (lf 94566926204972) (lf 4093878285) (lf 4093878285)) (node (lf 4094124061) (lf 837764095133827116) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348821) (lf 139646433427552) (lf 53332287348821) (lf 53332287348821)) (node (lf 139654554501334) (lf 1153006176934510612) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1368199) (lf 3277079) (lf 846768000148668454) (lf 1368199)) (node (lf 2751782949) (lf 783713199668314140) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1144009971320422446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 124805576917028) (lf 843875) (lf 843875))) (node (node (lf 81605370723245044522893318) (lf 3359063) (lf 7969849220534656024624) (lf 81605370723245044522893318)) (node (lf 8707655931444491223180) (lf 1035940071326973980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1135009369000984634) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958091) (lf 1130517868430622782) (lf 1958091) (lf 1958091))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443187349) (lf 837756400163045406) (lf 16443187349) (lf 16443187349)) (node (lf 48933972254741) (lf 116554675732564) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 1153022669072302092) (lf 974947) (lf 974947))) (node (node (lf 122606352326811) (lf 1026916381478387758) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 8412679162496524402732) (lf 4228341807) (lf 4228341807)) (node (lf 119311374647448) (lf 1022407284762116108) (lf 119311374647448) (lf 119311374647448)) (node (lf 2072701) (lf 1153018271562596372) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253509) (lf 3375405) (lf 999900283084193848) (lf 1253509)) (node (lf 15637749925) (lf 94564040146972) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 1144027563506122806) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 17181925536) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3178845) (lf 1153025970828460092) (lf 3288473613)) (node (lf 97318524477583) (lf 1026937269984591900) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 954875277229064268) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941709) (lf 1130525566220091472) (lf 1941709) (lf 1941709))) (node (node (lf 12416393365) (lf 112155286536197) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407757334) (lf 9371909846634584522782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1144030862041350228) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1153002877996924942) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592719) (lf 139646432886791) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672799) (lf 1035922480349102124) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389353501) (lf 1022413881966198798) (lf 8389353501) (lf 8389353501)) (node (lf 141304358953151) (lf 936836693490270230) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1153043560464629782) (lf 1204357)) (node (lf 1351717) (lf 963886877416013908) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9371783754641110941742) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701903) (lf 140752723279892) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11476787339) (lf 3506491) (lf 1044953871544025176) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 112155286749212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 1135032458745249846) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 1130506872374657072) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013707411) (lf 3309929) (lf 1153043564893814872) (lf 12013707411)) (node (lf 3288702993) (lf 138546787385372) (lf 3288702993) (lf 3288702993)) (node (lf 12396576851988690042896) (lf 9371981929517390020684) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911055) (lf 1153002877862707212) (lf 16040911055) (lf 16040911055))) (node (node (lf 102265185853578) (lf 927828393717252126) (lf 102265185853578) (lf 102265185853578)) (node (lf 103916399648923) (lf 918828887084285996) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 126451891093594) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 1153024868229808142) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 303109) (lf 3260687) (lf 7969822186842263846938) (lf 303109)) (node (lf 88859811084653856798556166) (lf 138547525812320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 95663954804782) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699514015) (lf 124805308432410) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 918813498284261508) (lf 3211591) (lf 7674701309857208188966) (lf 918813498284261508)) (node (lf 103915728511141) (lf 102261024309276) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315496973) (lf 954865382027067450) (lf 7315496973) (lf 7315496973)) (node (lf 909387) (lf 1130517868027969592) (lf 909387) (lf 909387))) (node (node (lf 954846693886673028) (lf 3539321) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824099) (lf 783713202621235230) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 1135020364117262414) (lf 6107586579) (lf 6107586579)) (node (lf 17248886961) (lf 999887087602483212) (lf 17248886961) (lf 17248886961))) (node (node (lf 34636696870935) (lf 94566926450732) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860061) (lf 9297996777246626889772) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287332425) (lf 1135032458745413732) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 855771900063236116) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 335889) (lf 3244315) (lf 846773497706807344) (lf 335889)) (node (lf 3288670245) (lf 954849988058529820) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 102260621656118) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 124807187529788) (lf 1859747) (lf 1859747))) (node (node (lf 113810124955787) (lf 3490135) (lf 1153035865627951152) (lf 113810124955787)) (node (lf 1433647) (lf 954876376337989660) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 102262635233338) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056395) (lf 1022425980218163268) (lf 2056395) (lf 2056395))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 1098981675520901284) (lf 918821191845249054) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 119311307530389) (lf 1135023662652145748) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 1153025967607234572) (lf 679987) (lf 679987))) (node (node (lf 105014166282383) (lf 112159112134710) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228309023) (lf 94564443177004) (lf 4228309023) (lf 4228309023)) (node (lf 6376087635) (lf 1022420478901846028) (lf 6376087635) (lf 6376087635)) (node (lf 1153060609606975724) (lf 1153022669609173012) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1384593) (lf 3440943) (lf 972880884343177276) (lf 1384593)) (node (lf 8560118009301034123428) (lf 94566053412892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 117653784674358) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 1022425978070679588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3244383) (lf 1153030368875036732) (lf 10805715087)) (node (lf 131403519221903) (lf 1144030862041055260) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 954875279242330188) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676909) (lf 140752723837016) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139161) (lf 116557292929052) (lf 14564139161) (lf 14564139161)) (node (lf 8120639543) (lf 1144001175227154462) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 1135024762163773526) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 6125012664882062114830) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843104910) (lf 102263507599418) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551768223) (lf 1144008871808794668) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389402701) (lf 1022425976594284558) (lf 8389402701) (lf 8389402701)) (node (lf 140204310388959) (lf 6936723451720333836310) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 855771900465889306) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1035944471454072916) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161584323) (lf 7896134300734210031662) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 1022413882503069718) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 6936768495413189017636) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 6040240156) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1144040757645852726) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757233557544) (lf 1022425978875985968) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 1144039658134208540) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 954876376740692046) (lf 14027448525) (lf 14027448525)) (node (lf 16040714415) (lf 6936669403027247153164) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537051025429) (lf 1035914784774340638) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 94566053494828) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804116066455) (lf 1144052852273938522) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1153035863346249742) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1351813) (lf 3195157) (lf 1153024869035114522) (lf 1351813)) (node (lf 127004935774371) (lf 1144039658134208519) (lf 127004935774371) (lf 127004935774371)) (node (lf 7822338331541218279556) (lf 95665565466670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139652943691934) (lf 1022418280818081818) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 1171471) (lf 3342663) (lf 7010609521500759752752) (lf 1171471)) (node (lf 130304812916909) (lf 1135009369000722460) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 963872581281824826) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 1022421581634715708) (lf 614443) (lf 614443))) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416606357) (lf 86867458834462) (lf 12416606357) (lf 12416606357)) (node (lf 14430134467) (lf 1135020364117311566) (lf 14430134467) (lf 14430134467)) (node (lf 1153052362330144944) (lf 6494001588452941152268) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 52231030431771) (lf 95666571755566) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570745373) (lf 918828890037256236) (lf 68723570745373) (lf 68723570745373)) (node (lf 103971162662587912732344344) (lf 1144040757646000230) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496542763149099064) (lf 999887088139354132) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 598057) (lf 3195173) (lf 972874287273410608) (lf 598057)) (node (lf 7046832169) (lf 1134993975837704220) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 112156226453558) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 124807724400708) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7600770206283894702214) (lf 3277145) (lf 1153049059767681072) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 1026933971449659420) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 1135009369001230394) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389501029) (lf 1044959921273897028) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410069) (lf 95666437472284) (lf 3825410069) (lf 3825410069)) (node (lf 1098981675520786580) (lf 9371873817837565493278) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 134704738771093) (lf 116556286394452) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007251) (lf 1153035863212032012) (lf 2007251) (lf 2007251))) (node (node (lf 105014032031895) (lf 9060433974) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341855) (lf 1135001672419590188) (lf 8523341855) (lf 8523341855)) (node (lf 6510305357) (lf 1022425976460066828) (lf 6510305357) (lf 6510305357)) (node (lf 1139548161054703804) (lf 7969849205141493235732) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646761) (lf 3359031) (lf 972881983854805054) (lf 1646761)) (node (lf 3959791659) (lf 837765192095219740) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 1135024762163740726) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 1022418281623388198) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456909) (lf 3375457) (lf 1153043563014766652) (lf 11879456909)) (node (lf 105015105872015) (lf 117655797940252) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 963882476886474828) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 720654015100207116) (lf 1957999) (lf 1957999))) (node (node (lf 50029859676187) (lf 125351036682245) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416516248) (lf 1134993975838244894) (lf 12416516248) (lf 12416516248)) (node (lf 103367511432038389123694614) (lf 117655798022230) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 846764700405825550) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521290481808) (lf 1135009369605242938) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 963865983540707374) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 5704884253) (lf 140752723230734) (lf 5704884253) (lf 5704884253)) (node (lf 9445881521099734106302) (lf 1153018271696814102) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155659) (lf 17249059068) (lf 7969840199041750106134) (lf 155659)) (node (lf 2617548835) (lf 1026932874152804428) (lf 2617548835) (lf 2617548835)) (node (lf 4094107697) (lf 1144009971319881774) (lf 4094107697) (lf 4094107697)) (node (lf 53332690034775) (lf 1130507970007253012) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1812062219) (lf 3178809) (lf 936857584882286662) (lf 1812062219)) (node (lf 12550774955) (lf 95663551791132) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 138546787336246) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 1022431475763118118) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7674638256168252850316) (lf 3424613) (lf 8191291225207982391364) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 126450683035676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 1144026463994593356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735087) (lf 5534689831825006821388) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707979) (lf 8926461980) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 6862972516317008347180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653084887) (lf 9372081014206750490710) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549845) (lf 999887087736700942) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597579) (lf 3195149) (lf 140748227035162) (lf 1597579)) (node (lf 11611218085) (lf 8926265434) (lf 11611218085) (lf 11611218085)) (node (lf 1613893) (lf 954858784554647598) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 1022425977131155478) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 6936768496512700645414) (lf 81000833945388945089052676)) (node (lf 90673421238057828838834188) (lf 138546787041308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 927853687049044106) (lf 918836585008037946) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15638241449) (lf 140752723509296) (lf 15638241449) (lf 15638241449))) (node (node (lf 10182728842672787832836) (lf 3539315) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466419) (lf 139646433427484) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 8486466157483194499150) (lf 14027432081) (lf 14027432081)) (node (lf 17248919785) (lf 828750301762093068) (lf 17248919785) (lf 17248919785))) (node (node (lf 33537050976269) (lf 918828890909671468) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 7822257251347178405932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061472918) (lf 1135033558256894048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 6936669407425293664276) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 581639) (lf 3162391) (lf 1153040262198132762) (lf 581639)) (node (lf 1035923583082487942) (lf 139646903238776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834057990211) (lf 9298194936729743179822) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510288977) (lf 1130517866014703642) (lf 6510288977) (lf 6510288977))) (node (node (lf 81605370651179753903570950) (lf 3260753) (lf 8191201142220318539824) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 112156226453532) (lf 130304812884109) (lf 130304812884109)) (node (lf 936861435992506508) (lf 102261024571450) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941675) (lf 140754334220348) (lf 1941675) (lf 1941675))) (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685090965) (lf 7822257243650597011486) (lf 12685090965) (lf 12685090965)) (node (lf 48933972369429) (lf 8412679184486756958292) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 6936804511016068513804) (lf 974965) (lf 974965))) (node (node (lf 88521357615255) (lf 963865986829303854) (lf 88521357615255) (lf 88521357615255)) (node (lf 138551150198956) (lf 9371900847131911159852) (lf 138551150198956) (lf 138551150198956)) (node (lf 119311441764505) (lf 1022401787203895308) (lf 119311441764505) (lf 119311441764505)) (node (lf 2072827) (lf 1153012774004375572) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384583) (lf 3227943) (lf 891813892027105336) (lf 1384583)) (node (lf 15637749927) (lf 918828887084204060) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 1144026463994478646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 138003608764510) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1140973581) (lf 3473755) (lf 1153025970560024632) (lf 1140973581)) (node (lf 105015240155307) (lf 963886874261880860) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 927853679867445324) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 1044959921408114758) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393367) (lf 102258473926661) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 9371900839435329765406) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 9298194957620464107604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 6493920524759159963662) (lf 2023603) (lf 2023603))) (node (node (lf 105014031999119) (lf 138546787041287) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 1144008871808598060) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107602973) (lf 140752723214348) (lf 6107602973) (lf 6107602973)) (node (lf 14093884496544365527102) (lf 828750302433181718) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548899) (lf 3326211) (lf 1153025968278323222) (lf 548899)) (node (lf 12013854883) (lf 113258758094926) (lf 12013854883) (lf 12013854883)) (node (lf 175926021652528) (lf 837765194645454894) (lf 175926021652528) (lf 175926021652528)) (node (lf 53332690001999) (lf 1022435872601735188) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11476770955) (lf 3391803) (lf 1044949473497514064) (lf 11476770955)) (node (lf 11745452171) (lf 1135002771930857500) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 8053850166) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 140752723427366) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 3424615) (lf 1153040265150922822) (lf 1812127763)) (node (lf 26941189365801) (lf 125351037239324) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412365) (lf 1135019264605683788) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958095) (lf 6936642381429482881036) (lf 1958095) (lf 1958095))) (node (node (lf 837756402512576650) (lf 138547525812252) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559979) (lf 783720901215895596) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804250415255) (lf 138546787385434) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007253) (lf 6936768483318561112078) (lf 2007253) (lf 2007253)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 1153018271965249562) (lf 7158066364012550996100)) (node (lf 1368103) (lf 138547525812314) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 963865984212058158) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579599) (lf 1022439171270885398) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 112711552835723) (lf 3293509) (lf 1153022670817132582) (lf 112711552835723)) (node (lf 103915460059301) (lf 954865381221548060) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 927843784262795322) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007725) (lf 1022424879901212728) (lf 1007725) (lf 1007725))) (node (node (lf 10268876947) (lf 3424633) (lf 10268876947) (lf 10268876947)) (node (lf 1532083) (lf 774706003769131038) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 113256140849230) (lf 6107603027) (lf 6107603027)) (node (lf 17248919729) (lf 891800696545394700) (lf 17248919729) (lf 17248919729))) (node (node (lf 10478020865789331144716) (lf 94566926254124) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107771) (lf 8412553061706957799468) (lf 8389107771) (lf 8389107771)) (node (lf 66526426882133) (lf 1144052852273938528) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 792721505279934484) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1630343) (lf 3293463) (lf 855775199403425830) (lf 1630343)) (node (lf 3288670247) (lf 86865042718748) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 124805711134758) (lf 1876195) (lf 1876195))) (node (node (lf 113810124972175) (lf 3408215) (lf 1153025970023153712) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 112158239719452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027648652) (lf 1144016568389943354) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958059) (lf 1022439173955239998) (lf 1958059) (lf 1958059))) (node (node (lf 963853893275631750) (lf 3441023) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12684927125) (lf 9297996769550045495326) (lf 12684927125) (lf 12684927125)) (node (lf 5704818709) (lf 1026937269984641108) (lf 5704818709) (lf 5704818709)) (node (lf 974899) (lf 1153024868095590412) (lf 974899) (lf 974899))) (node (node (lf 88521357582479) (lf 1144009971790233646) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 963864886311043116) (lf 4228341791) (lf 4228341791)) (node (lf 977398781112287384) (lf 1022408384273760268) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 14020088513050675347516) (lf 6936804515414115024916) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384581) (lf 3391789) (lf 140749837697080) (lf 1384581)) (node (lf 12416589993) (lf 94564442800156) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 116554273030198) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 1022408385884373028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3195229) (lf 1153029269363392572) (lf 5435957261)) (node (lf 131403519221927) (lf 1035944469373550620) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606508239) (lf 954875277631717452) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941677) (lf 1044959922079203408) (lf 1941677) (lf 1941677))) (node (node (lf 14563877013) (lf 112159246352412) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 86867861782558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 9372081013107238862932) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859795) (lf 720658413281001486) (lf 1859795) (lf 1859795))) (node (node (lf 7010483411371519295630) (lf 139647037456438) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105015911243935) (lf 9298194935630231552044) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510256205) (lf 1022418280012775438) (lf 6510256205) (lf 6510256205)) (node (lf 141304358887647) (lf 972865490509299734) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 792721505682587674) (lf 1335429)) (node (lf 55528357404707) (lf 116557158760532) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033746499) (lf 918829987535618094) (lf 5033746499) (lf 5033746499)) (node (lf 53332689936415) (lf 1022401787874983958) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 13624270987) (lf 3522875) (lf 140751985180760) (lf 13624270987)) (node (lf 1417261) (lf 113254932594716) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1144039658134208566) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738633) (lf 855780692867924016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 139646433230876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502292496) (lf 1135019264605880396) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911023) (lf 720658413146783756) (lf 16040911023) (lf 16040911023))) (node (node (lf 102264984453258) (lf 954849991347306526) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 94564040228908) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804653068487) (lf 1135033558256894042) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 7969849201842958352398) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 565253) (lf 3293455) (lf 8191183115727181119514) (lf 565253)) (node (lf 88859811120682653817520134) (lf 139647037456480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 95665565417518) (lf 125907840344261) (lf 125907840344261)) (node (lf 139652943757518) (lf 137999447965722) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 7527046280383705464964) (lf 3227975) (lf 1153025969352065062) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1026922976333217820) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 9298113878533520130106) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 1022439173552586808) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 783713203023888414) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 1144027563506221134) (lf 14430150867) (lf 14430150867)) (node (lf 15638077617) (lf 1044923083876270092) (lf 15638077617) (lf 15638077617))) (node (node (lf 52228882915351) (lf 1135001673023848492) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094009373) (lf 9371783753541599313964) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 1144039658134372452) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164280) (lf 891800697082265620) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598033) (lf 3277083) (lf 882802294725836848) (lf 598033)) (node (lf 3825541157) (lf 86867458637852) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 102261024309302) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 138001327063100) (lf 1876069) (lf 1876069))) (node (node (lf 113811198697611) (lf 3178841) (lf 8191327243009885143088) (lf 113811198697611)) (node (lf 34637904994343) (lf 963883575726948380) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1135009369001033786) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 1022431477776384068) (lf 2056363) (lf 2056363))) (node (node (lf 1677910037) (lf 86870478536732) (lf 1677910037) (lf 1677910037)) (node (lf 1098981675520901268) (lf 9298077834343338311710) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 117112149942421) (lf 1144030862041104468) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 8191237151226128269324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326799) (lf 113258623778870) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341879) (lf 1026915279752085548) (lf 8523341879) (lf 8523341879)) (node (lf 6376087579) (lf 1022421578413490188) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345131196) (lf 7010609506107596963860) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1646737) (lf 3457327) (lf 999902482107449404) (lf 1646737)) (node (lf 1400875) (lf 1135001672419213340) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 117654187327542) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 1022435873675477028) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3277151) (lf 1153035866433257532) (lf 11879456911)) (node (lf 105015105904807) (lf 117653784674332) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 9298113888429124780108) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 1044959923018727518) (lf 16980484301) (lf 16980484301))) (node (node (lf 7969822190145161576596) (lf 8926216220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136297) (lf 1026907583170740254) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232641372183) (lf 1144031961552732246) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 7010456380421731205134) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843072142) (lf 102263507648570) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015844126878) (lf 9372080991117006307372) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510190621) (lf 1022431474152505358) (lf 6510190621) (lf 6510190621)) (node (lf 140204310257855) (lf 7674593214670058078230) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 891800697484918810) (lf 1335431)) (node (lf 11342749859) (lf 116557159006292) (lf 11342749859) (lf 11342749859)) (node (lf 13624729795) (lf 927837186790375470) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938719) (lf 1022418280549646358) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1155085) (lf 3440961) (lf 1153018272636338212) (lf 1155085)) (node (lf 33538393350157) (lf 6442893340) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 138546787582006) (lf 13758980291) (lf 13758980291)) (node (lf 15638257893) (lf 1022431476434206768) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 11879702673) (lf 126451891093532) (lf 11879702673) (lf 11879702673)) (node (lf 114912858316945) (lf 954876377143345230) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040927409) (lf 8191048000041778364428) (lf 16040927409) (lf 16040927409))) (node (node (lf 1946378261) (lf 1134993976576671774) (lf 1946378261) (lf 1946378261)) (node (lf 9224227824150620029098) (lf 1135001672419295276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061571270) (lf 125352379449440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 1153043559927758862) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1613957) (lf 3227925) (lf 7674701303260138422298) (lf 1613957)) (node (lf 127005338427555) (lf 1135033558995271782) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 1135002771931267118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144036915261587614) (lf 1130507970409906202) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 25840603766799) (lf 3457359) (lf 7231970450385677025328) (lf 25840603766799)) (node (lf 130304007577741) (lf 1144016568389681180) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8412679170193105797178) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 1130507972691607612) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685041829) (lf 86867861487646) (lf 12685041829) (lf 12685041829)) (node (lf 14430134419) (lf 1144027563506270286) (lf 14430134419) (lf 14430134419)) (node (lf 1071986469257216176) (lf 7010510422517748121612) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 34636696838159) (lf 837765197128482862) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107373) (lf 9298077842039919706156) (lf 12685107373) (lf 12685107373)) (node (lf 103972048106303450790821912) (lf 9372081023002843512934) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1024123) (lf 1044923084413141012) (lf 1024123) (lf 1024123)))) (node (node (node (lf 79791760605869320014184452) (lf 3260709) (lf 999895885037682736) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 1144001175226662940) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 112156629106742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132933) (lf 124807858618438) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7600842263877932630150) (lf 3342681) (lf 7010609525898806263864) (lf 7600842263877932630150)) (node (lf 91276186993368266130636814) (lf 1035941170838618140) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 1144016568390189114) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693645) (lf 140752723673156) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893717) (lf 95666571690012) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 7896161313535881281566) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 1135023662652194900) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007219) (lf 1153040261258608652) (lf 2007219) (lf 2007219))) (node (node (lf 122606218076311) (lf 125353251864630) (lf 122606218076311) (lf 122606218076311)) (node (lf 34638576148527) (lf 1144008871808548908) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389402715) (lf 1022431474018287628) (lf 8389402715) (lf 8389402715)) (node (lf 2089087) (lf 1153025968144105492) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7379454317793767374980) (lf 3408183) (lf 999903581619077182) (lf 7379454317793767374980)) (node (lf 3020251147) (lf 918829986595848220) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 6443188278) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 1022420480646676518) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940557) (lf 3490145) (lf 1153049060572987452) (lf 14026940557)) (node (lf 131404458745999) (lf 1135024762163740700) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 112156629221452) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735143) (lf 6124958620587021942796) (lf 8523735143) (lf 8523735143))) (node (node (lf 50031738724379) (lf 125353251864604) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1144001175227203614) (lf 1531963) (lf 1531963)) (node (lf 122610110882003) (lf 1135024762163822678) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 855771899660582926) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805821592) (lf 1144016568860000314) (lf 10805821592) (lf 10805821592)) (node (lf 139650795946142) (lf 95663551856686) (lf 139650795946142) (lf 139650795946142)) (node (lf 8389304349) (lf 1022399588717477908) (lf 8389304349) (lf 8389304349)) (node (lf 9445881521099733975230) (lf 6936804516513626652694) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p38316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a260cd8e34a23f447c205528785024832942c2ab0db54a0e7e08f390336409a8ccc70b0e7925263e79199129122fe48f88bea5030f6c1e889bea4ff18743f0527d9e52066c80d527b928e228c20451cb8f7e472c3e752798b021dd293bc27d0756483293ac039007a0c6c14182cca4e71b3c3a0527190ee224a8a1d1430ead49be1268e8ca4a3494402f526d85d20bc41d3526b80be494405652698e1a1ff2933c70b0d0d499631991eca4c744fc44d4909923e2422417c041126e20bc06352618f921f2c17883fca4bf1bfc338525d8f921f2c17883f8903b24a440e805ea46348c402f525b8efe1b74325835906ae08541d4865d0f9e241e4838931128149661758242a4af235c423c937108d48e60b89238924724fc4918756a4ab135c2ba8a0aa4a7236441ec93910794946413881aa49f177c2f485e519dd4936085813ca4973be43e4924b1a5b493430386090c1634b2926d24d1a7e186c6c0524d8c3a1884691524b8f92492c6c886279a5e189c6b8524b8f92491c924cd770c1e34da923c6110c2a348267bd24719ee343c2f18d5e99ef176c2ee8cf6a48f363c68285ef1aa949160b4814aa48736bc6c7861d1afd22064988880924b24c4492875691b724a446d5241926e20ba91fc79b0dfe16942d18605088a1fa4487867091a71e842bc88d30ce148f646188279272209a91dc1732473040403f5237820601fa91ac5e5160948ce2e1881f80be207c46e5231903a24a4462522f8f960f1a916c049061548ae07c807e832b05d403f4193832a008c0c9522985760f1a913c27d07660e22912c31b24471c44183522182b205842bd456b8712225c2ec45638ac61d742b5521f884210642b0521d866e0cd48dc51c18f921c6c8e04897912e2294475521b8f921e9c38987fca4331f141f188fea3371f1c8cd52178202080a8f7d1ef0ff9234649888d0a42b041403f5213914a225a908c8831223247c488519d8f8a0f8c8ce4949929222343f1c7c10fc61d3c1c2520fa27e24ea906c7c507964672905c1cd03fd467e326919ea4131e6c37f87e0a40f112433852058a3a1412901c3b924030c4420651ff893a13128fec48b00fd214e49b8852a3f7207c02f51f9892201fa445c8f9111547de298857aa3eb1f2c1f88800a3e719fc3544817902e21b28f8c6ed0e7547be3b3839e92371c443a046bf92361afa8f6c70d0ff547ae3888302a3d31ea43fd493d8f7e1e743f24811902224f28f3c28d0db5479624e91e381b2141a8f0c43b0989477e3af87730ac923864a588e08fcf1f043f351dd80ee476e03d81fca3b31c3440051d7927a24fc44e48ff8f3e1f92409c81311fd475608c81528b9b1e1c2b245c98b9201ec2e651d38a7214ec01751d18f960fcc40145a784e20c922d0c5a70eca16828e7c7070f821e7c1f587e2a39b1294251802ea39721e48e4c7c10f361bfc3f146758c9a19d28e3c6510e2a11743d5868ca38b12748d651c3900a1ff28e0c3f10ff946fe13382610ccd46f632886550485245e40b89170d7d23a640988e8a37724fc47151b98942127c01751b78eea46d604d8423024200ba487c90f129d46ce3298655005d46c63ce86270fc146be0c5818d005d46b637d9172a3571f043f151a98c9e1e143788666a34f036414683ef060d4696146830690f346644a44815902a21e28d1c40706d1243e498890ea3430a04170491992321afa8cfc4490ce9234e488891f11a5467619483848fc31f043f0519b8f0e1f528ccc94b127521de48f8876a32f090438b8244a32b01341208717229d207e48e881e86bb106423042ef809a19e4177824286a70d4c3af835ca32704041025191809a098c1758240816700e415d80b2a31f045c08a8774a31b0cbc1cf518b8e2202ec05986ed01220a3c36d51898afe161c3ba51878242154c2a05185807605b403f51678cfe12148b346818ca21a0436d5183841208b48c0c78d06ad45fe104822ca2fb0d5c1a9878d04da1aa28bdc3570f1e198422051798c9e194c21f51779cbe11b473044f589ea107c22f42f785ee0e741068294a23344648ba846508c613a420c84c4a2eb11fc24084c4a23313d488c51738f960a1c36d517182ea12448b5516f8e2a127436d516d80720b1426080b6a2cf01348b3516b809a099403f516987ee1c6c1fd5167848a00b423145918b2e16443ba51658fe60fec1ff839d0e2e0c128b1c04f090a01fa8b0c7cb07f5457e32887c90f4e1dd28aec2c122a5456e8a980b522b31bec16551578722063a8aac0fb03f5454e01c80b290bb24e442e514b809a452a8a7c261229d45460b88202a29f01341048244a29b0bac8a4514b848a005c03f5149809a098c12340018016000c000805f08962064459c9371165451e247807ea28b24ec40b888d12420e1435d87568d5b1ab43588757070a450e49289311121450638e850aa27f252c44651298dce44a289ec32f06b544ee0f982f103e119963278664a273212c4948832a26f255489ac40d11472054451513383060e32898c431005d44be115912d8c9e10ec335512b929a223e49f888ea253028c15347dd8f8e1f72893c82f126e2302892c6bf129a246649f8918a2471de437187cea2430c4438383db08121f8c88fc89b223b252c4a4511b8f0e1f72100c3b701463ca20ffc1ff00e6080288cc41f08cd445e140827d171d) (ReplayFast.packedGroup 6 0x1b6a98fc16502954c7611586f50cd54c6e03985d2a6330f043ee531787564c5613e8388a6271c7436d5311850e0e7a987c32f0ee94c3614683fea46348c428a530b812a038a984c28723194c1e148829323a54c160479152a5f31e4c97c530384420b2a980c45d0a014bfe3d387130ff54bf637283b90f9d4bee13b838ca5f30f743f252f79212196a977c6850d161b0438b91bf25de090297ac5ab0f694bce43c87cea5e31c5c34252ef8412199a976c41908bd4bae3e7920f070d4ba638987a70906124434252e78a6e1582972c43f0ac14b8e0a5802301c54b861338240a5bf10a4458805ea5bb1dec32d48cd919a24aa21bc6f3086e199296dc09301b54b66408892ca5af09ac1be52d582324b4e0b3814aa5a305d42e852cf8ef61a443db52cd903621ac11952cb860e0c241458244a5930a341cf509ba136425c3d9906ea58f08ac1aa52c5887615828f0c6f323c14b0e04980dca57f1c6c8f4526d8de61e2c21d8664a4d703e407052658e3247a292fc6f70fa9496e08181fca4b316142e8524d8dee132a91fc7850de21f5291cc1190295489e07a807ea40f16cc3da51ef8e321fea8e1c0f701c1462e13c86be8a071b3428151878832118a882c3ff2209460e3e0923ea2cb07948b2517b83ca06428adc03124d544ce3df925a8ad71f142b55121807e45ea88cc049257d234e32688d2929700e48c5493f807a460a357c03922b51ab635786ac92731f0489049378f42481a498c7c923dd24be027911892531f1489946738c9a19ca493c7cb24d92486021924c923f193492f491d8f92499248ac04d24b1242e1379238920b1f1491349018f92470a47fc7c111fd15fe2bf918687131f141c4465b8c96196a093c033024d19c63268670843700d410d421d806a087210cc035043110a601b8428885700dc21540a9806202a2055c0310155029601880a4814f00c405340ad806202b209fc043027d04f6021813c8283010c0a0413b808604ea095c0330255031602080c48193010406440c78082031a066c0410199032e02080ca846b011411a4237808a08da119c045046504b6019812c885b00dc2164239808a08e2094c03302511136023844c889f011c227444b808e112a228c04708a11f963e087e490df24fc43748fb927e2412410c94b104123364a5890a918f252c466487d929621f2406c91d101922b648e88ac90d32474434485f923a217a415c91d105520d648e88349173247446348b7923a22e2455c9291155219e4948866909724a4425483f925220fa452c929116d2216452888491ab240446a48cb9202232a42cc90110b11afe48f86be91f324c44974899913223ea479c89911e522c644c88b091bf226446f48c99132232245ec899117923be47c891490f723e443d486b91f221aa430c8f910c1202e49c880a915324e44774863927222a2404c9371011208e49b88628eaf249c3ab482192421d5a02fc82300bd206e410805e9033206c02f480f9032017a008c80f0021203640680109017202c00848e3929a24fc47185d8870b1f141c2438d8f8a0e321c3c7c5070d0e2e3e2838aa2471efc89147e98f821fa22ecc7c30bb11976325865c89c7013c27152938dde4a4a922c04b248949a63e49268a4cf1944933529b8a3a4a6a94ac6ed252948961419224a3b31f248ec51ed8f9247b28fac71b23e947a63e491e885df098c177519584c246528cbc04d232d02ce07e80b2a2371f1c88d51bf8c9e46fa1aec04f06b9469e38e91a6a3ab012c8ea51b18e0a46c28c6c7cb231913d602784f4a2ff09848bf42f781320bda8b3c26722cd45b607f916ca58302348ae4241809a0902121c04d048509160268244849301341244463809e118a233c04f08cd1186027846088bf013c22f4465809e11923ffc7c90ffd1ff63e487fc90031f2440047fb8f921fea401c7c91005091e0268246845b00f411643a78f960e9a3ecc7c70fb102e601c80b8816b00e405a42138caa084a212c653084904d601d813481bf012406f40e38092038a346c6510d190536025814c829f012c0a741538096054a0a8c04b02a1038602480e081b7012406d40dd8092037205bc039016d02ee01c80ba8297012c0a546678c9e199a334c64f0cd11a2e328868a8d13194434446878ca21a1a342c6510d0910fe01f843e887b00fc21e4443807e110a220c03f08810e7e3e5839e87431f2c1d043a38f960e8a1d2c7cb074919ae327866a8fb71f1c3ed47d78f8e1f5a3eac7c70fa94aae02492aaa54f1efc95352758dde49d28dec04d237945e601f91789e770a7c14d8f3a9013202400852bf81b64af604a92bb812e1b6a95cc05f024e20f440d52b788c6194c2108774a56b1dd409192aea5671b4c14982910eea4ac629e853f005d4abe36986d1013a46ca956d0a721720d8c7fd46738dfe19ca955c0f909ce4aaa271c4e3083e1182955c09701b94aa6024804d06094a9e3e187c519994a9602785a0a5270c8c94952a19f320b6485b529fa5424a7a951c5370acd4a8630a860b1a694a7e69e86211b1d4a760b98204a5371c3c24e8506a5333cac0d48fb4a52f006c00e8190a52b1c3c28e8740a5271c3c2918740a51f193438187a3251d4a46140894987ce2522947c2310ce52526383888d8f7e252240bc81711194a363bf86dd0f9f1efc3e74871923e21c2945ce011b92)) (q (ReplayFast.packedGroup 6 0x12748b08501090a013c283845327761b6c04a82fb17361aa46218d7909961314079918717d24f526c2cd851ab6177c6a84d858be217946c54d798fda0fe2621c04f093a4eec1cc93d30f1a1fb495992b697371c3c28e849d22c2141c37684530db614048c8873f090a09cc347804f08ba116434f84cb173613125f4c28522a52f365d683b919ad2ebe3cb85b30c0e15e25cfc78f23a6159a5cdc09505f603cc06d9185013e1bb49dd842708822e6c403911b0566454a5cdc2fb012a09dc1e48371100a0fcc3c785650a561dcc8e9820b050a0d6c1d48b9b173e2fcc6da8c4b0dc24e825cfcbaf173e1dec6c28c431b42364c5f483110b66181c86b4b9f8f6e24d45cf88a318864cc45f44baf8f321e5c63e4b9f926624b4484888f0cb61b845da920d173d2086410892a97374a9c6bc8bcd0ef21ef4496888f10224a3497e8b9b241a2eba6bccd79179b4d245e693b9191e367c3d28329241a192c3bf9142979b30c45e78bcd27430c449d053b9a7724efe2ef8bdaa7731b949d08311276f177c61b53a1854a4e84204534999aa4bde2ef8cca9af31de46bc93490f2e16cc3db8cd112661b7497b5349979a32fc3e78907920e196a6bcc7791af216cc5e687cf128224ec47c913f0f6e49763a783849af31de46bc87970f6e24b44478811070a4a341948c8a9af31de45e58c771af24bf43cc83290c964d228c8c70f0a3a12748b085070a02114c376873504de03dc9de925d0db60a149e591910fda1a1c9e2525d8e1e147424e916124ba141a8b0c51d0e1e1bb48b0873f04de1fcc229849d06fa01cc9e587c7100d458624e86ed0a3a1c3c13991610a0a12149df851d093a1c3c8b08505090a013c3f984530dda4eec22c869f100e1f1c9e086db099613143ee808f08820e3c1a3856523a60a2c1fc4517810e031a288c51100ae145a8b0c1ed0fe6114c376849d0e1e4582229c49d0dda1474328864f27ca1d8c3b486510caa1d6c28e86ed093a4eec387873f08a64ee402480f705e207b406a81e70a024f549ef93b6a7731c3c28e86ed0e7e114c328826f0ec612749dc850488a7127426593eb08a609bc24e85070fe6195432793c7100e1dc43ad83fb06fa0f049f6c16d06b5114e3b187690ca2127427d80f705e2114c06d9187011613229f5c49d0a0a140417887f307fd4fa67718e8b0cde3bca9f2c2730d52122c2625161a2c24f929f3c54b02514f960f687f30db60bec1ff526181ee0bc493091188d3b206c477869ca7c701ec03e837ca7c336b43488da2a77f4efc35453d180ea4f429efc6ed0a3a1c3c3f693df278a1cfa9efd187009e09cc24286a90f1a4adc19d866aa7bb1e543bc87b7126624b448888110ce21aac3e753db82ce0df29ecd3d917e60ebc5d953d987720eac66e53d5a562168a487c79b2392243c48f53d3893a4efc283864f009e4eec1be878d00e6059c0b693d308ae4f543b387730b454f569ea87610eca1b6c04a82fb22320fe40f0829127af048c01753d58b461dac36d82fb25660fe29e9c78d230e118c264866b004e08ac8a953bf8c9e12743f988070f8e1e1436d93bf0c6216441cc83faa7a301cc1be53c584de12743e487f30fda141c17893bd08a6461c26482ad01161b6c06d93b9a7724f0e03d837ca30f11fc8c3445384de013c24e93bb08ae114c03f81670b461d743b9876f0a6e4f0c9e2844109914f3e3cd91c9259e4f3647c894ea7971b6c17383f922e60c929e4c20704314f1e15b822ca78b164436d8507055a4ef29e1c04f0c9e199c2c886db0eea082c283809525614f063c38785088213129dfd18709894ef617880f706492f3636e86e517994eee01f803909914ede137804f093a0fe41ff87cb276e4ee436d91ad07320e3c1ce8325256e01ac9b453b98ca61dbc23186310a0e079c2d153b784de013c038807708fe0c942649173050e0efc19780af056e46cc1ad81130749440e88190eb080a43629dac32f27670e9498683a0a44f489c18353b181f602ea9d7c16502a14eb609393ab907a21229d4c7150db54e9e0468190a74b024c0c853a383663dfa9d0c86f11394e7e12c91faa73b0fc414691c10ece0e9a9cdc3a107461d9c36787fca73320ac4205393a3f64e4a9cbc7930fc94e560908541004e06429c9c8dd0b7d4e4691e80a8a71f04640a6538d84560d629c5c1ff0326409a9c4c78f0ee94e1e0398134a70b1c543d5845d0d090fb61f688fea7071af41c653818e0e1f9a9bfc283059d4df61418306a6f70a0c36d53798e360fc4401537784560d6a9bac5910a094dce1979371a56646329b7c3750f714db61ca8774a6d7473436d52c78f1a4b1a9b4d2b307494d9e3d58774a6031c5498053658f1a19929b1c68f251d4d86045802ea6bf058c0a5535d865e0e929adc22b0ccd4d6611882e0a6af243c94753558f561a1a9a9c7a304624a3c908d21106d14d4619783a0a3171c248c5534f85260e8a897c78b225d4d3647c87b8a697054c8ea811b07414d26410893aa68f01f403c85d2a68b04e43d291f6a6870ca41c3534182d2054299fc0fb09914cf6379822ca677127431c533984ca091a99bc075236f01e40fe47f18fe21fb48db9172a66b01dc10153338f1611fc21f533186221022997c5370ac94cb63c78356a65705c41be5329885e1582993c17b070d4c961978356a6470e440c953218586) (q (ReplayFast.packedGroup 6 0xdc01a8e72aa0f11ec23b8ed6a79b4f348e453e5aa0e2c4a6a5c83d27c92b2e56686911595351e6a38d4aaa3b00cc01b8e08aa37006c03180b4aa3305b4a8bc26f06f9545604580dea9e7120ca79551382ea120c2e95511909a04f26ffce0b0aea37faa87c08b1bd554363ad87d499eb0594679c1d103f533c667a8cf30d2233c2a85c13d24ae16f2a84c0e723f545e62439178aa0f193c3288b110d222c3aa82c0230169540e2768460aa03196472e54ff808e010c7134e0f8ede1d6c2b04d498a9e383a577caef0d222bb26a3c64f0ca235243488d46a9fb1d8c3b786510ca616942d184e908c13bd677d8ef50f663aeaa7dc4910d5153e60678506a9ef194432a8244a9d353a473154f59dbe153477a51798c9e194c22094bd22f153ce32886530b0a118a4afc95d12be01faa78c487087d53be19082730e7953b61b18e18a9d7178464254e98c8e3982a6ac03b29a9539e02f88b108590e1e4a6888f070d53961028e68a9b70f44a6d54e39ce2196475754e182ea01fc137826b0599537e07f85288c4f1f7c6968626a9bb0c6c1fc4e2f9dca3bc42ba8e2ea9b70f5c62b54d986361cf2a6bc17d198d535608994d3811a46caa0bd4170409534603a8204a99f20148f654cd8f0a1f72a65c3cb24ee5326931840ca6b71e349ad54c78c3a182c65e4cbb9976184466351f3890a47ca40fc81f0b79531636086c7060d47ce13391f2a9871064220459d915a23722cac5950b3a1dd2a60c265048952fe0888163029d52f63c3925ea97703f48a954b985ba429a345c26304e21a2a5d7c531175d52de19a8291073d52d634692e10d0952ce37d82d0a96303f408284c8a67f040c99f54af8dda52b629394ab81f6132aa54c0f525b5529e39887250db55296080929ca94714c42ec534d87ae23fc1ba934d129d528624e851d2601527e375949d87825002a4dc1e50c79526632887ab2711215e41a8856a92f1baca4ac3c10fb54e2629b9388a9274bcc3f05491950e2a242ef8a8f0dd6176c541948d8782446a3a2c8051512523454347438e8a1b043a149378c9a24daa47c7190c6a4742a46c5df151d522e22e9385290a16a4346924504ce00a41205489a0b641ec2029068a90f059c0a8548588ba1eac2cf527f8f3a49fa26fc49509bd520e04683a2a2df19448b75481884e196aa3fd21312aa46aa896c78b225951f640287d6919b09a419246718f6a2334338547b8666463c1ad54798dd61f6aa3bd1ab0d6e0e12a3ac1210a8151b637587d495171a7c385873a922f1c348f4486d922e21b2530d3cd23551dde544946d0eee1bc4545877b1519234e22488d28eef2984548877728e720143ea547186ea0f2c93b92630811298653085dd150d51b6a368a8e94c329fca388a61150551c63be8a8c94c31ddca368a8f0dee2a343bd8a61225a2a2aa36c77915194c66347926c94c31ddc3bc877b151e2a2c378822b14c251b498c8a7ca8df0f5c53d546d84fa0f44543877d15061d2c3a3860b0fca2534447838507520ebc547911b0df20eac530512f8df644baa35c76706a951a621d86f30cd60d3c2b4546784561bd416554658a6e174247dc8fb1259518e0b9925aa8c344748d5545f85a60b3c1108289005d2fee60483e317f54d6e37a935aa6e71f2c9b9436f922622141b7545d834606cc9dc53d58052008c0a293d4a8b7463ca225459829e515e08e811b0ee9515604580f322a602d48fe80db28a7127438e937aa8a322f441c544f81d6029c41488a509ae112aa26d441101d512e2a684cf821604aa263c4cf0d8a131aa24c33505220e92a23c46b082a04a4a0a8428a88b05ac09a51f984e647e2a21c66f046951064238823027608cc0d882d501b550fe01880ef101d50f624584e70db6197e32f84bd087d50ee33d858b08c550e636386d9099550de0148025032d47e600f801702ea47e2a1ac6e90d5150ce3c6866aa86322f442845098a9a105421445038a06142243dc71310050c5e40d887b062d50be1ed83cd07a6316aa16c429116220b2a15c07d00f21742a14c13b001a08caa13c171040950962428464a8471d643b28564a84305cca09941f80ee0812a0ec71b07ea2002a0dc6c10d9a132aa0cc64521a94dee37d937aa02715dc809541782d61592a0ac8b11089504e0b985d0a82344fca07c89b081550360ba837c905f021c417540b8c864352a04c0fb2539501e238881ca80b1b1436c82caa8071be4a00c7890fb9130625c84c10db54ffe12b8035008605648fd455982be042c2ba813e8aa7154c2ac8774a7fb13b406f53fb823e02341ca8196a7f317ac5aa53f7907e20ca9fac66308814fce08f8774a7e3042c094435186a2463a9f7c26104814fae2ad8134a7cb049c00380a4a7bf19ec35453d38ada172a9e5c11302694e669cc8128a78b04340cd8128a783023405a53bb813206429dcc083018e029c4138830a753049c9d5813ca743020c064534980e6174242ac10f031204f44258854a54f19842ac8440a3fb022c07980dc8fc7447489f87e2a323227444d888f223a1f8a3a9c7c50e9a1afc44989510fc51d363a6875322c346ac86bd12b070936d604780ff0169367e8e693a89af309ac1164c438bd217b45644be9820245425cdc03f23f9114e387851d093a458428384530f961f241fc80d907f5114e28e870f0dda464439f827327b6) (ReplayFast.packedGroup 6 0x45f68be90c4a86301ccab681031e8212bc861517d9d2a3a4c1a590c127be42fc2428fc902ae010c09b803300b20424199944b10762104423882323f60394a18917d06ae19b433f875d214e4ab4091813f027608e42b981b1017e576c8635431802a0394af29162973f008c00e801500522e7a9efc4850046007400a802900564fd433191d306661e3c9ef877486973f24011801d002a00a401595d906964314a1890bf27ea474c3c78564ab8703bc861543182ae4f4e0198415289603062ba804300b20424011883b108222cc42391fb0896558c07284d1018244860d895c286975764ae38fc902ae010c01980591d263a542489121217e1054afc880f27a622ccaf88333069645f43369431089d4f4e32b841502ae010c09b803300b200a4407805f116622c421585432bf64f4c122837d25594f4e248866d27a6113aafdc13702ea4ab434f8244abb311bc23590c5224242faae3cfc902ae010c01980592bb243142489121217e1054afc805f1162571c32b854f085557e600e801501ca01fcafbc17320a957d686187332195571e1998fc92bb2431489090bf082a12440ab81091d263a54af8834b22fa19b49b394318ada17229b3c13f2862113a1a5c3330922008c00e80150052571c1a586a925624d9aaf8c33309223a543c783572ba652643545121892200ac9fa83332be24482aecc157021200ac2ac8849107a576485f93f52bc3150c09555d98ab2212441e893f82ae512a1a8c15700860164011848f0916430c85f943f2ace3d0202cc93f1ff6578485c825f2192016424284910916430486290bf06a257647e44351abc242e412f90c904ae427412890a7049600a47498e9506a10166af090b904be432412b909d04a2429c12580291d263a5402c8351abd60d42af9d13902754cb60b9956c80b300acaf090b904ae427412f90c9265a4fd485f8fc904a2429c49f8ffb00ba0164084833322fa19b433f90c1082a576486285c90ada113c45a883d0a9e04aa996d5e106664cb233cc6790e22090aaf8c48b00563a54ae992a706660d6ca4c95ef8cc61aa2aecc41500ba0164aec944b0a9a195c42088ad085557b63368244abd719f412255d98aea017402c944b0a9a20ec4208845116622b446f95d90b7957a60e49454abcf1ba433255e582e24152af1c67f0489578612595dfa6564152aeec241214d576eaa88f8eabb3017412584150896113c214866d0a1e1aa424790c2ab6b066cada55d789161102aeac48508c5574e0ba95d189221742ae7d5cb1e81571e0ba84910b9d24fe49f95c6ab9b007400a8487246d572e25495c981f602d249fc93f2723059482a493f84be4324125802904a2429c122867f218200ac12b909d1d263a5433e94570f1e4fd485f84150cda09041b88111023624fc33c8fc900ba01640849391218a1534095883b1166113c2b6857102a2431c0f581e926f94e460158257213a097c8648e931d2a092c0148251214e091433e94570f1e4fd485f83710222046c49f82970cfe4304248939120a9571eae390b8a723007400a807f2ada03d40818f411f1e430c26b9390ab8f059c125837cab8b03ec8a955c381ba3e3aae0c0b51e81047608e833aab7f091485355bd8a86153421e90beab7712fc29455b98912172aadbc0ef095e029aadac085014d56ce3d4862f24c956c6236844aab5f09cc03f55ad82e6553e07a8202aa43055caa79520a71f071c9c755ab8106039c06355a98906117aad3c119029d569604580f30169568e2bb844aab4347f41f79514ab3f1c64400559d891a1742a03c047280d566e00a801d00fd5666009801b00fd565e8c7813486770d2c19d8774aae7077cab94d4b904e352aacac48d020614a2ac9c41b087d5646023841525bd563e13986a8ab1b04840cb558b811e024436d55738b1255caac4c663087d4fd624593f4ab0f0b74062558589ae031aac1c1b305b20312ac0c1b30a2d54de0199536aaff00cc0af84792a6d55f60e79454aaf71054337844caaf3078496d53eb82264faaabbc083095e02a2abac7870fb155ce0b4938eaae303cc8a9556f8a6e16a2ab6c03901f601fa9c8c47301d612bc04193910a2955ae27384f30db5500e2358415089610a443188b4a4cb1c64401524f8ef21f3a3f1c3d104fa1f8a67bc62f24c913f61e2940289ef33dc92784f70bfe17ec56344f7a49e2ba43008cec85eb13dc27e86da85d30ba417a86daaad304340cf854f288d559e2348077114e142425480b4aacb077c9c755638aea04f2ab0c10d024d557e14e80a8aabb01cc03d86ed0a51556e103886b10c208641888232aab321ac11b539f806a056c021847d273d555e09492530b79555627d845e843b0934103821caaa709cc1358666aaa313ec961554fa75604a2aa6c07300ee173aaa5c5290dda1332aa4c09505d2037aaa3c47f09f64bb28a3c105228d55161768243004a037aaa1c03708ea47eaaa0c087018954fe16582d101fa02d2a9ec0af236554ee04991b2a9a7546ca69553982ae5486085813aaa0f541c76e84731ddd49bea90926f1cf154de8fd8841025154d6079808b01b554ce04280a4aa6301eca0f552f82c6044409a552d820254ae0b58204aa5305aca93c0fb040954967298e55080e39429e1c6510c9e09cc9e186a8aa471be41e2875b0fb94fb69f6837caa4309641298e6eaa3f)))) (q (q (ReplayFast.packedGroup 6 0x3f240198059003a0054426885123f6237c072807f0cc2431c2b990550d5f05c485c87b30a9616fa330c45f09d2555432bd0c305f303ac7c7411d8056118c22f84d11ff6010c06090c90002431423e805b1f9200cc02c8109005204f409d8573218e13a4aaa90c31f1e03ac40792412b02032c81582d50482429c1b390bd22ca432a000d05500b603048648fc90066016400e801502e60d2c861847b023a3fec02182f92182000486386570cc255b403f8f4101ca03d4a1f8f8f2482135cac0920b205519860b993348caf06c40e681d720563e3c075808709ae501c41980c680030be4860811d1ff6010c06090c90696430c23d817300b63f2401980591d263a542bb84d50002122485f8415089622cc45e880f287e214407585539e8224847c781b128a9000626a85770086016400e80152ada01fc7a080e501ea50fc0008f8f24820704ac242f9823a3fec02180c121920d2c861847b02e6016c02c801d002a120cab6807f1e82039407a943f1f1e49040418237218e070426c80c6846f120c0b99258823b05cc08e82f92181047608c902b018243241a590c308f605cc02d8fc900660164084801d002a00ac023811d217e12241a8956d00fe3d040728085280e0516a9b88290a86029c254843c823b011c08c902b08f600cc02c811d1e82066c04280ef24a256da08ec1192056008cae5956880b73f240aa805b02ae057c82a8ffb218a0464815811d1e82066c0428237217e0be48608415028a430c1a5c48d23010be6241917c846f046c0158e931d2a122411b94570aa61e3422042378b1e17420a2c4af2b6e20a44558236823b3f240ab8ffb02be431482a805b02aa03048648023003a00a407d956d0906122424690c1217e430c20a811d2b96051445a8863046f153c2144145882a55ec22695ed214d047626884d509ae431c7c781e901b903067e4801d018204740af8144823b030400e811d028b43141a59054823b0304af8811d1f92016408480150a9604a441d8841104622b417c86610952051485f84750a1210b421490c10cae003c242916323e61aa4853866d046e415433cc16502e24ab2330cfc9023a57c4060854b2a0a0be602c810901ca03fcabf90c2828b04242a58129108a237caf88059003a12fc861957f08f203ac32380e51f1e16f45cd90550ada05947fd85730aea431caa390c081833f2408e95f11e821abc17c8679218a057ca188109025221043ac805900564f7c0a280c12a6e55fcaa1846f218642fc860866108be4f5628e843e8183566c862815f01de039c82a90c31f1e05940b893d501824302a18c059021211a424795c32a6d05162b68f410d5e04740848fc905f219e4862815f025220ec423875d0eb24f7cacd81451ff604fc2d280292bc6579495653df8212057c09488412be2016401580e52afe550c86190bf0cc2149c21f4679abe20164084801d002a00ac24892a7217e19e47fd81572bee01fc072953708e6571a33cc4912be20164084801d002a05a403f80e50cf254dc235917d218119e608c902b010a0054248801d02d201fc02d815d20aa42e48c0943101ea574c8618f8f0ada16348608415289d0be67e48e931d2a0be40ab815f02ba3fec86290b92bf2515a17ccf410d5e04747e48109003a005401581292bb2039407780e720aa430c7c7848f230201fc862816502e2030486084ed27be4f52060cffb1076211c0198109004600a40158e931d2a558c2ac80c103624ab420a80dd01b619e417c943d217d4f56011801d002a00ac276845f01ba075c9ea55d99f9204747a086af2bb212c4afa55d9abe2042402c953708d204a4420882b00563a4c74a80a700160214041902b1f1e0464090811f1ff61dd4aec90c52876430423695c6abb3042402c953708d204a4019802b2afe030486190c109da4f7e33d84608d5f3f2435785432bee448624885d2823b3f2408e905505a600741a586af8a9643121a5c4912659047682a8fc906960d447fd811d0d5e0b4e0d48f40818311bc06042c985921b1c16946af82ae427402c8109004600a407d91530d5e0a5c141812b1082217c9e495dc86a3007408c902b033641547a081652ad90d2e03b8469090a123c248848b2182430c86290bf02be0d447fd834b20a90d4624890c502be122c85f84852182105424790c308d201dc08480230aea0d4445988472b62558c26884d722410d2e019805900463a4c74a81192056066c7a0957d016a3e3c25495d8823b3f241a58ffb023240ac9ef819f023957660759590a7bf00ac2a193f50a9e42fa08ecfc906963fec08e95f120aa0594aec80590212008c00e801527be54dc85f80e500fe458c24790c12186511c07784a92b8104767498e9502be057486290b9023a57e62c795d2abe300a4af853df86963fec82a81652bb23f2402c8109003a3a4c74a93df1736430407280472a6d57c602380452182578c85355d986963fec7498e9508d2576486093df217e11d486295db82d245f62c685d086973a4c74a834b218212149ef90bf22fa11d423990c52b8f430c82a918182e6040cacd517d9d2a3a4c1a590c127be42fc2428fc902ae010c0198059003a00a4015917d2876571c03980e5103a20a4aed90552ada040c07a8f4121863e3cabb8297045a0ccc8c055db8046007400a80291d263a54ae992b10675571e00a95f722c5) (q (ReplayFast.packedGroup 6 0x2c542f28aea9d2b17b42f38d5e9d2711cc20a84d52b452e6e0ab93f0915b526409a46af8dd2199a330c12127e5195e25881a906a3020c1a8400180024152316c6f322590006000851180f253421a8c0e7014d0d2e15886da85a7190c2eb862c846f081c119411d898202d2000c00120a9045e2b685d0822b007400a816f091a01fa02dc48300fd01660439584800705bcae840018002045c08a801d00563a4c74a816b0006430c02d959b2ada3d0402c847b08e611e423690c9217e431486092a728761dd202cc113205604447fd80f51f1e039402c90c109ae030202cc113205604447fd81b30062010c02c810900560474862815b101e49044238517027a13442b6845e823b04447fd8113205608dc86384d9018312c4a2e405b80ee54ac0004003800205ac0888ffb0086016400e80150696040cae690c500fe42fc0ad8469091e120401b90c9218215d420a805b114e203c2a4800280b700a44598660800700040118429085612a432c909d02620d2485c80b50f663d040508af0800301640848023003a00547e480330182432402d8001218a11f408e811920560b4c82a81650006430c08195cd00fe42fc240854d2182011cac895370952066cae042f981ea566a001cfc9000243142a58002800b06e4ac24003823a04648158fc9033e047482a816505a603048648001218a11f402d8fc900b20424011801d002a54dc09480470082000c002884121823e3c41588ad01ea01fc23f90bf2b6e573c21442d3800243147e4854b01ca047400e801505f204741a8807b05a6430408e8119205603048648001218a11f402d8fc9004600a424390bf082a14447a095671166195c330c6af089d195e00090c5023a0b4c86080e50ae2431c82a81d303f9144607280e7278a41547c7883b039e037445984d109e2112c2b890c686a33a4c74a90c301de03ac82a8f412afa3e3a169c001218a3f242a5811d023240ac02d8fc902123a4c74a82d302524f141a890551e8255f4240865685f34e4403f42d3a0aa210445c802b023a0b4c86380e50002431401181652b36120486180ef01d619147a08f8f2b96073c8fe84d10a210b4e2cc8660823b03048648001218a11f402d8fc900b204240158ffb0086047416990bf0a9a54dc17c856d0ae615d486390c10cc3198424090c301de03ac82a8f411f1e19e627d81d723f90be623e85590f66577c85c42d3823a3fec06090c90002431423e805b1f920be4169905485f3010c0198059021200ac2b685730aea431c860847f08be198426884e9103a54dc86188c50b5a56f4254851285a7047406090c90002431423e805b1f92042400e82f9218211fc1698f412ada05c42a590b90f661562169c2f9218211fc08e8ffb008603048648001218a11f402d8fc900660164084802b0cf242e40b8959b01ca03d440c95371f1e209c169467988fa04243d9854b0ab304a492985be85f304747fd8001218a016c7e4810905f21564424883d27cd0be67e480c12192016c00090c51ff6010c08e82f908fa00cc02c80290d5e19e47a08b9b1f1e429c86184d701d611448b1c8bd00bd429e0118552973700a406090c90d5e04747fd8001218a11f402d8fc902122e6c8538367217a07548fe812709a220ec459845097373fec014824105fa42f41b0932b217119e601480c1219204747fd8001218a016c7e4867904822e6c07780e721863e3cae682fd02e242f41b090b89737010c23e80590212152ca9b4679823a3fec02180c121920004862847d00b63f240198059021219e4ae690c301de4ae2357c66d0cde56fa17cc47d00660164084802b00ee039407d80f5280e54dc7a08f8f10520b4eade80830952029a08ecffb008603048648001218a11f402d8fc900660164014811d218215d482a82f9217e0b4c07280fb01ea040ca03880f1e823e3c86188331166135c9d0845105aa19bcaee42f98002431406090c908fa016c9e98fc885a73f2401182f921860b4c2a9c4bf01690be602180c121920004862847d00b63f2401980590aa601ec2a5819f1736191c81581c905f2207a2a9c47d00b2152c2a9411d9ff603048648001218a11f402d8fc900b2047403b807b090211fc86190bf0a9a154c2b990c722c61abc82a5163800243147e480430182432423e805b006601648fd88412895154e02180331d263a5482a9163218e19142de881f11ae03bc07588470aa5458e02180330d5e203c4238921036207f2357ce931d2a03bc0758f411f1e075ca2a411da0aa04742b68ffb008603048648001218a11f402d8fc900660164084801d002a458c09e884d10a247ec46f80e50d5e01fa8b1c11d0ada3fec0d88b9b808603048648001218a11f402d8fc9006601640848023003a00a47498e950a9606a47a094552ada03ec7c7817122a602d485c87b30b7e235c46e884723f604fc07586792186465c12084b926f504767fd80430182432400090c508fa016c7e4803300b2008c015845f09a22e6c08e9163103a23148b290c709d2430c82a81a90c8e3d04ae58512a2cb06c400090c500b6042400e80150ae606dc0e081c3027e41548158f8f217a03d496d82fd0cf201fa8b1c1b117360004862805b0212007400a802b01ca198403f9055218e15cc0db81c1038604fc8158f8f217a19e417e92da973700ac02180c121920004862847d00b6) (ReplayFast.packedGroup 6 0xcc4b0d56918e261e9c343438d8f8a2394475892524261aec1c6568f875a2c2ab0dc2852c355a3624c856aad170dd4b44d41126855a16145823f042559ee0bd96852cf55a1e0bd818316155a06a1996810ccd5a1644e888f07115a0e1d683ab14ed4e363c6938cad03122c21e567f893a132a9bbc78d26ed59f63d59266acf70f64206567981461b9c152567780f201cc19256759f9640b40cd8f42ace74f44192567184de0c92b37c41b094d3f9e80c906d036e3f9ab36c16d279559ae143832f077e0e92b34c3bf2611599e24c85d8accb0a341d1566380ea4f6a332c78d0cc9130e25d84c30db55986ac580b490fb21f4495553faa7e0234168565f81fa02ea862d0c5074944c6819819f1fa1199637986652262199ab2ec225005d596e20d843cacb30fbcb1546698cce19a423f84190de610f2b2bcfaf033e405ab2ac7970b5e1ee2b27d64f1651594e027845b005d594607f90b8ac9f179c6ce564da0d6101482e564b813602342655649809601240fb564788461502b22c02701b9590e19a95e5074d590626384cb007e46e2b1fc7c30a5e248ab1ec37d06b144c61129130ac77244433a51e38e3a478ab1cc28d07de0e9ab1bc3dd0c4a1f92b1ac49d0dda4a6cab884caac67023405c563187560eb4535562f81360642b16c6ef0e8151ae140832904620da4170887711054c0e3ac946a99730a149814c5198a20f441e58c7298a332e41eb8c50ac570a348c65629819e140a0a6c1110299589ea43815102c60d5ab12c79f223a44fc8d586b724191d3e946893b227e44743bf86dd25d60e243a786b72355588e36e877f0cb957de3cc95f6ac4300f4037803b00da0df41a9561fa7da0d52b0ec02f009e57e2210c02d084257e2b0dc221042558663779617850e0b2ab0ad5e52891584e37589010eb21f5ab08c3af05024a34907920ca42308c4908928f8d224a3ab07c3af0f9e24ec89f83d10f3e483435b92f2ac1b0a0c37786daac17121422f43ed8f9e21e41f655e5804a00a40c854838172023ca4152f3a5e646aaad1c3ad2bc9367e3288d9ea6d31f2c9b453718f964dc28c1c64d230544963e09124a66714dc999555b84ae556a2acc15f0ab156462359590a69b1e4c9a652b38f964aca95bc04f256d51fe3cf947e8b3b11bc2ce558388fa568a896c1b322591f8e1d587e2800b03ac002502b8f2640aa060c0eb0181531e04395829977531c65d545d81ce51729afc11126bd51a63c694688e9b1acc3a655fb865257eaafcc7132bf1548623e9520ac1305740965237809648daab0c15d2ac101660758058aabf03b4aaf558581d65612abdc4772af5558e0ad9562aaef03acabb54d38072534aaa2c0f72a8953be37794eea773039c9dc560782d6496a284c46f0a11510e12994428433095c10c56058c320fb2621c5df18854b3e3ca92ceabb305a4aec455f84da157aae3c4f12b8d197e247865e89d7121427550c78782431ab01c1732b393fee2508ffa973f04c45cf55a181e656829f5c16f27d556262459588abc7099caf153c9849a4f22aa8c1e32aa124de380893695171ba454553a181ce4e829e3c269278d19ce3cd86729243055c490491d8f52247248ac2631229240638689008aff10742bf4a7da92229f2ab8c08b2ae158060b593caaa9303dcaa454c388fe530aa8ac0f32a2921ee3d3887aa63b1e3498e55ff8dee446a976c47f25d9138e24084e2a32b08248ca435d88fe0d728bfc03d22fd57f638e80d9061551fe1f1947f233957ee13e83e3070957e63d394b4a24b193489291c8a7e30ccc9f855f786ea1edaaabc15f2aad4dfe18d937e886f1a9421b55f5878a1f6aaefd5df2be73a546a655df89fa577c57555f186ea31c2aefcd4d17860edc3728d5f2bbe20146b08d5d0dc2356435886ab0f26579465a83c1219157be1eb840aabcb0f440bf947f0711577e5e186e11ab21b9491f8d5eabbb1aac3589160832b09bc0ca459d82b610542ba842b0b3a16faaecc58f029d574e491887f06d10d360b6834d2b2d573e07f80baab9b1bdc3ee55cb890213a4232455f891657ba2abc5570abe1dd2ae3c1e924d5570e021815b10394d969b2822cab8303dc06f9549257556fe00580c88cfb099c33e86a8ab7b03e427881e325854f9e086815f033e4f9aad1c25f2afb058440e55678dde1cfaa90c1610f66170aa82c0fd217153468938512a99b1b3c36c850aa927040c10254718d821b3c165544f9d2a2c0c57485f11615512e081929c8b0316042e4543f81f2037a8a3c271228d50f604d80990db550ee3c586aea863026c25344eb8cee13ac230455381fe154a9f9d1bf04894fc6198802ea7df00b411653df84124fba9e9c0f90a514e46387849d26931bb436d5333a84615942b193330b4948de0b29236a61f1ea493452b98f964c3a956c71b07ea1ff2953c3ab28e1494e198833323990ba6174925181ee44628f9c6530ca21dbc3b1859f23371204230518182d607ea8bec78f0ac14596375919aa25b560408795f2861301dc9a4430186121b3c18050c98de25332863d18d0f12431636387dca187194c3278440a18303d496150bf81f642e604691529d2b3a542ed85e10bbe2bca853cb031a9a42762ff8d8ea0571de4a494ffb815e0a2404e45fb9ff62bac2fd8ac89ff718042ff8cee9f930624429883a9e83042ca904e959d2a))) (q (ReplayFast.packedGroup 6 0x5ede1fc81f4af6b12242b457518d3e5d42bd9c13300fd5ec621385688dbf1dec36f865cabeb1be4afa57af86ea439abd6c71d26f9086e103821aaf570dd41b557a985061c4418d8302af4f484c4aa889511d214c430e87e90d6b1ad42ec57a58b461eac1ae47178f321de438b534382fe4d0a430c3750815086e4358861046a4b3c10d57a38c22182c6a18d511a3a5a5c9c257a18752503e1f18375281d5e7e2db85aeaf3b11742d4579b87c64d0cafd817f17b9577638286210fd11c5e19483e32bb91a8636286cd0e790ae63d587170d0d0aa615482b90db5115635087ab0e161154342579984ee0c34a33565d850e0c923c6c6e90f1a5972bb9c49d2ee55e5e0bf8b6eaf2b046c0a957938dde1cf2bb6c70b2ed95e461178368af1f594c346578d83c64e92bc5c1df26955e2622b8424af0f012c02481eeaf0b0facb9b55b1917a00428b1d1632b615e0e13e947eaf0308c4448888106d114b6297852d1ae15dfea2b8152aefb0c0413392caaedb1ba4bb6577b891e14a2bbcd14f060552561e0918d0d8e5252494c3a90fb51af613382468d731af435c914312510e361f0832903060e32bbbc7050fc14dce3c483c126e55dd6a1e8196ab930234ae457738e1e1474b3c94c3098945861f3870705024582bb8c0d90e3a478c36c8306aedf02f4185576d8d3e1cf2b5bc4992d6d5dae3fe87ff0e3218e2bb4c0d903ed5d9e36782ceaecb1bbc16657638dca40aa218c431084919ce3488672aec31bbc1674949876609f43728948aebf18745b54199811a0662aa2c2632a895d7607a80dcaeb71d6c327917f06a95d66b878ab5075e2c52babd0fb21fe1ecc87057558f0a199aba9c7a90ee951ce3759472aea34e146bf574f8e0a5cbab2ed6d92cb95d3619f8774ae971c34401535984f20c449ac5749a23e47222fec5fd1629125638284950ea55d1e372960eae0b475cb82414d82c60532ba2c1370b455d061ed9736ad271bfc89245e3ad265d022d7c5e30b5d5d0e3b38802ae832f941dd8a6eae7f1a7c9c2573d88ba4e143998502adcf036418045af8b5e5b9ab91c6eb0fb95c6e3148d70a8031baca00571184de4caab87c3bb075a335a5e6d72317995b9607d9426ad270ee41db8b148b5f16bc84e963f8dee52722d7c5af2e36331aae9c70f0a3a1cfa2d7d70f0f261df4b9e83292ba658fc2f38af90b5e18749a6563f87a235c4581852d075a51daae9c32907a21e4c3be973f0a5e179cb498b110f5651dcb7295d30c965b1458755d38a5e0dd43c987c10efa58fcae9892d045e5c44afb54778f8251dab9fc37507a22c0cb12c3ad281f5894a07573d98fe179c54f55ddabba583ab87d70f162e179c6c85689875a0f2c0bd9688ae77067c7dd573981b24a6ab9bc70723554f869f08da8acf31474b3c967eae3b1bdcb8e54778e9a1d5c4929213129e51dab49d1c92d2625323a6c6bb0e99225e44b85d8ae670f6c6074623ae66188c31586251a5d188e6c886231a7d5cd60fb81f30126037ab99cb7f16de18845ad51e78e22479a657c621195d5cc687d90ef0a9a3f62b97c6e507724bcab06c7112c1942762a18e95213a513ab96c4890ba55cae2d185a10a7a1182b94d51503e15c9e1e68c40ae4b098c1925723875e0eac5f257218f921c6c8f3571f8c661ffab8ac68f24ce369ab88c68f24cd5c3eb8797110dda150cb8a971d8f121f52b8dc5e715695c668eb840aae1f150c3e6970eae2f43f47ca81c120155c46b8888050a865c52b45c3cf075a05ecb458c90ae2b3a546c75713872e1b6ab1ac51d2c695c4640285432e1f3a542ff8b02ae1b3a545b7570b8d3e1cfab84c7a90c664742b83c3cf071159fe376851d2cfd479638686350a3a4792b82c3b926615c0e28e849d09915c0624c8183079e188c2b556ffa5b24dbab7ec37507965be49b756fb83de1fcc0f856f9926a228c2054bb18216055c5d856f7a7a20812b7ac3f52de718d4932569da87a5a72b78c1a71e315bbe9e89426addb594ca5a530987e64c22b75c37518ad5ba694e817300ee174ab73cac90bce33fa2f1c5e30bfa2c0ab72c3ad075629bab71c17304054b261f892c890431f14194879910424dbab70c7130d095b463d4871b2da15b7e3198802adbb18d443d56db92661ed2b68c6332da15b6601f803d0cd55a061ea840eacbb5974b4056d78f52167ab6ac3d508155b4e38d96d187ea200a9b7c79926dd5b3e031802ead9b082416642a58dca4bf41888279054a250ab65c64d0e02126435f56c9845e499a68ac6911a294cc61e99330ad8f1c441ff56c58d3e4d6ab61c2b706a559e6ab88504a28b09e418896788f7f562c05c46ad875e1efc1e583290f4a1ab48a287cead83060c0bd8b0cad7f0cbc1d356bd865e58e2b5dc5e50bfe2c32b5cd20f25f95ade38486be8547085415156b5809a013c34656b38db20b32434c23310d221329d6c3d527595ac606c8502ad5f17942ff8b08ad5b461c28053ad8776102a1b6c13706d92ec69d6813a974b2ea45d8938517495a563269694ad570f341408388886f1e3421b56a9a3721312b53c3cb268559ee14083cd2cf55a9635e8388acab1df4b2a56938efa5a4ab51c08d032d110622084c6ad43008c09a569f839607eab4ec661032d0a9643882a4ad3705fc644569982fe2dd2b4bc68f2bed5a563d08924ad2719343ca963eac37) (q (ReplayFast.packedGroup 6 0xebc55d4c0398060f8c60856afa3922ae292ec7e70fca1adc92e4d6b9ad61e3cb5797f2a8e31aa43a1519d8dde51c43a051438f820ca48a1919c8e9f0f443a74d6b9ad61e246cc57e18f3e32126b5c7890f1e35ac3c485e52fc135aebf88d6aafe7354cbf8c5ed15e15fbe31a91eeafdb1164a5a5705ae0a4bf2980d3850e664c02a45c71529154eb61ba93ac8e571cac36d57eb8be216babf4c48f0d515f9e37691e6af5f0f5cbd757e5ae8244acb5557e38e0a18843f0567b875a59eabf0c5e716495f7e559850f15395f7628097db8906118aad7c4ef0db5334e24795ae99931e4c3f04ab999a62ae42f08cc8afb31cfc3a186eb100d5f5e131820d05ca0902beac3dd157d50a6425886728515f4e04180c4afa30aeca8257cf891200fc02480f703291c5e1e18716af9b210409557cb8b16140abe4c6ed100e1cf2b8cd71925195f1e79381a91f615f0ebe185af0bb62c32be2c49d0a3a1312be1c5f30b5d5e8619787cb051a59641d2943d03215e7605c963305260e92bccc7232b155e061ff918ca43b1bb4b1c8771243a479ab4bc28d22dd4fce28e870f23e14c4e14693129b730b443cc83cb06ea5e04bcc85d5100e5e843c7979d0816227c44e88f9111e49dc94385f917ee313c37793f30e220c6c6dc873d0ef65a5abd0c2d10baa5e846d756a98dd657fca5e926d0c5a10eca348733044a14ecb54579989fa5f0c168978506ea0f2cbcc840b113a223c93b8bdeaf870b44bc28375079629e4a08d41124ed5e8e0f683faa7e71ba4897935b04564c7434f8dbf2aa6313c388828306361d0416695a50aa60c1401293f2af431de41ba979b87965e6abcec2d10baa0dd41e58b290ef25e6eb81889d08155e661ba83cb282219dabc2c3ad075629e2bc0c37507960b442878af5075a102c44e888f0cee355abadc10b2a6d5c0e1d79702ad735ae493b5751a3fa0b32b9ec5b326dd5c7e29886acae171de49b7892d2e07223c408920d0d621f3ab7ec7712eb5479e3e591e6a28b0edc8a256438522590ab41c3af2d0500160438004a98f03a4a6356e18dd25c2ab6cc7a92e3d5a3e3769702ac272014b09544d808a51323f8c7cb0fe11b7e34886df259d311e376873c98671a7c9364c239866311c2248c22acab5cd407b81f6ac4b3ef40d48f34aaa70ca4bc09286a8ef1d64a67540f891a14a2999c7a72dc11aeeab891872e050e2e47288eb124a484c35d838aa637147428051699aea179c57f47ff8ff645a43ff4669a7be19a2378c6f12db145060398528925301dc98d48fb81b24502287c8fb1252143c2d74929a66620143758928a753042c9d453338b5e143c1d685db05a22c3247dc5af0bb6143c1d7968e8d670a041c245d5875a0ebc594450f8b6e1df4b7e42d18baa143c168921907c61e64bc291c92f4216bc35986eb06ea1e2447d87d6a53f1eacbce46fd86360c12359c2d1243217542d783e30f3246ac38283750d6517562ea83e30f320b448d587050dfa472490c832906ea4a7c9998d5b1a9a18746a2973f0f5611749c28d590d1a1a3c3bd822f10fa57da999c7990c1618446a88d432e7e1eac22e8d4f0d1a1dec11797a310fb21f41b4529faf421d5c28748fb8c0a18643058611253e2c1c52b8a8711f62bda94fc3e32c4923ee06c973c8bab143c168921907c61e648d587052f4217543abc7872e451ace1f1860b2c4a2b622eacd1d0c16347a287d29f07c61e6416891ab0d66472490c87df06521f1440383750a1e23ec5f28da71b1e49dc9539213061a1754bb687570ef6368247dc3e30c162f7493b83ab28211b7e47d86dea53f143c3cc82d12f0a0f8c8e492190fbe201c94f940f0ef64ccc305861d1b4e5d446d053339b2e30e49998d92a81f0b4490c83e30f320ca41bf940f0c165d642ea9476a81f143ca078b0aa6670c6cbb642d185a25e849999722a6870c141fc53338f120b42981cd4d0b66350a38bc6f922350b46168850f875e1c5a168c3e312aa228c1ba82d12d06102a168c94f11f222041f183290f320dd41b4822f05a2143c981895511465f0a981c37516362bcc3bd92cf2caa57dc5908aff23071a3cb3e450f85a20dd44a788f92f424d6cbcc868f075a57dc3be8af285a32534447927705a25a0cbcd8a7685a3253c44083e306521e641ba8369045e253444797c505a219dc58d877b0a1d19de1d693428a1f23e4afb868f06ea1e6419487c51636192c96789250a1e14c457f42d186521e641f1894f11020dd41b5813711f25e849ad97990d1e0eb43dd85ab05a22bfc2ba890f0d3e2c82168d12f131e4c7401f935b0d1e10e421986f50456193c3c7853726664b1c981876d27e2460c2d28289164219dcac582d0a6674f44aa9918526655f16be2877b1b260dd4bd0968f2f332554451894d111e0f8c8ce979908115f164a788f92bee1a3c9ad894f11f24dbcafb868f11020f8c194879906ea0da4117836b12aa228c3e297c50c964b3c49297c70ade503c57f57c78a1e503e1d6940eaf8b2c6cbe1c3ad08155f061428240af7f106421f5383911e46ec9c157bd8efa16dc9b754d98dde1c44a6c57bb8e1e1412287d67d1641137e28784deae171c2cb854bb98bbe17d45dc54818e7e13143479480a5eb1e2c936843b0d1e4bd42b0536b8e1e4daaa85c15b2a155ece3c785610aca10d4bd95383a7061762bdcc6cd0999) (ReplayFast.packedGroup 6 0x100c1188e691da22e4cc308304978f4f0c1328e8d04de3a941358e791dba3bcc36486d30ca261bc70783471c2615345e38c73053a6104616586fa7863beca918806b0cb61945254a43a7864cac73449d193de290c11889d0b0db1dbc3ad83470ad161ae32c8e76b0d354047345867831606348d958658776264ac1ed83d1d41618e0f283a498e735a41188c72b0c307548a84b39980e0f5459c51af8da61dc432a8653139e301c4e883cb182a46bc1d3585f8ede1d6c0b68564b0bb040ca13585bab32454ac22c49127c12c8e1398b22a7c309c48d551798e7245e25f5c64f0ca261145f54d158c9e19449f04d138c9e194468a8d12b0b3193c32a9832ad9f376c2588ed6ad77394414d8e54a9eb1b24327865300fa09bcbe4843ea5b3193c328827309161aa270ad4f51c2931263708c4f189231341dc924f25b24b3ab27cdc91ca20a74726553d8caa194c6b7c06b2d9d346e01c96bb1652593c6b785eb026254f468d56bb80725aec2f685e915ea2b4c098953cb04b6094726424384ce090a944d2891c01615e24891aab0ab098c8de585380de01ac192585180ee01d48d54e719d2239c414e8dd2b09f39f43378eb0b09b12fc21f584b8ca2194c2c684629cdf39bc32c8e82b093156cc1c584782ca07ea68acd151a3161165fa869117e1610e26580fd032935b66b486911ad949ee93d928caa03540472658419bca60feab88304b07b38142a68e9ab077099c8de58398912430ac1bc7710eb60d62c1ac64f0caa0ad4c19c269045960c6368876f0c9e1b0c329875b090e122426585650885607e26880e0aa770464a9d52278d921b4c91391bcb037606c3cd4b23891e46aa58ecb27163a1a44591581d8d8e1b3c39e581b8b5e3582c01d02703463ce2b36d66d1f815e9e0809670aedf12342e9522b891a48aabaad8031d2a513c2f98d54ad6316bc3cd566d83523ce2439c6e5249d21be4378872accf16bc50c5113af3e1ee2885c5370b993e767ce84db22153e7e889911109ae3e7a902c70f009e012424e920499931c14664563780ca01a42e855bf8e261e9cb5a55a38e1e1b14272873aa4070f6c90155538096013c2d444b58d224f7224dc49b0bb112ae25a84ab0d7d4c562b8857520294b6e05a80bb0dde562a8d1c4b109b24ee28d0c15b10a9243619e949880b7013c02d48858e120ca41e587a504622dec4868913111e205444292872346468293fc49d097e1064282519f893a10bcbc45125a24a2dc430c8d9aa24b182c3068b829b5b1be43ee43b187624c526d5c22f2edd0b8e02f881d117a20ccadf844c85bf0b8c35b82de86df0dbc33a42e18e060b826d2c3e71b1b1c1c4464d7d8f3a5e9a6aec6ff04fa1b9c8924d3b878258aa686c0db25b64d3a66ac5312ccd323e34f9754987b1204231479b8f3636325f1c74b0f9d2dee3d0919e96271e8caa9479b96261e6c2f38d5c8f372c4c3cd981f1b5657fcb36479b8f363694c0e8dad303e36ac1e28be33036323c6be8d0d19aa60746d683d1162605fc98b921312aa577469d938508ba1e24c0f8dab0dd61f54399927f2c6e5d043028b7b2d6230f23cdcd0d19aa2c4cc0e8dad303e36ac37f879b078a2f8c13e95a2b05f129406a850a991f60746d68c8f11d2343466a8b132d4b0f4430e879d0a620eb40bf85d92f4e5a92c0ed81d305e35742f38b12b05f607c6d5960f900a52f28d5c6510c9e1aa286bc77f2c1d223644691ab0e96435a8d5d1ab0e8e2232647c895162636346868cd5075a05fcb538c8ea4ff343466a83d124fd49c6474895311d6484c1e8925c8d0f1a34343841f2c150b861ef9287046249c4170582d8f124f7c120826506a960ae136822cafef0cd414883a6a8c3562c05952038e0e480cbfb889b0e8e5182686cd0d1b1960a61aa826527d9609e3c4835b06ae09ac9954d0d9626179c6ae85ed0bd636ac68683c12bfd49fe47f8c8e8d6b447447085310c3a1ad493f5825853a3722c11c8052839467e380919eacdb17ac6865377877e59ac1979377258e44bcb365821811a00bac0fc5ed16251fa638383db0fd1607668685eb1625606e3cf8c8eafd707cc04981f6ac7b175455f83bb19c153e63c4803d00760d62977c51f29f1492669692489ad71e24037803d007601b4b1e434d8f120d541a6835a8cd31a7c97786690d0d1e3e2228bae8f135fac6b5878f0b5e1e3c2ed87890f1e17cc585531b893a4c6ac0cc5db16e5365e2ed8d96a2b30a1c1df9158b02f4a5431c57ebafd61e3a8f8c70d23e160561d7970ab0271a4449b581186ea31bab6ac53103061762931c3ab24ee498cb6a580f8eaa1762c02c79708921c04338571987765c62bfbd2fd23ae480a3c7c78f0f1260143c797f6a40f1e5c903518b8c96462a9bfc6ef26fd60361058294afd75fac6b557258db21312860c0f705da5c92656c1c92181185e30b8d3698d331a41688cacb01717942ff8af68ce31a4433853cd87ae4f34afb58098c2a32b2ba7c3d72e9d2d7e65a82d118e118a63148b610c3a2d7a314c6250c52350ac03c7051231601674a8d4d300717e4a275801999a0b4464357fb8f260ebcbfd518b8dc2462abffc7e507ba0f5c52757fd88ae1402bbbd11d2eed5fee946893b223a0f443f257f985a22a9abfbc7891d2a35525b2cb650bbe2d82bfac3d711fd5fce57885db16114e061ed9380afe3))))) (q (q (q (ReplayFast.packedGroup 6 0xea45fa87990ef20dd4b7c87b697eb0a6c3b8864f0caa1d6c5938b8317ea366c6a0817d06b260ac72544038ee2100a5fbc5d5170b1a3c6244a498baa292436986c915224aa418c86510caa344c5c2839130ce0c0c1838e59048a03d48db4b85877e2fdc594829b0d921b4c3b8864f0ca219543ad9639170a35041ac914f045a0c1403a80792ae207ec9454d41869e4d7c6a095712c9e35b607a91809a831b2436986510caa0c14122807500f207ec68dce351a2b38640d98dea9a271b4c3648a912552175414d87710eb60c645248c4f06b21b0c1e382cd1a363672627c6d30d924aa43b787710ca21954329914f069e0c1418183fb01a6079c0f093d69893201c622c6c90d861cf261dc03b0caa194c0498113005d2e4eb60969914bd2c7636486d3060628f47684a9193a22a442ea8b1d06ea313258ecb930c9e31143288c4895232a441df8318952327442ea8c4f0c9e311436e877f06320ea460a832925d62a440bf8c3a8bab2c7418c83c12a460ea44e886c90c9e1b0c328865506ea31346db8cdf17ea2c9c3cd94cb061a338439f85d5048a453c03a8079040a39a4c1298690bee12fc68945d585361b243698303060a0fecab881e103ce07546e481a30ba9338618686c90da6193c32a982b147a0c0c18283fb2ae20754c124b1d86320f0414d86c90c9e1b0c7568df1163a338475c873d0e7660d48bc94e319b636e46db4ce19be22c741e08a3d07f20a6c36486d10da636fc6f783050e6e4f8475984850a0a3ac426b8cb11b72350258ec3c107f2548c14d86c90da6193c32a8b1d1d7260ac51e873519c12c7614d86d10ede193c328875b163a34542fb85f31ca6344c6b694af040a4a7409985649be30f04a918bb71b722fd26dfce6b1ad307540ff4ce1b07e39c251ec6510caa099c122431986323af46b4829b0ee21b4c1d28eab19c219443ad94f906aa0d5cc33914f147935a66b48e2107f6074472a4d6985363aac3b886510eb60d8c73f914f06a93386025804d1ad12fc670d8e310cde389a2eace391c2e0d8c71e43198eb60a6c3b883550c9e195418c8067045a548cc3243198ee227443698319074a17543e6963c8bab1dc436989d106320e94328875b05360d548a786c90baa3054670952330b25494182830303aa0fea18ccbf106321756bc295230ba90c6614d877129f21b4c18c8c15073e619c1ff431985361dc4a7c875b06ae044c8d980930ca20d548a786c90da60c1418598590632548c67083ef26be46046d9ce5329da393a5f8c29b0ee21d6c1ab94d507760ee4548937f14f128f69af8d6893a3194432a82d5049227441fc8e81053628f475649d193a259ac4e887710da60e946f8865105aa0f045f88a3d86ea28f25f8c6510c9e08c46d98dbf0efe5c145f84df193a259ac6f882d50ca219541248e4f148359dc8c949d18ca2195416a824913a23a041ff81cb1c9d27466f882d5053619444e882311482619c1ff8ead06c639647118165242d37c616a86511c2a27441188a411cde619c1ff8e591d3252a416c8df09cdf0b5414d86d30ee20e9c1ff8e6f1d220d8c70e81d11ca139be3288231062259ac5f84e158ca2195416a82491d0239ec70a83910ca2195416a8249053639f41ba83112cd62fd270ac29b1cfa101c73f4dbda9aa018c85c4d699c420d8c73f4d65b0b23a92525c7a30e060f7ca354a3d9b7a32841188c4c85370a6c51e8a4b0c9e530c329847f087e57fc328835d2a461dbc3ad83470aca53ccb1a4c2d955236e455f4a4b947a0a6c70793c30ede193c329875b27c6430c21f95ff14962f1ca13834700ea50342b24beb80ea509a525c651193a0a6c861864f0ca610fc73b95fe947b0a6c70793c30ca228f46df8a4b00ee11fca138bc7978e397a525c29b21864f0c51e8a4b17d61dbc3ad856502da201c6164beb807e193c3298489087e1b2436886c31aca610c39f4a3da7861b243618a3d100e1cea51ec64f0ca60a6c5f58489087e28f401f93c31acb1b2429381952f912fae14d93c329ea0df49f1985f21852f1e727866f1cd128f651b85df14611a762b290c285372f1c1a28bc7068e2f1c14d8175281a01f4c3685d28537193c5f58a3d1c1e4f0c937951f05361dbc3ad85671aca368c6b48e151a9215342db85b90d3a0394a138e009c2b35a47048ed90b6e057c34e80e51c07509c72e4d6988ee11f476c421d9ce608747414beb8ca20a6c7078e6f178e38541a38e0317d619bc3b7875b281a159c6b44e158536383c7378bc727861b24361865104de1cf470a8beb0cde32744038e779b7a0f046dc8ab89c2b2f1c1a38e029c1f194432a94c09c071dbc3ad8bc71c1e159c14d86511cee35a66b48e031db236a42db8e149cef1dbc3ad8bc71c1e159c14d86911c2b0a6c32786511ada1e6c2f98b1c9c1f61b4a894beb9daa196473a4bc785364f0c36486c3178e2fac39e951702da617c7074e038cb239dc2a68e0297d70a6c403952317d64f443278651163a0edca138e549c1f38546b6c64f0ca235b46b24c7382ea0df403e85d2985b1b243618c2c978f05d49e186c90d862f1c616d5170e792f1e361875b14871f74403429ba7861b0c3ad8efb053605d41be807d100e174cc3687dc85370a6c5214403b0ce58e214dd3c30d921b4c361865100ea09ac13782651cf23a947468bc71d8a0b2c14d8ba117e2) (q (ReplayFast.packedGroup 6 0x27be1e486c90d862c745c28bf513de1cfa5face5d176f074c0ff4b85b0ba397258ec1672a2d27be76d8ec90ec61b2476f8e830da21dbc369864f0ca21cccac787351dae12142488e9b06063b54280859f1db20b5c2b884d51839094e12782531d3627bc76e49d18ada194432985730aee3b64bed8ed49113454472e4379808a094c40c42339be606c41bc97d327ee049a10ec21d020208cc1b18e2502ca27440fd4233911227bc76e87b3046527460e881cf1d920c646f948899112464c1b887710eb605ac1ac488984a201143278655278e376c1bd88891dbe00c439a87391dae541c07791fa843b3b7c10e81611cba08cea528ed8843b1cd476e89d1043a2c7412880450c9e19545c2983530b24f1c76082972a46376c0188819101e47ec4138823111208cc11c837b00121a4405283bb19292e160228e732a3e081c966421d843a0d8c7128111170a397258ecedf0e6a1ce4a83421d843a3972443d84b1da908761b88697043a0d7c76483631c4a040467a46978ee21d6cc1a8356843b38240ae951d04a208bc0228e73040e08cc432882310ba221c10e837b13a227bc40786971db927be39a8ede93a309440728b1d1ce6081c4f78e5d104627441198e2506be05946798ec8974335a47644b8586c60d7c7128ec902ca07440a54b39852e4f224f7c85b13de2c7658e8e9b01d203b42038df31bb63b041609570963b0dc43b8864f0caa1d6cc1a93c71d82376c1ab840101ce39747648df302d62a460ea921693df39cc9e48297062a3a6c4f78ed701de376c52480eb1be5292604594ba93df1ce476f49e9811602ca1bcc09f06f227a40e58e5c93db4adc76a49e982123904086810f1c12389401d804b255d2746128836304650de636486d306f2249e1858c49060d0de66f98ec90632020c07381b106f220cc433800d0ca219541248e83124e389408583671c1208cc128824d1d5e0d2473949279be63b2418c8109013e012c4938e41255e043401d8e08924f012c76487630d92077c40181af124e0f5c4dd4927b0ce1ede1e885d587ae2fe218cc6510caa0b5416e831886f3194432a80c52b0e0b5418cc2491d050a6e89b91c8835f0c640d783d3053606bc1e491af16710a6e0d783c90d921b4c328829b229e0c0c18d985885370a6c1bc81af07921b2436987b706360c0c51e8b850ba91ede14d87710eb60d641aa8379035e0f2436486d30f6e0134624830718760e9c1e347b785361dc43ad835906aa0de40d783c90d921b4c181830b00921eda42cc3d507962d421bcc379063206bc42c835f080a3a3c6248ea690b30de414d8eba8cb70d9c70f4379aa460c640d783c905361dc4327865106f2196ca7c83c11572336c5db83d507a62d4460a8859124e60d462749278da619444938c490e6a57f475c984f06ba538a493c6c90da62924183485986f2548c32d83c106320dd466f465b863206bc1e4829b0da61dc41cf83d3182a1b2436987710eb65bf41aa985906050de60d783cb0633196c0d783c90d921b4c1bc8c490632301c18589ef05360c6cc2c885905361dc43ad835490b361643b8875b06b21dc43dbcc3b124e0f1a32dc3790cb61cd43ad83792a462e840d783c90d921b4c6248319180e0c2c55495711bce028c92f8c668cb7196c1bc952330b206bc1e486c90da6312418c8c07061627bc14d87710eb60d645549571187637940d18e4a8cb7194464e864f1522325a1bcc651193a193c64b81af05360de454885d59d7210147524379835e0f2436486d3147a0c0c603831993d627bc0d783c90da61dc4a1783d9074e619c5a241af90b20a6c18c81af0baa1edc7358651193a27a44f6864f192e1b243b886c30eb6328c62286dd0efe1a3c51e8ed31d763a3c9468ea704b6250c4a0890911f2588c32d821519421e541bc87b50e820d64aad8475020605ac40d81fb01d207546fe45d5835e0c64361875b07521f5c2ea8ca28f6f0c643db8ca310b31b0c0d7950c8f6f193c18c8c97061a2fd20d7c9d10e6a33843278319192e2c7465189d10d1e1edc1d4928d12862424b118215128a216436986c3059a027c5548d13024a0efc62d969b035d344e18c864f192e2c7465189d10d1e0a6c3b8875b2265338618c89ef0c9e325c58e8ca313a21a3c3db83a9251a250c4849623042a0a6c3b8875b17420d6436986c90e6a28f46708311180e0c1461d83c72c7235045a24ce18c9e0c6464b8b1d19461edc1d48bf5a51a44d44a34b1d8f6e274451e83190c9e1b2436986552a462e84c158735163a3a641e083fb07f20c14ab881d52c9d2c764e8952306322e843db8311180e0f0467047b786322aa418c86c30eb61f743db8ca293a3194418c8c9d0c9e325c4e88a918d2232824e8c3191da22744651952315220f041fd8e69039607646448e4b0bae3bda548c29b1d721dc43ad8ec5080e35941aa49d186322aa43dbc5f9192517561dd8aa886332a4418c85d513a22c743db49d197ea1edc6248319306a274414d8ebb306e3a3c1ba803b06c63134719840326bd3126328865517ef098c12244038806013436486d307de48b42014bf58baa201a58ec31b078d1ede2ea86c90da62a445fb8b1d0f6e0fec5fa830503aa201c7354bf58ca219541228a3d00ea01e4a724a49aae239c23dbc319077e2a445fb8b1d07221b4c36492a90ee20a6ca7c84031492) (ReplayFast.packedGroup 6 0x1ede0b581d924b5003e76f87b711121b443618805001e131442e400f801e2ec47044bf5822246ca5c2c6911b4121766218b8510b92ec618c8e5c9597193c3288aca97435a848a94b858bc217ac6874b398f36177c2f08b2490bb310c58a85dd15a11ede0d78e5d10ba003c704803b0da61dc40b5920b03fe08140eb81d900ee01d403181011be63b2491383a706023a6c16d87b6963b0eac5594a25961617d456349d18bee17e468248899cba1b0c42e800f1c121b440b5920b040a390407d8103267e376cb6781a3158d217636886c31db6217472085d71112376c26681a316062b1c32096cf1db2512c72e48899db6217472085d70da21dbc0078e0900761d8c36186510caa194c4448049011655c4ad2802f2a4613140888e2513a227b42d484812a0527b66b88af70bf235d2444c00f1c121d8c36486d10ede27b4283850b01fe12041198a251112168c0b78b84944b1dbc3ad952f309615824f6cdf31db6003c704876f0eb627b4a978561144a136426d8ed71daa1234c254a259db6217472085d71a5e190c72e944b1dad27b642e8e411db637cc0dd85d70ede1d8c32886531c4a27444448b6f16d2190c2d185a91dae1234230488990ba003c704952903e12176368876f1db6003c70487630d92044c176885d1bb65354046804b009e4a5caa981971c4a142c8e889d11a5a289242ec00f1c120bb404f885d0da21b0c2668df31db61b2476b85072d9e190c26c8ce690bb21740818e5c90bb003c704885d02de081472e485d801e38243b7875b0ac2580472e431982d6524a176c049187508ce3288653187908760e7954e814b16f4bcf85c0801f397410e8e9b001e3abc11980a51bb603ec10e8e9b001e3abc0ae86510caa07fc0d881cb03a207540ec8e411c4a37cc76d810d13a204f44268205106a01e412294c71d0508ce2028ec8814b08cc0d480a4843b003c757815d0ca2195472e821d17ee3a0a119c00f1d5e049412d82571d361a5c73940a584663b5c0078eaf02ba0294712810b024e2104176885f11110bb608580431dae003c757815d00661944329883b1082211c8fd84692a0e11b476a84630ada04fc1b18a3d1d05029600781250ee21d6c0528358817f19543298039304102961198ed705da00cc18c800f1d5e057405f8df300822064413885d1082012c09286c90c9e1b0c32a8653007a1a5c0938109000e04340178e41011a376c052829730561cfa05fc85d1082012c0078eaf02ba55840938e41021202fca9d42ed801e3abc0ae80e501e203ac0778e9b1be6376c72e821d0116073c74182ed01b521761198ed710be2174444c0f101d6222474d8df31d06221e13182ed2379217601982331dae0c640078eaf02ba47ec0228e83001e04943b886510eb6453c1ac431988d211e423688871db108ce0078eaf02ba049401987710eb621741198e41021a0d64093869710823a6c18c8df3008203a48fd8e5d020608140b9816513d90c6600781250ee21d6c1ac86971d363abc2028ba11cb9094e2c485d08467003c09287710eb60d6472e8b391bb62c740078eaf02ba2fd46f9825303963b2418c823284a72fd46f9800f0ee204943ad83570d2e39747578c1d1c4a2fe45d8836104a63b2260ec103308d2fe60e0920b1db52fd60078771024a1d6c1ab8697007a3974757815d009256f404981c92a7646cc76d8e250212274409393a91076070c4238ec904a604fa59cce5d0206003c09287710eb60d649608356963b003c757815d01da039c74d8df3043a072474182ed2951217612f825b1dba1cdc74d4253872200f436486d30ca2453c74183631c4a012ca9d830507ed003e72e985d001d02fe03681db029502a61789578801f3974a1380bf1d36383c741800f10ba222441380fb01ea376c6f9825301065b3c0544a4981f627be0b8969e84a7193c32a8297053a35e473940bf801e209c05f8df304a6376c72e810113de2924b678350949305c40cd969f1c8127be72e80bf1be6094c6ed8083001e21747078e831112209c36486d306165e9c14b81a90149094e07e8e02817f003c42e8e0f1d06222412980bf1cb9094e024826f001e209c3278655007a08b49e38345052e376c76081a71a9654cc0ab8e412a76389205fc0f704de003c42e8e0f1d06222405f8e73040e09341298325277a3b245f480330392073c0698e411c4a04340ab83672899094e1298e8291133b5c327865501e203ac0778e9b1be6376c9e38a4904a72ce473940bf88d22c72007ce0f109200cc741804513de38940ab825317ea20640078bf91dad003e0078e8313de38940ab8253006601144248bf510320394085888905aa039442488b5091a12042478ed91daa3b74ab185750cde06c405f8451303e37ca007ce8313de38940ab8253006601144248bf5103203945fc800f1dad2fe60788e9b2e223972007c84913de2fd47128e8310ca22d4444848d0902123c76c8ed51dba15d4a21866f001e113a444c9ef1c4a212408587630ee21da4328875b17f23b64a7e92b71daa558c0d8888897f327bc712884902ea045c0ba892103622e125face250ca2194c2348b1d16463b742388ed508c2118c27484ed0ada3b6c6f981c1124127b623487630ee21da4328875b1db211bca7e89ec963b193c3288b1c970b080c72e49efacc627bc764816719e6397258ed58f2a0d))) (q (ReplayFast.packedGroup 6 0x1d6c56f8ae32a461f543ee8a69075214544608805248206bc00280c906220a6a454c267060905363688087088a1b2405e850d0a0a11b4075814d096222a4ac2883911921462454c4a9115206c43278653087e01ec03b8ae32a4602ec0fd8dc8915317a456c414d8da205e422286c9017a1434282846d01d61b4c3b885131182490402c8005029a0ea41d28aad03062b620a6c0eb010e144c46092410376230c41380a72b0222a446288db107e1b4436480bd0a1a14145fc814d1caa37547108ebd01f633d20a6c6d10d8605342658ac0829b06c40a680fb183f33ac0fd414d836202f468a8e6327ce3804088814d02c60d1c09a856d1ca6150c0b085bc97f306c4368864f0d86194cc248489307210fc2a184cb0c06060460f8d151cca38042c48129290e2fe260fc0fb2dc52fe60ae8e528a3f02f400786c90da2147c5fc8e3519e6154c73080eb033e3804c248e630c8e11e460f84a90b32141472f84d70a262304920805902fa34ba417c6dd0efe472a2ccc0eb017a1b24368865106ba461c26885070a2616644608d15105d307e2a98e61017a1b24368864f0ca610fc03b847f0176141472f9523183d33ce71a81a31b912fe60078bf919e53416032820499e733aca0f8cf2983f135c60f4cf38d861b443278653087e132ca498ceb807e1dbc327865300f601e4032807302e6430cbd9843e99cb17844f64bf9817a003c36486d10c9e194432980fb0aa62fe41ae847f230e141c21f863129e633ac0fe4bf98a3e003c07d929d17f1308e6728d2f0bda34f25fcc6d10aa61b2405e850517f203ec611820519d700fc3b7807b00f20194bd990c299cb17e42f08d34984703ec05d9523183f307c67585ed19c9307e2f586011a692fe65fc85531c8a067ca948e0c97f31944268835d01f6135c721819f2a56382a5adc76f0eb615922a9c64f0ca6121cc26451f817a003c36486d10ca2147c5fc8b5b1a0a02342a9850706ba30ec3b18d0519461dbc328800f0d921b4405e808d0aa6141c1ae85a901f642fca918d1319c205cc60f8cf3035e5a7c4014c1f8ec6328c3b785a9217e548c07d8e111dca06ac76197d12d3e3a8c05e86c90da61944767830705b6308c2f68c1e99e71f7c679800e9a271b2436880bd0a0e34842f68d2a9a0b003c368876f0c9e1b0c329875b3062430c21f85652896132a679c1af0ec61dbc328835d0b5234b4674d2470c4d30ee61d8eeb09ae3b92670ce2f19c215c42b98e2699c33b8c2bb8e2c99b705949c74b5b97f2147c05e800f0d921b447328e011416141c73084d90ca20d747008a0b1cc239940d4864316b63722651c04b19452d6e3b1876f16b6284c2d48ca3823202fa505c64f0ca6121c21f84bf14152fe628f800f0ede193c329875b17f2121c861843f0aca12fc5c68c67839a518a5fcc51f001e2fe40e68c6723ba430a633c1cd0ede193c329875b194610fc2b286d10d8605cc6334ca38ede1d6c621c4890ac92fe628f800f0c9e194c7008e6101d62fe4244983929e655cc21f854322ee397c70c84a909ae055c0858c43118a1452621c83f025522e645c851497f3147c05e800f0d921b443b7864f0eb62fe4282856529852fe67308e630a3e2fe400787630ede193c328835d1cbe135c62180bf0232169470c85751a4a349c64b8e69193b1a446944c978ede193c329875b0aca575a621c51f171b3804505c1a91b91147e05e800f007e1b24368864f0d86194cc2481130a3e282c5c68c431cc639845fc91b329aa592c6e4843f035a12c4245847f1caa39a42828e5f068e135c72987b319d12fe67308e63017a1b24368804b009e2fe470c850524aa397a621c6d10c9e1b0c329816b039a310c21f8c67a2aa132a621c16b039a4cd25c6ca0b0226612402080bd0d921b4432786510ca63bc47328eeb0a0e191c23c80eb06ba3b9426b8b8d087e534c2458de31dee00c425881ad0a263b0c46283472b063ada5c6c1130da21b0c265964b1b7a065c0c881cb2cd1282e0898a0b3092193c3288653090e10fc25f8b8d06ba310c18c8e64988712a42a18041187a319c7318dc91cbe15b4018808301ce06b42378e55069e0d1c7268e5304ae058440e805f1052237c6214c67808230f47318dc91cbe020c07381ad1caa04cc61e83471ca6058423780310a8655941a78e191c9a15d412b93ff103a23744148c438b7e557c3d98e510e6e39a261ec16b039a496a5c6c64f0ca6121c9ea4a0ba18601ec09a451f8c0a044c00787630d921b443b7851f29aa023402792972aa6154c0cb8501187647445058a0f0c3a06ba28fc00f187a6124328851f06ba310c26d83191cbd147e24390c30a86193c329843f0c0a612402080bd007e1d8c36486d10ede1b4c36186510a16147c02791870ada168c0b1807f049631147318dc90c8200c407381ad1caa0d1c1a78e5302c2207c23e8e69228e28f472882cd2c9e0c1472782d9171931160e381fc988718148f98c4316b718143b186c90ca2195469186271a7234bc30f81af16b6200cb6981cb1842092463582311c9d310e32083191cc530f630286d1001e612405e86c90d86194428384cb06ba30ec61e86410c863ba261ecce70bd634ba61dc4d909b63b8260ec85703112fe63b1876f0096013c2d24bb9977e2ee45dd4bf79b0a369c6cb8d66937b0d9c4de4bb180924d82444c16f2b39) (q (ReplayFast.packedGroup 6 0x236ca9085bf0c8215b4732918709e2397c31c857503d23862066c0c9019a39aa056d8490c9e194c21f84a92186150c6e4803f11862104415885f015a02ac07680091ca20864be78e529187380402486d30d8619445cd96091c32394cc25816929c245ac5e38a7290ab09cc8c2482d8aa6121c39b882d1b923944076864f0ca610fc25490c30a8661245918e011ca6282c0ae80ad105220fc096482d8c9e195414b982b2c9d166621f86d10d8652b2066c00f019a05cca498598904b13b41ae4599b09222e401f86d10d86132c07d81730caa194c6fe8049011600bc0fe851f8ede1dc40e781c90245033600780cd0ca6193caeb876f0eb62094245851e819b03342cc800e904b0c642b24599890e040c861876f0eb6505a28fc6c90d8620b2066c6c90d861cea064c00f0a3e0324066800f0b3254c48614599801e1b4432786c30ca61664412816b2a6210fca9384ca905b4f843a048258ede1d6c2b286d10d86193c3298489087e5024265462792d6262416889648b330c64081876f0eb64a742b2451589a21854311425389a21854313414d9bba136c6f140cd8ca213441ae803f0ec61dbc32786531cbe135c26d8e611cca121c2a990c3087e37242a184a90062039c1a88829107e236c06698491cc611bc0a68e190b4a15d4ae1815b15f6092c2df8695235639a20a6c0bd0096044495781df26bd03362a1876f0eb638042b28b9b1c3205a412940c98a3e003c06480cd1cbe0534327865308fe10fc25494c30ca20d7402780bd0d921b443b7875b1cc2141ca798e6308f20a6c2b294d50c8e166471a429b8da21b0c265414d8c9e194c72f847f087e12a4a61865106ba1dbc3ad855309d2372473293b9038206c470c984b26be1592066c00f0c9e194c06684870206154c21f84a9029a377446493b8829b193c3298487087e194428e835c819b02f4007814d0da21b2405e85050c9e003c066848b0ca21aa405e86c90da609c41338e9d1d0a0c1416c8a80819b02f436486d10c9e19440a68505019a3b9a0a6c6c90da219441ae8507230e18c4327865308fe10fc36194ab183d032628f80bd001e1b24368864f0ca211140a6829b104a03242828eef019b2b7c28a8adc81931dbc32786530eb6121c08190c3087e12a406493b903620334b718564819b05ac064864f0ca6121c21f84a9277206c492d40c98aa6040c02080bd1bca11c40668dd101d20974064882d02ca311241bc16502063112416c4872186150c2a98dc5105a370c0ab975a905b154c6e28487088a1b2436898491bc253f42ba8ad7187a142a064c0e9090e430c2a18553007e371c0648dc503665604419883f109620b2064cdc7010e097407484710206010405e804b246e059495781090222370ca9b815d1ba645ac1358dcf1b9a0b6410380c9288621ac41b40cd8aa6379424390c30a8602f401f88c31b8e021c45480cd00a6031c419883f109620b46e2804b255e242c0888dd302ba370a066c553020600fc06682d530aa373c33782dd1bae33d46e388a9010e02f43b1876f0ee21da4328875b1b8a21546f181d9133a485c0b592b490ab175c2bb88549187154c22287630d921b443b78ac1038e07346e285a90a16378c2bb8ad6819b121c86185430aa602f401f8dc71152021c0668833107e212c4168dc500964abc08481110252370a454c103037206cc6eb8cf51b892096222882501ce03a445485530e6e3742412c64f0ca6122c21f84a9088a2094414883306a222a408185530e6e374446180cb119306c460f48c385aa0b64c1d8dce9153122c05e86c90da222a2412c64f0ca6122c21f84a9088a02f436486d1104a06c49dc88c3115314146ef8ceb12e255b4138826711523a7c16c8e869187154c3998de6905b2e6c0878dc32ac6230a412c445017a209441688c9010622a4560c103183d232605e8445105a20943278653091610fc2548651019220c441380a71152040c10180790d51230ec248de09153122c36486d10da614146ef897119d62a04454956c905b122c9f0482589160b54c1d88251d0e0b649f08e9e904b0b54c1d85530e6e20940188dcf05b23742412c82d02060b54c1d80411cf6230c73e825b104a5b8c74548c382064542416c10300820b6439b882d22a23a42416c251104a5b8c750482588de55f214dc64f0ca639842438553218610fc6e484a90062020c07380a7277220a441281b12482032416a829b3076393c16c84518e6e394214dc83f114a150c0208e6908e20a6c73198491c022e6c70c84511ca6057412f881c88a3383c7348471088a2f1c228856d290d0a6e23880410ede1d6c2d595830aca394c1a48e4d04b2570c9af8e18829b1114236851f001e0534416829a91731dbc32786530eb6110c621843e905b1b4422286c9017a1434282800f0c9e1b0c328865315ba2b7c41684cb087e2b0424584b10a2a3792416c00f19d6549a28ac69115c10a6e36886c9017a143428280eb0c9e194c71a829b194638644b894d51c0214542449839087e150c2548b9b1172210228ace010ede1d6c2b28e630a962b5214dc0eb0a1a1b4432786c30ca6132c6e4843f010612c40538489105a398c46486470a25053636884450d9202f42868505029a0a6c2ef8ad885371b4422286c9017a14342828ad9029a177404386d1088a1b2405e850d0a0a11b407586c30ca2) (ReplayFast.packedGroup 6 0x147e0278dc90ec61b2436987710caa194c0ea81c90a3e035406c8dd7074e200c0179281035d208e6f187630d921b443b887690ca2194c3ad823308ce4adc6ef850723c601f424181d5237a37846eb8dcf0ae619141b38c768d3b37240b580e504090a6e0a68ddd0ca2194c14d8de3104608cc34e8466904705346ee829b1bc653cc6e486510ca6477423094fd0d3b13ec6ef80eb1b810a6e0a68ddd1b9203943b1876f0c0a0a6cb7185a285371d8c3b887690ca21d6c8ee92b6829b371400787630ede111420a829b1b86042c34e86050aee16a40a68823104a37040e084db06f120962bb800f082a3724029805701ca52a496184d106f2112c0e188bd1bae214417e813f1b9e0d8c8a88dd2904705342bb800f082a371c0db837916d618245b4414d8aee18140078415088a37243b186c903620de40a68dc103aa094e4018253035d1a766f18dc90d3a37040eb81fe8d3b0a6c6e480e501d2374410287710eb605c4285c69706b10a6e6e2829b0ada15dc2ba8de31bc2142c6e080eb1112377a14dc00f082a371414d8ddf01d637041768dc7021e1a746f184d5036e0de234ec0eb1b82142e6e4816b01ca1eda14dcdc9001e10546e2805300ae1a746e080e91ba21cdc6f2850b1bc630f46e3810f115204f442688b7089e19bc14d450b8e6e37946e084450ec61b24368876f0c9e194430284db0b52142c6928c9d1a4d1a766e4800f082a11146e280e50ec61dbc1768dc7021e1a741bc84d11036378c2d4800f084e1b443b786c30eb61334aca85d71bc215842a48d42903705ac3dbc1d703f91a761768dc7036a06dc6eb87b71bc50de6029805706f1196e27685998ca2194c8cd437986f204f22a9c4150895110e434813a86f3213445b844a853f1ccc735429b9892373a10cc47123f503de89c9538815303dc054416195962b3a096caed246a2c6a093c04b17e9036e03c91aa819b019c8d540ad9ab61a446ac40ab9cfa196c756404595360b44558400f801e011405680ab040a1dbc3ad807b02e61a72064d80b22d102b6a9580ab8c9e194c03b8598813f043ca854045819a0324007876f0c9e194c3ad8deb013e575c055873525b201144168564808b003c06680c91bd602ac04f848b2356394c728825b1cc203c4700815d0066194c32795d70a86122c21f8049007e1b44361865504ce09b47278e4d008a02b473184cb011600bc084812b1082210c8fd955b22ee0d8cc258e18815b16ac64b40ab8c9e194c04f848b087e575c024803f0da21b0c32a80ab0996022c098802e81571ccc04fc09f0e72121c86180f90aa604b4726876f0eb6593c0558e010aca282c05640ab8aa6372472880ed0da61b0c09682cd2c9e39a432888251cbe11c4023864f0ca6121c21f84a901f2393412c803f30920bb473180ab1c6a394c0d1808502da456c053916b02b620a47278bc71c32219c103823517b20b542eb95c71cc9027e14f80db3092398c7308e690c8e027c72987b30f35027e06d80490ca6195401f8e61013e03bc6e4808b005e044470c98491cc6191c44380f70ec61dbc328826f230a11fc72f8bc70b4a15d46bd409f825a39344438e4f040e03dc06d98491cc60bb47348e6108f6096401a8049007e1954329809f1b92022c0178109022238640ad944d06c65464729409f9c9e0114c248e631cd2398423d8e4d04b200d4327865302c247ec46e81271ca6027c22185430c8e548204fc09f0535049e734847b1c9a09647278045006a058440d886b013e081c369826f230a11fc72f8bc72886049c16a834729660c920b0d8491cc605840ad8e531c3209bc8c2847f178e049c21a952e824f38d432884b103462b3206dce691cc211ec70080db1b9203bc14f812702ba057c72997cf1cc5049e0968e4d110e393c10380451cd2096401a803f0c9e194c40c8827107a086471a95b5024e4f1210cc8871c9e03dc02486550ca6024ca9d802f1c320424a26836701523962093c5430952110a06dce010d921b0c06d815d02be394c73197cf0e7d036e02486530caa00fc045802f021238047308e69025a39343b7864f0eb60de40788e51110e393c10380db05aa2074a9d8e35033e049c41d88232886086472f481d8ede1dc43ad885e81b701243298655007e022c01780f30ede1dc43ad951501b6207442fc1232fa20d6a40ec6c90da219440f481492d590de6ad28e69025a393412c80351cc211ec1bc881d118a206441e80490ca6195401f808b005e042470084a910be5784c1c485f88f6398c323851a86f31dbc327875b008e010c72f8e19043311fca61984b0ac904b673486c90d8604b410c83790d2e1cfa1bcc2191ca639a40968e610da2193c36186553092398c3d9829f278e60d46e484cb1caa06b42588ace853f1b24361873e843339a4096864f0caa09ac1a4822d0d921b4432786c30caa22e426593c72acd04b6024803f0ede193c329848701f2430c21f812d04d601fc0ba97b2825b19444128e5f08e2154c6e48031090e430c2a1864f1ca6086414b985922fe394472780ed053e39541a78e0114160574096883d06f10866729825f0ca2209472f8471008e193c3298487087e12a42a98dc90156612470086971416057472880ed22b502ae3278653090e10fc25490c30a86154c6e4876f0ca21d6c731856508fa05843d982ed1c6a068c04280ab1052)))) (q (q (ReplayFast.packedGroup 6 0x20144da8a450f025ae44f046f18c56086c40296670be219c64f2850f13f9196e32d850f13f20de44fe465b93be0de44f2421b943e01b400a806f04360fd43f989d906fa052c1ba899700da01ac1018fe6843727cc16a89d9143e01b401d8039007a01bc3cc837506520f2c1be8f4921423f44819880514420ebcb8587792e06057cb5c887f125a4f141b48843049a086a315c62b0de2196c9bc87671ad5196e14683f10ce21c6c00a8013002e01bc03887eb0cb60c2c183824529ee1cbc39a97210d0a13d4b8481908de30fc414696be8d2f5e7c83546718e3601b4035806f00e2486c400914b0616196e00a978c8c57288cbe18a468a3f27ac5118a470a1e27fa285c77b0ce111462288a270c2a2832228c60b0c4228421bcc7850de10bb617686250c56283a176c9950c42266211ac47f2f7d08ce0c583372c71081e01880412a1105361ee83cf182904b63c4959681b715542ae877481875ac457540578c162aca029cabd00a3177c55940118bb62aca006c00d00223864072820500f6036a006c011001a003c21386d10d8601440088e1901ca4a740088e311c32003402980e5001e109c3b7875b1c5a1a742b08549046602ac71395232b9e42e42548e171a8e0c64ab48dfe80a338a407580511bd1004600880e5253a003406180e522a6008c02b8011001e109c3b7864f0caa1d6c2b09445040a01e4116983681870044072929d0185045600784270ede1d6c2b080aa8187003c213875b0ede1584a9180abaeaa028674a90a680af004407294268023003400784270da21b0c0088e6101d637ac028c4c52b4900460558e35021e028400680e50ede1dc4008801d0046048c8a980c300ae123c42a800d014202ac71a810f00221dbc3b8812301ca008c8a987cd00a239440748deb0186393402b8a3d1c9e081c14b805300aa36cca20885b2791015e007842730d2015a061c7cd058239540d28131289d015e32780570bf202fe2f68d8880af193c58285df161d01460118e35001e109c3278655278e1cdc05998691caa0694098812c802338d4006803901ca003c213864f0caa015c6f58d1501d2021c72893c70e6e3934c348c490022013c1198599090213a434e81f1032a36cc5a04011801e397c20a8e6900a2015401b8e4f178e081c008880b117a2194abd80c3046902ae006800f084e193c32886550156398408a80bf00ae01340278deb01d239449e3873730d22f1c51c411581563984006864f0caa044c0a68deb01d239449e38114829b003c00680ab1cc2044c700854f084e1d6c3b78569021203949e084a90142014c3b1865b2b7a397c73285a9288e15dc2f68d42822b003c700854f084e1d6c3b785690c9e5f4439b8e5530d206ac57640ab801a193c32a8114814300343278655014202ac730811581d603c46f58e5100ae0bb49e3881c8157003407280a12172548c00784270ede1dc4327875b0156044c70085690a9e358c57981ab1caa0b04c348b2306b102ae32880bf00ae01340278a3f1bd62f1c07484508143003400784270c9e1b0c32a875b0156045402b8deb01d239449e3873730d2028439c87d481431cdc71a8d150c9e2e0405081f109d2166208ac0ab1c6a0034072800f084e1dbc3b880230246454ca918379022a053414f9868822b008c07291532a46003c16082271caa04540d28e630a922bca1bcc76f0ee2094e0988122829b193c58d8d930bc23682055c00d0ede1dc432786551cc203ac0788deb1ca2015c9e389e902461dc43ad8355025e545a050ce351a2a193c3288655170236c40f78915178d015e01c86550ca62ec2006c14d01da147c285869d0466003474e8e1d01da3a842ba800f082a039c6f68e5101ca1d8c364805705da05ac71d81fd021e06c40eb81d506f2094c751405781da039c6f68e5101ca003c213876f0eb6159c702983d15ce066c0508e3b2806072426892c2801b142c28f869d0466053407380e5001e109c32786510e6e02ac0068c492e2238646f58e631cd2393c5e38e5f06ce15d472c8d8305e25404abc834925122bea006c0ab029a039c072800d110e509c6f5400d8156142c39b851f0d3a08cc029805700aa003c34b97111cc6393c5e38e5f082a15d4227936711760034aac46978156142c39b851f0d3a08cc0a680e701ca194470c8de917e245440eb8ce118f102ae28587370a3e1a74119814d01ce03943288c490156208c34b8e2d1c62387c5f8881a9047208c72946978d2e0c64c1b48238ca2398c7348bc710371ecc64c46978d2e312439b869d0466194439c8ef5193231ec9f4857519c2206c6fa40ab989236cc41180ab0e7238cc1b18e8e815731246f78a9101551a763b1876f0d3a1692411c16b0d2e60da285c51f029a03b407380ef01ca1dc43ad8e611c5237dc74f88871d0e20947598363104605ac28548239dd238a43b186c90ede1b4c3b8820303ae07540e48eeb0b46200c4118eca904b221c7438ee91c521d8c364876f0da61dc40b8986104063b2c0eb81c906ce3bac2d1880310470e9c2b98c5307a206ba28fc14d0a3e03bc73080ed294a3a7a28fc0e5253a05340768e510e7239aa14dc6d10d8613320a6c14d1bba372414d851f29e6075c6e080eb1bbe08cc34ec48129f9147e14d814d1bba37146e487630ede194432988230b461a7424184610a3e370407494a51ba1) (q (ReplayFast.packedGroup 6 0x2c0a06dc16f01b604b240dc835116e031c005844a8f1b042cab1442b882a11ac215478383a6052a3c0c03101ce203a38ec4ed01b91c4e2ad816f2e591bce27194a6816b573c05a82bf2b1516e602385b90b5a458a371c7cb065e5262355c449175d1a5e009871d0f56117434688fb305e08fc8e692b1029216a2338c7790f02354a32dc16f0aaa04b22ffc53b03211516013802b032d11463c483bf06a90de6840840520dd0a8607c93fc843711d421440d78df60a2405782cc80e3077496a406f8f120ccc1ad406d82b604f201fc28f01ae027201ec28d060500ee0af85730382029492b8920802b4a1c90791228027086c00a88b9002601c400988b9007e00f44d2931d13f200ec4b489fb13a60dd4b8c4013917200ec036803f00de0ebc1e68013263a0a846b5837d064e1acc9098947251a206c46142a1802600fc98e8a3b007658444f040139172004c421403d917200f41e6807187a6274a01ec03d062200ec1dc88b900e227e493d89d306ea27ea038c03d04f20c4401d83b90dca01c4927928d147501c649d8947227e228c1c28409064e0dc4a7c403d807a00fc34b406b9ece3f0c16e8fca807722e40098a450f1235ac33887731052288200cc6d90991005e8658f450542427a009c01728f220140094017802620141e080130436005c00c807100d61c4c3d392ff243600eca5a406b80d60de403780710d510b861e58b1280d7086c1e2985308a2004a01dc3f72fde18cc22f403985020b82009c54500262644036806b040a086c4e7803b007226e4c2983110a8f3ebc0d48f248a8b0f14b10452f8eb251ca228c6eb0e1a1cf2152c19b205d01863c4913c8027196c03083db00260a943c99741062244da152c06100260f6c2ff974112aa228cb1083a92401004eb108013054a26dc522801308a20efc4fe44518f260ea4030870707ce0a048b09191064e53e41b8840a877b124c3a942a58752018438383c507822694140947f1345018610d801580da01ac037807112be272c2f089c8802714bc22884a90436004c15280150de6268200ac52f08a212a400982a50dc61c1c00a89b113f209e41d9881c802b14bc22884a900260a94371877f002a26941d79290802b1dfc4a48015077a25a200ac77f12924a3449d911d239e274a009c061002a004c00c885f0f190a96228821b0a8e0cbca7c83710f1200ec01e913d075211442a289b112fe24e40518747054915161ed8707065e53e41b88789007600f489e83a90f96114437185450efe20bc93d92f306221e744d489b3293226aa297c03b007a1e2429783bf227914be01f931d08a21b8c10d865b0a5e26fc4fc870707b61dfc979879f13a514be01f931d08a21b8c10d92810a5e273486b89ba8cb70ea4b1045ff8f3e27822a3c5e913911146228803d007e151ca1985ff2c420ea41df865b0d621aac36e89f928fe277a32dc21b0cb61e0c140888c8bff26b42ef89ae8a5f0a046c644518a8a14bc42f87890dca086c01d803d10ca44f419783a929f20dc422889c1140e0c441ed927a88a3086c01c803f2d1e11442ff888d92ba17e44e545ff8e0e40ac2ff48658cb61b941d9827d0f0736943c1481d87ce22323c1c21b007200fc4e092812d1e223438289c28de727344df89bb0efe5d1a32dc9f70bbe27d2297c789140214bc50d877f043627141dc831107b6252493d89f306e20cbca7c45ff90ca287a2a3c6ed0dde269a2a2c5e50bfe25da297c03d007e1bcc335421b843620743c188bb0a8a14bc2f289da8a8b151445c852f0cb60ef43c1821b05a225a22a2c78306ea1e0c454852f04364a344a088f90f821e4c32587790f72151449283271ad51516036803b007e01bc2a3854506fa3f4a461ca1b13be143c4fc48a9843614bc3c1865b0ef24bf44a388a3077222a41ba95ee915300f401f89df0d2f1ba4a19465ba4ea196a297c81d0a5e1a5a32dc81d135226b42ed96b08a5f196c297821b2c420f041e288a91349196e2979275136d14be29782971172210a297c8c30a5e196a3c1c81d0d2f287c51585e7130d14be325881d04361a5c50f87832c420f041d489fb04fa28ac29789e10f3e450a34bd62104361a5c1e089f105a2275234bc81d1192236c40e806d00d601bc03883c106fa274c1ba85d3040a1a5a46dc3c113e523261d4827d103a086c6b582d1007200fc19383d1070a484cb47895513ae21a4b33465b86f2207450d8a3b2c420f0432d48c3918617bcb5848c3903a086c50f88bb93b20b444f988b9865e35aa454c2d11345221e1eb8375081121a630a8cc890cb21943cd8a450bbe28aa432c06d007600fc038878710c9086e40e821a90cb158ca32856890bf00f401f878b10b71ba43354843878e5882416cfbb1e66066c8114829807600fc2b44825837606cc7f848239f0e06dc7b7481d80da01bc1be881b807600fc3c494f910171dcc2b447858eb21d942b446f1a03a1fcc812462ba03a4e8c7f5451f8df60b3210dc62b0a3e18ac10d80150026065a10dc62b00da0064038821b0de2287c4f985d31432202c4cb96d107ea507450a921b0c6a16cc50e84630f0a2822405c06d00d606c450b81830406409a378c6f10f3616bc378c06d00e2174c37847858892443a378c6f10b6e01b4037878513a60df41ba90ea8f0b143c2ed89da8de3176c515421b8c56086c37889fb24ea) (ReplayFast.packedGroup 6 0x1bac64791a915721a3c48f4d6586ea1e649b787bb0ef61a3c8d48ab69a970cbc6a58ab49ac710bc01740578f3e5cdc47f960514fa184452880571561352e197805080af5b4402b8abe9a830cbc6a08a930ece0f241eb8abf12022acc55a85df157935066a08d4b07962a7c6adc5df153935063b38d41079224026a5c3cb154d234e38088d294ff177453f4d41879635026a3c14f03dd35061e88aa89a6b34d41f283e114f534d652683df149d34b60d68f389a57067c7e04be38f4e24021d9c3b304fa1b945f183849a5327a48d64d27a91e1c643b191c4905f05c4081882e9a4b1e24ba64a1f8bc22dc2478d357239d23b608993a690a72014afa41898092287a005c60311e223b445588530852002c0c445c1821e11e404f979f0b81348e3af87730ac1113636886c90a09001626b800528a21132690c66327de562227dc0f503ae555427d96449a2b03fc24395ba85df0824177804d0916198c8bf82a913d2564a2e5c1730b95344e93896a499e7488420547a58f4a2aa2675c20f048933a684184b31e6133867c1905105b2416a669c6c30fa933165c98b5096eb1f7c5e48b7517a92f7e57c861d16052f4e617861d18692f265e9860b0c222f225e9cbdf0c0e2f4a64ec1ef03e6036431b4c99998a181c6674c9783363ed263dcc5914b25e5c5a54c5998b2535c55a4c5982f6060c5814b6d96d22db45bf8d810c3e3642629cc531e26067c78f4c53834606a47d54c4f809a099c03f4bcb834e3ef25bac61d17952db65b6971b16dd2db6312975e96572cac5d5817d14c92da65b486190c2618346bb4b6996d22dd43038b6c96d318443058b68988b3114b938cd8988b5ccc1f383e31801307e3cf836896b334b460f45158a2a182c30c8b5898875664acd8196983f33a49248d9098070bec95586da97c31e2419783c1218929c65388be097af0cc41164a7197ae17845384bf98eea15845fac427001d0cde19b818b07412fc63be911296bf45fc5af914e976309b41398358970318443058d7496bf1a7caf34b418c2218746c74b23af6a1592589c1eb26bd2bb614197c095bf03fc158811dab160472510c0f52aa1207642e8cff095220743008a208b83056c2e0925700d92b761eb911f2fe9110e3c9860b0fc10316adb84af2859002608781b30311001e127942910660314003800908852b5e0b7855b2b712b361d69286959709a41aa4ac1890213b49e94a918c16254c47f93970bc22a92540c17f076129ce3e3870b0dd61b6a523c17f15c902deac580b6948b27943ba4a3b8f0e159a51bc433026200ba515c49f0849289e015802d084a279409a457d817202ec011938686cb0d942be46f58dea0a1c1df966b04564ddca9f4a23848e092403e802d08c1288642e89b51b1d004e0098c4e824f004c0934a1f802648aa201c01308052876009986680b7004c02d4a1b8026487250cc0132f65285e009936a942b004cb544a1380265bb2508c0132f1d283e0099372941b004cb29466580261992505c0132c3928260099236940f004c9294a0580264fc20cac0130329280e00991469403004c98349ff8026367a4fec01326d127ee009937093f3004c95847f180261fc24fbc013256527d600992b493e7004c95749f1802646d24f5c013239927a600991b893cb004c8e949e1802646ca4efc01322d5276e0099170805f004c017407f802601fa4ecc7cb0325275e00986ef28bd27567a7829d2149274e38696c693a3300c1f583e718b1273e3b797b1001d27363e497529397051c0fb49c98ede1d943b5875d2efd2716009848d2429270e7c481bf1fe527060ac813a8a27136432181c10a26449cad546698e1619a201dc479007504b60b7812c937f1decc0249bb8b5e2d7a4dcc7992f55269638789a48d2f18c434b465b8ed6196a4dbc7cb262526d62f089d08a2b1f7c28a485987ae2162343c6cd0d0d26ce24e92ee90e7187c9a2471d81f21c722a9c46b0aa511461978450894b099caf5403f894a00fa299c3b910e508de1268236893714cc24d453d8a7a5e224d8c53d233d26be07397d2935b1e2499249ab8f124ae21aac78906a90d6e3c4835a86af1e241ab49a98dda52024d3d43d22f5269624e967893471bb4bb949a18f4648424cfc7892c4d26763d5948a932f5e7c98149958f865ada4c8c0372b21261e1d594ca92ff1e24a3d4677879619da4bbc013092209c491d4971838e4d7a4b7c2b72a0925a60e08157021615dc40d95108077191401d495fa10242640e28f889293004c21d853b23a646e405784cc922b17e44c14203922a080c4a48a030bee25e24a4c915040617742f0896e922b080c5148a050bd625ea101d205040523ee36086c50a090bb62a7810b02ae511a101c63d11f60bb44a48a13122a0194031820292bb26642ef899e92930bb403280630406252448a8a0e92930bb448a85e112e124560278049211a3e1c26b90889217191c84648fb946e28c42f0899291bb122c21d86a891b70c6cab848c9a7e64a54138851d0dda1c3c24e967f098a03f4213800f238a479c19248c389fe13e436d42c385860abc17a48bb878e0e541acc78906b122e62c493409153059c0a581510b36515a446d1c309fe4942432c6a32331217e95580e101ba14a404a87112691210e26885150c4618245ba482f8026334a414c5d7034612c4563481d90ba))) (q (ReplayFast.packedGroup 6 0x2092760d68314ca0ee455e4ebd841a090275dc6fb05661b6a75cc885187d34ae69590269d6f0124a2a808b13c13ad60d481ab1e393ace0cd819d1e9d37ae3b18dea9d631bec14282cc9d5f1b04bdc4aed95da4f7c1664ead8802433a755c1b320792d5e38d80e08c032d5c3008b570bd62dca178c2f12385374e6e990609d4f52fc0f74e5d9cba295a752cfcd0a9e434273cce791f713a8e15d965e9d43009c01295a92bf13a7eb5f83c6944b20745124e459c8a295a74ec5f13031376e1c982930522376a74dd07b1fda06d48104e99853a412274ac49d24993a461e38e289d1f4f7c1ac400782b2001a00cc6c70031370e6e181f09d1b128404e4d81865e5e72414cd8110523a2e0d281ad1e312d5e5ab85ed16a53a26a0683569d0f453c67583589b0336040d68f309d0b0eb41dd83b717693a0e139940c9053406c83b88291e51083e34695f9041e457a740c29301bd39fe36186d109892f5e5eb83569ac727a46b18e109acf52dc19b8d669cfb0a4c0174bd797ae0d4a73dc391078d289642e8a251605249e36989269c631f243308e312d3927863b8876f13c139e60cf90209cef28141ab4c798f2e1e643ca8c789ce70d5c1a987710589001e1b180069ce305bc9e54d6586620d6215ec2bd250935066a08d652de23e8a5a7c3ad07762d3a4dac34101b520764da881c9cdf06a47984e5d8bba294a725ce55034a38d2226d4f30899391e52b8a591c8b177c52e4e43869e0b32720c26319d538f633083912ee938ee15682bf0db538e636186d3059d38ce1a180da9c630fcc0c84e2f811a044c0cb4d819e5236048398829203538b636097669c5338a40d581ad1e1138aebf88b249c533ca40d48fb29c4f1f24b4e4e2589061192157c2af2641388e244843e9c43066c7984e1f90f61c6cbbc4deb89861e123dec08d2b191a063e49691266637ac34047bb8df6132a3a3c7bb0e8e1ef270ed5a703ed386e0d48f369c2f417c202907e90b3216459d83d116890d2e7ff90df06ce42aa162c2c50695385636296b29c2300bc4f284249c1b177c2fa8d029c1705a4ad3415d82ba54da704d08d1f06136c8434e05806600dc0188f109c070d8409d4dff806600d40188f0a9bfb120c92c49cf8eb6273a6fccdf721c640341b190b49bef37dc800835f1fed37de1b08367215937d61b083672095202ea9a86352a291d7e3af880a9be71b1cb9249e1824627826f8c1b5203537be82d9069080e41ca6f6c87b104b1c6c965462b8c5620947b981bf1fc9106e20d802e9bd7107c22f4659806a196423b94e68f031e0492093a09bd30134131807e9387270c8404de78d8e0a2c1419364818b11cc062482b908220acada4de3809a01fa6f0cf7901ce3c926eecddd01de03ac77e4ddd9e62039c7c1421f843e0d62301c5d70c05376e4f285690246358a6ebd0271f1206cc7f9490784d209bc1ac477fa51a1dfc4834dd583a216a26e9d079080e41ba6e8c28f25760c126e7c04f08fe01fa6e6c7ab229d371e07480ed1df93716085813e9b875b4c06f421982be055c7f74047808e08626e0c2d705b63d926dfc1dd23a936de20c802e9b671bb4be24b698c22181c58643e787ce2da47364db18ba2174c2b685431b4b24849d58b9a9a6f120caed4c5b82d217425ffc03725bd2da63e387c9100d291e305861519610f9e3e487c7100e0f9a30bd4a50e7d0f9e1f386431df10fae306861687cf3bb45238b691a6e072472381cf03aa3b3477687c90daa478c1f383eb079632240bf8aa887d73bb41f38e2b0f921dac3e58c5b19320d9c1b0929f1d124ce475a43e78f96182c1f38c5507d630321f3c3e307ce2ffa69bceed0daa1b2c2838a47948e182430a87c919121f2c6678db91b35291e77687cb148e182c658cc691a65291e5b487c90f9634dc6588da5148e391a6d2c7c918da1f2c65881cb07963b325b4ceed0f921dac3b086d50d962da46d885a31c5605ccaa785071bf214540e08da49b6305940a581191c8e553c77687c90daa1b2c2838df90a2a06ec6d2c84316b9367e3e4863a9b2f11cc20a80c49b1b1fcc4034d8589ae0164a2885529b0727344034d819e6a40940d090769af707449af4d778f120d0c3ba4d7593d618f26b5d415085535a613182409acf4d3c0174d65833a06847844d41a4fa3eca412c62b037206d47b7400785b2001a411cd41104a208a6a0cf731fca0704812496988da13544b44ac38a9e12cc0d48ac2963f2c7c25884ad1eb12c7e88484b31eb91ff63fd81d90ff92a5e7c884d721a527567cf84d909aa3e6a00bc0171e762752152c2a51e89015e27e80570ebe51b224ac37524c5015e02b8d4106620ccc1978327100a2c7c313849514c62a7c552827d07561e4c1c2921312aa21a48e487e5152e2a8c302861113d64c0454d4495865e015c58f862706620ccc1938db90f3e29d43cd83ab24ee1254bc1916124262b3c3828a8d12aa27a457092192c0a147430291e314b5352e3058af6963f2aa448fcdb9164d1256197862700ae350413e83ab0dce49dca3f849524261bfc5708955163e281c90c86050c224c0457e4057865e352c55e86eb0ebe51cc3ee8abf067e0cbc5498abb1a962af41ba8ab50f3235043b98767064e015c4a8894f1222220447c89b906d204dc1178d650b5616cc55885a5088a247c55b877b259e57dc8c18ab8923f) (q (ReplayFast.packedGroup 6 0x2d043e583b9077629bc5818b1715f22da43ce8d872cd614c456d81790932238cbf14b41944a02ac3e58d7f1b1e36bc58a853116821e741db81a517ca361cb348c230792126447195dc9673429c0298b39100e435c84c863b0bf2177c1dc8a6d215b59ac0f296689673201c59c8053213218dc785c8c91449361e3778db3272259fc217843505620a245c0ca0521be0d6a59ccb811e16361a029d0c3215a2ce466685e100a52ce659c90a69e17181c78550df826204cc0178fc319712ce685690c316720eb457f50d78c82425a59cc807075a2ce4862c5b3212d430e85685df0bf22acc40383af20f142d66c885ed162d42861d790a0a15b5d64853c80720f142861d68b14a11b0eec1d78ab4a11332ec66c4fdb9fb6335a7fbc0f9281d2d9e3908ff696a32e0c5a88b450a1e2d9a73ac6c50d9a1d026eac6331baa200a32cc00f0cb2264473a50878da61b0c32886550492453cba889269f3f1ea43c487191f3d19ae3c486a9210e1c4c1a7866aa10f1e242b4906d8abe0d626cec5e10bf236727e9c70f0a3a3f4c94a505faae202e4ae780910a0d4146b1290b91dd1412e1ba8adca093331c6dc8c7ea08b32246dc8cce843f0cc410f42f185e249ac3a0503f8566537c25c86daa06733646dc8c92a05332941688c5c9dd73bac584502189821d0280ad7f916513f6e7ed8dae9f8f2f542f58bba9f8b34442f58d909eef3ef479a819b20493dd61688b3e9ed73c4c58b4caf995e331a789ca9f05a22ad2781cf6b1dff3c0c16b82db1dfd3c0e7898f029ed737040cd8f6b05ae0b6c7ba4f6b9eee0b648144dc19b823f1416c8f6a9edb3db416c8fc69fff1c2c7ff4f3faf963cfa05fd28d017d3c6658b8adb0e0a2c545378f192ec62c5a806cc6b0c4231fa478cc911b4e23c461f4b3996722c22800c6ed0db20a4c6f984cd0a4e454a73ec1232fee39f41d34fff9dce51c27fcc4cb0e421b6a6efc00f096612b46ef485f81f2217a7fbc72d0db53fb6388977d0e791dfe6d7877f1b453f9e248848d0e7d1a1638586a30d093dc67b882d91ff136766cc98011b393f8e1808fdf8e2208fc11d92ca9dcf124424687429da31224768446b801e11dc2358ee69fb70b446484dc38f925bec95e8dc29fa70ba42824fd187ba41fa7e5c70d2e11357624b8d5c9f870c84191807e9f7f05ec8124fb987ae31527d9d41b0e7d3ebe37695d28d670f343594c6186c63182220c4410995390638d828d1c820c2a220c49f08813e0626c84d51f013eae848864321310bce17382f30db53e360dd8f7e9eab4a8416b82db1f193d464258920800b11b40024f319fbe3d540cd9044854b0a947e64e9da07e3d440cd8fda9d332834ab74cef8f3616bc6774e5b882a11ac2274b5d836207fa52fc9211036213252dce671c6e06f472d4a518f2a3a72527d35f2cd9210e7988e9920b51e563ca8b170c4a2c0a3cac60d0c322c32311ca5b14be29441688a4e8a2b210c311851516b9142e3ca850a9b7f36fcbc54ee5a6723b9279dc7c32d951dfe36e877e8e9f0ebc3a744cf82ae133a226c44d1e75249e36489269b8b055c6e24d2182d64552647c6eb191d29ce1368d208fe319445394431893e10c232dc70f263514f63b2865a8947128c29e439b87361fc2509c7ab142528463d58a109d3b295c52f860b14b12d96b868e9d16c93e7e2818f3f0a0e013c50343eb8c4614541f54f9d87a60f3459d414d87b2053275dd58b1d753e6e1e081929f130f3cbea4f8383ee592408c802e9edf0e441fc4f67878a55c2669c75b19a509d6106820b04e9305e2fb85e1182d3d963d496de9ebb18c43d496f303ce55ba7adc1ef0b1207d27acc4c714493d5e3cd89bb30353d268678ffd06c242ea1bcc37920c1288e33f8a229d931f1c1e18ec89e7f140c79d92789e7b17842fb85f319d93cee36886c90a0d3b2676481969e7318c42814f378b0e163c0fb4f2d8f964db278fcf1703523e821cac7cb072a28743ba4efd9dfa06a47b14f1d9e3a17842f98c269e3b30d42f38c289e333c6478e8ae50c162b6278ec6090c2a2c3278ccb1715b618845814009810e00225cdcfe317364052789c2d91e7d3c467a182dd1e7920ae077882a9d773aec8a94f0b97023672626cda70bda362a5f3cfdf033e41125e4cb7517922f9a4e8c04f005e279420c856887bf27446268cdf07be3282626c9d118993bee313899297f70f6c5fd4ef98582457403a822c9c2f385c8364ef78ca6194436886c92fb93bd66888cff0c3a33f2779ce651dde399ca2a4ecf9d9e3d5c2568f5a9d9f12c4259910699d33b3c6744ef18bf2178461c4eefa04a068c79a4d4babb207c25efd08d09623cd25b4cbdf162e2da45804bdf97be2da46a54eeda0ee06948124eeb953a0b445594ec59dd63b140d28fa29dd73b147d94ee9a04a067c7de4ee5a7be092419883549dc7127447d84c49dc33b8478c81a91f453b860d1819f1e1139be7378fb89d6b067c75a4edfa04e3fcc0db90989dbb5074b944edb8396374a76cc7850b9127564ea8f9d1f3d3b5e1e382c106b13b2e7658fc09dab03ac0788f909c37386c7df41c19fe642640e08f889da73b4c0ba83569da70d5c6f0d2d706b5371e6e38de09c4340847108fb89da312342634ecf896212b47964ecd940a0d6a765c1ab20f1150621085409d93548c3304ec58356067c80d4ec3a436) (ReplayFast.packedGroup 6 0x17440b785189793201c83c915d2e1d230640398028a33201c69541958b9206543ab85188e9f0a34b2e45198e9e1464a108807118244d4462d67f14492306184942b21720adca0684508e9f06542e494210eae201c77392d11ba514660ca85c90eae1d3a0cacf0b078206521d8c54722f24a620cacf0b0dd617243c3879b28420ec4899819503ca1f5439c87230a322d6461d962527d6131a28cc7c71dee5dd4089962520664124844861d1b7231da0cac545286e3c2c2e483b122661bac3c383092c6e50843ea8739032a59fcb20811322ed065637585c90f0e1f5439a87230e7244cc3e3879b0b5e0c24b1b9421036230ec2688bc903c655cc6ee844d287a5dd4ac6810902262c8c94c8e6f1c3617440ca8c4508f6055416a8519118a230441f884b248204ac0658f611c063da25e4c545286e1bac3e3942117923bdc622977502264a6261dc5450f8e18dc5ac95a92c4a4fac0898ecf032e5dd46738093187637ea5e4c0d91f065da469b982e902f5a143d643b19e161bac2e487c7075205e4184942122e20f240f281e11d921c3c94d8fe7278217440ba816f139e5894bba90891dea047c27e83591792085413e9129102e0ec2764cf0b0dd617243c3830922e207943e3942116b245ec8b4916b2c4a0acc7648fe51bd545ee184917103ca2d643cd94212782503cb1293eb1d9e317a8b8cf0b0dd61f1c2e48309284250dc2a2917122d2273c8bb870f2cfe127475d51778f0e1f1c31b8b5922d6589404682b31d923e0c6f587112a2945c678586eb061250849e091770e1e3f9c2e8816f22e145e620297c6a2ef0c249e0863716b258941a38e16a2e31e6c94c915ba9b640ca785d4210e9e201c78591349f9f222456b8fce9fff18dc5ac8ee88f7b18dc5ac8eee8e9f5084403970f0e9e0f1c83c474f900e1bbc3de8ecb11124fac0b7874f2ba2344636284c48f7b1bbc40385c928561e243a7915b225e1ef4be891690ad212fc7ff87408e9f201c0bc8309278259b444493eb163e4c746888ca71a1e1d3c684516b8c6e2d64828516991124fac7e7c16f1f9e13128b1c16f1fce174289ac637226945860b78dfca2bb59ac2f1515bacda3b46768816f0ba13ae675c8af915b62a7c55a8a89110a2c4275cceb9198e17b466b4eb9a27a456c6118c4d0bda3ae46485139ad5644e28adcc7f186a362c4428d2ea2ab0c9c359514b804a465c1835147929a45062f6881122811f9e1e18dac870f0f441c387e6a28730d49018bd4950335f45405141a51a362289ecd710bda35fa89cd6a7180144d65ac9098a2675f4407e95ff2781449e902951a992f407464b8f2aa1cf0f1c198822106b13b260468ec921712f2e5e59076a16f4a345874f35ad8635025e5cbcb1e69425eab88d409c3b38740fa503185220cd4109501b8ee635da807c57721e93f9638883f89f9f57447d9400781d2001a362c6c50d9a1cea36ac6cb0daa141a7ccd0cf201e3e648738007216d246ea62891a9f3b27ac70847d78f0e1f5a7a3cf471f9e066c8184e39a03606dc7f44ce199c241fa42bc857203a070c7f24b3384323eea0aec25b01d205722e6c9e50b992cc67ce8b3307962cc26bbca01074d0b2671c8d7705912fe63ad87710ede2fe283ecbb30b662ea20dad02320fa06d47f74feb9fd6425a353c6a70d4a01fa88fc4872cb53c1604280871e090e66a2483990526048c0174fb38d8a1b3439f4c4f851e3a320a6c14d10b113fe3768fb28917122c62742e989fe0ba2029d60d00a5444e7169566a1231b1c367873e9fd74264322909090af06dc0de8fea8013002442b958093830d844e0510980ee46aa883d4bf1d8943ae5be85ed16dd31064f29329005d2f4e5e98c40a16b35146b0861d1a99416e089802e9fb73f6c3cd4dafa16a36ba7edcf6b1fb642d42f68cc705a231fa794cf290346406a1f6c77907d9317e6538d1105a2317a829cf6b0f3517f625e95ae8bf717ec68785fd1abd02d608280b49f0b03fc7c295ce816b02d471d8f85a60a1302670d025036a3fc265dd05b19c2191c7c282d920a5326665d8c98a1c71d942b0508f80e65982022c04515f9416e847905aa12b1e743cf8a9aa11f191c82e507b81fe4f02618c23f061530ae83e864720f530968478647212916de61285b70b5a30c2612cc2b0b66309286bd79929751df6c06829504220d522a8c5b70efa1542861c6db2b16603275ec2651d79405655e90151649429e3638304800300043ad86c30fba1dbc3b887690ec62fe4055452d8a6214b46a24f198f3a1e7c63b4cb7998e17ac6534001a80200025e2cbc5075632da760c7051a710ece1e8893d129a223c40883b29d0b3a1476048e3a29e082c1808294816f02dc4714d878a4e149403f407b80f64502029c72100a52d06142802e9673425c3239090932b191c485d64d20f9238e48590928fd3435c84c40b78c82190c84540538e5a03fc05b4001944a238c02987e900021814b1a8b588003014c4718a251672000485a87e90f9626542f68bd5240630d41468b40932b2894403879b11923c623f4c7cb050e4e445ac8637100e43f2000ca25015635fc6c78daf0f3a18746c38277050e0a34148829320022f9461f843b085e0c443f48da1005e254432586e100022654a5d967f1a79361e6d78d8f1afe187451287cb16834e4431b907691c72ce40298a250156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f45378bd31276447435a974102f258e45444bd3962a2dd6299879a927b100c1d9897b007e59acb3483bf039600021d9c403162a2be458b8ab5127a29bc5b483b2927b100c55a8b1515f22c5c5b48b0321420f4449e85e50bd225345758ac9102244bc85b4681959217a458144038d02100c5ba8bd3078257fcc0d4945928a14ca5e9c4031b5d2dd67e284038d022f4c376949d17a63c64340832f0f962dd467385e31842100c14697e72c724e442498179187631dc6bf8cbd1b1d31de37285ed1a5e1c14815879a984330ec6108c7699cf3c64b3490ad0dea59ac1e4817903c21f9494d894d237633541dd914699ab35fc6c78cd51a79336629c932896eb2f4c340860516b25ce494d8b752cd20784b354bd38d02527c5124b75a4862dd49018bd2997b14c42ec88e912a646c4bfa8c6a991b0f6c9004c77987e317e18883db226e5d0261dcbe50bda2f52617c0eb29a2145a610c5ed22852e6687d900b0ae643f2340c68117325ac465a486fa28a21bc9ac4b998d02606c34096b11a8a353485a83ad1a252a0637f8ec08d033f6c3408cd921122a04aff83a90f36412c62b4a81996e1a063408fdb0f360b4461095ff078a31fc63b94db173205fc5404c218f360b4463f8bf98bd6317a1c5c7c507152fd661a8c2f184205fc66a46bb8dda4a6c35d865a979324449b14a1d8ec62fe24f0d28d0f9e1b94538492797aa33fc8978d888d0340cc3cd43358bda331a01fc5c9007e15a419a803f0d0216ac3cd8b150ef20fcc54f936f125a20442998829acd229ba340c03f0b9215a419a8ab50f3616ac3408b14902f4c6458747bdae3e2a7a340d815153d0cd601f85c9066a15a63c39472866b00fc184942b28420cd42b483f30e1a1ef4b5f86c7051a0a4c3a780df1fce316c0f74569866a00fc18494210ad20fd434083c7102e3ae431a8ec52c6a222405d8828902f1c343e483090ca24ba42e8816f1a824c1428c4681807e15a438683350f92508437786810c6a205c4938ee12cfe22240b788291dee57444da87ed0e75249e18489270906123432d8ef725b5249e2e49637285617440b4816f03e20354ad289e12722147415682b12ace18b43544817807e1a0431a870d2856503419a87c928424ba42e8816902de07c477086ef2b4a45bc24e82b31ce51a0601f85690dde1c341fa83350f920c24a108eb90ca24ba434085d11b1a05bc9418ec525b61bbc15d8ebb207e39d2340c3090ca24bfc3d392e918b6370a2b4c335007e1f2418494210f7a15a41e388170ba2123424486811eb202ec73f894a902f05a40b7909703dd1ef62e4863524ca07cc3ac876502d252fc59185d08ad31e6c01f86ef2e1e1c3419a87c9285650842d5940d124e15a4340828306365ea47f394f70ba258340b784f50f7a09148a790e705951ef63cb87a725e21a3c34f87bd19ae363c6488da10a62192c3bd88208d030cd401f94211d720c2497485d102d207bc75080de8ad31bbc386830903e607d440181692bb217440118fe70636037a28cc0bb22a63e1426186ed0122131219ac03f061250ac28c83f3281a1c342b481e30c6a59a485c8681066a0a348d2830b1c82453c1cf88bb11124fac7ac4335807e15a431a851907e658dc0f1818b2cd21a04712879b0bc650ac0c685c90b5644f41238a251ac60a4419a8213044a205a340c70d28565034184921b25d217440b78a1d051a469439a872f0d0128763d390b90e1a287401694b72b5222ec9ef868c943b1e9c90d82412bf21a1cb488a2525da1c9c39984c88f7b1de43da9141125915a601f8519061215a485c88c5284258dc18485c9007e146470583f30ad2178c386879b10f606340c58a1d0f9216acb9a828d0f7a1ba489e8817902e34f46d389bf1b411ba601686e9044a1b6c31684a6902f1de405f89431282244447c936f191631acc098c8c8f7b38946b18a248cd7205c6c7456987e659a228cc03f0612508428c81e507ea15a497487bd0ba242e41e3866a8ad31514a1b97db0ad2196c51249279afe32f4c0a8c76902f186c69e47bd8dde1c343e486510f4e50f43c48e308a3300fc3868545286e1f24184942b284214640f186352b5215a4912892721720f1c3de824506161b1cbba81131c511ef697485d10cd705bc7144569abf23ae228cd42b281a382c2e4803f0a8a50dc18494212fd621ecba58197048a5f6c3ac87670226146485c8e908a335fac0cb81132b1a151437797a92e6a196c9e08e290ad22c8c21f866b26b51136b538c8c87870dd417041958dde0c6c1418e1f059900fe2e4879b007e0654375948d1ed5065601f8b170f3616ac58a877916d24d3454f403f8b9200fc3ab803f032a50845e4403fa84217240ca83c30a3223043de87870f8e0c24b1b942b078a0c9401f80d91dc2222456b816f0aaa0d3c1a08131089a016c3ba88171f39230637587c71d4602cc15d94bd01221ce486b8bf50989146646083092c6e50ac75182bb078e286c19243c3832a508461d87cb0a321bac1e18ce7188b1bac2e483092c6e311228cc195284214626fdc70b0f5930ee0ca94210a321bac61d8ce78f7a1c3c7f385d102de3b8261dc5190dd61f1c2e483092c6e30ec622c0bb22a64c1401280231f9e273c50b8ffe9877146437587c70612548c1598c3b27223f3c7ff4c3bab4a4b6c38787110c6e5eda28cc8071dce) (q (ReplayFast.packedGroup 6 0x3e92682c2831a0a0b3244bd657112e10146894d47a53210142a34d3d98d61ab462b4d399d163ca2697c6471a3f3ccc0d190229a2740740cf8fb49a1f273c8c4458b8b1649e2599cf811c11086610c8b3302b63e82683cd07211611d48414d0788f211cc8424d05a6fa465418040d79c2a1bec06b8eb11b6e132267fc249048e009403a80de99f71eac74c42f581be0a5417a4cf9a7be46548d24c93a01a324a673c2db1f15338e63883d71ac114b61e8852c99ab09948cb4cbd860203ecae29305229532de14289f8903f11e440f4ca58c8a41ca63cc159246131de87c8575201130eea5c8f8e986b0c640b591930e8130c62b280aa985320140554c2186122d6a4cac99529112fd67ea903903363d325adcb5b0986158a03dc07b29252f8e0318d0497a717841d94b97909a04ea3e7cd030f9e32a25bdc5f70bc2329251bc5e10be6355a50dc5f70be6338a4f0c5f70bc233ea4a4c19b208d250e2868648927b17842f98d52924f3ccc0d48fba924b17e42f08d98922717dc2f08d06920317cc2fb8cf88faf58cc9d887d691d715c42bb90068f1b3c5c799878d1e11239e44a8405203a068c79548a1a02e068c7924895912a406244bd019033e3ec244ac1a31e4d21b6770839125311e861ba886c892f125c373864d04f21c0c3d048858e1e55c494d905e90df00b4231486d87a61022233ce25243e119a414c3d30e064d6240bc6ed099520561a383788faf02e405d9571004601cc6a347cf875a187468947bd8a8a51d23d7cf43034640b2297c52f299d1e8643691448e032ef41688b948d5b1c141c346759aa619ae1688c6e870f05fc24c8621070d186e1688b968bab140c24286c487170f2c1c545798ef21ed22b7c16728b114b61ed85d487171de41c54387875a0d96938980f070d088e31692f504460d9218bc25d062d0e2e194838b302913864428c26889343cc878857320090ece8228d9a86cb1bec4a4403f876602fc57c83650c6a112455a83f32b3e201405f8af907660d942248ab507e6030c3cd96dd153e00fc58a87790af22a241ba97051051112654f863508921e6c0618375100a1bac97f941d0fae2c4454483a905c1112654f8329162a1e6cc0a877907960e2e35697030ade21fc4dc4365817e0ecc0618569017e2b6c57c83b307162c0c24c861b09c22c4422483f301861e6c29887c3162a1de463b85e915922a7c1ba836527ba1b7440b44e187e61e6c3cb80c3160614c43e1897b0ca21e9c5f18b1518ee1de42f48ac918662c3c325928d128224ec49288e1064e17640bc8d7713550d9622487a10f9e250c4a0891111a25a541b28b7a871702fc55a83b3017e0e2c2b480c2871702fc58a80bf15f21e6c58187790f7902fe1d980bf07160fcc226c52f1201100e1e9870310dd0e2e05f83b3100a0e2c29797ee87170ecc05f880507161e6c2d78cb5297a32da1c5c3b3017e1e6c2d7838b0ad235121c5c3b3017e1e6c2018805071614bc956438b98f216bc1d68805197a2f4c449817f12220e2ca39923f0f0e3564638928f1851100e4028be325fe0f241fa879b0c0a16bc1d68cbd112a23a45fa82810ad235342968d1f02fe5a321c5c5311a72113430d8499112d02fe1d9803f11d602fc6d3838b07e61e6c2d78d5f09c2523c3b3857908060ea449e4579a91e1d943ac863507e6567c06c91a70e7215848c38502880732446d38c3f06ea100c45093310af1100e38183d310ee100a2bcd66917c9138664883b307e6363c6bf87a10e1a19ac69e849908921c042bc8c3f051a1ebc47388bf122213846d586748f5f28d450d45798e020f4c1188b7b12262054201d66926b22f921c5d70f017e335c4758da70766363c0bf8c9106521e6c1c5837513c2100a1c5cd7f1b1e14c43d0866b1a7a308422488e711ca0e2c48888d1126e1ebc2bc40bf8766249c3b380bf07525c3c1f9893da622178a05fc03f124e1d643b2879b0b5e1de449e80bf128223ac2f68a3697ab5a3c8c3865a946f23e41d986350f3616bc3ac870d007e28a46a68d8b18fe0dd4afb92cf0d1e3624af386af230e60bc1128a37284524f649e879a97a7362c63f8d2f17a630d42248701046258ec44940bf8f9e02fcaef49e1a3ca289205fca25258a02fa493c3b3124e0fcc63b83b3124e1e6ca47893d91d644f42f685af187631fc1ba8a251b1634bc22493dd0d221a3c49e48eb87661c3432887a72b7e1e6c2d789e11abe32441ba8bd507e6523c8e8832f135659a46bb8a0117ca178c0bc818d03c630844f288eb11464cc46188c3e97ab27846bf803f07661e6c3cb87a719220dd46c787890ca21c343e48cd707960ca433b817f0bd6224444a8d0f110223a4376836b18425a7431a96f323de114c81b85732069286e6108179143628924f0c3b30f3616bc3d395bf0ca21c343e48779124e0fcca47832f135659a42f18c3b1aee14ec29c8a01031a00bc37489e1128223e42f6877918fe2f54afb83752e0a1a3c35a823f2d21249e3cd970f0b5e30ec3bc8335124e1de44a088810bda35c463f83cb0d5a0ca4c0a856f137132f65e9817f2271249e3e79123251a1b942f6892698ef59a42f14c3b8bda3532610c66b19a92f4e61a928718fd24f69368d888cd719ac6bf46b58bda30d2201ccd7187e369c1708c9087670ecca4f840320a50ece2018b0307660cbc58b8af90f3a) (ReplayFast.packedGroup 6 0x529c1bc4ce58f12362ca398ce49b17362c67294bd1f630f0405f81e512262dec1e8908099cb362c5ad82ab124927b6be88378924b02fc672881d0bc227b44928ed12189362e5ad8113274e3e6c31d8b5b0c720aac73d921b078e044cb1787890e322074bc6976b1b163b443b28561097a461c47d4fa785562d6c1e381132c5e1c346c58fa18dda20727cec9c30c013e4e84d879a99bf4f441ac4ca199420f2c66f4f8ba2b61e6a7b5cf5707be14b462885db20893b8e9d584ce99cb42e4b288e2696b72d6c155966d2fa242e49e8837896b70794991472b83de55c468f8ce50b662492277c0bf0c6e13bc59c471f8f121c4c5ad918922c23b8c31b43e98e3e1caa1f2c3e907ca315a797c70f0c6d389e7c980be9bd71b5c8c48a4496b74624444468982de37f4ae88688948b1b3c363916293b7155cacb490b8db21b3c36b863d26ea18ea3fcc6c71e5d12ee2c48f6a85570f143fc8d8d100e1c3437787c90fd60aac0ff953103ae18cc31a922512161b6c27a89db0dde1f2438686db0a2254c45f183bf078a0aec08e96e52ada12ec7d9816b263a1aa487395f893b71bbc4ed834f2a5a0b324edd42117c60f144ed84a1093e281452282b52e220d62522c7891c2a088425349db878a2072485d42117c60f143c482850512129c446c78906822914a2d44a78156108e4f2856485570f143fc88070e1a1bbc3c483bf0fd6389c3e48d8d05560aec2118347136a129c31980bf0adf249467285b31215129e9af94551ea9108e1e287f9100e1c343f582ab05661f246c482bb0dde0474ab3958b0f120efc7138d8d111a18cc31a84bb1bd60ce43ba8423094e02c42b781ef1b56276c5ad80aa9bd70efc1e28ed70ebe02aa446c3c50ff2201c38686ef0f120efc3f58e2705561f246c48d8d28aa22344548f54911b515476b90e706663bd4315804b029627a484742ab878a1fe4403870d0dde1e241df87eb1c4e1f246c68ee106820d3c8c7877505560b3436d87390636223431996470aae131c40e488d9dc24d7c4468f5485570f143fc88070f121fac38686ef077e389c77083471b1a0aac40ac8e711411fe61df83c5102a1fe4a0480fb2dca08140b58ed723be02aa3fcc3c5102a0aec16382b31f160efc6f583471f4218cc05f83790f921fe43fb811d1f393e863e48f1b26be51546cf4deb8f921e2469581930c665a8c05f86611f421fd408e8deb0b922ce27d2c17528560df27d0d3c120f63e4e1848b38902b3e2c40a82b51f2607fc8c9971103b205ac1ac876724d13e764da8b389f270efc7c5966d30063e3e0898f8e902b3e2c1e2881503fe07647c9834f063238543dd8a249f271444a98921b0e1a1bbc934873d26561d9c9c686a89f1f1f2438686ef2ee9047e3b6811f2ee93e2e1e283bf1b392056c01920b1f16079440a966c9f170efc0c94f83801e109cb1996511cfd368e375870d1b461efa7c0cf0b0f7d3dfe37687cb20421d041438f849efb1c348104da99bae18026d1c70d0dda3e14a30874097071d04b1686ed2c652d163e5965120f60a1c260477f9b52368c348877e96872d0c3cc879f17052d0e5a1879316893dae7f38c5a9ed3201c7b0cd2d20f13d662728b669e0f27047834f1f9dfa4a640df8f1e9be341c46f88fe8942f009400d80230512285a7aac62b1de912ee6c4958b09753d363f587ef1c4d2fee48085f717f50af639182bc9e4f52f47934f47a1f6191c87b4eb1a0f23ac47e04f338e8650d43a04f2f841a069a795d0411ea6066c7ee4eb59d6a3c3c0d18fa69e533edc0d48f2e9a1f1e1c687910a8b8f171c0bb4f278f0e48fc9724f25a12219ecbdd4f1b8226066278cc10123013c5e31c930f0c793c36b47849d230e3f4a785c70d0e1e18f2784d17508c13bde4e780aa9b3f375c77a42bf857e03f46cf9661267638ea0d0c1a11e8d13be2778f849deb43ac2f085f916e5359e4fb83a69877359c0c6802e85af0b5c61d4a618f2629843dc4a3b8a6e52f4bbd8a3a9d9f1984b5142d9a09e0b647bf4ec9854a2fd42028f309d830fbc1469222873f618c1cf4eb99fae067c81d4839907206b40d58f148a2f145c0d281ab1f592266143930490733d3c0d48fd88a2f40f40cf8fd886c3145c41c889905a50d2e1b0834b20060d8c8584eb1833a409a750c43b0f16159a745ce8b21a93416a628d0497db52f47ab441f858e562c6c4841f005d2e765ce8bb3171e00e45f64e999eaa433c85482dd1f213a4651485ed1469185630a860b18d128ee37587430e7a1c3ca078529090e28ea745d0d31f2243446c2902e9c833d541524dab9b5654520d3c1a704812bb6363927291e333248a388f090cb1bbc7208aed034f219412441a19d1606840d38fa49d173c340ce8f1a86c30d2c1b0835f1fe9236e46d95149c830834b6642438cfe090a70fc06513f113fe46e84fe9c13179c61544bb897659ba701c2872ec1370e6ac932e823b03fc08e4d9d9b3a3f6a6dbc7211f09339e91293052445305629683df285e301e6038db918290b5e16b8ce69b5f42c485e82d91f2536ae18097a92ae1329683a8ca520ed36462d085a30f5611826c5c7cb2e25001e7be8fe920aa413400390629b130acc16386da8bcf31442f985e71b220f446634d718c8a207a335c93d0be628dc2f0866b196535663ac875d0b4535366a681a3033e3c326a6cf1b0352))) (q (ReplayFast.packedGroup 6 0x199c1c384b7189e2d9c13a8d630bc228c4516904b13b90e1e48985e10bee31748258d0285ef1e6c82490332dd60dd40bf8c6b203e3dcc26e838684170fec47341e3819613bc0f1832f0782363440387eb1356082c171c3c10155082e6bb804b2f0e18e431592050c01078e06584ef0556078c05f820b0b92086417b87ef2df63e14a9782e285ef0aac27780cb03c6082c10c85c9017e0f1c3e98db705c60d3c2be8637134a268c647892e85c739e4323973b2045086605f8ee12a5e5bec31b967f1e79082e0f184ef05560f1c3e980cb0f12082c3f787eb2df6515c10c958b0efe454a10cc4ef0416032c0f196fb297e3b82105c4ef05560f1c3e980cb043236dc4608637188a1c3c89387bf2b1612748ff939124fe454c50282e30aae17341058cde8433078c0658ee11d4e032c27782ab078e3b8409981e30fa6086405f86372cfe0a5668f891313c217dc2d987ce843350ac18489b50ba20864391832505d61a243d642199e5e3f9a0f1c4ef05560f1c402863a819713bc06582950092078c04982f707820864af289f885ef0a540f18192852b13bc1558789052a0bdc1e087d31e9a0ec40f28f57087e0f7c08997750e42506c79e443f9eae42e4b2889291c110f7e2f3929887633e6c17bc0ab052b032c27787890a6e08641e087d31e9a0a540f2943705ee0d040898e2f23125264bba87210e46506c388824907be1e6c5fc904885ef1f4c1e08d0f06724fec08f872307610a5627780cb0a6e0a52065c4ef0f12032c0f182f7272a08641e087d31e9a18ea17bc09303c617fc14acf9b04330aac3c483c7100e1fac79640cb89de0aac3c4856f07821f4c7a6857f08f61724065834102264f2c31d877500ca01cc05f90b9087e0a5410c87232ee90a56a1b96408433079410c871124460c0414584a50e7d08665fd8c2a819711ec2e4856f078213bc3e987891e9a0aac0658193017e0794b288c2b078217cc62840cb88f617242b783c1032602fc0658e6f0c8e249a065c47b0b920aac277856f07821f4c0c981df0432079494c80bf03623bf43c48f4d0afe1c8439c8733287a371c2a38e1b05b609746a397c7068a0ce43ba82951bfe199c06594c31e52501c0238833109a26bc3c642959eb218da065c79125323bf439c854705b6172410c86d9099a0a5418087ad27a24f8c341954b084a032a14ac2190c0a0a542db802d1286032c47e89012eee286a171d7bb1e4a575484840cb89a23bf402087390e6613a42908dc70a8e386c794843d04ba11c47028781101e0b8c920866f01963c7c17b8f2288f715bc1e084ef0fa61e247a6857f055611ec85c83091c5e15921efcc2b0a5a0f7c65d8c0688f715bc1e084ef0fa61e247a6857f08f615842b28341022617f42ab443f8e425dd213ac487005a007c13a8d87087d11ee2b783c109de1f4c3c48f4d0556064c23d8113136a17f66fd977488f707940d88309285655cc2a187891e9a15fc77e929900822c8c2e8815502ea5f1c1d887350e721c8c1928e1b1bba39bca1e82d504be11ec0cb8637021213440658781106620fc425812b1e0d15fe0908f2f2ee915be05584ef100e17f405f82ab078e1fac1978e7b0afe0d1c4da85570ade5f44b2889948adf02fc73d881d098e1ce42b7457f89de201c38682ab078e0e5c2bf9633184242e22bfc2ab078e13bc40385fd0c6a0e5c2bf8efd0ac64bb4794881d0dda3fe425b8e6f09ae308a2bfc2ab078e13bc40387eb13560e5c1978e7b28560c242bf940d0e1a1e241ac8b5f06160c941d845fd85560f1c1cb863927222072277c2ab09de55c44644593878e3a7c19796391d0113be2fe878909de1c7c2cd85930eea0d04695471f8e3e13ba3bfc073029d1c7e2fe94bf1a5514160b48d372b3a1412277c7f52e3a02ac46487bd09de18c431987f50bfa07bc1e482ab07521e2430294bd0a6e0f1c4d583ef0dc61e442c38565069e18b497384271a2a2ce43cd877f184631343f288f1228e2e12277c7f50bfa1ef40f782ab09de0fccb8e83c689df1c7c2e488c90f7a0aac277471f91921ef43fa85fd055652f41e3832f1a561c7c277493f8b4a387cacb47f58bfa0aac3c487f5103a34ac1a09189300602e405d857d004e01dc29b8f268feb1ef415588c90176573c7134509927e505428447bd8fea1ef42fe82ab1b46600a4f6c375167d24969fc8b6e8feb0aac2fe87f52ae2600a3fac5fd0fea4d7c6cf48c98bfa600a3fac5fd1a551ef633987bc8fc3166c2c989aa8f7b0aac1e385fd0f7a232431e47bd9a564d7cc0195711b5117f62fe86738f1251b22fec5fd0f7a2d6c1a081e50c625b643c49189055618141e3818d02260d3c1a08347103a02ac1e3839707521e249c4949925ce1e4421386730fc22ce2339c62d0f3619cc540877e8fc312dc6c546738c5a1e6c748877f18821f841098951228e08bc4888da70ce636822fec7bd0bfa18bc9918f168bfb3e6c2fe8fb70c7917f63de8b5b06820aac1e383971cf6044cb17935f0f1216448c4834725ce1fd44f6962f0c7a17f4bc6941b0a091fd63fa8b392b7a3e723fac37907d23e4a3decb5b02260d043c48ce51ce24f2c7d380bf124a18d405583c10f7a1dd43fa97752aba2ce2492cfa705562d6c492971d1f613e9e7cd8fa70c753ede15583c711920aac1e383971cf62d6c089962f1ce20d1c2fd8b391b17) (q (ReplayFast.packedGroup 6 0x39ac39c84c51d462e320d7c07b002660d400784270da21b0c62480cf0e721cd42628ea301a71b0c368800f084e13143278e531c3261a46748c611c9d033e735807a802701ec00784270d921b4432786c30ca239ac403952300260d1c4e78b8d019e5f64262958f00ee02ea067c7630da21dbc36186510ca6573c28e8f090c6e16940ba976e802701ec7358807078206bc36486d300265f640678a3d01a61b2436981ed2685033e0d786c90da60fec51e80d2802701ec73588070782548c0d786c90da61da40f18013019e1a7450e821901a70c0c06942198ee2194432a82450492453c03c8c9d27960d62009c07b1cd6201ca9183c10e66078c10586c90da61dc43b486510caa07b40f283f9060a004c734824506b20aac03a80790d3a28745d082188557092c03a800d29e650ac9a394ff0c62150ca0784a90cb1082e72981591c31078e0d786c90da60fec067869d0c7e13c40f140cf8d921b4c06781e3860e034e2968e58819f003c21386d10d8655c427884cd1fed032e0ef819280f70aac06780cb03fe034c318863303b2075c0e9920b055618140f1807b100e0f04375820b294a1ce4a9690d72216179c174420b819607fc069863300f6201c1e086050556482c0e981d703b218c40f18511265654c4179940901f6616c65e816b22163dac105913085e7032c0ff80d30c6601ec40386eb07821814155920b03a6075c0ec863103c614445f183a90f120bcc1a0831923120bdca2d94450f5600a412285e706021ebc2f985e11e3a0c445e042f78f124b9ca4c84ff070d0bce30283870be617841798a37127a412c63742f38f124cbc687944b06620cccb20407b819607fc0ec920b05561e2403d80fb27624c1437687d51d3d01ee30282ab0196482c0ff81d303ae076406986330c62078c288932b05e652940809193064a05ac38896bd078e1bac03d8f310e760bdc3c48537297a4a8c53983590ece16941ae8c8f046901ee90581ff0202144419296bd232605ac318863303b201eca5e8f3105ef314417b979f19420f5ca7542f3819607fc0ec920b05561e24179831915da51b474f41e386ca078c07d93b1260a3a7c1e08bec86cb1e6c1d4880707824124819904b1a79078e28881ff03c604048c9832502d65af41d841e38a224cac0ff81b103c60d0418c816b12362bb41028295074e03947c58f9883c70d940f18aed1d3e0f041d8cf8b1e61078e5f181032896078a1b2c79b0b5e338c79841e39476508c0f142f79ebe25247f042e99d3a191c79540d3819607fc288920b05560ea40698101064a252cb5e83c705d220141b242e98196482c15580d30202144419281ff2d7a19cc1e340d3819607fc0ec81d70a2254c45f1920b05561e2417483410632034c17b87eb100a516c3ba8d77078d0bde06582e9075218dc0b5953117c61444ab681ff05ee02fa069c16b2ada0d3c1a0891b15da1d0c73a8e9f0fe2027435e80d30f5a084c44642e9819607fca1081d903ae2f8c90582ab0f120ec431a82e9100a0f1c74f97f70526129a174c70d0a224cac0ff80bf284254c43c4921b1d8649a40698e870ece1d947c2807b06b2311c2af856705d2440a1d8c0cb05560ea41d880fb27624c149c88636876307fc1b2c0bf0c6e0bde302967f070d0bce288932b1d910ba672085b6852b091c1208029115909d69ef8d650481041ea628fec81a71c3479940cb8556032c067c7c7245d032e15584ef0196041c02480cf01a61fac3f9880503c71e241e38e9f065e27da069c0cf0556041cab88049019613bc1d487890c0a201c1e087d31dc20d1c1a0834f112a4624bd181e30c62205439c872321825524ae082130db6034c24982951c1209d214ac7890262106c97341e3af4618f4ab88294819f13bc06787f30fd60aac083957101963b844da81e3017e07a4402872a83c71e2427780cf0fd6032c15581072ae23b841a08775068e1fcc0f187d32ae218e414ac4f905d220520f1c049078e35dc05540cf8556041cab880cb09de201c1e087d31dc20d04ab888071dc218ec0f481ed017e18dc64e84f11186033c74a81e3064a50ac14a41e38f1237ac14a4107819613bc155878903c6041c179832f07821f848c485911b1a201cbfb96bf0fd60a4c4fb893f00d2019c031806530b63b82179c4ef05560f1c40281070cd63d5a173c789040618f478582e72b16164422b8a0485cf18f478589a50f7d082e2f985e1302224f2083c1e309de1e2429b8107065e0f046c1410783c6032c27782ab0f120f1c3e9810705ce082c6db90d705e60d048c4938929324b9c2cd81ef07f2252c38880750f7e237439f42f3a216343c7ad858506620ccc1fc894b0e22018c3df958b1ac50b9e29b87890fde27343df958b06620ccc1a0875f085e35bc8a9420b8f1218f46db8f811e1626c489393912b162814485410789de0aac1e387d303c614dc06583a90f121814770834706820d3c0988895231216449c49499139a166c08387350e72082c31881ef07f2453417982e70426124c13a8c2505ee590468f85e10f6628b217bcc251a3e17842fb87b31a0509d63cd904920665bac1ba817f18d61c141b2420b87f618ac10588591855082e4f6879a820f1e2497388951dc204c409986051142082c31881ef07f21c4417b8275020e1cfc24583052872244c5bd85f71a5e210c38042758e66) (ReplayFast.packedGroup 6 0xb2c00784270c9e0a5a156c1cf26bd0aaea8b835483db07b400742979c9a61a4b5d8a7084332c6c1d78ab6840718e41f9863683db15246a441e59df20d620ccc26d06a905362a6812a8197548c05d407b858a430a003c0130006001c19780cb00f607ac1d040cb8fc236fa003c013000e000c065807b0c66441a03dd35f1d89001e0018013000e07ac0ef93510405001e00180130f12001c3e5935f115226b2003c01300064d7c0038ec502320662003c19326be3502001c01300f6001c386814d00060794197966b074a0e84bce808f0fe652ec7bf400380f6001c0a680130e1a1f2431a8633017e07b4376958b043252ec46d82ad1d8a5bec08e91f100062ce210cc0070f12004c0f480ab00f6001c009814d0c6607b437687c9043201244059571197258344f481311d89086600387c900f61c343c48013029a18cc0f686ed2b165bec0f787411efa1fdc7c284bf15be25fc7628cb9148a310469180672c3d07b638687c92b4a4b6cb7d80ff1c4d079603d8007029a1e2400981e90e1a1f24a2a81e501fa4b6c76286ed2b1652ec18d82b71c760afc24f87a903da0864502834c83db4e241fb8a050c5625744cd41e583ca07b400387c900f651540a68789002607a438682970dda1d043f993d10c56339c5a78b3120e10a5e0f280070f9201ec386829683cb001c3e4807b28aa05343c4801303d207946e941ed800e1e2400981e90156001c3e4870d00f63e1407f92db097e4c7426082830a4a147405780130dde32e40a68ec528aa1e240f481310c724b9c50981ed00ce1aa462381e58fe63d520a6c78900261c343e4808d029a2d140f287eb0fe619844d59669231a52dca4190b90d8e1b64031802f083a13120f2c32f0e1a1e245c1950512de0c849f68450829b023438687c90f1238bcb518ecf00de1fac4b78b832ca245b456f400780f6004c3c481e5029a06c410187cb065e59aca2483a52d7a55c4bce982d0d9e023c44c8f85297601cc9e8909115da26b41aa982b100e5b8433195ff2b2e1eb42b68591000e0aac80c90691ef6419c6c29064855737bc2038f7920ae405c6c29058815b1e6c2d780ac852f4f4496d4219803a019409a420380261e24b918d9c83db004c65c81310f124584389918906865014165808f1c2105360f2801304064ed403d9455029a079400986051eae0fec3158b51168621643f29071129e0eb447c8b4716765ef45a6414d83ca01ec0098789029a1f2c197966b074a515436786d91f0a18ec31e85912f7505360f2807b00261e241019455029a03f41fd862b03da0c6c6d68b31043107b69828f0b0a3105360f28013040601eca2a8ec502621e240f683fd029a5c8c3158219900e2d3c87642039c6e069472b41ed8c7651543c4871103da080c10c894b00ea18f417386c711f60c142c8845d19d508663778cb91aea58320f6c71101fe3e1496d94530c79079603d8013011a086419781ed03ca062c1cf90ad29061b1c36788992ca2541439f806300e60a5c9e593d113590a5e00994b7065e1f2c3c489e51ac626ac2c8867b0f5907b603d88ed03d9086603d8e2f03db004c3c49723100e3b2a03dc01300f634e20f4c6eb28f9078e3cd85af2be106be1be8dd2819f46349e8874e80f71e2400980cf28e61f2471481af03c607a403d87eb03da0cbc8c6881d0156155c80041eda8e63e847a641e9a15a3e3a0f1c0131c52044c0d78193277646320d7c0130f12033c3f98f60819f5c8c7b4409d80fe1154122407b9ec2004e0098bb7002602740b5952700f6004c04e920b03fe2f8c18c81d713e604c4361800f084e1b442648ddf1e7a33ba04ec07b0c9e004c3b88655013a5b94067409d8ec61dbc3b887690f12482c04e40d3adca1dc43278655019f0d641608511045902760ff8be303ae27d2009c01300f61dc406980cf306a0274460952f120e4f6c1ac409d87821b4436980cb2516049c04e81e926bd033e06983c100f6004c0d78f67019e548c00784270d921b443b887690d861e246699473143a54bc0f1873f098a2ec488480ba83c7328c3b480cf143a54bc72886c90da61cccae78faf0c7a07ac18388971c1e179c16c8f1c835f01ec00980cf0ed22874a978b8c81a7004c03d86d30ee2034cc1a81af05765f440598e9f004607ac9698b1306b106be0f1807a81a7004c03d80cf0ed22874a978ef6819f1b2436184ba80271e24009947300f6033c1a38ef6819f004c03d86d30ee2033c4028d8d035e60d439c8735189207b41d397d101a507b603d81af0026033c40283c70576078a0d7c07b0026033c4028d8d001e109c36486d10da61dc432786c30caa06bc39f81ed077e0e9cc1583591b7a132440e40cd80d203320f6c3c7001e109c36887710d8613140f6951b2b4a3b5ca6a81ef055506be03d80cf0e66004c4028d8d001e109c3b186d10ede1b4c3b88789035e18d42cc94ff08d608641df83a7031a062c7c183952a7a01a4aa542198416003400780370ee219441e3829703da3b5c71781ef1b5633fc7348e5105aa0c5a0d7c07b019e004c4028d8d001e109c36886d30ee21b0c10c83bf074e3e0c0d742198ee20f1c0f68ed71e360864bd495350557346c77a42198ca21954843824909e25eb20f6c6d30d860b341a78b8c83c7003c21386c30da206be266881c802701ec00784270da21b0c00981af068e)))) (q (q (ReplayFast.packedGroup 6 0x7ae90d81eb25fd1e9658b85dd16191e3684a87a516011e060b581651b850456376866b135101861488115045a01823bfd6dd2b66118a3bac17f0306293225ec289168106ee7de8f6303763e8a25bc4bd096e0ec23b8c0eb09ae206a3b7c1f103e60fd406f4769838a4b8c0dc42c197262afc1608cce8a0f1c3c2834763957e0f2c554475f8f12587a270cd511a8631bc68e84e119650f6e37783da855759dcc1982aa8eb71aa439d473f93d65ff4017472b87a23ee233ac67519651c8604b83b0862f0c5c55547018e022e8a38fca8f150a29f43bb8a7b2e3e2a1a379c093287d1ba65418a7d0a1e29ea36dcafd15362b9c2878ab0889311244758c7685cf0b9c1e346d38a6e5b5a368c74f09750bfe93582ff0b51050e0a1802e8d9303e4961400d801a285a361c00d1eb10fa600683e8823b003408e411f801a047a35ec00d1ef91a760068f0c80070034001469b801a276a15ec00d0579001e0068006883f003420f458b801a162a17ac00d05e91a260068d888d0700346db467b801a1ba228cc00d0a31014e0068052816b003405a466b801a435a330c00d1fa519660068e3a8cab00347c24653801a2d9a03dc00d00f519460068ff88c9f00344da4617801a3aea300c00d2cc117fe00687be8bfb003471845fb801a38f2162c00d05890abe00682ae8bdf0034b4e45e7801a38ca2e6c00d1a5116e60068d248b6f00346e845a9801a300a177c00d05dd1696006977485870034161459b801a1bca261c00d0985166600695e88b2b00344db4591801a5f9a154c00d05511626006885e8aff00344e6453d801a14f206dc00d01b504b6006812c8afb003496d456f801a51821a6c00d0699159e00697a08aaf00348e2454d801a479a2a3c00d2879146e00694528a270034b0644ff801a155a27cc00d2b8113be006939089bb00344d544cd801a562a262c00d2ad5130600686608677003419d44bb801a529a253c00d0b291296006938889170034a2b447b801a25fa23bc00d28a911ae006945a88c300349bd4451801a4982227c00d09810e6e006839a887f003488c442d801a463a20dc00d1295101e00691ac87bf00348c443db801a45ca1eac00d134d0ec600686da874300343ba417d82fa18941ee9042872b4eb46a943878dea353a1b2c789044a216a1aec789065e359a1a1c3db28dd0c5e54a82d1159d0c0e36386cf0e750bde219822c85e752dc61d42e996922dc46dc8b3c85cf1bbc141831b1c864dfa16cc3d513710b060be8cc4857f4704a48429f87a22a4a0e2c85719c106f61338e8683730a7c0dc81bd038a3dca0dcc29f204a06e47c3429fa0fe3e3480e41a79ad2069a14dc60516650a5e3d48dd4841718647e841ed927a5fca0d6c287200100860138020801f12c40074161af2a267a0aad7d70ff1049e25b911e822b0e5c6ed40cb88da16e2010c021144d003e0778512801b003c006944b0196003c00686c90d86185a065c0cb001d034e789879a801f0034364864f0d861944a9885110d52003c18c80cdaa5a1cfa007c769143a0034055875b0d861f740078427019a034c14d40cd801a02aca98864f0ca214443549523057e384c006800f27622b0c6f240cb801a614494e40ada47a146a006c00f084e193c3288655001a019c026804f019a2f1c7348a33147254041169523122a28fa006c00f084e045473f829b01fe032c24684a90da21b0c328865302c239a423b815502de22242e9807f0ada150c0068db31e12397c20a8429114e22cc2278bc704c237a414b400d8196003c21381151cfe123414d80ff02aa05bc03f824b0ba6150ca6a8e35111205847348477095200dc368864f0d861944329834f2a0210b445788ef0d3602b458289811b66175c7848e651cbe2f1c2c4841513be003410592de815b003c21381611cd2055408a829b069e54040658e7f111202b4368864f0d86194432985e11b663c240938d3082ab003c0b08e690196109c08a8e7f091a12a436886c30ca2194c4e78e010ba6153c0aa817502d2394c0068db304be26447848e5e815b0584734800f084e045414d8e7f0952032c368864f0d861944329879b015a4f942d789cf1b662224a6a8f090ada392c72f9403024f397c3b1876f002639942d484db2a1e049a0b0c00f084e0a7c08ac2c1057e273c00784270c9e0b640f68dc9096604540b085e1035a39541a795011a010b6616082d91bbe04540b08e611b92190c0d68e650026395216cc68f0d921b0c51295232cbe1cfa15fc64f0ca20afa160c2c11cd107b60f695ce85830b043998cd314490b0673480cb30ae09b432786510922563c0078e61095a611436987710d860b04b2782cd14ce2eec321835500263992160d851017607b6a918a24822b1e6c32786511a121a4468540cb801e1da432786c30ca21d6c50e80cb015a04542f985f10bb615240f682c10fba0d3cc358b048583193c3288d9917ee1a446c94115801e109c16086510ed2287432780cb015a53a436186530eb614946d98461022a1f7416c82e70c9e194457742e78ed228743b1876f002617842cf89971cc50b6649e8af0858319443b48a1d0c9e032c15fc0ad057e17dc2f785dd15e2353c3488d50857f0afc2f98160819739a4007842701960a7e14f8e7e81970a7c3b48a1d29d233bc6ef85fb30a2032a15fc64f0ca233c214bc6d30d86) (q (ReplayFast.packedGroup 6 0x572a002c03b21b607640eb80591fbe00642b680050106504c86c4083803208747fe857521a615c401d90db03b2075c02c94c5232e578c39e400580b20b5400c821d1ffa00ec86d81cd205e075c7c881d9008615c40d88469000a43642ba90d30902121423f90d521ba434476a80372a8220ccac195c32176096466a909f1bce0c1a002c03b21b607640eb8571039a40bc7c890cf091a122424190d521a2434c20a95ed000901662b882410076436c0e681d92fee00ec86d81d9219e15c4123921b1829013e24282430cfe21ba00cc03b21b6073481781d71f22021c10e8ffd021e076486781b100324364036884d106a013c86a8ed500b2561caa080c721a642a416a84d1144600ec86d81cd205e06c410e8ffd021e006486c806d109a20d40eb8f91009e435476a81d9219e021cac390a92a820b5486e939f27be427a027c03b21b606c40e6902f0032050486c4019843a3ff401d90db039a076486781d71f2215c40d88173020e00640818082803306c401d90db039a075c0838173205e076410e8ffd0ae24354052804f00b61614996954d09ea3d1407b90d1095e1c843dd8019297a5afc74f8e85219503de2c288c915ae20cc7a88fcc814b00ec86d81d721aa3b5410e8ffd039a3e440d890d31d161e0c2368a5f054900ee10e8ffd0ae200ec86c8173014a40bc07b8f91009203d40c4805b00fe435486984890aee434474988a511ea225207bc03b21b205cc10e8ffd0ae203dc2b6857721a6016c081940b007d03de05e80a5007643640d880f7020f123424484831d1503de10e8ffd014a40bc01d90d90ae203dc996944b1e8a215c86a40f7814a08747fe902f021e06c4027806321a6136c07b884d11ce509c85d40f7906a22dcad580590aa63d1486a844b21a1029601d90d902e608747fe857103923e4405290d509b203dc7e6960127d6150c461864321a200fc239856d0b8a003ca018f4521a6013cab640f783923e4405290d509b23b5401d90d902e608747fe85710362055c085896921a6013c241805b265a3d14ad58833107e212c09e856d2bc25532052c1cb219e07247c8803b21b205cc10e8ffd0ae2040c24680839bc601fc854830105ba26f201dc21d1ffa06c42b98107205e07240e58f91014a05ac0b88fcd124200ec42690d5106a020c7a281ed097e3a92041cfcd219e3ff42b881b10106039c4d780f705aa09d485440a5aa622f8c083902f043a3ff42b9815b008615c40a680a5040a55b4b00831901ca3d142a190d5006235c2083c21d1ffa15cc0d8810721aa050610e8ffd021e01b4424883d06324f9c7e641078ae619142e040a580ba072c10e8ffd0ae6056c0d8814d020e3d240a0885111be0c64a0c80a4820f0534b0081cb039215c47548349067a427c12c824d21ba42a4026882f21aa191401f890d020e0a520a6c1cb219e07247c8821d1ffa15cc2d586050ae23f34085803b21aa040c0a6807f1bc61fc4854830105ba271a473c21d1ffa05640d889c1027a433c2bb81d921b522560d882d30f07434c54b84d503ae436a2b8c51120c1112e68a870f11290a963898fcc82bf13c42c4414d9f9a11a424684870902436486890d302be105426d8571089622d441e814c843b08747c8816503fe08143c181c703a6436c0d880fb02063d1415291a321a908760b2821c8f071e0c1a090cb11ce42ec6bd8eac8f073aa44b8902f022205943c4931f297e1e0c10283190362073c25390db01f643547c890d313aa3d1432184b108da30ba473c1652ded1cae39583b291b7307406348c3895212c4461404784be011a056c119038e4c7a053c085015a029a464d54725da3e4476a84d12b01195e0d493990cad230eae48f44897f12fcae448af822607249d248a98bae068c04291a0914313a49764897abb2160c1d048959d5203fc25f857c83db2d740b28ffd024a16ac44a87f50aea434c2748d150ac6078c2d981ec912b3ff42d590db0c8215cc0f18dc3007e2daa446c10b27fe5f322eac113011a42fcb3481968a2b14842ea43eb87d6145242fd47703d119de5678c63111a217c4a6888f0cee340a446c60b1a05217ebfa8c6290b71bb424e870f252a133432c94ba90b33ddc9918bca90af13640604853821e0d9c09d40f7837e0d9c07b95869087044c3e386eb1037151c0c847b186d61ec42bd48158bf22a72245c48b2489202e274919a8ff3042c2a781288feb3b8c49047f180964a920a9c48b02a51fbe29b87870afd1f861d693268f9f5ac40f1477787e61ddc05f47bf8c6600fa3bac7cd01550a8e151835483c702ac0f1949f19690b66249859083c70b641d7879b2bbe493c4a388a318e2078c1e5840a85b3357c3c4879b0eea358442981e9100a2f0c1d4827d15d6004c48b8d45007e31c45b18329241a04e4448888105b11dd63ba879a8eef1ea4507477586fe26ea069c6310c660dfc6dc9049206631ac35680d28e8b2efc5de8b9507162e8a390ccfd13c22b1238fc1cb2cd50a061d78281241a44fc44d83cd10c1038e985872101c51ba654686e914fa36e453d46e9950e2a343748a890e8a1c7ca5e8a7e8e3f1c7c3ba86330f525d2c3ba891d0eea0f2431987a914fa29ec1948777100a2a3454786e92e06605429b87bd90fe16ac3d9d74513711dd653e8d3529220fdc0ff8a8703261dd480e47afa80220723d6ce851d8d) (ReplayFast.packedGroup 6 0x5dc41ba8fe30db20a3c47194c12856014c851829d1e95075603d927707560f2c89f889b10c2345c3cd85dd1b31005603d801503aa5ae43bc83019c1a1e6a0eac01506220ee4189834d04b20c340ea96dd157218d493287592b6601ec38c8c0b1982036418394c5060237b41ba94cd237e111425a8cbe83ab18d493287592dba56cc03d871906ce304406c8ded00f207521b3cab906ea1de4299894111f257dc967936f0d1e16cc6078cd101b20c1ca628667051e238a00ac3132b660d3412c836d002a0d9a1b6c7450e41005603d83cb075e0ca431a831324ca1e44ad9830d06da0dd400a877907165c0c5c5887f01b25e44180436da77e1e6a189c34d04b201ec20a845708fe0c4c3a2836d0716136a1b6c07b0ada2ecc3bc848b22450c4e23f8457082a0fd41e4834d04b218d403d84d106262ecc5d48b8717461e641ba877922461ea44a08bad110223e4bde936f2bee2e9c2d5868f0a6e2e942d1823106d90c4e23f8457082a0fd403d83130e422f3c00a8b8a862711fc22b841507ea0f241a682590c6a01ec3d484972c2229c4b9f83130bd22ee224bc329171e1de4c0a850f2e0616ac5c4887f0a6e1eca23fc457082a0fd41a6825900f61b94188849724ee484c4a3924f08fd136e2fa879a892f30242f48c0c8917250447c936f0b6600fa23fcc190bd230da22bc3f5069a115c1888c1b187217ac3744457869a2efc5ee85dd17c910561a682591d090f0e1dc83af0e8a0d9e2fa8bac843b0874252434d8c6a14ba189cbab17b20f0c5ed420f8f4e083a16fc5dd277107562888e1c80f718d403d941d082a07544028c9083ab18d403d941d100a01ec20a91e505bd02f61b38a05069a0a8cc06407b882a18d438c87c9017a0c4c24e851d0dda4a6c902865b01aa0dc440282591936324423f95b30f52115c0f381d5099630143818c9f088a01ec245862d0a6e32542d185ab0a15122e64883670b0202da23fcc0519361c0c64f865b088a1bb424e8bd5230e31f403d85b30a1650cc64a4371a536127438c87c927e6200494a8cf704e24ef432c8bd486270dc43ac9473082a0c4a16fc2df18c90dc631a8415299e0c4a11bc237263902f631a92ff100a105405e831398ca324416fc5dd190d02f631a92ff100a10546488c9f0cb652842228c7d017a23445d78c86817b18d497f8805082a528463e865b08b2111494d80d52dba324464f95bf0f4e1e24502844b192a02f46438baf118e1dec4958370817b30143c4844b10ea327c64894a118fa16cc94d81d503ce02f432d851d0952279c4f183c909a21724a61845321160b7c7f7906b1a0e03c41898c78889730cc3344415882a177c40a841486e31e9c3e487970b66481c3dc868f06e2499c9ef835909fe36cc5124415953e0ece2f68c7e85bf417416f87352d910a563818294854b1274152436f8ef62c6a1b3c789140a0e8216ec6fb050a0ec2152c6fb07610a8e37d83b1051232da14ac7a304620dba12cc63507e65b7438c9709144a349c35d42478bc21e6a121c89312a249720dac5a11ab214dcbd292e682fb091caff817d00de295c2fb8b5282fb06d4121817d1605090e0ff81b510be06d40dd82950485091e0da856904b21e6c8928be1048d09662b48259167a36e45f08b4884b306d42b48259191231fc5f081ff052b0fec1054259875215a46dc8243049a2f84663424d8c32412a011c4a1004612f40578650848f332c5b88b0903fe3efa121c1bb076508e60ff8006846f10cc25e41b58eae004c3e38787036a015c1ef41b58f0e4cbc9af8757002615a45f086230eae07fc00985690c7a2f840f683fb0c5606d427886471d35037607185b701b907b60f691650f9d08768e3938506624b820f6c1ed0dd6446c06141ed87821f44a39905282fb05043cd81bb00de0fec819817d209106ee1e093b4829b208c9af81ba828315a43e740a38916163c9a0406f94b23bd40a68b4b00de2dfc0a087cf01462cbc52c8805297a4bfc8fa8b6f16aa2de459b87c3092d053659f806f16fe1f3c3cd80a3165e296493b9213128e14cc5be8805297a24920a0c1ff000e2962051c06f16fe29643cd87cf16de05043d48b3f16d6028c5a5838b0bd62df4b078b54828307fc52c800700de2dfca678ef480df01bc3cd80a31eea2d2a083c6dd0776493a051c7cf01461c5c5be40a394b21f3477a406f94b23bd4b5887cf0f362cbc52c81ff000e01bc0a08b370e222cbc52c810716960edc0ff86eb0fbe266c19783c1142a4ecc6c0856716aa210c5b78bcb0232028c30e8fe90fea3c3a0a0c79314b2266cba08951142a21c48a28b5480df041c5a58b2f14b20edc3c98b770dc201bc59b827906225d0449c895106e20cbc1e08871054501be0838b4b0dd61f7c388832f07824ecc2b39615108601bc6bc89ac820f3dd43cd40f7807e2962063c75921c502966b5812881072b1c555818314a5016601f8d2080ab486c7124005a0c207fc0029060807750341bc401986820e82002c1b1043a3ff401d90db039a075c0ec902f1f22433c087800521520b741b380191066212c43389c12a7208dc85d8fcd0692427a00cc1b1043a3ff401d90db03ae073481781d9219e006400290a900aa43640b98f9105ba15b4aa08ed52b3a435202ac3671f220b742b6815b0aea214c869884f109a21ac41a954100aa3b5411c90d50cda))) (q (ReplayFast.packedGroup 6 0x49a490d939b296e1d94a1285472b7a01a4ac78431005e062c78b401f80361c3494a86ed0e7a1d042478527065e4b243c487c907e60bc400f915f074250943fb806500d209cc99588552b1e3a8403340698036123c19786ed06ae0d54136855f1b0e1aa498e8a2b025e089401786550a8e0a4c74640659f4a22241ab401f8eca007c8f6406380360cbc964870d0dda018ca24966b074a069cb3b82ab0db2545c0ea835504d20c946c394b10abe1cea031c0630f121bb438687c90a8e01943d385fc80cb006c3e4870d0dda0e741d8849f0a8e0cbc96487891dca0194b0d85cd06420c8c2fe89f102261fdc73b940d13de1594033c7e90f9d019600d86ed2cee545c1ab8355022609a401783251b0e089403b875a80c71c34498939b013249a43b294b7243659a48ec832f25921f24032863500c5019604c9669297652dc19786ed0d3a018e00d82ab2cee10dca8b846506ae10c482d40498f921c3437683b1052615b41c791d924360124059804b8d3a18e2024d1d90ada605a00fc6ed0f9218e499d92950cc213bc2c88293003e0e3c059921b0d39007e3e484ef052205549f984850e1a155c94a86ed003e1e9c42d869c803f0cbc3c487c9256e0754155401b803e006c2fc85ed1451007605f806e8037006c51a801f0bc228ba00dc01f003a527c00d8067031e018c03281fb0092012c001882300de17844cc4067803e1e24a4f86eb00ca018c024804b00ce01a462187dd002603420b4c70d076103465f181f0817b445498a9110809b0a6435f401f80ca018c10280bd131e034400f86f90fb6007c05e898f009a01244028efb050e05a438886fc82d3259405e898f13120dd400f88051df6264c3cf86e9239e253c47c8bf10e2e25d200fc06700ca02f44c780d106fa015c05e898f003e019c1aa90c90459034605e898f01a20f144ad40d192ca05a40cb896b01a249dc4498877042256fc1fa898310521ba2108cefb032f02f41e0898e82d3034400e801b22ae012c4ab8049104603440b489930fe6375a0b4c0bd131e0f0431340d181a2007400d8be3032e0124025862b2f0e255a068c0bd218e263a05ec97b0bbe25e203dd423265e158c2cf878b046900e69c28491238e099c3d587152d6a00e494f816900fe01ec281962901a2267203dc039253e05a49c287ab0e2a5ad424891c704ce148c03f4039a70a14dc890853f270a471c13387ab0e2a5ad40ba816f007214044f5823f04e900e629b875d270a528439987290faa13da00ac34d001a02f41a5871900f6005431a834d04b2507405e828f19ee00fc01c93b7189500e601c85f91b7500e601c92f719b900e601c8acd061a224c5e49792817b01ec31a8719100233dc00680150f9202f41ba86ef25261804108906f186a072c5fa40bd80f618d41a68259283a1c6440087fb0ece005467b800d0f920dd437486ef252618041e480bd04220854170823115562af4189830d10ca42ba10acafb16420e2c55c40bd8dd20ea477280bd06520844963821913420ebc5904211a9de4caca0687e9007d02f61d48aab157208c485794ef0ebe085411586df04310036b3f86350cb6481400a849d0e32101c3e482dd054a146c377800d058a0acc32c8faf090a08446d9918708321ea45c080bc851f38ac1dd83ad19b908463e487a708b211ec50541d58d3e5a4200ac6350e321f2400a89b323ca4a6c37684ef0cb60354180880504b20bd410881d5002a479431a929b01aa1f2438c89b30cb61bb4180880504b20bd4016967127c60a3c7d74301802a18d497f8370851f1dfc8fc845283ab60341e38354802b18d40ea828f002a0ea442f428f83aa18d4c114015851e18d40ea801500f61c6440292ff10020fcc55c830115760dd455c8005229a59dca8b90af04621ba2180c36706ea0c021b3cbb31952100c608428f802a01ec1bf828f0f4e0d9c4c38b9c86cf01ec0ea801506ea2014180c005148259dca8b906e851f18d4a6781d4843b201467b41d5802a01ec3e4825903aa0a3cb6887a906024f641d783750a1e2f1410e836686030a3c3d496d100f607541e58635002a0dac1b6913f113610241ba830086db0f2c93b9287092d0dae1478cf72da2075400a807b06d611749c287331e723d7427b436b86d64a9c62580391b750dae5c8803917dd0d9e1d783ab1722292c5f7428f851e01ec0ea83cb0652096400a836706ea4a9c1b68e85062610245c8889d111e1aca1b3c28f00f607541e58259002a4f6488b94c924190d2e1808b24853b3b941a5428f80f6075431a8259002a1c64b7a83f501b21e444c3836d051e0dd426d8bf2851f0f2c194840f113e2274440888f06d60da409b822f03f20c2c0bc92fa83ab096403d81d5053a0d9c1e18ba9051e00fa1e1c07b03aa0a741ba8015077214cc4a388a308210d9e0ea829d0ef201ec1ba8259002a56ccb6883c906ce3024b828ba286cf0dd474283138812475c891429d83aa096426d8ca8851f1de41e185b326de24b4408853322460db20eac2591956335c2ee8ccc80a750ac1848324802b0c4cb6e95b3069a0964186807b002a014c5da8bf317a22fbc5f283cb06ea16cc0ea8b911d0a0b820eac6352dba56cc06c96e71bda3f8ca60942b21c9014e00a86350626567cb6e95b3069a0964186807b0e321f2418881d519ae330c6098cdd0b66036418396e71bda) (q (ReplayFast.packedGroup 6 0x354a180c5af2be500e622e803885eb1b3c36380f9087d0b76723806f1cba0b74b1f862285e70ea4a0042f180c2118216ece47046f1e24a39401b803608da151c01b0545008e00d80228447006c11142c580361dda155c01b09790a9600d873e8533006c179428f803620ba04ec01b013909c600d842284db006c20f40d78036035a134c01b0731096600d86a6847f006c620423d8036437a000c01b000108d600d8d868467006c7e14225803639da10cc01b1d99085600d8e108423006c6b14203803627120efc01b0d2d075600d89d6837b006c4bb41ad803621520d3c01b1431065e00d8a148323006c503418f803628120bbc01b2ad9055600d8a0282a7006c4ff4143803627ea071c01b13f1034600d839a819b006c4fb407f803627c2031c01b13d5018600d89e88097006c4f2402f803600ba024c01b00fd007e00d87c9003e012c3f987eb09ba1bb4030806300922014905901b0155018e00d87cf140213bc01f86388093006c00f804b000e1bb43f987eb09ba0184b348605100a1c343e48049140214e480d853b09de0ec40bc8547005e124c33d806501a2033407194a300c623a4534894515c5038e54e8a6d161614cc3bc96fe80c71e5ca5188e511a223e43558baf00c61114999868f240e15e41b740d18b66033658485df1649019657b85df15fd018e59085df160d018600d84dd0e1a1f247e5806506b9012e00d832f0f121bb438687c9009647449bc806300c24f449f19151087e4a6c06689f7094a1f3c639972b0132006c00f806127c6012c26e80cd065e1f24252878926f2112c29f870d0dda27dc1d889e923a2200c9e8843f00c62014068967d0e661102068c01b0f9e4f448a893e307920cbc3c493df047a4fb48c28391104621b452a85f114b9033600d870d0096200c8e886ed26f21f2400f806127a210fc94d915127c6018c26e8805065e1e247d280cd0842117c346868526663af49ef91850e661cd48ac93ed07221464411806f1c8e20b442c86451c41033637684dd267202ac00d832f140214ec1d889e904260d14b0a4099889e02da030c06300964de4386880323a2007c40287c900c20264066929b2a6a2f52066c0d109ba1e2437680e3028610b40a980cd083a06b20a9c6ed2c8e0ec20a1c9ad03fe0e444118b6481a3006c26e86ed140214ec27783b113d207fc07195e51046391c0ff88231de9026600d806100c6012c9bc870d100613748e8832f0f121bb43e48421019a13bc1d880e30132128434389e50bfa4f7c11e81ff2c2a0d64411864f026601bc6c380b6819b006c197878905260a441c7802f085a0d5a04cc7890dda1c343e483b10a821a1c2168e8e80c3012c00f88050f920cbc030406380961c348e8801f100a0cbc3c487c902a6018625280aa8097007c3f696690f4e1ea403186bb00c21d9419787890e1a1f24233804b2856503418480cd231a146404c94691da200fc1ac96430459033644c94388133018c00f87a90f921c3440287ed00c259a43d386bb0f12119c025942b281a0c2494e96bf0a32382c7688e87013203340688df90c8641fa068cdf70c8637d47f840cd9ab62a9a04ccf2920a239bc26a8c228097006cb348765065e1e2437685610aca10ec21a8131009646341d896bf069e12844f48191042600fc33e80cd016d018e00d8061003e1fb43d387a9065e1bb438687c90b921f3c04c83b12d7e128405b80630a2207fca9896010882131c995818b20da199204cc01f0f521f3c2e480610fda1bb414986d9099602dc031d6692b89018629287a90f4e1474232801f0e661fb4b3487650f121c343e4804924da012c25b80990ac1012e00d878905260a446b181310aca50ac62d8060809330a400fc70d0f92007c024804b00c61fec8ec8917071e12dc04c80c700cd02664448ed880c7012428e949700c61fdc26e820300d314dc05540638036012c02485250a4e147400f83bf292e1c3419787c9261e49a43b2809900c601fc06885d1297e01a41cb93cb096e45f2068cbb1120e311a031c07900c50266024930f0a3a18e2031d21b2b961d943c487c90132018c7d28c30813304cc05540698b2607ba031c765065e0d64031839703be12dc3c285c902ed018e00d83bf065e0e9cbfb8593052608b40f784310285012e00d80490a4a149c00f83bf065e1c342888a0903fe0c64a138fcb07e61ff41ac91d924361d9490595cb1cfa5fdc218822c8093007c1df870d0dda1f243a0873b04e2012408083250e9e0fc48fa939d09de486c65681cd23024cac0de830a80930cbc3c487c9013201241ef891680931c34376873b013212443a08271003e0efca4b804900d2012c1f980631c89012e00d870d0dda1cec248874104e2007c3e4856f077e476490d85c92ba2012c35488dd2cee0d94264823313d101a603483f12cee174204ccb390091012e376856f00950126376870d0e821cec138801f077e0264068803f15f203dc03191d926760122068d497162a0cbc3e487a9094a2c0c2f295f281331bb438687410e7609c400f83bf00d20fcc0378063000e245a034c01323b1018e3e483f1071e0e449de967709de05441018822803f006c19787890dda1c343e4801f00d2018a00fc01b0e1a0cbc3c486ed0f92007c034c91d0f5215fc4fe80658a7e206a00fc01b0e1a4a54376873d0e82123c3e4801f23b2) (ReplayFast.packedGroup 6 0xbe40d881cf1f2a1dc447b82d285f33b1c3c480a2829f05940a7934119b640f417c8f4f010a04447ec8eb30212074c87e81b1039e074419b8f9501ce0194022860f0c0e236a17cc0fb02ca08120e9d07903a622e418982f920f205940e98300862702b483c430180ca496c7a342f9a0f2074c9af851685ef02b481e42c9a1de5cc46cb4257a1c2095c16490a481db057c7ca405f82b615d487790ff08e200c402180ed21960be4215859d114e22c44598e5b0aa619b4337869509a242cc17b805e85f3010c87f90ef0aea056c07690cb0b5611c417c88b311ae16fcbab971120f10be607690cb08e200c472d85530cda19bc348869309a242cc9c982f7aa8a039c7ca40ed88e200c4076825d1032203c9c98863116610ac3488e5a85df101400242c9a1c23b1c128825b04be42cc86590ff05de00ac16442e39d8e03bc07390f71f2a075c0af42e1890e53c4a1d843c85b30ccc1aa42c9a7ea0bbc199813106ad0b16237847521ea1064877428190564f12136c7cb0f8e0f1c3d64239805a0bda03dc53700f508c60d8815e84471eac2e7420f8ada0072106c0ff0091075620c84eb0cbe578c33f820d09c60ec20a0c83d27cd03de99b91dd02ca0be498f40c380ca1f243d4806900de030c0a087cf0a6e03dc0ea820f002613741f28c5920762f3411181ab83563ea2111d01d1e323484164420f81ee1ea4ba541ed80e61da20eac5370f5213740c940f780d21f3c29b80c305aa1ea426e83f68187030c034823900c9030e07b871b018601a43d4806526f2200c1e4806f0f521f243cd87cf03aa17b41dd924f0d62331c0bd9707227e226c9d68c7e83ab251c45193ad127644fc62b87e1064e129207bc0c301a71ad403240c381860504034806503fe001c034806f00ca034cb45879a81a71ea495f9379100a335a061c141187d01a6b68806918025b4431987a9299e3f2c3cd8c3f06025d2c6078779302a14dc1e483292e061ef2034c0650c661ea43e480c300d2034ca67879b0602129419391551122220447c80f70766324207bc3010a6e0f341ba879913720b841b48137045e168c2d598152e2a1d1a069c0650f125b4431987a90f92315c1e994cf0e1a1e6c66b83010ef20dd429b84a52e0a0c9c1998331175a1bbc06985b906820ce407b8ab9041e284c13685471a9903de4d0935319a21a3c35740d398ae0dd41e987890f521f240698ab91dca2684118935321563344347833b0d5d034e3778c5706ea1c343c487c9041e284c22d8289099a0ec40ea84a1061a0c4c65340c380ca0ea41dd83ad10be0ea466b93090bc501a603287a9058a01a426e406583da019406981b101ee1ba4140879b0ef2030c58b8a51100e4be4a6c894f0d1e23e4afb8a9e818703dc374828101860fc4b3440c3953e034c55a83cf18b20194846879b0ef2030c14081ed06521e64b8192eb144a24b436e8223161d0a0606981b100ca29bc1408b1714a21e6c1718532850303dc374836f156a0a34537806507e25afc061879b02f214cc49d88e105b22be43d4828085b32c0c07b86e901a6019430f85e929460b64564436f94de2c0c0698065079e060c4829213128e2dd207bc0f7156a034c1ec836f162e1c1c032879b0ef21e4cb978a6f050e07b440387cb05aa06c45818a510bd22b24277863d22090dbe07b8ab500ca007c34042818a6e137207bc06505021e6a069c06f01ee0dbc3188adb0c0a1efc58b80650f3633244a6881101a62ad4856853314dd0dbe07b806506de2c5c1c58a9f0f3e0f5c061879b0ef21b8c58886ff279a5cbc347869114de4d6c587438ba0a60dbe07b806f00ca1ea47e596d30f362ad4374828185022a7a10bd6d105b901960f68b14808b2be403280451602201436d94bd06dd0226370877b07560f4413e86ff0d224724b4987e3121e253420b8903111e4b7432e9317070a154c10b8089065a56c21c3c70f0a3a127474a88c113510dbe1b78af885330cdc14c436f86de1c821b8c3c12cb10dbe2ee8af686db10bc155436b86360a0cbb243678c3e5b521b2d4af04090d763d28ad2869b12742ca434b8eaa15ea171c87925f107ae159844e83c73bcc77481250299054e80e819d1f69041e08382ab02a5041e38a97ec800702ac6a98ae905c60f145e081e3020e32cc0018c6f06ea07acb448b608007041c6598c27062259ec0018b6083c7078c6ab42e38eea50046aa41ebada207aa0f1c675020f2ba40f18c271aa60d2c6ab87932e82253440882e31aaa480c083838717810b8e6a9834b1aae1e4c0f18c272e822544438878905c60d345e091452b9a33b21a6c7890fcd0d2e3c482e303d202aa171c775078235520f1c1e31aae0fc422687751aa9078e0f18b6105c659620f1cc6f03c60ea40d88ae9078235541a58d4f251a251c451839483c72ba46a981e306ca0edc1b340638e2258ac1978789051a1f2c37783db06364dfcb0b8cb900c601fcad083a11b9a0c120f5c1eb00070d3400141eb932e35543bc8c6f26de24b440892fd06ba2f02001c36d0e1a201448e836b07e613843d392ff03d61ff40018ae886d72014386961306d620021b6c80507ea5074b09836b80262ba21b3cbc1077613f46aa4365acb231bc1268b6086bb13f4055434b8cea31bc3cf8b6107ba1bd45e086e507720d2c338972e86972d8437f87051aa23474b9f862907da))))) (q (q (q (ReplayFast.packedGroup 6 0x1742007c05921fa015400790f700163f6403d900b013e06c483c817303923e54075896921ea120c08b87f4813f41e4ad6805921fa003c87b807b2e2e190c03740598182027c00790f700f6402c0058fd902ae41e40b98dfd21ea03b47ca84d703fe06c40e68059207a031489640ed83ae56b2062c3731f4a4382060c09f00aa003c87b807b2016002c7ec810b02ae010c053846908da43d42c2941320f1027e04f9078814f00cc8fd97cc813f003c87b80e501d65b8c0eb8f9480ab002c7ec80550912029a02ac54300a9016603d900b00163f6408581570ada161409e90f5109a11b43b8400fa0f2518c0b9848d001e00ac03d900b00163f640d88db08057002c28b400f801600ac83c809f21de12fc7a78059001e15b403d900b00163f640858157018a12a4060813d1b4a21242a1882706a23e540e48b64818b15b403d900b00163f6427b85431b4a03060d89462813f41e4007856d00163f6403d900b01823d3c04f854f09660bb46d290f50b0a2b04b8b409f801e15b483c80c10952109c2b6807b2016002c7ec81571d5e153c3fc82ed1b4a20ec87a81b11166161487e91e92e2e027c1f540c180163f6403d900b1d8e319c2cc97170a9e3692053c54f21dd027e26884ed0aa643d202cd575091a01562e9817320f100aea258eca801f580c83c400ba0f2056404f907900f6402c007903d0016039408080f501f600147ca8f4f036600c401590fb02b611e402a84d109ae43d497690ef00b221244268827106a081cabb830f2a81016604f800f207a002c07290790202001407a8f9501f63d3c018802b21f611e402a84d100ee135c87a845f005a01ec80581b300ea043c03680592a82531c16a82412165016683c800b01f63d3c04f800f207a0394080800501ea3e54018802b21f611e402a84d109ae43d497690ef095e01dc22f841300f6402c0d98f05106620c44558827043656dc2d6801c80ab01ec80581b3021e5604419884b2b86558c12e824f21ea43fc8b390b28057003c81e9079001603d407d8f051e9e3e5403b850d013e01ec80585cb15ae150c8778b1f28ba068c26884d7018a43d420995a88017002c7ca80eb001e40f403d900b0366027c01590fd0bae190c26c801d001100ae02c907900163e54007903d00f6402c01580c128123d3a015d07900b2002c7ca809f09a2135c31c863721ea076402a400b80b241e40b587b721fa190c007903d0bae01ec80581b7021e027c763802b0a86156c8778473095a002c0d1803f08ee3d3a015c09f20f205ac03d900b1d8e51140968003005651e4092900f0191016687d8479001e40f42868f4700b23d3c0d184b101de029a02cc50d1e8e027c02c9078801f41e49059079013e05ac03d90fd0c8603b40078b9916d607f407a9716801f41e407688ed1e9e43f4b00807b2016156c8778473001e22bc7ca40eda1fa190c01f809fa0f2027c0768149021a58020a4d03d029201ec805810f013e43bc07690fb08ea15b483c81c72a160c647a3414981da43ec04f854921dd03b6076855d0fb2027c83c814902b30c6487b4149944a1434a0484c681db027c877856d20f205ac03d900b2c0240f408780ed00fa120c24690f521ee052487e81b71d2622f4428813d02b20df487040ed81da41e204fd079013e156c24480ed82d6174a04fc07b013e356487e90fb0ada41e480587d92a523d3c076903d2c0223140da4109a07a03b60db88a8813f03b404f8f4f21f615b483c810903a63d1c0fd8c3d207907ee83c807b201605ac087808500da213441a925b20f205ac0eb81d91f2a43b407389af2b0e0b6c85990cb0202098c6f18dcf090e43d4ac290f683a741e403781cd207a068c0324109a1f601ec80581b103a607ec084903c83f700c403d900b02b641e40218c3d21ee3c64077881f000a095c12a83492149074e83c81c7207a30f47a340ed813e3d3c018807b201643ec0ad856d20f205ac0218ec70a86580481e810f2d6216d40e98103090e0124171824b101e211c03681b1036603b20e9c07b201641e4b00903d021e00c487d815b0ada05ac02190f701de071c036884d23f6092c1be8256838f41e403d900b036206cc8c080f51f2904260d98f951ada41e204fd0fb038e07ec04f94792139027e0e9856d20f201ec805809f2a1640f408481cd274d07ee83c816b1e8e496c3188d1483a701ec8058ec7036211dc7ca88ed1d55071e83c80fb02d611a423c847d08de0b1402490f721fe43d4351880a829f228487741499d8e161c09641258906088cbed40878e6e374a03dd07903a643f409290f700f6021c26c82ad1f29021e03d935f00f625c481e812521ee074c87e80870ada06c40e78f9501d60d8203dc14903a6021c0a781c700f506f6759903c829f053c7ec816503f603ec75982f6829f052487d812521ee074c87e864500c9049618c81d3010e20dc0a4807b9fb240f487d90fd0a2e190403d410d8f124b9a03dc5d7024a152c9f38003108a01ec47984a90c05021e9d78cdb207a052487d81d321fa06c40e78f95010e52fc81e8fd9021a145c9f385d71f9105260b2814f05a606f40a4925a837b0b4c2468a09020602b481e814f0b1e16340b281d321fa052c0e885d717d643b487a90e105de06f46f4868b21fe42cc1af866f19050b4e056903d029e163487a856d03a643f487b846d09aa) (q (ReplayFast.packedGroup 6 0x9bc5654087865e0d541f781531db60e94197835502a626b4c0e8319010d054e08288cc818b002c74289ad065e0b74b03935f02ae054c8c6962b018a270a0abc3a51bae0a34062415380163a144d69607073a044c136962f0976374a0a8c4771bad053e07d860082970f1c00541498ec60f5c14f41458dd20d0c1e98aa8828352dcb15832f0dd23434c168e98827f0194a968f60827b03ac53b85f514cd04d62f082dc825714dc2bf41298bf20b72092c1250346067c78a41259f5a06a4790411b8d82429a08bc6ed091212446884029abce00a2086c2dd0326208a077c7c902d103ae05780eb14f215a40778a7681d702bc07586050c4258d453440eb94ea019405785df14ee57fc1d4904b14c502be0868b0d161229b4075851d093a478458286e12c6a181405783a9077257fc58540af8a3a12748f08b050dda045c559949d015e40ac58541178ef65fec1e88b0b048657fc484838681d729b456c810d161a1c140758b0b2bfe0ea41e08ab32f062a72075ca6d15b204345868b090ef203ac54e410d94da15a45858b090a6624ec89f810c821f007c1e3410d953a49dc00f8ab28163085c37440af8f961c1c37f87050dd22c1c56c86ed2d2d012e3c48cd90df61e2465c804b05120aac098827080971bec65c82cb059e089c05780b10096069a085c5dd00c904262ed8064802b5fbc3d3801481df177c03240ed839207fa075c79f2e9d03a60a99070816b0e3c05a40e78e5e19aa053c7c9014d01ee3c5807a801f041400740e58ed60a8a065c1730f0101a6034803e818b1b5c17a403980725212060c6ef047902d61ce8268808301040ae40a78c5e3e7a052c3df1e7d027e30b8600810b1a24739408189ba1ffa03dc43904b2579a036d3050a3100a65eb8135005260cc16c405f8296054429f811b0afd0176305980880b31c4c2d04055801a1dba027c4f30b520bd426240438ec21dac2d1402b965605fc0bd8b2c801741e401580e51d8e002c7ca80eb01ce03a487b8f4f2196003e392857d097202d2005c00f21f601ec805800b1fb2042c76380430b3211dc81e81b103ae2e6403681411091010e015800f21f601ec8058ec71e9e03bc87b804321fa2e640ff81c90211010e0eb84f123ba1622015c00f009e3d1c027800f21f6020483c804f00aa016402f90f50902003c87d807b2016002c7ec810b02ae040c29484a9005615b42d892ed08be43bc209842911622114095402b80b201ec805800b1fb200ac5ae8da48057040c02c807b2016002c7ec810b02ae010c02e802b014e07348a890e104b6097c865873721fd017e02a800f21f601ec805800b1fb2042c0ab804308de016405390790206017c87780850f5e12a42844085801e43ec03d900b0aea11bc0058fd90216055c2ac9447014a12a434c977b21fd015600790fb00163f642a5807b001e43ec805808521ea15d4268800b1fb2015483c81030216055c02180a700be43bc2a980c111690216027800f21f613a4040405580aa013c00790fb00163f6403d900b0b6211bc2da805d21ea3694274971680ab003c87d804f00aa020632090fc80bf121c0864055809e003c87d800b1fb201ec8058ec700aa11a423c85b10b6a43dc02e82311b49015604f90f500be43dc83c81d7241603d403d800b1d8e40f404084d11d6e3d3c0628055009e003c87d800b1fb201ec805810d0216055c019804303360214a9b80ed0826032a040c0f5001e43ec03d900b00163f64bae91fd004e02047a78eb305920314076810d8496095c0b8804881db042c0ab80330086570c0a240c581ea476a02fc00f21f601ec805800b1d8e13c483c81d723fa057c7a78487091e5cc402f409fa0f23b1c0eb809f0902057a04fc04f001e3d1a02ac00f00f6402c0058fd902ae43bcb9884af0501013e00790fb00f6402c02780c5173215d487a809f00aa41e40058fd90cf228840de409f801e43ec03d900b0aea43d45cc856d08f211d404f4055809e03142b6800f00f62e6402a8f9521f6402c2ba90f500b2002c7ec81570066010c76380ed21c22234852810d036640f441c95c9217e25bc25486fb05620014497916f04b64bb491990ef2eae2ffc209960a821b0314107804e81db03142b6804f003a002c03d900b036606fc81e90ed149220e2062c04f001e43ec03d900b00163f64085815700ba01642de88d9018320f4095405d801e43ec03d900b00163f64085815700ba11e423a847d08de43dc87790ff21ea3b2c14790e1018204fc4278849111620f426785bb06f5030603d900b1d8e0d8c0ea90b2809f003c87d800b1fb2013c2a5800f21f601ec805800b1fb2042c0ab8ec72aae04a423c847508fa11bc41d90f721de43fc87a88471b8a0754859836321c20a3c83c404f801e43ec03d900b00163f640858157008615b45cc857521ea01640948841009e55fcaa1809f829e43da027c07b2016002c7ec810b02ae0164094884511be003c87d857521ea2e642b68ec700ba170c83c809f1e820304870975704b6094424290cb216613d402782e507d103060d8824b018243fc12e8be9219503060b8807b2016002c7ec810b02ae0a3c24290f709f605dc7ca86571e9d027e12583772656438202cc00f21f6002c2a58fd880ab002c765400fa0f205cc03d900b00b243f4007903d036e01540058fd90fea15b42bb90f50906) (ReplayFast.packedGroup 6 0x184c402909882b70fc40ad415d82b22c343f9815d16120c3427e8a6d292e058e55992a71539057658487f70fe613f4536800506221ba415f815b87ea2acc54e849505b905660ac8179046e056c5f083f880a713f4029415b82b208dc593817902b606ec160415b87de30b20acc23702ae527c55f415780ca177456985db15ea57fc1d484fd14f214c4303931704fa22442b588d109322b944d2878f164d055631882a482771ab463540478e960cb490387b90276011c4264153995219dc68c414b9b6a0472068c7892cd20344b35414787c657ec89588fe8287185465741418bba2a5209fd34d152504f62f0811b8be6000a062c7c30189045e30d8baa82233a140a540eba132070c7f940cf87ae0dd453040cd83e244ec27c40c586520f8429886b906ce14c41c640b585ae36ba054c3452672084a050c32f304d026eae293b1004a4cf42664093831e0d52043c111010d00663c48018810f225ca5f407f83fe431c0e58be080fb03ac535407b9e7625449044079a052340a038cc93148e32243048c6c80c7182c775405b9542322c2f08c80805308a403d80488043005c197878900421d0c014805b00f201c4031813306b64cbc2b18001003e29ca038c029002e525c59c80a080c70cbc00b8aed074a1d0c73a86f50dde58b48ce8e2d19721c2c2af808d0d522e7c242821480b70cbc00b80210e8606bc03e807500b62ec2014c32f002e00843a18ee7005205bc02d8075281a00846e9405b809206b40cc4029865e005c010874317623a22010c021005205bca4b8017065e1e243e5805b07be002c7d587cf0b8a08cc2f1405b80c60084014816f065e055c00b87890f96172418495d10ba215543a7805b0d8a045c1d0918d278202a4bdd80711f5604fa038c39f0fee18fa031c02900420cbc0ab80170f960e94a2486d905261d3c181816f0f1224a4ae8858b02bd00a600b832f16720194014966b074a34e414994ba8053005c59c8065065e055c7b0896f0ebd0086197835702ae005c3c480210e1a4b24031837d27c659dc37a86ef00521cec8af86a880c70cbc1ab81572cd659ca010c32f06ae055c010966b074a0a34b394021865e0d5c0ab80cf002e1e240108063265e2ce43e740218042018e197835702ae5032010c39d065e0d5c00b80211fd600fc7f58071015207040374021873e18ea00bc063002e01fc010800080ff0cbc03f402f819a00ba03fc319304d018e00f878903d22892010c32f0f1200840f4801f025613da014c32f0f120f6c03f82213052586a010c029065e02d41d280870f96008425d96192ec2089c07f82352781008601080290dea0cbc05a83a5231a021c00b86cd0136024c4d683550226089c03183ff03ba04f411093df14225fa2049d4ef06f900a6043832f00420504062802906aa1d7ca8b82730d4100a60108141018a005c19780b5074a021c91c8093231a1f2c014949909c61684272949a805346341ff89d3065e1e240938b5f060a05540ab9517005103163e580b509760cbc1d2918d010e005c4e983ff24720ec4049811b018a050c3af41418042525c19780b5074a463400b839f0396002c3f485e2825f3bfc7888f00819b08e49b240b5865e1e2414682870d8e02d44d6835502a60c643ee88071ba502d63c480872a2e1b1c367837d04e6290c39e4087865e1e2403c8073004204bc36c829305220a3406680e30f5605040a38159073a1d7c3a7981d0abe021c0b68171016a128c212943f0b2e07c2043c287010d05660a3832f0f1203343d582930522038c14682870db201cc14c815b135a0d540b5815302b1056e0a387ab0db201cc03c878902e24fb4b388159b03a157c25184250b2e5cd20a0c12f051a0a1c010807302b2056c0b8967111323d840a0415b825e0a341978287004226b41aa816b02b90566986812f82b20cbc1d2918d0042005c097839f0396019c0998dc2825f04bcbc04159865e0e948c6807102c626b2097c32f074a46340108079002e1f2c38896590ebe050c0ac815b02c604bc04983050e62166c1ea85a082b70564388835702ce024c18287370976166c2d095a32935024eade80930e3a16820acc711238e0ae436487370609050e19783a5231a1e243e582eb0412453cbb687ab045a1304031413da7be0ffc9aa839f09c61682010c72d0f12290a00bc32f1da60084246832f0f121f2c0b78143027a0124bb780ff11121c4c098858b02b2380c0ad80170749056e36c82930522085209ec32f02de1e243e5813d0db20a4c148815b2ede057e098855b042904f6197816f091a1e2409e81590ba104f6010813d2f01056609585d2827b0cbc062816f0286008424687cb0e220a34964830527664aac28980170ba50316132826106a9005ea3187892ca25c8c403800b1a5a178c0628349002e04f20a1c1570405008619787890f9605648c6935105321b640a1816f27d600840adc58b2b39050e0ac848d065e1e241ab835b02ea09ac02481890206174479b814282b30cbc7698159073a12340b7815b0dde08ccb0b82cf044e08320adc15902de0e740c5944b02b622241f99659065e1e243e588ad1dca5c8c1098807069205760a98dd282b705649f587cb065e14f40c5818d0f1200bc444858b14565c8c5124159891a0cbc3c487cb074a512436c82931da605bc2e981310ab608542c585d082af))) (q (ReplayFast.packedGroup 6 0x460008011027a1f3a008c0310002004401b807f001213f4b778039193250840238375209643a41db907c808f011c0004039800200240188011006e01fc01c80478bc2315201cc537000201fc27e837500720ea41db95ff17561774380403987ae2b74ba4805d00722ae201bc00103fe01fc00484fd175a02fc1db85372dd6315c1eb8add0816050c44d8039223a5aba008c00900fe004401b8041800217845fc403780120b4463f801100fe0004019c5f700f1004600482d10002004463f811b0012004427e803100fe58d46348033006213f4b1a95310f120024a108cd908be2d640cb801100020b4463f886912a6204c382942109fa0eb403f811700b61cac63a827d0dc216cc3a9864909a64432019c001006213f4b1a819700220eb400482d100fe032c08b8cb100b61cac1b2827d0e0a1b841de401180120b44018800109fa58d4008813a80630004009940080131e6c0008009006219ca004c79b001200041db8033036218640ff8007041641dc01ad32303c500ce0008009076e00cc01a803719960dc461b97e118bd00de01a879b000200241db8033008230dc02387051a6600dc6428d730c22051a023c035001200041db9783190901061e8827d0e0e4644646403783be3214bc186ff1b2900d6008879a80671e6c50f8000806320142f08d9a8023178400040098002091c27e8bda80030194004800109fa176c2ee80108013000427e8a6c800313f40048033293e2abcb18827d00622bd4001800115ce1e2402b857f043a20142958ad5123a5c0416e4033806200cc55480350dee527448f8abe806b00cc018835c80670194000803500ae1fba018c03300ca00040188035808a2bdc1e095ff0bba1c82018c065006a00c41bf83ab00c6051a018c0350f8e00cc02b87df0062526403287c109fa00dc0578b0915662c1c56383750dd6193437f91c90dce25444aa8877114620a437483710a9a0b74249824d009a5a0201bc10b0f8e00cc02b803529321baca4e87df00622aec55c831706ea065c9e78ab6806b1bac01a949d152500d603287c700662a74305805729322a8c552896312c21f7c018800104fa357454a819715421b8403d80888067019400484fd0006527c3058aaf2c62051c54c400982122c24a4f97de8003000400480318792051469d81488013201400083c9089a00041e49495029100060188033161a1e74032856d16d21f944a9881309fa29b40008b090b66002401b830d00a605741b88035156500de27e8a6d161a17240578ac7061202ec5b487e512a21f0401b86e9062209e43838e9709563d0a01bd421161a2da43f289531026253444784fd0dd629b4388815d06e23f9c5598c5b262e05e464e4009806213f40198b0d161201942d9879d0ada2da43f2894d111e253c4688a6d0002440431b863b09a200dc866831506221ba41b880d915663e5c1d5827d070a4c5c004834a806f00cc2b68b69006213f45868a6d061a00d4a4f8ab2806b1e743f2895511460eac206403380021132018c6eb0f121f540198031100a36e403285b30dd6181c000856d09fa1f1c01a86370c761344387803700820c24036967f028101060d8806509fa1f1c61581d70bba3e5c9dc8f53099a571201bc8050ada01940008607006616cc01a863b036218dc26884fd0f8e1a0c27886c309ca09dc01b8f9705be3d4a01bc70f28020ea401880010ada508428281ef02f2055c6be8388806b4404a10907e806700c403286070f8600042b684fd14ea0eac13e844d0f1a2c9c3a682430fca1774484894d159e223c1c2874b0bb62bc4a5e819716321b840198ae10932601a019c4fd0f8e59fc387851d093a0452018c03100ca181c0008abb0b66113455f85dd0bb62aac5578197156e1dec09f4031a18e00060ac806502b6177427e949f00021adc2ed801104fa2aac557819715762adc54985b30ef6033a008c07d14cd0006179815902b614c40328a91119617743ce86110fca25444388031000206c44aa88a3129a223c4a788f911aa204c01a8011241a0e140198aa4802301942ee87c109fa2aec5558baf088a26940088aad155e126438281971232192c55b403580ca056c2ee84fd0bb600d45578a6515561b840cb8ab6806b0564032815b1522176c29888cb0bba1e7430887e512a221c4018800103622554451894d111e253c47c88d510261f7c27e920d070a00cc578815314ea065c3708b18806714c467985b3175e47dc023840d01e21922018c06509fa00cc01b896d12b21bdc4c2855112e65274a00819712ce0ea44be827d0dc200d401882a712b100060ac879d00ca18443f289551146056c54885dd11aa1f7c2b680830b5616c42d681ff0c76426416e80650f8e02dc00083a90fa64c8c206840b204a06040278f8700820532027c04f05fd020e3ef80650c221e7404182dd10e62a92041c56d0c7607fc03284fd0f8e16cc8fb90930dd604dca158309293a0ff40c9810d0e2240949de82fd05f6020c27780dc82b713f4536856d02b20194308879d0fca2534447895310262c242d9815b0dd20c444aa88a305e61e8454e415b89fa29b40ae83ef163a056a0aec4fd00ca1f7c3e381ff0c76424c32485c906121434057841b17be2b1a0adc3ef15662a7413e920c82b30564586815d161213f4536815b0dd20c440b483f302c505a603281ff05ba) (q (ReplayFast.packedGroup 6 0x1c347b28803297e1d9c09a81671bc104d638688030ece00cc0f98f65297e0d5a019c03300a504a60308590822f350402241158d1255c206ac70f01aa0552075c3d7129e255444088a3183e1024117830d23d501c603886a9222503961bf804480df0ad41ac405380de04a4037813500a503064d280dc816303ac840408d89ba01fa00bc0170285020629f806101c901c69ad931d0456519c35284330512030410c405f8dde1cb408b404580ca055c038808d00ba04543e4807d00a2056402287a9016201e4304815b0b565e7c0318537094a01cc19383310666051cba586d30b46111409b89b9110622fc04082dd2da207740f386e90e120a5426f805f00b63fec5064081836207fc0a48080828f014408a80b1028e18cc0a6415b80ca01f403987a90f92143c03185dd094a016c19883330df644bc03080350ef64dbc499870d01de144c48882890dd24a3c509805e82b301940ab8071011a017408a807d00a216cc3cb860f02b2017c0ad80350ef605743479691045e01cc19483cb06ea21f4b9e415d80e201f4032815b006a1dec325808d00ba183c3cb85b300ae022402887c50f6a24b449589352376231c4518079093214c45d794a323ee0d9c4108923088e06140c3838106560e0c4068cf3172d056e038807d011a01740ab85b30c1e0564b62805e82b31e5c4df803526b61a3c49b88d312221d24b6d415780e201dc00c807d00a201cc1e583752821023604682dd022a054e00680dc811b0144038808d036207fc038806500a20f3c08a8079036218340a4408d8362023208ac0710229053616e81ff029102c61e683cf016105260c181930de1051e03880510c660b74046c08d271501c603280510bbe2c2454e8375028d0146032805100e1051e3bc83af2f3505161998331031e1064108414395da169c18140af815e03720a0d423015504fe1ba807c827b007c06e413b8666094a098c71f2cd1046e041800a815f019405585df015d045e03f80191949043e71c907680030004087411580024052088c00105cd043600092288213000487340f180023bc2071c0011dad03860008e9e81bb000451240cf800239ea065c0011039032600088ba817f000442e40bb8002308a055c001015502ce00097c8814b0004064408d80025a1a044c0011315020e000880680ff00041e3407d80022c9203dc0011b1d01e60008b0a80ef000453b407380022a9a038c0011579018e0008af280bf0004590405d80022b8a02dc00115a1015e000898c80a700045b9404d80023242023c001165101060008cd6807300046bf4037800230fa01ac001163500ce0dc81c5036200cc3c4816100be1ea4ad9807316ae200a019ca5b037206c423b803326a207149af8d411f1241fa019ca5b037206c423b81c526be35043ca8a5b037206c423b81c526be350401983a32cca4d2cad9930a806706e40d8803500661c6c0f680e08067200c3d48032806b56cc019c0450c260192018c0011b3900ae00080b30576023c74f40298a42141a00cc0011d09004671b81a31b95002600081108007023485c93d10449000611b86eb0f121f7401b8003000200243c9801100621bac3e383a9078200640bc8029007e00cc5ac90990056589408985a50d9e1b343888651182e5f945bd4033800600a401f8019078200dc00880310dd613f43e3870f110a169408c8113007201040f0929b0002589430889e0805300640008003078200dc00880310dd613f43e380330e1e22142d28119022600e402081e100524a6c79e87ce8053000c00c8011006e00c427e8033110a0f043e386eb0e1e16940898119007201040f087890bde047c2a2803500520d143e3910b0f0a029474182e080834a64000403987925da429640298032000c1e087c70dd600cc38785a50226046400885c7023e0d6401a87890bde1514018910b0f0a162c71180290a4658a201ac03109fa58d2019c3c100321514a1b803109fa00ccb19808d21724fecb518e2f01c601dc03a8073023236441be85d306b2065c77c4033803200041e08037002200c400486eb0f8e19cc0209625068e044c2d287110e463dbc70b4019800600dc018800109fa006401f80350c222d64b1a89e08033011c000800307821e2401b80110062002437584fd0f8e14dc01980411dde3ba401c80192ae204c46a597b725ce1c4426184cd051608fa020c14305a201c2019c033078200c400484fd2c6a0102019c001078200dc018800909fa412401a8a472c6a00ca023c001006e1f3c01a860b023500d600080030f12004401884fd0f8e500477790991dd255c4341834103e2021c05b402ba86e13f4b199651011a42e49fd96a31c5e02dc03a8121281a24a4a3481e4800700dc00880310dd6000c3e7806f00562db4312817d293a064a015c06f07ba1f3c000907f006a000427e90772bfe0edc7e340038006527c0c94003802200c4023800109fa409400181bb0055000e0048037002200c402390990f26000427e87c7076e317c2f085f31dde078c0018683166a05f405b83090835011e00480370f26004401886eb000213f430c83eb0c16221459683b718be2cd417484fd165a00041e0834d04022d4a01cc01100621bac27e87c72ae258cc2ff87112f6d00de375949d006e2f4c000403780121baca4e90328023002403f801120660044000807f17a5) (ReplayFast.packedGroup 6 0x1b200ac00f07f2305464b40018db21b3c36b800f008a0054000803301a2144c60a96ef010a011c0d084011d69011e36c86cf0dae0abc009974306b100ce0008033008e015603f800f027a020c092404d920e0c92023c00100660114007804d1d6900ce07d93048003003c7628033008a1b3c36b800f00fe0e4c1488293008e0d6402a80b90caa00ac77c80010166198c6f94055801e3b82023c6d90d9e1b5c363800f27a2027c7704033808a005436c86cf0dae003c0688513182a016c00381f5006604547704045801e011c0228ec5001e0acc7704045808e0a24142805b0f12011436c86cf0dae003cb778055055e0d643b9833300ae5084b7489d1052d015e3b9800f00ad015636b86d9001e016c36780472dde02140ec81d105120a143c4982706a61dcc19982a900aa015e2b280aa80ab1444a98942128965ba467d8070808f011402d813d07ea003c03f80191d6a01fc982808f27a21df2022c00f0106011c0228eb101420022022c6d90dae03440224047871e0fe4141807e802b004436c86cf0dae003c041801500265d2c09e876700fe0acc1578c972dde0d6200ac00f00ad00465f3800f802254a4008800f008e52fc003804f002a07c2023c00f010639b404b80070022003c00a81f10156004400a85370f1200c406e832f09ba216c04384a7018e34544ea80ba802b55c40688030801f00443e4800f002a2474029935f02a1005604b94bf001e00440038014801f0044003804f001e52fcb7d95a501e6022c02a400f800e013c3c480690f920044b6887a9085a011c00780db0662017402f96fb01aa545202fc011000e011c02780690f121f243d4842d001e0174776870d1eca079c2c680a7053602ea02ec04f0f521f2406d8331028e024c09685e70e1a1a0c39680ff280a13342be80550b1a057a007c04f0f1204f438687c9002202dc02f800f0d0603fc2668cb90afa015411f952e808f1e241a0812a8023032cb3f805b0f12017469c80110682019403480133006011c0008023025652fc76896fb287e02da032c05d0106600a02ec16b00b61e2406586ed00ba01943e4870d040a0c641b28c3501ea131c24f84a1031e1a6c3f687a9297e07e2032c0cb0dda020c18c941b186901760b5919300ba0c641b28063810639d202ec16b0f121bb43e4805d0fd60c641b2846b098e12840a284fe80bb1c3461a405b83fe025a02bceb9034a06aa028c5112a6205dc0b58040809b4d4400c4041adca038a01cc5c900cd00763eb966c801701a404a8013018600743cd800b009a010401c807500f5002e0348193066a030c0348161003a0ed400587f303fe37c2023d6bd0221011628983f8806b02bc03e80d300a602bc028804700f2189402287c1019e01dc04480570f26016c02e87050932019431e85db0886013c0318951129e25340bc95e511f246ec24d85d9017e14ac3a487510a6a4bd401a86e123162464374827b04fe04a44048119022620ec0418b9a80b702bc02880470f26034c02980790c4a5ffc4aa88a300e602bc02287cb06ea035c374828d09de042c02d40d781a6014c05780cf00ee0c44b4040d3808a02bc03c80af00a2011c03280cf00ee182c06986e906224e044aa88a300e601f40418887000a0ea4520802081a702bc032832f2c720fbc0bc80732c560ea414680af00a2011c30583d72fea1774548805b11d2164424985d90eaa04fc075405181ca04f402840af808a034405740cf81a20112049c0fd0e461cbc0738601099a196415b849f012502f606980bd202215cc88740c58012033c01040a3920e2ec43a14097800e013a04ac193009d01d630f81830a621e5c19480c502720f849c1887f119e1ec200dc0f70e1a04f43e4878900361e9c43d96d300ea01fc08486ef2bf217ec0f8809506b20ccc0a581070146035c06e40958f120cfc9ef82af0586162c34340758e1a0d5c1a993df2d221c9c03a401b827a006c714804480eb047c08b401b827a03dc38687c900fe1bbc04b836b06b20ccc08f81f102965d9407c809502a6037c03a8929003653ea0a5c6ef057a064427c40f983e21c34bb29567012a03e402a80dc812f04f403f86ef0f121c343e48227055e0ad411594fb2ace052c3f683f50bf6025c0f8414b83ee065404b40f7827a1c343e491e923da4bfc3b3835706b201fc15782b504561a8477380f6828f0cf406d40a3812e028ca1f410f83fe482c0e5974a81ef50ac35440a3812a194a027c789009e028c9af80ab0aca4cbc4e440a38f12013c05181ff0f9203dc1f58e6681ef03dc28e80dc81ef1f243e5804f07ce31ec72483eb0daa03dc71b404f8156052c09d805303fe051c41180dd029a1f2423b870d0dda1144027815700fe0064087415782ae01841108e1482af13241b683b0829b0fec0a3414b80a607fc06e801f01063b7a0a4c3f51a09025e04b84e7287d03460a486ef077e052c65c80d10105052e0a48287077e463418d814b07e6020a0a5c287077e463409e83fe8293052409881fe82930efc0104147838a07cc02940f19d8a3b840f582c70295034e2229315202602f201bc6e901e2034c01b412b825602aa035cdc100d5008e37d8022826f1f2409b402bafa200aa014c515005104ee29d813a828706c43fa4023804e008a082c1050da104de37686bc826b1bb43284015802a3b72019c03303e6)))) (q (q (ReplayFast.packedGroup 5 0x1f24000800f02261694377872d0011003e00085450e1a1f243c480030dde16942a3811f0bde04643d4800f001b3e940068224801f1c343c487c90002151400186ef0a8e50dc012400d8002064c0038fa501c6006a002c00503260002002c083000200141c88020800b014c00089d9000e257c0588477149d000e000807f000638a2000c0270002032c002800d0dde003c1679409009602aa007c015019600140088023004e000400681ff0f1204c4007802b0212004ca04802584e202aa009c005001a07fc098800f0002032c013802b02120054008813500c2004c0e8813b0155004e00681ff0a2200940078001000a032c013802b04ea04c40848011002a04d4030803300261b34a988f652e96504c0a04033804e001400681ff0262009400783f9182a59d401b80ab1e06073c09d402b868a5b9428f40118056009c0658005001a07fc0988025000204dc1fc8c15002100ae0078124804f003c0138517004e001400782bb0249009e00681ff000a1444012800f2e2209d4b0d94a501961e240989531002a1bbc000872300461cd439c83b104e24d6c24f8441021a0892012c015000a144c006800f03fe54c428881310066128424f818f004a05dc028817106ad009600681ff002a001428980330942127c0c78711000213bc18d802b0dde003c166802704420814178816502461d9404096d3004900ce00680010e22001418d9531002a144c377800f029e0b341159593004e4a742b180aa804f001418d800d03fe005428980f5020605240314015802a032c01386cb001a0014000831b03fe00ae0eb81d9060d009e3e4800d000a013c00a831b2e72020c28895310d9658b4a258a090086492a00ac7c90eda1f2c006800f182a0fe47038e3f033a066c75f80411bb100360068015010639b2006c00f1dc200143778001004e0ec400a800d023a018a013c015000a59ac3888026802b003400280072cd61bbc00087c90e1a03bc00580cb0942127c0c780052cd600040078ec51dc203c404c80e31d063eca006c005000e59ac0078323063600543e4870d001a15f4770400d80020014377804f2cd60c6c00a80ef0e1a1f24190800f001a128424f80cd031e4f6c0378f34804f003c60a83f91a250056002800f29ba005460a802b01d100965ac8c52800b0114000800f008e01fc07087cb065e04f402a9571276203ecae2803300da106c2778cf5009a009c012809103b21c2c01b82490dda003c7848083281200147b880bd0b423db4052814280ab01540224047808a01fc09e800f010634aa022c00f1d8a1444000935d0032003c08d96ef0f921c341a9809b1d6900ce3e580fb13a6) (q (ReplayFast.packedGroup 4 0x3140c6832f0f121f2c760803d234e076c006858b00224d1c132826704760984350815f06b100460048083007500360048007001706d403340058012000c002801f019500260008009039607fa004c0030002002c00a8009001a004408080ed03fe1444098874f064a0cbc1ac87110616453c545917e801b002400a800b00060cbc051932a8013040ca138103002a002c00187cb0002003439b87250e62151c06880ed03fe14445208013001204143a787890192049c5af830a802b000c09e8082802704040058003000204c40c581c9065e26b40268359120e0e5c1858209005d0046b77800d83fe002c0018001026207247608037065e42fc1ac8cf900d606a4097400b800217540b58003027a464c18c80831cea205c0654009800659a4b2c80172319000e3c48001000600c43e4870d021e50dc3b387a9284200240b5982700fe1bbc2a380248013000401894370006144408787a7048a54c42a287a908c650840ff81cb2dde03b490580ad23262094004801900fe112405a829d17f900260018031040a040c8c98001021e1e9c3b396ef0a2254c438687c90dde559c2d286a902264e32001c03100021514003800b0e1a1f243c48009016e004400186ef0b4a151c08f8119024215fc0064011816e000471793eb001f131c06540098e1a) (ReplayFast.packedGroup 3 0x31400381f7094e272c0058021072e062c0c680670dc6032c10880110152087c11a800c80230014001813d0012020c00080c5000e07dc06580670f960cbc3c484a700420d1c00680110e4a0de2008c00300020e5c3e584b725cd003600480070a060042005c00300020024002813d010600841cb80c5000e0cbc3c487cb0e22003418f831d0016272c0fb830b009202741be84a7005211540168e87010e004425d823528610046004800701063fac4ea879b18d65ebc69f400b801a0c7418f80012a0a000c0048005027a020c00381db01b2002c00480012cda39c40b785c50091003638880010012000c002813d0106))) (q (ReplayFast.packedGroup 2 0x168437182a12cda000c00480210002062c0c6834f068e0de48a4965520621c3c0aa400f801a55c4000800503b6002c0018009027a020c003832f0f121f2c2c5966d00b2003c06086f2801b00040048003000a04f404180c50042001c0fb800d0b063cdc046400d80061f2c1978789000a0024000813d0106) (q (ReplayFast.packedGroup 1 0x841cb80c5001a04cc7d5959d0fd10036001813d00121f2c89a84ef0039002e00180010012001409e8083018a001c0c6800b001a076cab8800f00ce) (ReplayFast.packedGroup 0 0x6a000c0688005000604f4005803f0002002404180070072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38316 : (runProg 6 (evenMask 217) (s38316,get4 s38316 0) p38316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h90 h91 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38316 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3261,Z7242,(R u1 Z4 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4474,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1607 32),(R (R Z5215 u91 91) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u46 Z2368 46),(R Z6110 u16 16),(R u46 Z2368 46),(R u46 Z2368 46)⟩⟩,⟨⟨Z175,Z3575,(R (R Z7460 u16 16) u64 64),Z175⟩,⟨(R u53 Z1038 53),(R Z4773 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),(R (R Z5482 u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2658,Z6414,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z377 68),Z3763,Z7788,(R u68 Z377 68)⟩,⟨Z1176,(R Z4875 u78 78),Z1176,Z1176⟩,⟨Z2024,(R Z5681 u109 109),Z2024,Z2024⟩,⟨(R u53 Z2818 53),Z6719,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z612,(R Z4027 u78 78),Z612,Z612⟩,⟨Z1453,Z5045,Z1453,Z1453⟩,⟨Z2217,(R Z5801 u112 112),Z2217,Z2217⟩,⟨(R u57 Z2952 57),(R Z6939 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,(R Z7301 u16 16),(R u65 Z27 65)⟩,⟨(R u90 Z895 90),Z4582,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u65 Z1700 65),(R Z5261 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2415,Z6194,Z2415,Z2415⟩⟩,⟨⟨Z243,Z3617,Z7513,Z243⟩,⟨Z1093,(R (R Z4807 u78 78) u91 91),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R (R Z5507 u91 91) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2698 120),Z6474,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1221 120),(R Z4896 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2062 120),(R Z5717 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2893 120),(R Z6778 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z660,Z4122,Z660,Z660⟩,⟨Z1496,(R Z5101 u91 91),Z1496,Z1496⟩,⟨Z2237,(R Z5841 u112 112),Z2237,Z2237⟩,⟨(R u57 Z3013 57),(R Z7038 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3417,Z7365,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),Z4706,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1762,(R Z5297 u112 112),Z1762,Z1762⟩,⟨(R u46 Z2455 46),Z6262,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z290,Z3689,Z7645,Z290⟩,⟨Z1119,(R Z4838 u78 78),Z1119,Z1119⟩,⟨Z1966,(R Z5556 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z6538,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z518,Z3876,Z518,Z518⟩,⟨(R u90 Z1320 90),(R Z4960 u91 91),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2131 u109 109),(R Z5751 u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u120 Z2909 120),Z6819,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z723,Z4206,Z723,Z723⟩,⟨(R u90 Z1533 90),(R Z5149 u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2267,Z5954,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7081 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3495,(R (R Z7433 u16 16) u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z999 68),(R Z4751 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R Z5448 u91 91),Z1814,Z1814⟩,⟨Z2600,(R Z6326 u16 16),Z2600,Z2600⟩⟩,⟨⟨Z332,Z3733,(R Z7696 u64 64),Z332⟩,⟨Z1151,(R (R Z4856 u78 78) u124 124),Z1151,Z1151⟩,⟨Z2003,Z5586,Z2003,Z2003⟩,⟨(R u53 Z2760 53),Z6630,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3989 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,(R Z5013 u109 109),Z1347,Z1347⟩,⟨(R Z2183 u110 110),(R Z5773 u112 112),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2935 121),Z6884,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z745,(R (R Z4358 u91 91) u124 124),Z745,Z745⟩,⟨Z1565,(R Z5172 u112 112),Z1565,Z1565⟩,⟨(R u46 Z2352 46),Z6010,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R Z3232 u64 64),(R Z7166 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3317,Z7254,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4514,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5223,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2403,Z6138,Z2403,Z2403⟩⟩,⟨⟨(R u1 Z193 1),Z3585,(R Z7471 u16 16),(R u1 Z193 1)⟩,⟨(R u117 Z1059 117),(R (R Z4777 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R Z5487 u91 91) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6428,Z2662,Z2662⟩⟩,⟨⟨Z387,Z3780,(R Z7807 u64 64),Z387⟩,⟨Z1180,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1180,Z1180⟩,⟨Z2028,(R Z5687 u112 112),Z2028,Z2028⟩,⟨(R u53 Z2822 53),(R Z6733 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z621,(R (R Z4040 u78 78) u124 124),Z621,Z621⟩,⟨Z1471,Z5063,Z1471,Z1471⟩,⟨Z2222,(R (R Z5817 u109 109) u112 112),Z2222,Z2222⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z6945 u16 16) u64 64),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7323,(R u65 Z31 65)⟩,⟨(R u90 Z905 90),(R (R Z4624 u109 109) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1734,(R Z5270 u112 112),Z1734,Z1734⟩,⟨Z2420,Z6210,Z2420,Z2420⟩⟩,⟨⟨Z251,Z3633,(R Z7577 u64 64),Z251⟩,⟨Z1103,(R (R Z4812 u78 78) u91 91),Z1103,Z1103⟩,⟨Z1924,(R Z5529 u124 124),Z1924,Z1924⟩,⟨(R Z2716 u124 124),(R Z6492 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z462,Z3854,Z462,Z462⟩,⟨(R u57 Z1248 57),(R Z4903 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u112 112),(R Z5722 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2897 120),(R Z6783 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u46 Z670 46),Z4150,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1500,Z5106,Z1500,Z1500⟩,⟨Z2241,(R Z5846 u112 112),Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z7059,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3424,(R Z7405 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),Z4730,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1782,Z5306,Z1782,Z1782⟩,⟨(R (R Z2479 u16 16) u64 64),Z6284,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨Z304,Z3696,Z7650,Z304⟩,⟨Z1123,(R (R Z4842 u78 78) u112 112),Z1123,Z1123⟩,⟨Z1973,(R Z5561 u109 109),Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6570,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z532,Z3880,Z532,Z532⟩,⟨(R u90 Z1328 90),(R Z4971 u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u46 Z2147 46),Z5756,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2917 57),Z6830,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z733,(R Z4222 u109 109),Z733,Z733⟩,⟨Z1553,(R Z5157 u109 109),Z1553,Z1553⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5970 u16 16),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7108,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3503,(R Z7438 u16 16),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R Z4757 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R (R Z5456 u91 91) u109 109),Z1818,Z1818⟩,⟨Z2610,(R Z6342 u16 16),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z340 4),Z3739,Z7724,(R u4 Z340 4)⟩,⟨Z1158,(R (R Z4860 u78 78) u109 109),Z1158,Z1158⟩,⟨Z2008,(R Z5660 u124 124),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6654,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3994 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,(R Z5021 u109 109),Z1363,Z1363⟩,⟨(R Z2187 u110 110),Z5782,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2939 121),Z6890,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z749,(R Z4365 u91 91),Z749,Z749⟩,⟨Z1570,Z5181,Z1570,Z1570⟩,⟨(R u46 Z2356 46),Z6034,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3237,(R Z7192 u16 16),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,(R Z7277 u64 64),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4526 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5232 u124 124),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2407,Z6158,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z208 65),Z3593,(R (R Z7478 u16 16) u64 64),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R Z4783 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R (R Z5492 u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,Z6450,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),Z3789,(R Z7831 u64 64),(R u65 Z415 65)⟩,⟨(R u32 Z1184 32),(R (R Z4884 u78 78) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2051 u56 56),(R Z5692 u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6740,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4046 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1476,Z5071,Z1476,Z1476⟩,⟨Z2226,(R (R Z5822 u109 109) u112 112),Z2226,Z2226⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,Z7343,(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R Z4648 u109 109),Z935,Z935⟩,⟨Z1744,(R Z5282 u124 124),Z1744,Z1744⟩,⟨Z2445,Z6226,Z2445,Z2445⟩⟩,⟨⟨Z270,Z3641,Z7588,Z270⟩,⟨Z1108,(R Z4817 u78 78),Z1108,Z1108⟩,⟨(R u46 Z1939 46),Z5541,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u90 Z476 90),Z3861,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4922 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),(R Z5726 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2901 120),(R Z6787 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z705,Z4166,Z705,Z705⟩,⟨Z1508,Z5110,Z1508,Z1508⟩,⟨Z2247,Z5855,Z2247,Z2247⟩,⟨Z3068,(R Z7071 u16 16),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3430,(R Z7417 u16 16),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R Z4737 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R Z5421 u91 91),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6302 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z317,Z3719,(R Z7666 u64 64),Z317⟩,⟨Z1127,(R Z4847 u78 78),Z1127,Z1127⟩,⟨Z1977,(R Z5566 u112 112),Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z6594,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3884,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u90 Z1334 90),Z4978,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2160,(R Z5763 u109 109),Z2160,Z2160⟩,⟨(R u57 Z2926 57),Z6850,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z737,Z4252,Z737,Z737⟩,⟨(R u32 Z1557 32),Z5163,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5982,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3197,Z7119,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3531,(R Z7444 u16 16),(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R Z4762 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R (R Z5466 u91 91) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6358,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z353 4),Z3745,Z7749,(R u4 Z353 4)⟩,⟨Z1163,(R (R Z4865 u78 78) u124 124),Z1163,Z1163⟩,⟨Z2012,Z5666,Z2012,Z2012⟩,⟨(R u117 Z2784 117),Z6678,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4008 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z5033 u109 109) u124 124),Z1394,Z1394⟩,⟨Z2194,(R (R Z5789 u109 109) u112 112),Z2194,Z2194⟩,⟨(R u121 Z2943 121),(R Z6916 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z753,Z4374,Z753,Z753⟩,⟨Z1594,Z5186,Z1594,Z1594⟩,⟨(R u46 Z2360 46),Z6066,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3246,(R Z7199 u16 16),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R Z7296 u16 16),(R u65 Z23 65)⟩,⟨(R Z885 u26 26),(R Z4562 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1689 65),(R Z5255 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2411,(R Z6174 u16 16),Z2411,Z2411⟩⟩,⟨⟨(R u65 Z218 65),Z3613,(R (R Z7487 u16 16) u64 64),(R u65 Z218 65)⟩,⟨Z1078,(R (R Z4803 u78 78) u91 91),Z1078,Z1078⟩,⟨(R u53 Z1885 53),(R (R Z5500 u91 91) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2681,Z6458,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z424 65),Z3803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,(R (R Z4891 u78 78) u124 124),Z1211,Z1211⟩,⟨(R Z2055 u56 56),(R Z5706 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2846 117),(R Z6764 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4092 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1484,(R (R Z5095 u91 91) u112 112),Z1484,Z1484⟩,⟨Z2233,(R (R Z5835 u109 109) u124 124),Z2233,Z2233⟩,⟨(R u57 Z3003 57),(R Z7008 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3390,(R Z7352 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z942,Z4676,Z942,Z942⟩,⟨Z1752,(R Z5290 u109 109),Z1752,Z1752⟩,⟨(R (R Z2449 u109 109) u112 112),Z6242,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩⟩,⟨⟨(R Z279 u78 78),Z3647,Z7633,(R Z279 u78 78)⟩,⟨Z1115,(R Z4821 u78 78),Z1115,Z1115⟩,⟨Z1954,Z5550,Z1954,Z1954⟩,⟨(R u53 Z2731 53),Z6526,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u90 Z1315 90),Z4936,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u121 Z2117 121),(R Z5733 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 Z2905 120),(R (R Z6792 u16 16) u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z719,Z4186,Z719,Z719⟩,⟨(R u32 Z1515 32),(R Z5130 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2255,Z5862,Z2255,Z2255⟩,⟨(R Z3075 u64 64),(R Z7076 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3456,(R Z7427 u16 16),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),(R (R Z4744 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,(R (R Z5428 u91 91) u124 124),Z1803,Z1803⟩,⟨Z2576,(R Z6314 u16 16),Z2576,Z2576⟩⟩,⟨⟨Z327,Z3726,(R Z7681 u64 64),Z327⟩,⟨Z1135,(R (R Z4851 u78 78) u109 109),Z1135,Z1135⟩,⟨Z1986,(R Z5571 u112 112),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6610,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3977 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u90 Z1338 90),(R Z5004 u109 109),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2176,(R Z5768 u112 112),Z2176,Z2176⟩,⟨(R u121 Z2930 121),(R Z6862 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z741,(R Z4330 u91 91),Z741,Z741⟩,⟨(R u32 Z1561 32),(R Z5167 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2321,Z5996,Z2321,Z2321⟩,⟨(R Z3207 u110 110),(R Z7136 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3543,(R (R Z7452 u16 16) u64 64),(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R Z4767 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),(R Z5476 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z6394,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z367 68),Z3756,Z7760,(R u68 Z367 68)⟩,⟨Z1167,(R (R Z4869 u78 78) u112 112),Z1167,Z1167⟩,⟨Z2018,Z5671,Z2018,Z2018⟩,⟨(R u117 Z2788 117),(R Z6708 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z599,(R (R Z4020 u78 78) u109 109),Z599,Z599⟩,⟨(R u32 Z1413 32),(R Z5037 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2210,(R Z5796 u112 112),Z2210,Z2210⟩,⟨(R u57 Z2947 57),(R Z6934 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z757,Z4398,Z757,Z757⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5208 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 Z2364 46),Z6080,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3257,(R Z7226 u64 64),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z7248,(R u1 Z8 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4484 u109 109),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1608 32),(R (R Z5219 u91 91) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u46 Z2370 46),Z6114,(R u46 Z2370 46),(R u46 Z2370 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3577,(R Z7462 u16 16),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),(R Z4774 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R Z5483 u91 91) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z6418,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z378 68),Z3775,(R Z7790 u64 64),(R u68 Z378 68)⟩,⟨Z1177,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1177,Z1177⟩,⟨Z2025,(R (R Z5684 u109 109) u124 124),Z2025,Z2025⟩,⟨(R u53 Z2819 53),Z6722,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z615,(R Z4032 u78 78),Z615,Z615⟩,⟨Z1459,(R Z5055 u124 124),Z1459,Z1459⟩,⟨Z2219,Z5802,Z2219,Z2219⟩,⟨(R u57 Z2954 57),(R Z6940 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R Z7302 u16 16),(R u65 Z28 65)⟩,⟨Z897,Z4586,Z897,Z897⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2416,Z6198,Z2416,Z2416⟩⟩,⟨⟨Z248,Z3619,Z7517,Z248⟩,⟨Z1098,(R (R Z4808 u78 78) u91 91),Z1098,Z1098⟩,⟨(R u117 Z1909 117),(R Z5508 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2699 120),Z6482,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z436,Z3835,Z436,Z436⟩,⟨(R u120 Z1224 120),(R Z4897 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2066 120),(R Z5718 u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2894 120),(R Z6780 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4130 u91 91),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1497,Z5103,Z1497,Z1497⟩,⟨Z2238,(R Z5842 u112 112),Z2238,Z2238⟩,⟨(R u57 Z3014 57),(R Z7053 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3418,Z7367,(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨Z1763,Z5301,Z1763,Z1763⟩,⟨(R u46 Z2456 46),Z6266,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z291,Z3690,Z7646,Z291⟩,⟨Z1120,(R Z4839 u78 78),Z1120,Z1120⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨(R u117 Z2738 117),Z6558,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z520,Z3877,Z520,Z520⟩,⟨(R u90 Z1322 90),(R (R Z4963 u91 91) u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2136,(R Z5753 u109 109),Z2136,Z2136⟩,⟨(R u120 Z2910 120),Z6820,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z724,Z4210,Z724,Z724⟩,⟨Z1535,(R Z5150 u112 112),Z1535,Z1535⟩,⟨Z2268,Z5958,Z2268,Z2268⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7095,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,(R Z7434 u16 16),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R (R Z4753 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R (R Z5451 u91 91) u124 124),Z1815,Z1815⟩,⟨Z2602,(R Z6330 u16 16),Z2602,Z2602⟩⟩,⟨⟨Z333,Z3735,Z7699,Z333⟩,⟨Z1154,(R Z4857 u78 78),Z1154,Z1154⟩,⟨Z2004,Z5653,Z2004,Z2004⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3991 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,(R Z5014 u112 112),Z1349,Z1349⟩,⟨(R Z2184 u110 110),Z5777,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2936 121),(R Z6886 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z746,(R Z4361 u91 91),Z746,Z746⟩,⟨Z1566,(R (R Z5175 u112 112) u124 124),Z1566,Z1566⟩,⟨(R u46 Z2353 46),Z6018,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3233 u64 64),(R Z7171 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,(R Z7256 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4520,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5226,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2404,Z6142,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z202 65),Z3586,(R Z7474 u16 16),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R Z4778 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,Z6430,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z389 1),Z3784,(R Z7822 u64 64),(R u1 Z389 1)⟩,⟨Z1181,(R (R Z4881 u78 78) u109 109),Z1181,Z1181⟩,⟨Z2029,(R Z5688 u112 112),Z2029,Z2029⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6734,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z637,(R Z4041 u78 78),Z637,Z637⟩,⟨Z1472,Z5064,Z1472,Z1472⟩,⟨Z2223,(R (R Z5818 u109 109) u112 112),Z2223,Z2223⟩,⟨(R u121 Z2980 121),Z6961,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7333,(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R (R Z4638 u109 109) u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1736,(R Z5274 u124 124),Z1736,Z1736⟩,⟨Z2421,Z6212,Z2421,Z2421⟩⟩,⟨⟨Z253,Z3635,Z7578,Z253⟩,⟨Z1104,(R Z4814 u78 78),Z1104,Z1104⟩,⟨(R u46 Z1933 46),Z5530,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2721 53),Z6494,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z464 u26 26),Z3858,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u57 Z1253 57),Z4907,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z5723,Z2083,Z2083⟩,⟨(R u120 Z2898 120),(R Z6784 u16 16),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u46 Z671 46),Z4154,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u32 Z1502 32),(R Z5107 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2242,(R (R Z5850 u112 112) u124 124),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7065,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3425,(R Z7412 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,Z4732,Z970,Z970⟩,⟨Z1787,(R Z5310 u124 124),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z306,Z3713,(R Z7651 u64 64),Z306⟩,⟨Z1124,(R Z4843 u78 78),Z1124,Z1124⟩,⟨(R Z1974 u110 110),(R (R Z5563 u109 109) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2743 117),Z6578,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3881,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u90 Z1329 90),(R Z4972 u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u46 Z2149 46),(R Z5758 u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2918 57),Z6834,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z734,(R Z4226 u112 112),Z734,Z734⟩,⟨(R u32 Z1554 32),(R Z5158 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2290 u112 112),(R Z5972 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7109,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3505,(R Z7439 u16 16),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R Z4758 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R (R Z5457 u91 91) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,(R (R Z6346 u16 16) u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z341 4),Z3741,(R Z7726 u64 64),(R u4 Z341 4)⟩,⟨Z1160,(R (R Z4861 u78 78) u112 112),Z1160,Z1160⟩,⟨Z2009,Z5661,Z2009,Z2009⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6662,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3996 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,(R Z5022 u112 112),Z1364,Z1364⟩,⟨(R Z2188 u110 110),(R Z5786 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2940 121),Z6892,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z750,(R Z4366 u91 91),Z750,Z750⟩,⟨Z1571,Z5182,Z1571,Z1571⟩,⟨(R u46 Z2357 46),(R Z6042 u16 16),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3243,(R Z7193 u16 16),Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R Z7286 u64 64),(R u65 Z20 65)⟩,⟨Z859,(R Z4528 u112 112),Z859,Z859⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨Z2408,Z6162,Z2408,Z2408⟩⟩,⟨⟨(R u65 Z212 65),Z3594,(R Z7480 u16 16),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R Z5493 u91 91) u112 112),Z1871,Z1871⟩,⟨Z2670,Z6454,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z418 65),Z3792,(R Z7841 u64 64),(R u65 Z418 65)⟩,⟨(R u32 Z1187 32),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2052,Z5697,Z2052,Z2052⟩,⟨(R u117 Z2843 117),Z6745,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4048 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1478,Z5072,Z1478,Z1478⟩,⟨Z2228,(R Z5826 u109 109),Z2228,Z2228⟩,⟨(R u57 Z3000 57),Z6992,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,Z7344,(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R Z4656 u112 112),Z938,Z938⟩,⟨Z1746,Z5283,Z1746,Z1746⟩,⟨Z2446,(R Z6230 u64 64),Z2446,Z2446⟩⟩,⟨⟨(R Z275 u78 78),Z3642,(R Z7596 u64 64),(R Z275 u78 78)⟩,⟨Z1110,(R (R Z4818 u78 78) u109 109),Z1110,Z1110⟩,⟨(R u46 Z1942 46),(R Z5543 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u90 Z482 90),Z3862,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4923,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2100 57),(R (R Z5729 u109 109) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2902 120),(R Z6788 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z716,Z4170,Z716,Z716⟩,⟨Z1509,(R Z5112 u124 124),Z1509,Z1509⟩,⟨Z2248,Z5856,Z2248,Z2248⟩,⟨Z3072,(R Z7072 u16 16),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3441,(R Z7418 u16 16),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R Z4739 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,(R Z5422 u91 91),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6306 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z321,Z3721,(R Z7672 u64 64),Z321⟩,⟨Z1128,(R Z4848 u78 78),Z1128,Z1128⟩,⟨Z1978,(R Z5567 u112 112),Z1978,Z1978⟩,⟨(R u117 Z2748 117),(R Z6598 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3885,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u90 Z1335 90),(R Z4994 u109 109),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2164,(R (R Z5765 u109 109) u124 124),Z2164,Z2164⟩,⟨(R u57 Z2927 57),Z6851,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z738,(R Z4314 u91 91),Z738,Z738⟩,⟨(R u32 Z1558 32),Z5164,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5986,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3199,Z7120,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3538,(R Z7447 u16 16),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R Z4763 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R Z5472 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z6370,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z361 68),Z3749,Z7751,(R u68 Z361 68)⟩,⟨Z1164,(R Z4866 u78 78),Z1164,Z1164⟩,⟨Z2013,Z5667,Z2013,Z2013⟩,⟨(R u117 Z2785 117),Z6682,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4009 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1399 32),(R Z5034 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2196,(R (R Z5793 u109 109) u124 124),Z2196,Z2196⟩,⟨(R u121 Z2944 121),(R Z6917 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z754,Z4382,Z754,Z754⟩,⟨Z1595,(R Z5190 u124 124),Z1595,Z1595⟩,⟨(R u46 Z2361 46),Z6070,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3247,(R (R Z7201 u16 16) u64 64),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R Z7297 u16 16),(R u65 Z24 65)⟩,⟨Z887,Z4566,Z887,Z887⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6182,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z219 65),Z3614,(R (R Z7488 u16 16) u64 64),(R u65 Z219 65)⟩,⟨Z1087,(R (R Z4804 u78 78) u91 91),Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z5501 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2689 u56 56),Z6462,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R Z4892 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2056 u56 56),Z5707,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2847 117),Z6768,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z657,(R Z4096 u112 112),Z657,Z657⟩,⟨Z1485,(R Z5096 u91 91),Z1485,Z1485⟩,⟨Z2234,(R (R Z5836 u109 109) u124 124),Z2234,Z2234⟩,⟨(R u57 Z3010 57),(R Z7021 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3412,Z7353,(R u68 (R u65 Z63 65) 68)⟩,⟨Z944,(R Z4682 u124 124),Z944,Z944⟩,⟨Z1755,(R Z5291 u109 109),Z1755,Z1755⟩,⟨(R (R Z2450 u109 109) u112 112),Z6246,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩⟩,⟨⟨(R Z280 u78 78),Z3649,(R Z7642 u64 64),(R Z280 u78 78)⟩,⟨Z1116,(R (R Z4823 u78 78) u124 124),Z1116,Z1116⟩,⟨Z1957,(R Z5551 u109 109),Z1957,Z1957⟩,⟨(R u53 Z2732 53),(R Z6530 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z514,Z3873,Z514,Z514⟩,⟨(R u90 Z1316 90),(R Z4952 u91 91),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2119 121),(R (R Z5735 u112 112) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 Z2906 120),(R Z6805 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z720,(R Z4194 u91 91),Z720,Z720⟩,⟨(R u32 Z1516 32),(R Z5131 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2256,(R Z5866 u124 124),Z2256,Z2256⟩,⟨(R Z3077 u64 64),(R Z7077 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3488,(R Z7428 u16 16),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R (R Z4748 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z5430 u91 91),Z1805,Z1805⟩,⟨Z2581,(R Z6316 u16 16),Z2581,Z2581⟩⟩,⟨⟨Z328,Z3727,(R Z7686 u64 64),Z328⟩,⟨Z1137,(R (R Z4852 u78 78) u112 112),Z1137,Z1137⟩,⟨Z1995,Z5576,Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z6618,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3980 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u90 Z1339 90),(R Z5005 u112 112),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2177,(R Z5769 u112 112),Z2177,Z2177⟩,⟨(R u121 Z2932 121),Z6871,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z742,(R (R Z4338 u91 91) u109 109),Z742,Z742⟩,⟨(R u32 Z1562 32),(R (R Z5169 u109 109) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2349 46),Z5998,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3208 u110 110),Z7139,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3550,(R Z7455 u16 16),(R u68 Z172 68)⟩,⟨(R u53 Z1030 53),(R (R Z4769 u78 78) u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1837 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2647,Z6402,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z371 68),Z3757,(R Z7762 u64 64),(R u68 Z371 68)⟩,⟨Z1169,(R Z4871 u78 78),Z1169,Z1169⟩,⟨Z2021,(R Z5672 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2789 117),(R Z6710 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z602,(R (R Z4024 u78 78) u112 112),Z602,Z602⟩,⟨(R Z1418 u26 26),(R (R Z5039 u112 112) u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2212,(R Z5797 u112 112),Z2212,Z2212⟩,⟨(R u57 Z2948 57),(R Z6935 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4410 u124 124),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5210 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u46 Z2365 46),Z6090,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3258,Z7228,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z3292 120),Z7250,(R u1 Z11 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4488 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1611 32),(R Z5220 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2401,Z6122,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z180 1),Z3579,(R Z7463 u16 16),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),(R Z4775 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,Z6422,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z379 68),Z3776,(R Z7795 u64 64),(R u68 Z379 68)⟩,⟨Z1178,(R (R Z4877 u78 78) u109 109),Z1178,Z1178⟩,⟨Z2026,(R Z5685 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R Z6730 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z618,(R (R Z4037 u78 78) u124 124),Z618,Z618⟩,⟨Z1469,Z5056,Z1469,Z1469⟩,⟨Z2220,Z5805,Z2220,Z2220⟩,⟨(R u121 Z2977 121),(R Z6941 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R Z7304 u16 16),(R u65 Z29 65)⟩,⟨(R u90 Z899 90),(R Z4592 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1706,Z5268,Z1706,Z1706⟩,⟨Z2417,Z6202,Z2417,Z2417⟩⟩,⟨⟨Z249,Z3620,(R Z7530 u64 64),Z249⟩,⟨Z1100,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1100,Z1100⟩,⟨(R u117 Z1913 117),(R Z5524 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2704 120),Z6486,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,⟨(R Z1229 u96 96),(R (R Z4901 u78 78) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2068 120),Z5719,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2895 120),(R Z6781 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u46 Z662 46),Z4134,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1498,Z5104,Z1498,Z1498⟩,⟨Z2239,(R (R Z5844 u112 112) u124 124),Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z7057,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3420,(R Z7369 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R Z4722 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨Z2459,Z6270,Z2459,Z2459⟩⟩,⟨⟨Z302,Z3691,Z7647,Z302⟩,⟨Z1121,(R Z4840 u78 78),Z1121,Z1121⟩,⟨(R Z1971 u110 110),Z5558,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2740 117),Z6562,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z523,Z3878,Z523,Z523⟩,⟨(R u90 Z1325 90),(R Z4965 u91 91),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2138,(R Z5754 u112 112),Z2138,Z2138⟩,⟨(R u120 Z2911 120),(R Z6828 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z725,Z4214,Z725,Z725⟩,⟨(R u90 Z1544 90),Z5155,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2270,Z5962,Z2270,Z2270⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7098,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,(R Z7436 u16 16),(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z4754 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R Z5452 u91 91),Z1816,Z1816⟩,⟨Z2607,(R Z6338 u16 16),Z2607,Z2607⟩⟩,⟨⟨Z334,Z3737,Z7700,Z334⟩,⟨Z1156,(R Z4858 u78 78),Z1156,Z1156⟩,⟨Z2005,(R Z5655 u109 109),Z2005,Z2005⟩,⟨(R u53 Z2762 53),Z6642,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z3992 u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1355,Z5019,Z1355,Z1355⟩,⟨(R Z2185 u110 110),Z5778,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2937 121),Z6888,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z747,(R Z4362 u91 91),Z747,Z747⟩,⟨Z1567,(R Z5176 u112 112),Z1567,Z1567⟩,⟨(R u46 Z2354 46),Z6022,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3234 u64 64),(R Z7173 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,Z7259,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4522 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5227 u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2405,Z6146,Z2405,Z2405⟩⟩,⟨⟨(R u65 Z206 65),Z3589,(R Z7476 u16 16),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R (R Z4781 u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R (R Z5489 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6442,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),Z3786,Z7824,(R u1 Z392 1)⟩,⟨Z1182,(R (R Z4882 u78 78) u109 109),Z1182,Z1182⟩,⟨Z2030,(R (R Z5690 u112 112) u124 124),Z2030,Z2030⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6737,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z639,(R Z4043 u78 78),Z639,Z639⟩,⟨Z1473,(R Z5066 u112 112),Z1473,Z1473⟩,⟨Z2224,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2224,Z2224⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z6970 u64 64),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,Z7334,(R u65 Z33 65)⟩,⟨Z913,(R (R Z4640 u109 109) u124 124),Z913,Z913⟩,⟨Z1738,Z5276,Z1738,Z1738⟩,⟨Z2423,Z6214,Z2423,Z2423⟩⟩,⟨⟨Z254,Z3637,Z7582,Z254⟩,⟨Z1105,(R Z4815 u78 78),Z1105,Z1105⟩,⟨(R u46 Z1935 46),(R Z5534 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2722 53),Z6498,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z466 u26 26),Z3859,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u57 Z1254 57),(R Z4913 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z5724,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2899 120),(R Z6785 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4158 u109 109),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u32 Z1503 32),(R Z5108 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2243,(R (R Z5851 u112 112) u124 124),Z2243,Z2243⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7067 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3427,(R Z7413 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),(R Z4734 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R Z5311 u124 124),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6294 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z307,Z3716,Z7655,Z307⟩,⟨Z1125,(R Z4844 u78 78),Z1125,Z1125⟩,⟨(R Z1975 u110 110),(R Z5564 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2744 117),Z6580,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z541,Z3882,Z541,Z541⟩,⟨(R u90 Z1330 90),(R Z4976 u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2151,(R (R Z5761 u109 109) u112 112),Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R Z6838 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z735,Z4230,Z735,Z735⟩,⟨(R u32 Z1555 32),Z5159,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2291 u112 112) u124 124),Z5974,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3158,(R Z7117 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3527,(R Z7441 u16 16),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R (R Z4760 u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R Z5463 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,(R (R Z6348 u16 16) u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3742,(R Z7740 u64 64),(R u4 Z346 4)⟩,⟨Z1161,(R Z4862 u78 78),Z1161,Z1161⟩,⟨Z2010,(R Z5664 u109 109),Z2010,Z2010⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6664,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4001 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1366,Z5028,Z1366,Z1366⟩,⟨Z2189,(R Z5787 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2941 121),(R Z6900 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z751,(R Z4367 u91 91),Z751,Z751⟩,⟨Z1572,(R Z5184 u124 124),Z1572,Z1572⟩,⟨(R u46 Z2358 46),Z6054,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3244,(R Z7196 u16 16),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R Z7291 u64 64),(R u65 Z21 65)⟩,⟨Z864,Z4554,Z864,Z864⟩,⟨(R u1 Z1663 1),Z5234,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2409,(R Z6166 u64 64),Z2409,Z2409⟩⟩,⟨⟨(R u65 Z213 65),Z3595,(R Z7481 u16 16),(R u65 Z213 65)⟩,⟨Z1070,(R (R Z4801 u78 78) u91 91),Z1070,Z1070⟩,⟨(R u53 Z1874 53),(R Z5497 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2675,Z6456,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z421 65),Z3799,(R Z7847 u64 64),(R u65 Z421 65)⟩,⟨(R u32 Z1196 32),(R (R Z4887 u78 78) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2053 u56 56),Z5701,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2844 117),(R Z6747 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4080,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1479,(R Z5090 u91 91),Z1479,Z1479⟩,⟨Z2230,(R (R Z5829 u109 109) u124 124),Z2230,Z2230⟩,⟨(R u57 Z3001 57),(R Z7000 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3386,Z7348,(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4668 u112 112),Z940,Z940⟩,⟨Z1749,(R (R Z5285 u109 109) u112 112),Z1749,Z1749⟩,⟨Z2447,(R Z6234 u16 16),Z2447,Z2447⟩⟩,⟨⟨(R Z276 u78 78),Z3644,Z7599,(R Z276 u78 78)⟩,⟨Z1113,(R (R Z4819 u78 78) u112 112),Z1113,Z1113⟩,⟨(R u46 Z1944 46),(R Z5544 u112 112),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u53 Z2728 53),Z6512,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3864,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4929 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R Z5730 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 Z2903 120),(R Z6790 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z717,(R Z4178 u124 124),Z717,Z717⟩,⟨Z1510,Z5113,Z1510,Z1510⟩,⟨Z2253,(R Z5860 u124 124),Z2253,Z2253⟩,⟨(R Z3073 u64 64),(R Z7073 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3445,(R Z7424 u16 16),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4741 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R (R Z5423 u91 91) u109 109),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6310 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z322,Z3722,(R Z7677 u64 64),Z322⟩,⟨Z1129,(R Z4849 u78 78),Z1129,Z1129⟩,⟨Z1982,(R (R Z5569 u112 112) u124 124),Z1982,Z1982⟩,⟨(R u117 Z2749 117),Z6602,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z546,Z3886,Z546,Z546⟩,⟨(R u90 Z1336 90),(R Z4995 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2166,(R Z5766 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2928 57),(R Z6855 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z739,(R Z4322 u91 91),Z739,Z739⟩,⟨(R u32 Z1559 32),(R (R Z5165 u109 109) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2296 46),Z5990,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R Z3205 u110 110),(R Z7127 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3539,(R Z7448 u16 16),(R u68 Z169 68)⟩,⟨Z1018,(R (R Z4765 u78 78) u124 124),Z1018,Z1018⟩,⟨(R u4 Z1833 4),(R (R Z5473 u91 91) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z6374,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3753,(R Z7753 u64 64),(R u68 Z365 68)⟩,⟨Z1165,(R Z4867 u78 78),Z1165,Z1165⟩,⟨Z2014,(R Z5669 u124 124),Z2014,Z2014⟩,⟨(R u117 Z2786 117),(R Z6686 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4012 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1401 32),(R Z5035 u109 109),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2198,(R Z5794 u109 109),Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z6919,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z755,(R Z4390 u109 109),Z755,Z755⟩,⟨Z1599,(R Z5191 u124 124),Z1599,Z1599⟩,⟨(R u46 Z2362 46),Z6074,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3254,Z7217,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R Z7298 u16 16),(R u65 Z25 65)⟩,⟨(R Z888 u26 26),Z4570,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u65 Z1694 65),Z5259,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z6186,Z2413,Z2413⟩⟩,⟨⟨Z225,Z3615,Z7502,Z225⟩,⟨Z1088,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z5502 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2692 u56 56),Z6466,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),Z3823,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1215 120),(R Z4893 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2059 120),(R Z5709 u109 109),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2848 117),Z6769,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z658,Z4104,Z658,Z658⟩,⟨Z1487,(R (R Z5099 u91 91) u124 124),Z1487,Z1487⟩,⟨Z2235,(R Z5837 u109 109),Z2235,Z2235⟩,⟨(R u57 Z3011 57),(R Z7026 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3413,(R Z7361 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z947,Z4691,Z947,Z947⟩,⟨Z1760,(R (R Z5295 u112 112) u124 124),Z1760,Z1760⟩,⟨(R (R Z2451 u109 109) u112 112),Z6250,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩⟩,⟨⟨Z281,Z3651,Z7643,Z281⟩,⟨Z1117,(R Z4824 u78 78),Z1117,Z1117⟩,⟨Z1962,(R Z5552 u112 112),Z1962,Z1962⟩,⟨(R u53 Z2735 53),Z6534,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z515,Z3874,Z515,Z515⟩,⟨(R u90 Z1317 90),(R (R Z4958 u91 91) u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2123 121),(R Z5736 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2907 120),Z6806,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z721,(R Z4196 u91 91),Z721,Z721⟩,⟨Z1520,(R Z5135 u124 124),Z1520,Z1520⟩,⟨Z2264,(R Z5867 u124 124),Z2264,Z2264⟩,⟨(R Z3078 u64 64),(R Z7079 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3489,(R Z7429 u16 16),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z4749 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R (R Z5446 u91 91) u109 109),Z1808,Z1808⟩,⟨Z2582,(R Z6318 u16 16),Z2582,Z2582⟩⟩,⟨⟨Z329,Z3729,(R Z7687 u64 64),Z329⟩,⟨Z1146,(R Z4853 u78 78),Z1146,Z1146⟩,⟨Z1996,(R Z5584 u124 124),Z1996,Z1996⟩,⟨(R u53 Z2758 53),Z6622,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3982 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1340 90),Z5011,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2178,(R (R Z5771 u112 112) u124 124),Z2178,Z2178⟩,⟨(R u121 Z2933 121),(R Z6873 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z743,(R (R Z4340 u91 91) u109 109),Z743,Z743⟩,⟨(R u32 Z1563 32),(R Z5170 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2350 46),Z6002,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3209 u110 110),Z7140,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3572,(R Z7456 u16 16),(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R Z4770 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z5479 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,Z6406,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z372 68),Z3758,(R Z7767 u64 64),(R u68 Z372 68)⟩,⟨Z1172,(R (R Z4873 u78 78) u124 124),Z1172,Z1172⟩,⟨Z2022,(R Z5673 u112 112),Z2022,Z2022⟩,⟨Z2806,(R Z6716 u16 16),Z2806,Z2806⟩⟩,⟨⟨Z603,(R Z4025 u78 78),Z603,Z603⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5040 u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2215,(R (R Z5799 u112 112) u124 124),Z2215,Z2215⟩,⟨(R u57 Z2949 57),(R Z6936 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4414,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1603 u96 96),(R Z5213 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u46 Z2366 46),(R Z6098 u64 64),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3259,(R Z7237 u64 64),Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3313 u96 96) u112 112) u124 124),Z7252,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4490,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1617 32),(R Z5221 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2402,Z6136,Z2402,Z2402⟩⟩,⟨⟨(R u1 Z186 1),Z3581,(R Z7468 u16 16),(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),(R (R Z4776 u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,Z6426,Z2661,Z2661⟩⟩,⟨⟨Z384,Z3778,Z7805,Z384⟩,⟨Z1179,(R (R Z4878 u78 78) u109 109),Z1179,Z1179⟩,⟨Z2027,(R Z5686 u109 109),Z2027,Z2027⟩,⟨(R u53 Z2821 53),Z6731,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z619,(R (R Z4038 u78 78) u124 124),Z619,Z619⟩,⟨Z1470,Z5059,Z1470,Z1470⟩,⟨Z2221,Z5816,Z2221,Z2221⟩,⟨(R u121 Z2978 121),(R Z6943 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R (R Z7306 u16 16) u64 64),(R u65 Z30 65)⟩,⟨(R u90 Z901 90),(R (R Z4622 u109 109) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1712,(R Z5269 u109 109),Z1712,Z1712⟩,⟨Z2418,Z6206,Z2418,Z2418⟩⟩,⟨⟨Z250,Z3632,Z7568,Z250⟩,⟨Z1101,(R (R Z4811 u78 78) u91 91),Z1101,Z1101⟩,⟨(R Z1919 u109 109),(R Z5525 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2705 120),(R Z6490 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z461 u26 26),Z3841,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1235,(R (R Z4902 u78 78) u124 124),Z1235,Z1235⟩,⟨(R u120 Z2072 120),Z5720,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2896 120),(R Z6782 u16 16),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z669,Z4142,Z669,Z669⟩,⟨Z1499,Z5105,Z1499,Z1499⟩,⟨Z2240,(R Z5845 u112 112),Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z7058,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3422,(R Z7391 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),(R Z4726 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1776,Z5305,Z1776,Z1776⟩,⟨(R u46 Z2465 46),Z6272,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z303,Z3692,Z7649,Z303⟩,⟨Z1122,(R (R Z4841 u78 78) u109 109),Z1122,Z1122⟩,⟨(R Z1972 u110 110),(R (R Z5559 u109 109) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2741 117),(R Z6568 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z526,Z3879,Z526,Z526⟩,⟨(R u90 Z1326 90),Z4969,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2140,Z5755,Z2140,Z2140⟩,⟨(R u57 Z2914 57),Z6829,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z732,Z4220,Z732,Z732⟩,⟨(R (R Z1550 u78 78) u96 96),Z5156,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2272,Z5966,Z2272,Z2272⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7106 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3501,(R Z7437 u16 16),(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R Z4756 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,(R Z5453 u91 91),Z1817,Z1817⟩,⟨Z2608,(R Z6340 u16 16),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z335 4),Z3738,(R Z7704 u64 64),(R u4 Z335 4)⟩,⟨Z1157,(R Z4859 u78 78),Z1157,Z1157⟩,⟨Z2007,(R Z5656 u112 112),Z2007,Z2007⟩,⟨(R u53 Z2763 53),Z6646,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3993 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z5020,Z1358,Z1358⟩,⟨Z2186,Z5781,Z2186,Z2186⟩,⟨(R u121 Z2938 121),Z6889,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z748,(R Z4363 u91 91),Z748,Z748⟩,⟨Z1568,(R Z5177 u112 112),Z1568,Z1568⟩,⟨(R u46 Z2355 46),(R Z6026 u64 64),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R Z3235 u64 64),(R Z7191 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R Z7264 u64 64),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4524 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5228 u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2406,Z6150,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z207 65),Z3591,(R Z7477 u16 16),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R Z4782 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,(R Z6446 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z3787,(R Z7826 u64 64),(R u1 Z398 1)⟩,⟨Z1183,(R (R Z4883 u78 78) u112 112),Z1183,Z1183⟩,⟨Z2032,(R Z5691 u112 112),Z2032,Z2032⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6738,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4044 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1475,(R Z5070 u124 124),Z1475,Z1475⟩,⟨Z2225,(R (R Z5821 u109 109) u112 112),Z2225,Z2225⟩,⟨(R u121 (R u90 Z2982 90) 121),Z6972,(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7342 u64 64),(R u65 Z34 65)⟩,⟨Z917,(R Z4644 u109 109),Z917,Z917⟩,⟨Z1743,(R Z5278 u112 112),Z1743,Z1743⟩,⟨Z2444,Z6222,Z2444,Z2444⟩⟩,⟨⟨Z264,Z3639,(R Z7587 u64 64),Z264⟩,⟨Z1107,(R Z4816 u78 78),Z1107,Z1107⟩,⟨Z1937,(R Z5535 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2723 53),Z6502,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u90 Z469 90),Z3860,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4914 u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2089 57),(R (R Z5725 u109 109) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2900 120),(R Z6786 u16 16),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z673 u16 16),(R Z4162 u112 112),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R u32 Z1504 32),Z5109,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2245,(R Z5852 u112 112),Z2245,Z2245⟩,⟨Z3066,(R Z7070 u16 16),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3428,(R Z7414 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4736 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6298 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z316,Z3718,(R Z7659 u64 64),Z316⟩,⟨Z1126,(R (R Z4846 u78 78) u124 124),Z1126,Z1126⟩,⟨(R Z1976 u110 110),(R Z5565 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2745 117),Z6590,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3883,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u90 Z1331 90),Z4977,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u46 Z2154 46),(R Z5762 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2922 57),(R Z6847 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z736,Z4250,Z736,Z736⟩,⟨(R u32 Z1556 32),(R Z5162 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2292 u124 124),Z5978,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3180 u64 64),Z7118,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3528,(R (R Z7443 u16 16) u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R (R Z4761 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R (R Z5465 u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z6350,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z347 4),Z3743,(R Z7747 u64 64),(R u4 Z347 4)⟩,⟨Z1162,(R Z4863 u78 78),Z1162,Z1162⟩,⟨Z2011,(R Z5665 u112 112),Z2011,Z2011⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6666,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4004 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1367,(R (R Z5029 u109 109) u112 112),Z1367,Z1367⟩,⟨Z2193,Z5788,Z2193,Z2193⟩,⟨(R u121 Z2942 121),(R Z6902 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z752,(R Z4368 u91 91),Z752,Z752⟩,⟨Z1593,Z5185,Z1593,Z1593⟩,⟨(R u46 Z2359 46),Z6058,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3245,(R Z7197 u16 16),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R Z7295 u16 16),(R u65 Z22 65)⟩,⟨Z871,(R Z4558 u109 109),Z871,Z871⟩,⟨(R u1 Z1672 1),(R Z5250 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2410,Z6170,Z2410,Z2410⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R (R Z7482 u16 16) u64 64),(R u65 Z214 65)⟩,⟨Z1076,(R (R Z4802 u78 78) u91 91),Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R Z5498 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2680,Z6457,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R (R Z4888 u78 78) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2054 u56 56),(R Z5705 u124 124),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2845 117),(R Z6749 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4082,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1481,(R (R Z5094 u91 91) u109 109),Z1481,Z1481⟩,⟨Z2232,(R Z5830 u109 109),Z2232,Z2232⟩,⟨(R u57 Z3002 57),Z7004,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3388,Z7350,(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R Z4672 u112 112),Z941,Z941⟩,⟨Z1750,(R (R Z5289 u109 109) u124 124),Z1750,Z1750⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6236 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩⟩,⟨⟨Z277,Z3645,(R Z7604 u64 64),Z277⟩,⟨Z1114,(R Z4820 u78 78),Z1114,Z1114⟩,⟨Z1951,Z5549,Z1951,Z1951⟩,⟨(R u53 Z2729 53),Z6522,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z4930 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),(R Z5731 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 Z2904 120),(R Z6791 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z718,Z4182,Z718,Z718⟩,⟨(R u32 Z1514 32),Z5114,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2254,(R Z5861 u124 124),Z2254,Z2254⟩,⟨(R Z3074 u64 64),(R Z7075 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3446,(R Z7426 u16 16),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R (R Z4743 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R (R Z5424 u91 91) u112 112),Z1802,Z1802⟩,⟨Z2560,(R Z6312 u16 16),Z2560,Z2560⟩⟩,⟨⟨Z323,Z3725,Z7679,Z323⟩,⟨Z1134,(R Z4850 u78 78),Z1134,Z1134⟩,⟨Z1984,(R Z5570 u112 112),Z1984,Z1984⟩,⟨(R u117 Z2750 117),Z6606,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3976 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u90 Z1337 90),Z5000,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2171,(R Z5767 u109 109),Z2171,Z2171⟩,⟨(R u57 Z2929 57),Z6860,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z740,(R Z4326 u91 91),Z740,Z740⟩,⟨(R u32 Z1560 32),(R Z5166 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2299 46),Z5994,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3206,Z7128,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3540,(R Z7450 u16 16),(R u68 Z170 68)⟩,⟨Z1023,(R Z4766 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1834 4),(R (R Z5474 u91 91) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z6382,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3754,(R Z7758 u64 64),(R u68 Z366 68)⟩,⟨Z1166,(R (R Z4868 u78 78) u109 109),Z1166,Z1166⟩,⟨Z2016,Z5670,Z2016,Z2016⟩,⟨(R u117 Z2787 117),Z6702,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z595,(R (R Z4018 u78 78) u109 109),Z595,Z595⟩,⟨Z1403,(R Z5036 u112 112),Z1403,Z1403⟩,⟨Z2207,(R Z5795 u109 109),Z2207,Z2207⟩,⟨Z2946,Z6923,Z2946,Z2946⟩⟩,⟨⟨Z756,(R Z4394 u112 112),Z756,Z756⟩,⟨(R (R Z1600 u91 91) u96 96),Z5192,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u46 Z2363 46),Z6078,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3256,Z7221,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R Z7300 u16 16),(R u65 Z26 65)⟩,⟨(R u90 Z892 90),(R Z4578 u124 124),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u65 Z1698 65),(R Z5260 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2414,Z6190,Z2414,Z2414⟩⟩,⟨⟨Z228,Z3616,(R Z7511 u64 64),Z228⟩,⟨Z1090,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R (R Z5506 u91 91) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2693 120),Z6470,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3830,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1218 120),(R (R Z4895 u78 78) u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2060,(R Z5710 u112 112),Z2060,Z2060⟩,⟨(R u120 Z2892 120),Z6776,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u46 Z659 46),Z4116,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1495,(R Z5100 u91 91),Z1495,Z1495⟩,⟨Z2236,(R (R Z5840 u112 112) u124 124),Z2236,Z2236⟩,⟨(R u57 Z3012 57),(R Z7035 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3415,Z7364,(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4704,Z956,Z956⟩,⟨Z1761,(R Z5296 u112 112),Z1761,Z1761⟩,⟨(R Z2452 u112 112),Z6260,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z289,Z3684,Z7644,Z289⟩,⟨Z1118,(R Z4825 u78 78),Z1118,Z1118⟩,⟨Z1963,Z5553,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z6536,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z517,Z3875,Z517,Z517⟩,⟨(R u90 Z1319 90),(R (R Z4959 u91 91) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u121 Z2125 121),(R Z5737 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2908 120),Z6809,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z722,Z4198,Z722,Z722⟩,⟨(R u90 Z1531 90),Z5136,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2266,Z5868,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7080 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3493,(R Z7431 u16 16),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4750 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,(R (R Z5447 u91 91) u112 112),Z1813,Z1813⟩,⟨Z2598,(R Z6322 u16 16),Z2598,Z2598⟩⟩,⟨⟨Z330,Z3732,Z7688,Z330⟩,⟨Z1150,(R Z4854 u78 78),Z1150,Z1150⟩,⟨Z1998,(R Z5585 u124 124),Z1998,Z1998⟩,⟨(R u53 Z2759 53),(R Z6626 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3984 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,Z5012,Z1346,Z1346⟩,⟨Z2182,(R Z5772 u112 112),Z2182,Z2182⟩,⟨(R u121 Z2934 121),(R Z6877 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z744,(R Z4346 u91 91),Z744,Z744⟩,⟨Z1564,(R Z5171 u109 109),Z1564,Z1564⟩,⟨(R u46 Z2351 46),Z6006,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3211,(R Z7144 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3574,(R Z7458 u16 16),(R u68 Z174 68)⟩,⟨(R u53 Z1033 53),(R Z4772 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1848 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6410,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z373 68),Z3762,(R Z7768 u64 64),(R u68 Z373 68)⟩,⟨Z1175,(R Z4874 u78 78),Z1175,Z1175⟩,⟨Z2023,(R (R Z5680 u109 109) u112 112),Z2023,Z2023⟩,⟨(R u53 Z2817 53),Z6718,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z609,(R Z4026 u78 78),Z609,Z609⟩,⟨Z1447,(R Z5041 u112 112),Z1447,Z1447⟩,⟨Z2216,(R Z5800 u112 112),Z2216,Z2216⟩,⟨(R u57 Z2951 57),(R Z6937 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4418,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5214 u91 91) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u46 Z2367 46),Z6102,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3260,Z7238,Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38316 ok38316)

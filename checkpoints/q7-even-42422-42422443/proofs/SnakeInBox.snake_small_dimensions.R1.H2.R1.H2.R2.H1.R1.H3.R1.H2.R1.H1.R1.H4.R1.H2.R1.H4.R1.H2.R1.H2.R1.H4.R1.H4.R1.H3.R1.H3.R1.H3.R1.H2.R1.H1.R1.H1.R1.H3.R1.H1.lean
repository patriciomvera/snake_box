import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35443 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 882783598598979598) (lf 90117)) (node (lf 55528894341157) (lf 1035953267681312868) (lf 8560145037491505184828) (lf 55528894341157)) (node (lf 4228341807) (lf 8043744286519220420662) (lf 4228341807) (lf 4228341807)) (node (lf 68725718556701) (lf 124804502634516) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 10403029131) (lf 3547567) (lf 8117450179329202356244) (lf 10403029131)) (node (lf 12550774955) (lf 1008919572671741980) (lf 12550774955) (lf 12550774955)) (node (lf 98530627489893313900199942) (lf 117661435084876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 1022435873809694758) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 12013707411) (lf 3473779) (lf 7969930273233320935450) (lf 12013707411)) (node (lf 797232803100295312) (lf 11543412780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 43435743043599) (lf 15301640276) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676941) (lf 5903597691702104670220) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627467) (lf 981883680853491717) (lf 6936768496512700645414) (lf 12550627467)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 139653278580836) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 7010609501709550452748) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3473693) (lf 7969687075554907602964) (lf 1204363)) (node (lf 8412526040113757855876) (lf 17046683655) (lf 891820484667686980) (lf 8412526040113757855876)) (node (lf 140200551833775) (lf 126456051843126) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701903) (lf 1022405086678351898) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 95117487743115) (lf 3457359) (lf 6936768487716607623190) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 1135024762163740700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 139651667968076) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 855785090914435128) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 810731505810817156) (lf 3383707) (lf 8560036935707285307424) (lf 810731505810817156)) (node (lf 12148170899) (lf 138550008840236) (lf 12148170899) (lf 12148170899)) (node (lf 1071970524325265550) (lf 9371927891819419615318) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 7305577262904345001996) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143888187405) (lf 102260219002885) (lf 7231952435987167510576) (lf 18143888187405)) (node (lf 1116994424494424216) (lf 8043708256622689763380) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426865689) (lf 1022407284762116108) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104127525053) (lf 7969930265536739541004) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 188423) (lf 3309863) (lf 7231862348601457147924) (lf 188423)) (node (lf 127005875364007) (lf 11677319196) (lf 127005875364007) (lf 127005875364007)) (node (lf 499769) (lf 12482936890) (lf 499769) (lf 499769)) (node (lf 6510321753) (lf 1022408385615937568) (lf 6510321753) (lf 6510321753))) (node (node (lf 13892706443) (lf 3342681) (lf 6493974574551758274586) (lf 13892706443)) (node (lf 8707709976289488486540) (lf 15435874332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698537163) (lf 9371909873022863589454) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 1022431477239513148) (lf 893003) (lf 893003))) (node (node (lf 1253401) (lf 5637373957) (lf 8560118000500578123808) (lf 1253401)) (node (lf 103916265447603) (lf 8043699246124900122670) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 9372081014206750490710) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7969687071156861091852) (lf 2056371) (lf 2056371))) (node (node (lf 12819112091) (lf 119852807913477) (lf 7969849220534656024624) (lf 12819112091)) (node (lf 9224227824150619963546) (lf 9371927873127721943092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961290) (lf 1022398488803180558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040505) (lf 5903651735997144842254) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1187975) (lf 3506485) (lf 7674674278363839266836) (lf 1187975)) (node (lf 11342766245) (lf 1008908577555300380) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 1022420480512458788) (lf 827491) (lf 827491))) (node (node (lf 10805715087) (lf 3408231) (lf 8117360110635189665818) (lf 10805715087)) (node (lf 105015240155279) (lf 9371756731943835041836) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793849485) (lf 9372081009808703979598) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 124807723860036) (lf 2056431) (lf 2056431))) (node (node (lf 14563877013) (lf 1026915281966759980) (lf 8117459193125526880288) (lf 14563877013)) (node (lf 34638307581975) (lf 117659421818926) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 9372081016405773746266) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 6936723446222775697420) (lf 8121147495) (lf 8121147495))) (node (node (lf 6509830173) (lf 14630469637) (lf 7969840217733447778360) (lf 6509830173)) (node (lf 8389107757) (lf 837769591886659638) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057755) (lf 1022407285298987028) (lf 68725987057755) (lf 68725987057755)) (node (lf 3383707) (lf 7010555459613533536270) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3211543) (lf 5903633724897170210836) (lf 286731)) (node (lf 99517145063587) (lf 15435874309) (lf 936852082894962748) (lf 99517145063587)) (node (lf 8523341871) (lf 9371909859828724056118) (lf 8523341871) (lf 8523341871)) (node (lf 139103053766861) (lf 1022408384944848918) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 11476787339) (lf 3162439) (lf 972858889681436692) (lf 11476787339)) (node (lf 11745452171) (lf 117653516222492) (lf 11745452171) (lf 11745452171)) (node (lf 127007486173379) (lf 8265123241897275113548) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 1022420481317765168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161207443) (lf 3408249) (lf 990876586725834778) (lf 14161207443)) (node (lf 97318457376912) (lf 9298122878036193493036) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858300615) (lf 15435874388) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906480301) (lf 6936615359831718608908) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073868939) (lf 12080685108) (lf 7674692302657953431590) (lf 120409073868939)) (node (lf 8120639543) (lf 8264961099116549947444) (lf 8120639543) (lf 8120639543)) (node (lf 118761685926086) (lf 138553901154406) (lf 118761685926086) (lf 118761685926086)) (node (lf 136904768684216) (lf 8117414146134136815628) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1597587) (lf 3211553) (lf 6051252713483388846100) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1144050653720461432) (lf 972891875030270032) (lf 88858040197222780681601030)) (node (lf 4228358201) (lf 138550679928886) (lf 4228358201) (lf 4228358201)) (node (lf 69825364418639) (lf 828747000475746330) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 918828891447050372) (lf 3244369) (lf 7674674279463350894614) (lf 918828891447050372)) (node (lf 103915460059301) (lf 14630469660) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047094345) (lf 963883575726997582) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757233557544) (lf 1022431476971077688) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10256632912558071889926) (lf 3506559) (lf 7305703374689027883040) (lf 10256632912558071889926)) (node (lf 12550824099) (lf 8043591159733843034158) (lf 12550824099) (lf 12550824099)) (node (lf 44535523155985) (lf 8486529212276024311894) (lf 44535523155985) (lf 44535523155985)) (node (lf 958563) (lf 666609716973174796) (lf 958563) (lf 958563))) (node (node (lf 51129505521677) (lf 12483338298) (lf 8117396151526836600880) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 9371873829932193398836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 828739303894351884) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139548160517701820) (lf 5903624714399380570126) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1237127) (lf 3457325) (lf 7010510426915794632724) (lf 1237127)) (node (lf 8486322024707362447494) (lf 12080021532) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 3825606689) (lf 117660227125306) (lf 3825606689) (lf 3825606689)) (node (lf 6510288929) (lf 1022420480244023328) (lf 6510288929) (lf 6510288929))) (node (node (lf 1187857) (lf 3473755) (lf 7674566195271317061658) (lf 1187857)) (node (lf 34637904994343) (lf 16912449564) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 9298140911126400680014) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 1044959920737026108) (lf 909387) (lf 909387))) (node (node (lf 5972893719) (lf 119855693643804) (lf 7674692299359418548256) (lf 5972893719)) (node (lf 103916265447573) (lf 927837186387722286) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 8486529214475047567450) (lf 14698602707) (lf 14698602707)) (node (lf 137454121795762) (lf 6493974566855176880140) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10403111055) (lf 1089620) (lf 8117450194722365145136) (lf 10403111055)) (node (lf 4094124085) (lf 9298167918430513791028) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 1022413881966198798) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 991329) (lf 7305604285601620901902) (lf 991329) (lf 991329)))) (node (node (node (lf 1253509) (lf 3424567) (lf 8560117993903508357140) (lf 1253509)) (node (lf 11879653541) (lf 112155823800348) (lf 11879653541) (lf 11879653541)) (node (lf 97926090784102505085681668) (lf 7896134317226884448332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 1022431475628900388) (lf 1876195) (lf 1876195))) (node (node (lf 11879456909) (lf 3539303) (lf 8117396139432208695322) (lf 11879456909)) (node (lf 7010555477762724118670) (lf 8264979109117012951084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 1117010363385823316) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 1022438074980466758) (lf 1859755) (lf 1859755))) (node (node (lf 7969822190145161576596) (lf 11543830572) (lf 936836689732173856) (lf 7969822190145161576596)) (node (lf 105015777091763) (lf 119858445107246) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974708232082422267924) (lf 9371981940512506298464) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800663) (lf 7010555458514021908492) (lf 8523800663) (lf 8523800663))) (node (node (lf 123156108083344) (lf 1144034161046044762) (lf 8117423177522647384120) (lf 123156108083344)) (node (lf 68723570810909) (lf 9371783759039157452854) (lf 68723570810909) (lf 68723570810909)) (node (lf 51133398294557) (lf 828743701940862996) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260681) (lf 6936804512115580141582) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 7969669061156398088212) (lf 1138821)) (node (lf 99517413531813) (lf 1144040758250029158) (lf 7674737351848366751806) (lf 99517413531813)) (node (lf 69823216672815) (lf 9371927874227233570870) (lf 69823216672815) (lf 69823216672815)) (node (lf 1135030266232520908) (lf 1022421579084578838) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7674539171474529533974) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 688156) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035941177349128326) (lf 123158993305676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 1022431476434206768) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 3375485) (lf 7010501426313609642016) (lf 1220629)) (node (lf 3959857203) (lf 8486511174787770613804) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967695) (lf 17046683732) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 639588119208902668) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537319477275) (lf 1144013270459334708) (lf 7674701309857208188966) (lf 33537319477275)) (node (lf 136901614297257) (lf 102266661453876) (lf 136901614297257) (lf 136901614297257)) (node (lf 118211594469526) (lf 139654620758136) (lf 118211594469526) (lf 118211594469526)) (node (lf 1007707) (lf 7969849200743446724620) (lf 1007707) (lf 1007707)))) (node (node (node (lf 172037) (lf 3195173) (lf 7010483405318030360596) (lf 172037)) (node (lf 100616656707747) (lf 810742494416699420) (lf 100616656707747) (lf 100616656707747)) (node (lf 4228325425) (lf 9372080996614564446262) (lf 4228325425) (lf 4228325425)) (node (lf 53332690051153) (lf 1022424877887946778) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 43433863536651) (lf 3490133) (lf 8117414151631694954518) (lf 43433863536651)) (node (lf 103915728511117) (lf 1026943867054456860) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996995) (lf 1135020364117213262) (lf 5167996995) (lf 5167996995)) (node (lf 136355080093924) (lf 990893079735795768) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 118207768879251) (lf 94560953008133) (lf 792721501656055840) (lf 118207768879251)) (node (lf 33538930286629) (lf 8043600166933097791534) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 126458199326806) (lf 114912858316945) (lf 114912858316945)) (node (lf 974931) (lf 7674521151578461880332) (lf 974931) (lf 974931))) (node (node (lf 51131384569877) (lf 981896877879017548) (lf 7231970450385677025328) (lf 51131384569877)) (node (lf 105016045559987) (lf 1116991671688134708) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930329) (lf 1022424876948422668) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523604031) (lf 7010429358823966933006) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 204805) (lf 3408175) (lf 7010555462912068419604) (lf 204805)) (node (lf 3288670247) (lf 963870381587218460) (lf 3288670247) (lf 3288670247)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 1022431475360464928) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5435957263) (lf 3318163) (lf 8560009910810986151962) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 8043564137036567134252) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 9371954909019137376334) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 1022438074443595838) (lf 614443) (lf 614443))) (node (node (lf 3825475609) (lf 1089564) (lf 8560136014899087638560) (lf 3825475609)) (node (lf 828761849185206420) (lf 113261375242286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 126458467762266) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 7305631306099873546252) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771900466610318) (lf 1008923970718318597) (lf 8117504237917893689392) (lf 855771900466610318)) (node (lf 33539064504365) (lf 9371972909123995729972) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020867820241098) (lf 1022431474152505358) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260675) (lf 6789122473134578204686) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384601) (lf 3277113) (lf 7969840197942238478356) (lf 1384601)) (node (lf 15637815465) (lf 1035940071326973980) (lf 15637815465) (lf 15637815465)) (node (lf 125907840311491) (lf 9371873843126332932172) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202705) (lf 3457387) (lf 8560136011600552755226) (lf 14027202705)) (node (lf 8781505959783715618958) (lf 8265060173910305767468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 1026940568519524436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1022438075651555408) (lf 1941613) (lf 1941613))) (node (node (lf 50031738724379) (lf 837765197128482862) (lf 1044923081460269088) (lf 50031738724379)) (node (lf 101717107859607) (lf 9371954891426951331886) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 9298276029010826690656) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 792710506539778060) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 1035951068658057312) (lf 936849883871707192) (lf 11476983971)) (node (lf 139100906021037) (lf 8265069186607118663734) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555767885) (lf 855765299705135124) (lf 53332555767885) (lf 53332555767885)) (node (lf 3244301) (lf 7969840194643703595022) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 6936669407425293664276) (lf 1138823)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 936853182406590526) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 8486529194683838267446) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034767) (lf 1022435872735952918) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 80999653353768227677749252) (lf 3440973) (lf 7969714098252183502870) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 981902372551442460) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 9371972922318135263308) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999206) (lf 1044959919931719728) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 6936723457217891975200) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 125355869110316) (lf 3959840787) (lf 3959840787)) (node (lf 936862535504150670) (lf 8486484176279750525014) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449731119) (lf 6789068428839538032652) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129237069845) (lf 1116992772072472630) (lf 936839988267057190) (lf 51129237069845)) (node (lf 833265998702641304) (lf 112162266251316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48934106603545) (lf 1022398488668962828) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056411) (lf 882782499087351820) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1220741) (lf 3162407) (lf 720657310548230164) (lf 1220741)) (node (lf 127005875314855) (lf 1135001672419213340) (lf 127005875314855) (lf 127005875314855)) (node (lf 516145) (lf 927843783457488954) (lf 516145) (lf 516145)) (node (lf 6510338137) (lf 1022438072027676698) (lf 6510338137) (lf 6510338137))) (node (node (lf 96216999387275) (lf 3178841) (lf 7969930271034297679894) (lf 96216999387275)) (node (lf 130304812884133) (lf 1144037459110920220) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 8412679181188222074958) (lf 13893214411) (lf 13893214411)) (node (lf 136355080077480) (lf 1044959920468590648) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 14429642899) (lf 98965106622492) (lf 7674674284960909033504) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 9371765740242601426990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229322190992) (lf 138552827412566) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 6789095450437302304780) (lf 679987) (lf 679987))) (node (node (lf 85837127663780156267462668) (lf 1008919575289135182) (lf 846773493277622320) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 9298122882434240004148) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570648) (lf 1022435872064864268) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114808510) (lf 6789077437138304417806) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 335889) (lf 3309873) (lf 8117360107336654782484) (lf 335889)) (node (lf 3825541157) (lf 1135007169977434140) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 125356808634426) (lf 13624729795) (lf 13624729795)) (node (lf 123709823778976) (lf 1044959918857977888) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 3288604689) (lf 3391845) (lf 6936768489915630878746) (lf 3288604689)) (node (lf 97318524510351) (lf 6862999537914772619308) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 136353267253326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056429) (lf 1022425980218163268) (lf 2056429) (lf 2056429))) (node (node (lf 12416393367) (lf 837764097616855084) (lf 855771896439357472) (lf 12416393367)) (node (lf 31339772796967) (lf 981880382318870574) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 138553095848026) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 720652912501719052) (lf 7852564565) (lf 7852564565))) (node (node (lf 104464343285902) (lf 14362402902) (lf 8560280138883256778800) (lf 104464343285902)) (node (lf 4094074925) (lf 138550545711156) (lf 4094074925) (lf 4094074925)) (node (lf 1126020317460381850) (lf 1044959917650018318) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3449251) (lf 7969714093854136991758) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1812045835) (lf 3473723) (lf 7674701299961603538964) (lf 1812045835)) (node (lf 3959791659) (lf 1144026463994478620) (lf 3959791659) (lf 3959791659)) (node (lf 125358017388676) (lf 13690896460) (lf 125358017388676) (lf 125358017388676)) (node (lf 107598678076771388835266596) (lf 1022421580158320678) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812111379) (lf 3482023) (lf 8117423161029972967450) (lf 1812111379)) (node (lf 3288702993) (lf 113261241024556) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 1144034160575987796) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1044959922616074328) (lf 8389501005) (lf 8389501005))) (node (node (lf 10404369013426366930954) (lf 1144009971790233646) (lf 792723700679311396) (lf 10404369013426366930954)) (node (lf 855785096552530070) (lf 136351119769646) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 103367511432038939215151174) (lf 9150621013826612281444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 7674674273965792755724) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 1135030260326170720) (lf 7674701321951836094524) (lf 1351717)) (node (lf 138551150198956) (lf 981884780365381686) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555702301) (lf 1022431474555158548) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260687) (lf 7674701296663068655630) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 891790797853736974) (lf 155653)) (node (lf 88253503491431971867082756) (lf 15301640197) (lf 882808887366418492) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 8486466144289054965814) (lf 8523341883) (lf 8523341883)) (node (lf 68725718491165) (lf 1044959918052671508) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476770955) (lf 3260741) (lf 882786897133862932) (lf 11476770955)) (node (lf 11611234443) (lf 13825064988) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 9150548943038434689100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1044961022799544484) (lf 1022438072832983078) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14161191059) (lf 3506547) (lf 936833391197290522) (lf 14161191059)) (node (lf 97318457409704) (lf 1144008871808499756) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232104501263) (lf 1117018059967332436) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 6124958620587021942796) (lf 15906676909) (lf 15906676909))) (node (node (lf 14698111115) (lf 981883683739484212) (lf 6936804525309719674918) (lf 14698111115)) (node (lf 3825655861) (lf 7600878312461798129716) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 9372063007504822370404) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712007896) (lf 7231970430594467725324) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 1335435) (lf 3490077) (lf 8117261028144852451348) (lf 1335435)) (node (lf 1368103) (lf 17046757502) (lf 936856480941473860) (lf 1368103)) (node (lf 17114325175) (lf 9150620988537844842550) (lf 17114325175) (lf 17114325175)) (node (lf 52232909938767) (lf 1022407285701640218) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552835723) (lf 3490127) (lf 7010555464011580047382) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 1144031961552699420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286981) (lf 9298276018015710412876) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1022421581366280248) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 98966046916740) (lf 3408255) (lf 6789194540624220913696) (lf 98966046916740)) (node (lf 12550856883) (lf 139649520484396) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 8412724221582542372950) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 7674512144379207122956) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537319477269) (lf 981886979388424197) (lf 7305739412282139934768) (lf 33537319477269)) (node (lf 1531963) (lf 8265069185507607035956) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173128) (lf 1022408384273760268) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139105000063196) (lf 936825694615896076) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 319495) (lf 3375405) (lf 7674584206371291693076) (lf 319495)) (node (lf 6715398561535624495238) (lf 1144009971319816220) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094042145) (lf 1116994970223018042) (lf 4094042145) (lf 4094042145)) (node (lf 6510321745) (lf 1022413883174158368) (lf 6510321745) (lf 6510321745))) (node (node (lf 113811198697611) (lf 3359067) (lf 6789122479731647971354) (lf 113811198697611)) (node (lf 8707709974640019669132) (lf 1135033558256893980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 8265123242996786741326) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 1022438074309378108) (lf 892971) (lf 892971))) (node (node (lf 1677910037) (lf 8926167068) (lf 7010609512704666730528) (lf 1677910037)) (node (lf 101716973740197) (lf 112161863598126) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 123159932829786) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8117261023746805940236) (lf 1859795) (lf 1859795))) (node (node (lf 10805764239) (lf 119855693643860) (lf 8117423173124600873008) (lf 10805764239)) (node (lf 9224218816401005428890) (lf 8412724202890844700724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 1022399588314824718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040481) (lf 6125012664882062114830) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1253511) (lf 3522869) (lf 7969822183543728963604) (lf 1253511)) (node (lf 11879653543) (lf 12482723868) (lf 11879653543) (lf 11879653543)) (node (lf 46734412128323) (lf 139650460008506) (lf 46734412128323) (lf 46734412128323)) (node (lf 843875) (lf 1022421580024102948) (lf 843875) (lf 843875))) (node (node (lf 11879456911) (lf 3424615) (lf 792718203121172506) (lf 11879456911)) (node (lf 131404458762415) (lf 8264961094718503436332) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301381) (lf 981902372551442516) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 1044959921273897028) (lf 1958091) (lf 1958091))) (node (node (lf 12416458905) (lf 11543085061) (lf 891800693458386976) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 9298122879135705120814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 125359358771296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 7010510422517748121612) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756950164750401552) (lf 14630821978) (lf 8117414170323392626744) (lf 10625756950164750401552)) (node (lf 8389107741) (lf 8264979114614571089974) (lf 8389107741) (lf 8389107741)) (node (lf 53332555816989) (lf 1022408384810631188) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178761) (lf 7305703364793423233038) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3227927) (lf 6493929535256949604372) (lf 548875)) (node (lf 99517413499043) (lf 15436128358) (lf 972880879913992252) (lf 99517413499043)) (node (lf 34638576148527) (lf 119858981978166) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103322218701) (lf 1022413882503069718) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 13624270987) (lf 3211591) (lf 990873288190951444) (lf 13624270987)) (node (lf 12550758563) (lf 119852807913500) (lf 12550758563) (lf 12550758563)) (node (lf 127008023044291) (lf 119860458373196) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1022421580829409328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013756563) (lf 3449251) (lf 6125057710773940551712) (lf 12013756563)) (node (lf 97318323159184) (lf 9371909854331165917228) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858300559) (lf 1144040757645852756) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 7010402336126691033100) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 981886983751221386) (lf 1116991672560844852) (lf 7969840207837843128358) (lf 981886983751221386)) (node (lf 8120639541) (lf 100067638165556) (lf 8120639541) (lf 8120639541)) (node (lf 118761685926038) (lf 139653412798566) (lf 118761685926038) (lf 118761685926038)) (node (lf 136904768684216) (lf 846753702068322316) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1597603) (lf 3244321) (lf 6493974571253223391252) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1144050653854679160) (lf 990906273539784784) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 139650191573046) (lf 4228358193) (lf 4228358193)) (node (lf 12913153249393756520526) (lf 1022418280818081818) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 918828891648401540) (lf 3375445) (lf 7010609507207108591638) (lf 918828891648401540)) (node (lf 103915460059277) (lf 1117012562409111580) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047159881) (lf 981897974504915022) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 972878681226281016) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10256777027746147745798) (lf 3539327) (lf 7674638256163890004000) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 98967723868206) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 125358687682646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958547) (lf 8559955859918876213260) (lf 958547) (lf 958547))) (node (node (lf 51131384602653) (lf 12482723847) (lf 828759094768107568) (lf 51131384602653)) (node (lf 94905178124558541550600218) (lf 963869282075836468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930391) (lf 1022418279878557708) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089087) (lf 6124985643284297842702) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3506477) (lf 7674593213570546450452) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1144013269854748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 466993) (lf 9371909862027747311674) (lf 466993) (lf 466993)) (node (lf 6510223393) (lf 1022421579755667488) (lf 6510223393) (lf 6510223393))) (node (node (lf 1140973581) (lf 3490139) (lf 7969714100451206758426) (lf 1140973581)) (node (lf 26941189316623) (lf 17046683676) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 9371927887421373104206) (lf 51132727140421) (lf 51132727140421)) (node (lf 909355) (lf 1022424880303865918) (lf 909355) (lf 909355))) (node (node (lf 2214797333) (lf 123154228576284) (lf 7969840204539308245024) (lf 2214797333)) (node (lf 101716973625493) (lf 7896134300734210031662) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 125358956118106) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 6789122472035066576908) (lf 8389599349) (lf 8389599349))) (node (node (lf 12819062935) (lf 1106004) (lf 882802290296651824) (lf 12819062935)) (node (lf 4094124077) (lf 9371954894725486215220) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 1022418280012775438) (lf 121510733439179) (lf 121510733439179)) (node (lf 1729451534465302624) (lf 7674539167076483022862) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1384581) (lf 3473719) (lf 7010609506107596963860) (lf 1384581)) (node (lf 12416524453) (lf 963882476215304220) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 8043708269816829296716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1022435873675477028) (lf 1892579) (lf 1892579))) (node (node (lf 14026940557) (lf 3309929) (lf 7674692296060883664922) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 102266124582956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629901) (lf 1135024762163740756) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 124807858077766) (lf 2056395) (lf 2056395))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 8117540257918819696672) (lf 1269787)) (node (lf 101717107957911) (lf 9298140893534214635566) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 136354475212896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800631) (lf 7231916387398939181068) (lf 8523800631) (lf 8523800631))) (node (node (lf 2617548835) (lf 1026943869269082208) (lf 855785090578890808) (lf 2617548835)) (node (lf 68723570745373) (lf 8265060179407863906358) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605901) (lf 1022418280415428628) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293449) (lf 7674674275065304383502) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 5903651739295679725588) (lf 1204357)) (node (lf 125905692598437) (lf 16644087928) (lf 891817186132803646) (lf 125905692598437)) (node (lf 105015911309487) (lf 8412724203990356328502) (lf 105015911309487) (lf 105015911309487)) (node (lf 138553297944780) (lf 1022424877619511318) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1155085) (lf 3342663) (lf 6789122477532624715798) (lf 1155085)) (node (lf 24741897609229) (lf 136347495596060) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 9298167931624653324364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608413863) (lf 1022435874480783408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46731190509587) (lf 3391869) (lf 7674584212968361459744) (lf 46731190509587)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 113813078204559) (lf 1144050653250650196) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 5682263784414951669772) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129505521691) (lf 981884780365135877) (lf 855775194974240806) (lf 51129505521691)) (node (lf 136901614297241) (lf 9297996781644673400884) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 8117423153333391573004) (lf 1007675) (lf 1007675)))) (node (node (node (lf 303109) (lf 3227941) (lf 7674566191972782178324) (lf 303109)) (node (lf 127004935774371) (lf 837764092583575580) (lf 127004935774371) (lf 127004935774371)) (node (lf 4228325409) (lf 8265060181606887161914) (lf 4228325409) (lf 4228325409)) (node (lf 6510338141) (lf 1022425977399590938) (lf 6510338141) (lf 6510338141))) (node (node (lf 9961448974183116652550) (lf 3539285) (lf 846759199626461206) (lf 9961448974183116652550)) (node (lf 130304812916909) (lf 1035951066443415580) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107537483) (lf 1144027563506171982) (lf 6107537483) (lf 6107537483)) (node (lf 128108541542568) (lf 1022438074040942648) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12282175639) (lf 94566925828124) (lf 6936804522011184791584) (lf 12282175639)) (node (lf 33538930286613) (lf 8486322024702932336686) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573265) (lf 9298194958719975735382) (lf 123709085573265) (lf 123709085573265)) (node (lf 974899) (lf 7969669056758351577100) (lf 974899) (lf 974899))) (node (node (lf 51131384569869) (lf 13690830853) (lf 7674692308155511570480) (lf 51131384569869)) (node (lf 105016045559979) (lf 1144013269855010868) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354476007638) (lf 1022425976460066828) (lf 136354476007638) (lf 136354476007638)) (node (lf 115457101795695841518534718) (lf 7305577264003856629774) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335877) (lf 3440943) (lf 7231916391796985692180) (lf 335877)) (node (lf 3825541159) (lf 981884780365135900) (lf 3825541159) (lf 3825541159)) (node (lf 4765294659) (lf 9298167921729048674362) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 1022435873407041568) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731789) (lf 3342687) (lf 6936723453919357091866) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 8264925065921484406828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 125358150811726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 104460249186366) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972959257) (lf 1105948) (lf 7674701306558673305632) (lf 5972959257)) (node (lf 846776247694688404) (lf 9298086850338686091310) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 981902380672499858) (lf 9298194960918998990938) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566565) (lf 7674566187574735667212) (lf 8389566565) (lf 8389566565))) (node (node (lf 87971266216078) (lf 1008923973335646294) (lf 936845485825196080) (lf 87971266216078)) (node (lf 33539064504349) (lf 126455917625396) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020867820241050) (lf 1022435872199081998) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293443) (lf 6936696425724523053070) (lf 3293443) (lf 3293443)))) (node (node (node (lf 756688309946728580) (lf 3359035) (lf 8117414150532183326740) (lf 756688309946728580)) (node (lf 15637881001) (lf 13690830876) (lf 15637881001) (lf 15637881001)) (node (lf 112163408068740) (lf 963882476215369804) (lf 112163408068740) (lf 112163408068740)) (node (lf 64328208785445) (lf 1022413883576811558) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7674638256168252850316) (lf 3506539) (lf 7305766421785276301338) (lf 7674638256168252850316)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 14630469716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 124808529166416) (lf 8389501029) (lf 8389501029))) (node (node (lf 50031738707979) (lf 1008901982968873006) (lf 6789194542823244169252) (lf 50031738707979)) (node (lf 105015642841255) (lf 8486529190285791756334) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 9372063005305799114848) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929))) (node (node (lf 12013854883) (lf 15033171973) (lf 972878680890736696) (lf 12013854883)) (node (lf 139100905971885) (lf 113261912113206) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725987057749) (lf 1022421578950361108) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162383) (lf 8117414147233648443406) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 7010456383720266088468) (lf 1204359)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8117540274411494113342) (lf 8412490009117514285188)) (node (lf 140200551866543) (lf 125356540198966) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 1022438071759241238) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 720658410059857942) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 1008923970718318620) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 9371981929517390020684) (lf 5436416071) (lf 5436416071)) (node (lf 1044962122311188646) (lf 846777891659677752) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 7674593220167616217120) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 126455380754476) (lf 12282405043) (lf 12282405043)) (node (lf 8781587041621250719886) (lf 119861129461846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 6936642381429482881036) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537051025421) (lf 1144014369836744758) (lf 972868785286086694) (lf 33537051025421)) (node (lf 1116994424628740264) (lf 9150503893848021368884) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526963769431) (lf 1022399588180606988) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 7674737324360576057356) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1351813) (lf 3211559) (lf 8560009907512451268628) (lf 1351813)) (node (lf 100617059360931) (lf 1144008871808172060) (lf 100617059360931) (lf 100617059360931)) (node (lf 516129) (lf 8265069188806141919290) (lf 516129) (lf 516129)) (node (lf 6510338129) (lf 124804905287706) (lf 6510338129) (lf 6510338129))) (node (node (lf 11745239183) (lf 3227993) (lf 936831192174034966) (lf 11745239183)) (node (lf 6936768500368374268044) (lf 15301640220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 117661569302606) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 1022421581634715708) (lf 909421) (lf 909421))) (node (node (lf 118209782145171) (lf 102258473926661) (lf 7969822190140798730272) (lf 118209782145171)) (node (lf 93091568025198314593337364) (lf 8264979110216524578862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912791199888) (lf 139652339056726) (lf 114912791199888) (lf 114912791199888)) (node (lf 111830139851395718072385586) (lf 6936669403027247153164) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736230924) (lf 13825515598) (lf 7231979457584931782704) (lf 85837127663781805736230924)) (node (lf 105015911211163) (lf 9371909858729212428340) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007576) (lf 1022438071088152588) (lf 136354476007576) (lf 136354476007576)) (node (lf 140204511707326) (lf 6936651389728249266190) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598033) (lf 3375413) (lf 792714904586289172) (lf 598033)) (node (lf 7046766629) (lf 1144014369366392860) (lf 7046766629) (lf 7046766629)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 1022408385884373028) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 5436088337) (lf 3424613) (lf 7010555466210603302938) (lf 5436088337)) (node (lf 105015240155303) (lf 7527082324569524437036) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 138552290541646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941707) (lf 1022431477776384068) (lf 1941707) (lf 1941707))) (node (node (lf 14563877015) (lf 94563637493765) (lf 7674728328156437577760) (lf 14563877015)) (node (lf 34638441930791) (lf 11677630510) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076821) (lf 139652607492186) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 8560009903114404757516) (lf 7852564533) (lf 7852564533))) (node (node (lf 104463940632718) (lf 1008926172224684122) (lf 7010609525898806263864) (lf 104463940632718)) (node (lf 4094074909) (lf 139650057355316) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1022399588717477908) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 720654012013346830) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1812062219) (lf 3506491) (lf 7969849205141493235732) (lf 1812062219)) (node (lf 3959808043) (lf 113255335444508) (lf 3959808043) (lf 3959808043)) (node (lf 1630279) (lf 1117004865827668044) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1022424878693253158) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812127763) (lf 3359091) (lf 855768597904474138) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 9371873825534146887724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232238784583) (lf 15033172052) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 124809334472796) (lf 8389500973) (lf 8389500973))) (node (node (lf 10404369013426299748362) (lf 1144009971924451374) (lf 7010609514903689986084) (lf 10404369013426299748362)) (node (lf 828762948696850582) (lf 138550143057966) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8120901689) (lf 7969822179145682452492) (lf 8120901689) (lf 8120901689))) (node (node (lf 29140078370853) (lf 1144037459580928096) (lf 7969849227131725791292) (lf 29140078370853)) (node (lf 138551150149804) (lf 12214501430) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057693) (lf 1022435872601735188) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293455) (lf 855762000834707470) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 936826794127523854) (lf 286725)) (node (lf 88255274378863047984037892) (lf 15301910628) (lf 8117459208518689669180) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 117659958689846) (lf 4228309039) (lf 4228309039)) (node (lf 123709890977997) (lf 1022401787874983958) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 13624254603) (lf 3293509) (lf 891794096388620308) (lf 13624254603)) (node (lf 11745452195) (lf 1135020364117164060) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062975421309026468) (lf 124805710594086) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403111059) (lf 3539315) (lf 972862188216320026) (lf 10403111059)) (node (lf 797232803100295312) (lf 8265105209906579554348) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465414) (lf 1135032458745249876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 6493893502061884063756) (lf 16980484301) (lf 16980484301))) (node (node (lf 14698373275) (lf 1008905281503756340) (lf 7674674288259443916838) (lf 14698373275)) (node (lf 66524279136309) (lf 819754093865517108) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 9372081021903331885156) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712007864) (lf 7674692288364302270476) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 1597579) (lf 3522845) (lf 693635712783958036) (lf 1597579)) (node (lf 30239724199971) (lf 1135043454465704056) (lf 972886377472131142) (lf 30239724199971)) (node (lf 17114325167) (lf 9371981917422762115126) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 1022408385213284378) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 774698310208405636) (lf 3178833) (lf 6936804516513626652694) (lf 774698310208405636)) (node (lf 103915728511147) (lf 1008926169741606940) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047028805) (lf 9372062994310682837068) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 1022424879901212728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 98966248267908) (lf 3441023) (lf 6936768493214165762080) (lf 98966248267908)) (node (lf 12282388643) (lf 9372062976718496792620) (lf 12282388643) (lf 12282388643)) (node (lf 44535523156041) (lf 123159664394326) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040714415) (lf 7969660049559096819724) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129505521685) (lf 1008908580038639674) (lf 7674674293757002055728) (lf 51129505521685)) (node (lf 34638710399003) (lf 113261777895476) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 792710506875322380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 139105000063164) (lf 972854491634925580) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 581639) (lf 3391789) (lf 738671709057744916) (lf 581639)) (node (lf 8486285992611741450374) (lf 837768490630152220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 499761) (lf 1144016568389894202) (lf 499761) (lf 499761)) (node (lf 6510321697) (lf 828750299010629664) (lf 6510321697) (lf 6510321697))) (node (node (lf 13892968591) (lf 3391835) (lf 6936696432321592819738) (lf 13892968591)) (node (lf 8707709976289488437388) (lf 1144040757645852700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 119860592590926) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1130524465366270012) (lf 909411) (lf 909411))) (node (node (lf 2214797335) (lf 117653515763717) (lf 7231970441589584003104) (lf 2214797335)) (node (lf 103915996995749) (lf 9298077843139431333934) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107603027) (lf 9298167939321234718810) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 693631314737446924) (lf 1859763) (lf 1859763))) (node (node (lf 12819112087) (lf 123154228576340) (lf 855780692532379696) (lf 12819112087)) (node (lf 9224227823600260169882) (lf 8486511179185817124916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 1022407284896333838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1024121) (lf 6936669404126758780942) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1384583) (lf 3359031) (lf 8117396136133673811988) (lf 1384583)) (node (lf 12416524455) (lf 1135009369000722460) (lf 12416524455) (lf 12416524455)) (node (lf 46734412161093) (lf 9372080998813587701818) (lf 46734412161093) (lf 46734412161093)) (node (lf 811075) (lf 1022424878559035428) (lf 811075) (lf 811075))) (node (node (lf 14026940559) (lf 3457383) (lf 6936804518712649908250) (lf 14026940559)) (node (lf 131403519221903) (lf 100067101294636) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960662733) (lf 1026938369496236116) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 1022431477910601798) (lf 1958059) (lf 1958059))) (node (node (lf 14563942553) (lf 11543814188) (lf 7969930276531855818784) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 9371909855430677545006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 9371972933313251541088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 6789194529629104635916) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813465) (lf 14630469639) (lf 846777891324133432) (lf 15100813465)) (node (lf 33538661785629) (lf 102266795671606) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398294605) (lf 792714904921833492) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211529) (lf 7674638246268285353998) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 6789077440436839301140) (lf 286739)) (node (lf 125905692565667) (lf 15436144742) (lf 990895278423507004) (lf 125905692565667)) (node (lf 69823216705591) (lf 9150566945342316298294) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160135155916) (lf 1022418280549646358) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 11476885643) (lf 3227975) (lf 6936669408524805292054) (lf 11476885643)) (node (lf 12550758539) (lf 123151745450012) (lf 12550758539) (lf 12550758539)) (node (lf 127008023109831) (lf 9298140910026889052236) (lf 127008023109831) (lf 127008023109831)) (node (lf 108202919607636519910162470) (lf 1022424879364341808) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 14161240211) (lf 3187075) (lf 6789140497428692369440) (lf 14161240211)) (node (lf 1466419) (lf 119858310889516) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 16643981396) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 7674485122781442850828) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 1144013270325116980) (lf 8117414160427787976742) (lf 18143888236565)) (node (lf 94300641405253634983526424) (lf 9297978767246163886132) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 972895731106496662) (lf 9372081023002843512934) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1024123) (lf 8560136003903971360780) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 6789122476433113088020) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1144052852743716988) (lf 990910671586295896) (lf 88859811120682653817520134)) (node (lf 4228358177) (lf 9298276005921082507318) (lf 4228358177) (lf 4228358177)) (node (lf 1843297) (lf 1022420479841370138) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3424597) (lf 7674692293861860409366) (lf 1171471)) (node (lf 103915728511141) (lf 1135026961187029020) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1026933971449708622) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1022435875017654328) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 84023517546404981246148614) (lf 3309953) (lf 7969786161343779700768) (lf 84023517546404981246148614)) (node (lf 6863008549520194945170) (lf 9371756733043346669614) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396644407632502259728) (lf 9150611998930776129622) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958515) (lf 6789077436038792790028) (lf 958515) (lf 958515))) (node (node (lf 33537050976269) (lf 12483354682) (lf 8560118009296671146032) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 981883680853753908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509721) (lf 1022420478901846028) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800671) (lf 6789068429939049660430) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1630343) (lf 3522861) (lf 6789194534027151147028) (lf 1630343)) (node (lf 1384489) (lf 837769590141796380) (lf 1384489) (lf 1384489)) (node (lf 466977) (lf 119859250413626) (lf 466977) (lf 466977)) (node (lf 123709890961617) (lf 1022424878290599968) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2214731791) (lf 3539291) (lf 8117288053041151606810) (lf 2214731791)) (node (lf 34637904994319) (lf 1144050653250650140) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 8486511193479468286030) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 1022425979815510078) (lf 811083) (lf 811083))) (node (node (lf 3825410069) (lf 125353251864604) (lf 8117414157129253093408) (lf 3825410069)) (node (lf 846777897163571364) (lf 8043708253324154880046) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 9150612001129799385178) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 6936696424625011425292) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819062927) (lf 139646903238740) (lf 8560172052492199690288) (lf 12819062927)) (node (lf 4094124061) (lf 125356405981236) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 1022424877082640398) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 693632414249074702) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253521) (lf 3522871) (lf 7231970434992514236436) (lf 1253521)) (node (lf 15637749925) (lf 981896874993221660) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115941660810297348) (lf 8265069198701746569292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 1022438072698765348) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3359083) (lf 8117414153830718210074) (lf 11879587985)) (node (lf 8781442908838841073806) (lf 9297996777246626889772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 1144031961552699476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 1044959921408114758) (lf 1663147) (lf 1663147))) (node (node (lf 32437539397651) (lf 1144008872278605868) (lf 972865486751203360) (lf 32437539397651)) (node (lf 105015777091751) (lf 9371927869829187059758) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 138553498501216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 7674638245168773726220) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 1026943869403299936) (lf 7674728341350577111096) (lf 11208532131)) (node (lf 103916399665325) (lf 112162400469046) (lf 103916399665325) (lf 103916399665325)) (node (lf 51133398229021) (lf 846758100450377748) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326217) (lf 7010609502809062080526) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 6493947549655459119124) (lf 1335429)) (node (lf 125906229469349) (lf 16644104312) (lf 7969930293024530235454) (lf 125906229469349)) (node (lf 12819325111) (lf 123157516910646) (lf 12819325111) (lf 12819325111)) (node (lf 138553499295948) (lf 1022425977131155478) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 24740957921293) (lf 3375437) (lf 6936696430122569564182) (lf 24740957921293)) (node (lf 33538393350181) (lf 138546787287068) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575865442438) (lf 9371954907919625748556) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 1022438073504071728) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46731190542357) (lf 3416479) (lf 8560027928508030550048) (lf 46731190542357)) (node (lf 3691405347) (lf 9298167914032467279916) (lf 3691405347) (lf 3691405347)) (node (lf 131405532684431) (lf 1144052852273938516) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 5903624713299868942348) (lf 8523735119) (lf 8523735119))) (node (node (lf 15944730714125) (lf 12214902838) (lf 8117459196424061763622) (lf 15944730714125)) (node (lf 136901614280873) (lf 9371783757939645825076) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348821) (lf 9372081032898448162936) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 855760901323079692) (lf 2072827) (lf 2072827)))) (node (node (node (lf 565253) (lf 3260709) (lf 7969714097152671875092) (lf 565253)) (node (lf 100617059377319) (lf 1008900880973791260) (lf 100617059377319) (lf 100617059377319)) (node (lf 516153) (lf 112162668904506) (lf 516153) (lf 516153)) (node (lf 53332690051105) (lf 1022431474957811738) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 9961593089371192508422) (lf 3424599) (lf 7674701301061115166742) (lf 9961593089371192508422)) (node (lf 130304007577741) (lf 15033171996) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167996939) (lf 8043744299713359953998) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129425576) (lf 990893081346408504) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429659287) (lf 98959536390149) (lf 7010591498306157215776) (lf 14429659287)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 9371981935014948159574) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 5903651734897633214476) (lf 811091) (lf 811091))) (node (node (lf 85837127663781805736280084) (lf 13691297868) (lf 7969840213335401267248) (lf 85837127663781805736280084)) (node (lf 105016045559963) (lf 117659824472116) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159866687640) (lf 1022431474018287628) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114808558) (lf 7674512145478718750734) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 598021) (lf 3457327) (lf 7674638249566820237332) (lf 598021)) (node (lf 7046766631) (lf 1008906378532012060) (lf 7046766631) (lf 7046766631)) (node (lf 13356277955) (lf 9371954898024021098554) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844560) (lf 1022438072430329888) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 3288473613) (lf 3514795) (lf 7010510430214329516058) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 95669054717996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344237589254090412032012) (lf 9150611994532729618510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 124807321206846) (lf 1958125) (lf 1958125))) (node (node (lf 10268893333) (lf 138547391594524) (lf 7969849211738563002400) (lf 10268893333)) (node (lf 846777897163456660) (lf 9371873826633658515502) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48933972369477) (lf 9371981937213971415130) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 7969714092754625363980) (lf 8389566549) (lf 8389566549))) (node (node (lf 104464343318678) (lf 14362001413) (lf 972874282844225584) (lf 104464343318678)) (node (lf 33539064438813) (lf 9371981916323250487348) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020867820175514) (lf 1022438071222370318) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326211) (lf 7305631307199385174030) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138699) (lf 3391803) (lf 846758100114833428) (lf 1138699)) (node (lf 1400875) (lf 1117004865827602460) (lf 1400875) (lf 1400875)) (node (lf 125357547602052) (lf 981896874993287244) (lf 125357547602052) (lf 125357547602052)) (node (lf 107598678076773038304280644) (lf 1022418281623388198) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1204243) (lf 3539307) (lf 7674701303260138422298) (lf 1204243)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1117012562409111636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 1044959922079203408) (lf 7315693645) (lf 7315693645))) (node (node (lf 10404368996933625331722) (lf 11678031918) (lf 6936768495413189017636) (lf 10404368996933625331722)) (node (lf 105015642841239) (lf 9371972905825460846638) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 9372081019704308629600) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440164409) (lf 6936804511016068513804) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12013887651) (lf 15033475168) (lf 1044936275599802424) (lf 12013887651)) (node (lf 103916332548268) (lf 9150512902146787754038) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332555767837) (lf 1022424877485293588) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211535) (lf 846754801579950094) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 7231817312605183361044) (lf 1335431)) (node (lf 8412526037914533249156) (lf 17046683653) (lf 972881979425620030) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 9150611981338590085174) (lf 17114325179) (lf 17114325179)) (node (lf 53332690001999) (lf 124804636852246) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 6936723451720333836310) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 14362001436) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286983) (lf 136353133035596) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 1022420481854636088) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 810731505810817156) (lf 3539325) (lf 7969741125347505913888) (lf 810731505810817156)) (node (lf 12550840499) (lf 9371981911925203976236) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656526) (lf 9150566962934502342742) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129237069837) (lf 1144014369970962486) (lf 6936804530807277813808) (lf 51129237069837)) (node (lf 1116994424628740248) (lf 9371864822732938641460) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66526963769429) (lf 1022401787203895308) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 7969885229540465754124) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3227943) (lf 6493992585651732906004) (lf 1613957)) (node (lf 127005338427555) (lf 819750793317302300) (lf 127005338427555) (lf 127005338427555)) (node (lf 4094107697) (lf 113262180548666) (lf 4094107697) (lf 4094107697)) (node (lf 53332689952801) (lf 1044959918455324698) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13892722831) (lf 3277145) (lf 972859989193064470) (lf 13892722831)) (node (lf 8707709976289488486564) (lf 1117018059967332380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 9150548944137946316878) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1022424880169648188) (lf 893027) (lf 893027))) (node (node (lf 14429905047) (lf 102263507337244) (lf 8117396142730743578656) (lf 14429905047)) (node (lf 93091568025196665124454420) (lf 102266258800686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329751184) (lf 9298276023513268551766) (lf 123159329751184) (lf 123159329751184)) (node (lf 2056419) (lf 7010456379322219577356) (lf 2056419) (lf 2056419))) (node (node (lf 10805797015) (lf 13825531982) (lf 7305766433879904206896) (lf 10805797015)) (node (lf 9224227824150620029098) (lf 119858847760436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 124803965763596) (lf 1794139) (lf 1794139)) (node (lf 8523849825) (lf 7305586271203111387150) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 598041) (lf 3424565) (lf 8560081965106489327636) (lf 598041)) (node (lf 7046832169) (lf 102260219002908) (lf 7046832169) (lf 7046832169)) (node (lf 14161633475) (lf 126456320278586) (lf 14161633475) (lf 14161633475)) (node (lf 1013430876934635680) (lf 1022413883442593828) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5436219409) (lf 3457381) (lf 7231916395095520575514) (lf 5436219409)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301387) (lf 139651802185806) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941675) (lf 1022435875822960708) (lf 1941675) (lf 1941675))) (node (node (lf 10805780629) (lf 981879285692973100) (lf 882793494203629600) (lf 10805780629)) (node (lf 34638441930775) (lf 1144009971320127534) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 9298276025712291807322) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 7010501415318493364236) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 1026940568519524357) (lf 7231970454783723536440) (lf 1318945)) (node (lf 8389107765) (lf 9372062981116543303732) (lf 8389107765) (lf 8389107765)) (node (lf 53332555817045) (lf 1022401787740766228) (lf 53332555817045) (lf 53332555817045)) (node (lf 3514795) (lf 7674584203072756809742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885902347) (lf 3522875) (lf 8117423157731438084116) (lf 2885902347)) (node (lf 11745468587) (lf 963883575726948380) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 1135019264605585484) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040516) (lf 1022425978204897318) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10134659219) (lf 3391859) (lf 7674737332057157451802) (lf 10134659219)) (node (lf 97318524526761) (lf 963864884029325356) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523106831) (lf 1135030259721961556) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 1044959922884509788) (lf 7315497005) (lf 7315497005))) (node (node (lf 12550627475) (lf 819754097153851444) (lf 846766896207855652) (lf 12550627475)) (node (lf 855785096552431766) (lf 139649654702126) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511405016791359471638) (lf 136354743648356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 8117396131735627300876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528357437477) (lf 1144037459110920199) (lf 8117423179721670639676) (lf 55528357437477)) (node (lf 1564735) (lf 1116992771199762486) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 1022438071625023508) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326223) (lf 7305793436785970806798) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 972855591146553358) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1144039658604183652) (lf 8117504244514963456060) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 9298122883533751631926) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218715) (lf 1022407285433204758) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 10403045515) (lf 3342661) (lf 936830092662407188) (lf 10403045515)) (node (lf 12550791339) (lf 1144027563506122780) (lf 12550791339) (lf 12550791339)) (node (lf 118211393151171) (lf 9371909871923351961676) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 1022418282294476848) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013723795) (lf 3252619) (lf 8560262112390119358490) (lf 12013723795)) (node (lf 97318457409680) (lf 117659287601196) (lf 97318457409680) (lf 97318457409680)) (node (lf 100949364644899552838074382) (lf 1144039658134208596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 6789041407241773760524) (lf 16980484269) (lf 16980484269))) (node (node (lf 120409073868947) (lf 12080021509) (lf 7010609516003201613862) (lf 120409073868947)) (node (lf 3825655849) (lf 8043600170231632674868) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 136354877866086) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711876792) (lf 7969840193544191967244) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 1335443) (lf 3178785) (lf 8559982885914686996500) (lf 1335443)) (node (lf 56628540203047) (lf 1135043454599921784) (lf 8117540284307098763344) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 136351656640566) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364451407) (lf 1022413882771505178) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 918813498284261508) (lf 3211601) (lf 7231952421693516349462) (lf 918813498284261508)) (node (lf 97318390292621) (lf 1035947767908483100) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973352521) (lf 9372081008709192351820) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 1022425979412856888) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1237015) (lf 3473791) (lf 7010555469509138186272) (lf 1237015)) (node (lf 12282388627) (lf 9372080991117006307372) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 9371954913417183887446) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712428351662) (lf 8117234002149041668108) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537319477261) (lf 12482723845) (lf 7969822198936891752496) (lf 33537319477261)) (node (lf 94905178124558541550665770) (lf 9150512901047276126260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584173080) (lf 1022413881831981068) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 139104999932092) (lf 990868890144440332) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1171591) (lf 3440941) (lf 6936723450620822208532) (lf 1171591)) (node (lf 8486322021408760414342) (lf 98961684070428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 499745) (lf 8043744288718243676218) (lf 499745) (lf 499745)) (node (lf 6510288977) (lf 1022418281220735008) (lf 6510288977) (lf 6510288977))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 7010483408616565243930) (lf 7600842263877932630150)) (node (lf 1433647) (lf 16643981340) (lf 1433647) (lf 1433647)) (node (lf 14698504331) (lf 9150566958536455831630) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 124807186989116) (lf 1007727) (lf 1007727))) (node (node (lf 3825410071) (lf 119852807454725) (lf 7305757417884556427296) (lf 3825410071)) (node (lf 103916265447589) (lf 9371864819434403758126) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 9371954915616207143002) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8559982881516640485388) (lf 1728691) (lf 1728691))) (node (node (lf 12819112079) (lf 688133) (lf 7674728336952530599984) (lf 12819112079)) (node (lf 1548349) (lf 123157382692916) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 1022408384407977998) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024097) (lf 7010456380421731205134) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1187973) (lf 3408183) (lf 828743701605318676) (lf 1187973)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 55531042086981) (lf 927853679062138956) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 1022425978070679588) (lf 811043) (lf 811043))) (node (node (lf 10805715085) (lf 3506535) (lf 7969822186842263846938) (lf 10805715085)) (node (lf 96218744414351) (lf 9371765739143089799212) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301325) (lf 14362001492) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787))) (node (node (lf 14564139161) (lf 11543085063) (lf 8117504229121800667168) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 8265123225404600696878) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 126458870415456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 6936768482219049484300) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813457) (lf 1135026961791287386) (lf 7674701319752812838968) (lf 15100813457)) (node (lf 68723570810925) (lf 9297996782744185028662) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605909) (lf 1022413882368851988) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227913) (lf 7969786151448175050766) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 6936651393026784149524) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1144040758115811430) (lf 1044938474623057980) (lf 125906229436579)) (node (lf 69823216705583) (lf 9298140897932261146678) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295962) (lf 1022420479572934678) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 13624369291) (lf 3260743) (lf 7010456384819777716246) (lf 13624369291)) (node (lf 1417261) (lf 126450682986524) (lf 1417261) (lf 1417261)) (node (lf 963883583311200390) (lf 9371927886321861476428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563297027211302) (lf 1022425978875985968) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 6936714450018637217824) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9371927868729675431980) (lf 3691421747) (lf 3691421747)) (node (lf 114912858267791) (lf 16912449620) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 7969633027961332547596) (lf 8523735143) (lf 8523735143))) (node (node (lf 18143888236557) (lf 1144013269854748679) (lf 846767995719483430) (lf 18143888236557)) (node (lf 136901614297269) (lf 9371765743541136310324) (lf 136901614297269) (lf 136901614297269)) (node (lf 118761685827734) (lf 138555109113976) (lf 118761685827734) (lf 118761685827734)) (node (lf 1040507) (lf 7674701295563557027852) (lf 1040507) (lf 1040507)))) (node (node (node (lf 106501) (lf 3178789) (lf 6936696429023057936404) (lf 106501)) (node (lf 96218610196643) (lf 1144052852877934716) (lf 1044953867785846872) (lf 96218610196643)) (node (lf 516157) (lf 9372062982216054931510) (lf 516157) (lf 516157)) (node (lf 53332690051161) (lf 1022421579353014298) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 43433863553039) (lf 3473749) (lf 7969840199041750106134) (lf 43433863553039)) (node (lf 97318390243469) (lf 1144034160575987740) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 13825114190) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 972878682836893752) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256777044238889312262) (lf 9059926021) (lf 8117360113933724549152) (lf 10256777044238889312262)) (node (lf 1482805) (lf 6863008546213539004462) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 9371972927815693402198) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 6936651388628737638412) (lf 974947) (lf 974947))) (node (node (lf 51129237020685) (lf 981896874993221637) (lf 7010609521500759752752) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 12080283700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043033) (lf 1022421578413490188) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523735135) (lf 6936642382528994508814) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 139271) (lf 3359023) (lf 6936768486617095995412) (lf 139271)) (node (lf 2751782949) (lf 100061195714588) (lf 2751782949) (lf 2751782949)) (node (lf 401441) (lf 9371927876426256826426) (lf 401441) (lf 401441)) (node (lf 123709890961569) (lf 1022425977802244128) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288473615) (lf 3277151) (lf 720660609083113498) (lf 3288473615)) (node (lf 34637770711055) (lf 1144052852273938460) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 123159127523406) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 1022431477373730878) (lf 811051) (lf 811051))) (node (node (lf 5972893717) (lf 229381) (lf 846764697184600096) (lf 5972893717)) (node (lf 846777897163571348) (lf 8265069182209072152622) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569923) (lf 9371972930014716657754) (lf 14698569923) (lf 14698569923)) (node (lf 8121131093) (lf 7010483400919983849484) (lf 8121131093) (lf 8121131093))) (node (node (lf 12819030159) (lf 981902375571374166) (lf 7674737344151785357360) (lf 12819030159)) (node (lf 8389107771) (lf 9150611980239078457396) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 1022425976594284558) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 6493974567954688507918) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384593) (lf 3178809) (lf 7674692292762348781588) (lf 1384593)) (node (lf 12416589993) (lf 1008918473160097820) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115943860034904068) (lf 113263388508236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 124805576376356) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 3391851) (lf 846761398649716762) (lf 14027071633)) (node (lf 8781505959783715651726) (lf 9371783753541599313964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 1008926169741606996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 1022435876628267088) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 32437539397643) (lf 1144008872412823596) (lf 990879885260718112) (lf 32437539397643)) (node (lf 105015777091735) (lf 123156980039726) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 139653010145376) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 8117360102938608271372) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013838499) (lf 1035951068523839584) (lf 7674737348549831868472) (lf 12013838499)) (node (lf 139100906021045) (lf 9371864823832450269238) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605853) (lf 1022420479438716948) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195149) (lf 7674692289463813898254) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 6789095454835348815892) (lf 1597573)) (node (lf 125906229502117) (lf 16912449541) (lf 8117504245614475083838) (lf 125906229502117)) (node (lf 140200551866551) (lf 9371954895824997842998) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 1022431474689376278) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 42334217805837) (lf 3391821) (lf 7674566193072293806102) (lf 42334217805837)) (node (lf 26941055082509) (lf 139646433132572) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 125358016593996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999238) (lf 124806381682736) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 46732801187861) (lf 3441021) (lf 6789149504627947126816) (lf 46732801187861)) (node (lf 3959840803) (lf 9371954890327439704108) (lf 3959840803) (lf 3959840803)) (node (lf 1071971074416656582) (lf 8265123247394833252438) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735087) (lf 6493920523659648335884) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537051025429) (lf 12214919222) (lf 891803991993270310) (lf 33537051025429)) (node (lf 136901614280857) (lf 8265060178308352278580) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882133) (lf 1022395190134030348) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 8117450174931155845132) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1155205) (lf 3309861) (lf 8117288049742616723476) (lf 1155205)) (node (lf 127005338443943) (lf 11543085084) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228259873) (lf 9371864826031473524794) (lf 4228259873) (lf 4228259873)) (node (lf 53332690018385) (lf 1022435873004388378) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9961593105863934074886) (lf 3490135) (lf 891795195900248086) (lf 9961593105863934074886)) (node (lf 103915460010125) (lf 1135030259721961500) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107553867) (lf 8265105228598277226574) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093864) (lf 124806918553656) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 12282159251) (lf 98964972404764) (lf 7231952427191074488352) (lf 12282159251)) (node (lf 33538661720085) (lf 9297978763947629002798) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159329751244) (lf 136353804124246) (lf 123159329751244) (lf 123159329751244)) (node (lf 811059) (lf 6493947545257412608012) (lf 811059) (lf 811059))) (node (node (lf 85837127663781805736280076) (lf 13691314252) (lf 8117414165925346115632) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 9150548929844295155764) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354006220952) (lf 972854491970469900) (lf 136354006220952) (lf 136354006220952)) (node (lf 140204511707326) (lf 666610816484802574) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 204817) (lf 3522863) (lf 7969786154746709934100) (lf 204817)) (node (lf 3288670245) (lf 12214255644) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 8486529196882861523002) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 124805307940896) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 5435957261) (lf 3375461) (lf 6789194537325686030362) (lf 5435957261)) (node (lf 105015240155307) (lf 9371729710346070769708) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947084) (lf 126457662455886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941731) (lf 1044959920871243838) (lf 1941731) (lf 1941731))) (node (node (lf 10805780631) (lf 139646903238684) (lf 8117423164328507850784) (lf 10805780631)) (node (lf 1499191) (lf 963865983540953134) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 136354072559706) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 8117288045344570212364) (lf 8389566517) (lf 8389566517))) (node (node (lf 104464343318670) (lf 14362386518) (lf 990888681353740336) (lf 104464343318670)) (node (lf 68723570860061) (lf 136351522422836) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224362949183415074970) (lf 124804099981326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 7674566188674247294990) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006739467) (lf 3440955) (lf 8560136008302017871892) (lf 1006739467)) (node (lf 3154485291) (lf 1135019264605519900) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878448541828) (lf 1008918473160163404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022420480646676518) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1543675923) (lf 3285391) (lf 7969849208440028119066) (lf 1543675923)) (node (lf 3288719405) (lf 927836086876094508) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 1135026961187029076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 124809066037336) (lf 7315693613) (lf 7315693613))) (node (node (lf 10404369013426366930962) (lf 11678048302) (lf 7010555471708161441828) (lf 10404369013426366930962)) (node (lf 855785096552530086) (lf 126455514972206) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232641372183) (lf 126459138850916) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 7231952416195958210572) (lf 8121032793) (lf 8121032793))) (node (node (lf 8338730055520019054755) (lf 15033491552) (lf 7231979464182001549372) (lf 8338730055520019054755)) (node (lf 138551150198964) (lf 9371873831031705026614) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725987057741) (lf 1022425976996937748) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244303) (lf 7305766415188206534670) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 7674539170375017906196) (lf 1597575)) (node (lf 8412526040113556504708) (lf 17046741118) (lf 7674737355146901635140) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 9371972910223507357750) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701911) (lf 1044959918186889238) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 81000834017453136398098436) (lf 3539277) (lf 7674593214670058078230) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651620) (lf 1117010363385823260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 138552156323916) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 846777893270290488) (lf 1908841) (lf 1908841))) (node (node (lf 83572884127876) (lf 3359103) (lf 747685505382268960) (lf 83572884127876)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 1071971074416623758) (lf 9298140915524447191126) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 51131384569883) (lf 918836587491065914) (lf 7010591507102250238000) (lf 51131384569883)) (node (lf 1116994424628641944) (lf 7896134304032744914996) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 66526426865737) (lf 1022405085738827788) (lf 66526426865737) (lf 66526426865737)) (node (lf 114852565098911132447113276) (lf 891789698342109196) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 122887) (lf 3260711) (lf 7010501419716539875348) (lf 122887)) (node (lf 127005875298467) (lf 1008901980485435420) (lf 127005875298467) (lf 127005875298467)) (node (lf 4094107681) (lf 9371873833230728282170) (lf 4094107681) (lf 4094107681)) (node (lf 6510338081) (lf 1022407286104293408) (lf 6510338081) (lf 6510338081))) (node (node (lf 11745222795) (lf 3293529) (lf 6051252716781923729434) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 1144039658134208540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198019) (lf 9298122896727891165262) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 1022425979681292348) (lf 1007725) (lf 1007725))) (node (node (lf 7896026202252887867526) (lf 112159112134684) (lf 828750298675085344) (lf 7896026202252887867526)) (node (lf 93091568025198314593222676) (lf 9371783754641110941742) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734800) (lf 9372062999808240975958) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056403) (lf 7674539165976971395084) (lf 2056403) (lf 2056403))) (node (node (lf 10805797007) (lf 117653516222471) (lf 7674701315354766327856) (lf 10805797007)) (node (lf 9224227824150620029082) (lf 9150566944242804670516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52233044189211) (lf 1044959917515800588) (lf 52233044189211) (lf 52233044189211)) (node (lf 1040509) (lf 675618015739559950) (lf 1040509) (lf 1040509)))) (node (node (node (lf 79791760605869320014184452) (lf 3473717) (lf 6936804515414115024916) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 981886979388424220) (lf 7046897705) (lf 7046897705)) (node (lf 8338874188302428700867) (lf 136351925076026) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1022418281489170468) (lf 1859683) (lf 1859683))) (node (node (lf 9731956877) (lf 3506533) (lf 7674638252865355120666) (lf 9731956877)) (node (lf 131403519221927) (lf 98967589650476) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849541) (lf 9372062995410194464846) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958115) (lf 1022438074846249028) (lf 1958115) (lf 1958115))) (node (node (lf 12416393365) (lf 1008900883457245228) (lf 7674737335355692335136) (lf 12416393365)) (node (lf 31339772698647) (lf 8043744282121173909550) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045637) (lf 9372063002007264231514) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523817079) (lf 738667311011233804) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214830097) (lf 1026940570734198874) (lf 7674692312553558081592) (lf 2214830097)) (node (lf 4094009373) (lf 9372080995515052818484) (lf 4094009373) (lf 4094009373)) (node (lf 53332555817037) (lf 1022405086275698708) (lf 53332555817037) (lf 53332555817037)) (node (lf 3547567) (lf 6789194530728616263694) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3350935) (lf 855765299369590804) (lf 9597722763)) (node (lf 11611234467) (lf 981897974504865820) (lf 11611234467) (lf 11611234467)) (node (lf 56630687948871) (lf 1144026463994544204) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062977070778040484) (lf 1022431475763118118) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10403094675) (lf 3424627) (lf 891797394923503642) (lf 10403094675)) (node (lf 97318524526737) (lf 981879282807242796) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232238784527) (lf 1144037459110920276) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 127558583386206) (lf 16980484325) (lf 16980484325))) (node (node (lf 14698111123) (lf 98961684070405) (lf 8117423166527531106340) (lf 14698111123)) (node (lf 855784546461073558) (lf 9372062977818008420398) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038389123694614) (lf 138553766936676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643491687329514818043960) (lf 828739303558807564) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 55528894308389) (lf 1035953267547095140) (lf 855787289602146364) (lf 55528894308389)) (node (lf 4228341815) (lf 1144014369366638646) (lf 4228341815) (lf 4228341815)) (node (lf 51132995575837) (lf 81370505003028) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178773) (lf 7674728318260832927758) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p35443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4df617b937ca71b0c3c1c18362a717215443c538987ee0b0a93bd2770e754e1e01c803b270b0c6c9c2484f9242213a9c2c38f06a14e0e1008e60a7030b6417083c4a6ff019c035830093f327e4516537d84ee0b429bdc5ab0f0527e63e189f8a6f323e446e537782b60dea9bac70f0d111f9e48387e700bd4cf6296933d00bd4dce46d890b122d4dc60ac8072a6df0b6c122536d8b0a07629a4d349268e1e1a9b5c8b9100f243440353698b6201ca9b3c8e511914d1e0b1934691fb245447e873aa6a3078c9a8880a9003243c4004c778bc231da42cc85911a21fea644ccef0bfa322263bc5eb0bce31da9b2c047009a14829b1c5910b694d8607b812aa6bf4d7c30b86190c3633029afd35f19a2188c693535f8c4a189c65b4cc3998618a468b535d9a42187466552b98c3e188465a4c93a5724d7464985e519f94d762ee85df18f94ae66a28c8d0be233da3f7d2b90fdd4d6e2498520a6b3100c2008b80a6af0ffc6184b8d86220c4c5c65355921621a29a9c75b11ff242c47f873a9177241c45d47f3921a1fca9a8c907105532fe9a88cbf1a3d4d46312862919912f9e201840717cd4d3e2058c30914f229c9a6c90f0fdd4d2e09e837aa69305949a3c0ed00e54d16206840f166d4d0e0778072a683059c3c2533f8c4a189c65c49ed93d627b403947e980be1fa445e533d8fce241c454533b808e0bca99cc7f71067241c419533781ca01ca99ac16700e5232e3b486250a8e170c46588d510f624a41d586cb0f654cce39f85ab0b1532fe3138cbea6630eac99685c8a65f152422d848ea65b21f444088cc8f6f1e5c38d87b6916b242c45a48a391aa228a940c79302e217b4940532b910221f2994c86b11cb23e447252d58f26103496a532785ee0b4a992d26b12214c8e3c983ff25a94c862a386170b814c7e3cd87a4a5b7198c96d531d8dce1d0c2eb531b88fe1a22932c5f90dfa025c932531984de0e8298bc09708ce136298ac4b909d94c4e3cd87a69027243440953118fd2017a3f0c7e1108523c647886d2a61f181c3d352f58f361d1c194832b25ea1762489c54f00591f5e3eb8912a61b0c8c43a530b87be46e296bc0c50a39106e3cd841b25ad230e49088c2a5af1c8c3dd43078f360c8c96b4303860e01bc18153098f3610743dc47db8f361f6a983c13d06fd08be11782f2a60b130c25f802c8d1f198c34753038cd61c74246869ca5cf12e497353018f361ed2210c4210f6d4bfe13382610cfd4bf6335866f048923b63f088ed0da523be36982d111de245442852fb8f3e4be63698911124223b23eec7dd1195231648a88c4a5ef131c97ac4c5005949a693488c4a5e7023c22e810d00594bc61f8870705794bbe4718924a5db19b4337802c913723e444d52518c164942975c09709ad4ba60be818100594b9e38492a2a5cb15142f285c0a5c719a437f867ea5c30314143841905dd21d609e83788fb7061491d45018cc621d443c87d70fb6214447088f105aa140434748578e8e1642280c5010da51f7e3ef8856a58b1e3c96252df887a0d8a471c90b11c54b7613d82d0873b0e7436952db88fe1a3a96cc0e906114b1613b840905ee1ecc96282d0a5af10541de52d586260e9a969c27b06260eba968c5430af14b3e2a492cd827a1642965c5c109ae4b26461892111294b1e46189211221215647c8854a58b215447c8926a587090c38f82468fd323dc3f452c188aa124295fc03b04c207b410e52bd86de0e6295dc0ed03d1029601b82b101494ae6487882882f315242e9417782f2001c0bb52b7820604043a452b5863a0ef2959c31b06f14ac6286853aa55f1d1c2c452ad80724aae0af8072a5331a4c94c52a983da086a953c04d08b212e424752a58e021aca951c79b05021bba890c71d222b12e4377510ba21644841279114a217095412d910aa533012c94c52a180960994039411d81fe047294fc0ff02be047294ec7992512029c13e870909761bba94dc06f00c24a66123802b09254a1688b9287250a095c8865297809a01ca94ac2b106154a4e3cb8748a5230d4c1cc528f868e0e62946c0ff06960472945d289014e1c2415e5289806e0292418c90f10614a1e130804b03da091a942d1352246445c16d804b04c60922444c90d11114a0e3c6887310f61f843ee89111196170c2e2872b0d821e7a940c3ad0e72171a93fc20107ca1f6293ec7950dfe1e9293dc6bd0f3e244493cc7e110e623ec1d386cf0e751af635e86c30e760e9c93bc8ff121621da93ac0fd0245492e3cc924a8fb317fc2338759012e198433c88db0fb249ce423889924821b4426c527180da16d2937c7250a4149b60bf8183005948f62a48799247a17642628490a4d7248443952698fae248a933c13d03b5499629384af09ad48d691a85d8a4c7121c0165261a3ee3e0426691f8a4831bf4920525f822e159a92ec13d0b15496e18e8352a4b3230c2a284670fc222ac2b1525783aa0b840e9467d8cd219f292ac80b120e1fda929c79524a31c143d4524f88e200b2926c7990a92492e26085d0a4931e6491e52478f86362a922c9232487245443a5241812e0a8a91fc311074d22963f9890d114948f6260923b8a9217621cec91511dd0e6e1ce8071073548e61918329048d247e490891ea46f0f7c04b81b6a46b153c2a8802ca46719ac38f82410d3948c603680710615) (ReplayFast.packedGroup 6 0x4c8613b88da8a331b8c28c531b88aa124a987c72127dd23c625988f0a5cb1d6c9d745018e321402969c04527e14b2e022933ca58b1e4c99852bd8f224b2a93dc78d24f54a7633493cea52b018c9e2528f80324d6a940c4b32501232e3c988caa46b1e6491a528b806e4a7235fc03725151af635f86bca51b1db498d523f8f324c3a91ec71725894806026923c8fb31bf43ec4f438cc64f7a210c797084124b60d28f4292431e6c9c0491583464e62487c793247d243602093609217198c9ba490780964dba482c26f268d240e3c7920092031e4499048f982b24af2117c285045d23de20592d291e31e4497248eb82be4a3246cc26b251d235607492948d1b198c34643ab8f260eaa33ac6610ce9046601881188d13198c344420580660812103c033040d080e019820288d700d42354469806a11a2236c03508d90276017809c813300bc04c409b805e026a04fc02f013d04b6020812c82570104095412f808204ba094c041025102ce01f80b2816b00fc05a40b7807e02da115c043045508b6021822c8453010c114446f806a11ba08dc0310235120e0228482890b01142424481808a1202345c6630d15211648a8844903b245440e4897922a225a447c91511b11fb649087ec90cb248443247d191ee1f42441c8f7110520fe47b883e906b23dc41a47f991ee1fe2446c8f7111d20f6483883c9017241c4054803920e200a440c907111921b6440886c90c72204431484d91022132412c881104922de46a88b691632354458489d91aa2272411c8d51045236e47c88f090bb242c42e48ad921622b2469c90b11b521fe43f88d2910f21fc44348c190fe2302449c87f1125234646888ea90832344420483791a220da47dc8d112591f3e48787ce902b243c40a47cd921a1f3241cc90d10711cee482873a91eb240c39d48f392021cea3f6c8fb0e751b4e47a86d28fd723cc369405f8fda017a3f2c7eb00bd1f8e3f2805e8fab1f8c02f400f8faa003a3e8c7d1001d1f4e3e9800e8f9f1f3c00753f388ce1bd43ac84d901260b0c0fc867890fb21f4440892b0f650e9e3c983a6875f1e4c1d743a98f260ea21d6c79307591e7e3c6879e8f671e3c3d945c58f2217122e4c7910b9117063c885c08b871e442e145c78f22171a33bc6610ced19e63308678a4ff1bf493f53dd809a4f72997c04d265d4b0e02592c2814b03a405252ff8cd24bfa960c04d25814bc614092f0a5c31c9497052518f2a494291dc799247505e63cc8178a56b1e6c95a52a984c24aa294fc039253d4a661339298823b00e408e42438096090a122c04b0489091e02582468497012c1254493809a124a24bc04d092d12460268490891f01342474495809a12523dcc7970f711eee3cb87ba8493012c124421b8076086a91cc04b247117563cc85d48ba71e642e943c58f360f122ecc7990bb117463cc85d08baf1e642eb52538c12494a3d3c7950f4d02a601b80a8814f00dc05341f78cde07da22fc66d08bd048e01c8122823f00e408f40c7808e031a34ec66b0d3949d601c9274827f012409f40ab806e02aa090c0390241049601c81248cff19a433f46838cd21a0a34dc66b0d351a6633586988d2f19ac34b421980760862110c03b0441087601d821c843f00ec10f4473807a11ca23bc03d08ed11d601e847488f300f423c43bd8f360ef21dfc79b077d0f063cd83c087871e6c1e146818cd21a02342c6690d091ea63ca87a88f4b1e543d247a38f2a1e8a98ec79926394bf602592fc8f6b1b6436a87b48f9b1f3400753f181ba4cf29f7c7970f694cf624d933c8117022c37753ed96f60bdc59053eb892619b422d8748a7d31d2408793e2a7cf1ba4146828b0e924f962a5854d00594f8e37486e701224bb29f0d3e12266112c89253e1889a113c8ce53df8e1e1a2a9eec45909214f6e023804b05d94f66334867f0f0a09ac9de53d787761bba9eac6f704020a7a9e9c323082a4c1a9e1d3c327a301342c753cf8cde1ba410e82bea79b113489753cb8896113c89f53c98ece1da469952138726484a9bbc39326ee1e2a9e3c44d089e3d940c790d6a78b04d42d793c2a6b70094261935aa787163c2c5845b09214f067c9907d0342455a646c4c30182024263ec16503d129de9db8a7718fa17a46464f43831a06847a153bf82b605643c353bd8f061e140b38398a77716c432d53b98b5e163a909c39100e542167a79031035e455a7dbd0871f6e13f48424ffb9ff6486427e92129f830124025837e9f533f0478081951f513f367e68fb7032a3c429dbd3b70bfe17b467b53b7952a179455653b5872604cc1bc53b39f9e112c7e848738cc61c4c3b782270d151f863f08872a763160c3c353af8cc2235c42d867706721a7c1c0878490d321dc485886906c94eb642f884991f221229d5c1951c414ea623f8eeaa74f00e401d925aa74b430481581951e914e8e389876f044e14029d0c27b264548fe13d923ea73f0a943774f5d807200dc01d8f5ca403151c31285c2a3ef47dc900539d827a0762450c8f9114147de33891f6a7374e647a6819521894e660c681a11e754e5e2c08748a71f08049c75395807200dc6f98daf0342392a9c9c32d0e91444632792baa07f4ca49c64f5da07e44440d08f5c91bb0ce446e88f910bd4e4613c83cb26454e3e3ad86610dee0bdc13b83d90cee0a7c46d890b108d)) (q (ReplayFast.packedGroup 6 0x14dc29f80e50a4156de3348eeb08ea12647704131804e00840989540ab6b4adcad655b3866a080a084c13f020f04240838748ab1f12e4392958eab63224c3fe55afab4e1f5227bc6d50dc613c2277c4f70db613ba275c4eb09c21bbaad6c15d023d56ae41b888484571a1c11555a98e0619faad3c8070251569634885150921568e36e86ed09e5027e0d0809eab4303e40c6811aa54b0d2c09051158d264a9488a84908a3f224c40845198a32147aacfc409080210145f4559d81e214faacdc4e70a7d53fe03894feab3304a40068228ab2f058c0f45595861209bcac9c2710f1556460e087b8ab1f1c24a5845b982ca16e2ac6c06f0a79562e076830900e207a2ac4c0e718f9561e078853cab0b0c6c1bb4857827a215c98355838e3e090434c55818e0e1ea2096c14f01ee15d4096557f8a1e031a085c10b0e9155f60f7821caaf719342da55798232001c04c55778f021adaabac6930d6555ce07f811e86d70dac3a455718cf611d2467c7f9119d55be04080a6aadb115498d86ab08e955ae036853aaad30464a8e812aaacf11542c85135889644d240bc0fb02ea04ac4058816aacb1d141bd556389821762931d3e52a82162409c9262aac309a410e555f84d6086aaaec30f07060ce2aadc03d00e555660628426aaaf15242c555558aa61d22aa9d277121d55463c8878f1abd553e0af83490741553603d80b4a08300c401a80332081552e7738e810d0e3be22adc55b023555263f288d10d51551e2a3854319f15516aa28bdd0eba344aaa2c74f0ea22ecaaa1c87f102155069f2858aaa7f1d1c2c542d384f60b4aa9ec27f0ddd54ee0f58202aa730abc10d553787920f641ed8a32aa6b0b840718300aa670f841e783dd15b154c641288b2aa5f1f0c56554d38f36534aa96c161024954ae695927f160d54a66888ca117b6360493f8b22aa4f025c0dd54fd864653f2a92c32b0785548e2ca81170a86159aa90c0e70155547e38e823f0d3954764008808aa37037c05555198e2e1ecaa8bc85d067554561f7831d0f4a1b741e155138eba54461c1830f2a1f045c19d550d953a339c08b8bb4aa171f0c3e48d90aa131f0c6ad550787d650363aa940caa0b1f0c63154ad8dea52b2a81c31107920ea2a80c3cd07be2baaa7fc06d061153f62098287078953ee25984d8a9f31aac55d54f7822e15aaa7ac71716dd53ce461881aa9e32f1c6b18201162553be3e18cfaa9db2b2ca75c7c3156953a69f383bca9cf1c1c1f887a4914f09041bf409d914e0272a72d4dd1b25538e3df94a8a9c30e0c1878364a9bf0e3ca6154dd8f7e1f0c6b654db987a149c61a54d9882e1eeaa6bc7c718a1535638387a4a9a70c8c3a454458b265112a68c1f908c21a12a67c06d023d53263ae94c9175d533638e848d0d2d532e08b8aca8cef08043ad8676a9931d645e654c78da20ebaa62c7330f65530e18d834ea98348cc5bd54bfa8da1e92210c723084152f63b088fea9770c9412254b9871e1e1aa5bc31b071e0d32a5ac27d058152ce13e82eea96309f437754af8a8a170aa56c4670cf152ae10b8352a9531f1c6b754a79732149c5d254a5863a4f9c95a54a3876e1d22a3ac3d702e251d2a50c4b9289f1c74a27549f8e0219f2a4ec6cd0b8152263ab86fb2911526e1fe87b8a93301fc01654978ede1d946c354958e2e2ddaa49c17111950fa63ab83e8a9231be43cf547d862651f2a47c6fb07d60a7aa46c76f0ee234c2a45c22705a14ca69948362a9130f9c3cf54878cc61dbc47f53218e324c82a42c4b7096631baa41c74b0eaa3432a40c7ed122151fe3f387f6a8fb0c3c5c8547b8dda0b02a3cc5470a8a339aa3bc313075151d694183a8a8e7039c278547190c61ceaa37c265049151b636a87baa8d7089c5bd5469891200b2a33c06d0a7d0ae615c86eea86b150ca1a5465842e518e3818684a8c30f2ca2fc2790755517639286eea8b70c743a4545985024ad2a2bc16300e54f3e25d93cea8ab14bca29c6050cb1514641181b6a89f123428b544d8e92512e22b8472a8931c6c9f748a98eba23fa440c881115119d69bc8674a88f1e0c34b859308f615e2a22c69f0f05510e011832ca8831aaca1d543f822e06d2a1dc6970d361b5438f92ff2876090aa1ec8b1123550ee0f6867ea873115424754378c16502205cc28901720bba443c26704850fa61f4879e88d31654914405f88d2221c02f54358b2e15e2a19c6ff0f4550c61e3879ea85f0a1c179542d8dfe19f2a15c467282d4bee25792faa85314cc32d542782ce16eaa12c2730d65508e13986b6a84309bc1cc541f85de0bc41428246a83b15e445a88c6a8370a1c1de52e584024b92a0cc60724994d6e37a935aa3eb1dec3bb91f4a45f48bc8f954178bca4dd447854158a5e182c32c5413842e0d32a08c923118a23c2a07d2c70f3d503637d879ea81716bc3c354098e0a1e8aa03c6db0f45501629784b90a2d24062ef84b31201500e39193eea803158c45888dea7ff18343d153fd8e0a18243d153f984f64fe29fdc4c10c0e17429fcc3d70f3e4c941d553f7914223229fac7050f4948be3bc922ea7e31abc3c253df896617029e7c6050ba14f1637193eea5f71e3413d83d725f54ebe13886b2a73315149c0c4b70b814dd62b1936f915a231a9b0c5490ba14d6e2338674a68f1bcc3cf533d84f60eba998c2710d6d) (q (ReplayFast.packedGroup 6 0x1c1c6df963d2cda1dcc137954f0742380c0b381a11df2593c771855d151958f637486690cde0afc9b1963cad0759f4b32897305625a0c2278e98ad0719a43358d672d031a846b1567fa4d6216ab3ec9730ee659ee334866b0d6159e63e08c94acef008405356758a1e1242b39c6711c9959c60a2812aacdf220c406566d889a3ae2b35c04500823852523c561034a291ab34c7430b15599eb338ead8eee1de475656679d721dec77c56658f9225cab2dc6690cd62b043508abaacaf02f428e559b875a1b442e3536f84da0afa94ed36f0acd40fe08b84671be925ce4b983f30cd219bc383903f00de019ca59965d043a4a74acd964f2cb6597cb3196570c963b6ab31c64b1de9595e3349656acbf192c734565b8cd2396471f8e4d2caf19c455d564f8cd219b423a559ba53a0784acd529d80ce01bc07580f12539566e03394b32c9d40fe38383f312e6595cb2d903f2b365976334866b284a4ebcb23559ba07e566c36f87c327de2b2aacdc7830f0a1ba40f087c32cba390c21c8e4b2cbe019403593772b36593ab30c8d10fc9597e72c87850f06059c37486690cd619bc10e93bd057e0db401b8e4100e6013450686871c9d59763c2878302ce09bc18493bd0842287c5118072ac9f394431d8e56a07f5944b2749398ede10144398227207d24de49b893900e5596e4b996312a15596608b8d12acaf1c1c3d15637807258dab2ac7450cd619bc1bc837b083e0912b29ce711c060cd475c565180ce01a40f4564b82be049267fc92324860ea24b9cd6b12e633fab20d6411b7606846fe5641834a06a46cc563d9d72112474c4eb39caa3acc2248e94ac7358f40b1806703d14e5677e81932c7125ce1f987072c8225cc9ca964b0562100c745844b089e3a8cb1e8e4aac9725ccb2083f30e0e59444dc964aaca34e54334866b00de4a749d78785272a594455a564bac9659044b9939507e61ba4383964f2ca64ddc2018e4b089a3a8a9bbc16700e609bc9bb5653a72a19ac33787830f0e09cc90982450806594473c8ab3147e089c52a5651880658fab27d63d18fa1e1a9cac06700d207a49ca564b92e659041f987450cd219ac383964f05fa0bfc9d78783277a3f04b258c7d2729593e36f86e90cd20afc95f82eaac9719a433582ff242658ae9d78784a72b252c2019394a6ef09ac15f4973937225ca4f8c18302fe4bb24dcc6df0dce1d0c3358049008e01344f885910a42274cb1589b892e70fcc334866f2c9625cc9b1c26b043925ce4b9964b0e0e0fcc37486690cd60afc01b963d284a1e0c0b39363024a377c2278de6a6c70fcc5e38ab5022e33ea4b9d64b07fa59041f983c70dbe1b9c3a187450cd619bc336826f120e23e4b268783277a4ddc20f897301e2038c28e849126c5330e3ad8671067127b63d5935f198525ce1c08669242627b44c2894b12e61d6c188890f10ee217419d811713895936334866b2849592e334866b0f0a1acc3c3878500de09c463e9646ac93391c71f83351bbd591eb2196459c8e112c7215643889a113c7434ef79dd63bdc2ba8e1cac830fc4628563fac7a392c2278e8b056236bc0c781a11c5e4a7c6f9563da966565a67fc3f10dbe33fc9f78c5499ff1b7c67f93ef157133fe67f816b02e21b9c3a196310bb2351a67fc6df27de33fab1dc273073133fe3838cff0f4558e671e8efd034a06a47018dbf2c6f03fc04092ecac6b19a4335963380e21acaa59c06f01da039c94e4cff87e62f2c6b583c70e8a176cb1a8cff1c4258cca8183fd07fe52cc60b80e1276a07a267fcbcb062233fab1ac3f317960c441e3963519ff33fc21d950299ff19a46b28bcb0eb621dc42e8cff089a0ceab1ac5db07e62f2c6b583c72c6a07040df94b32c66540aa59c6df0e8a0ffc2008c1716e24ed495d94b2ac6b176c1f98bcb078e58cca8184351c8e4a7c67f8ddeac6721ec41181b519ff045c67f56318dbe4fbab17c8cd26560ea2b16c4b70b8958ae31493a88fd31fa42d256298daa1b74177562783e60cb2b12c7030cf9588e0ad8585027d588622a8474ac3f130428e561d8b0e1d22414c82910020462b0dc265048d58663498782ac2f07b410c561581d24a22b09c32905160ef2443c15d02411a5e34e88870d2d5846342826d0cf9583e38084710d0958367c5917d052e46e2b05c0e901e213c2a39c0ef28e55826024804703b5581e0c292f52c05581625d86050ba9580e0c2960107894bd63a392f4ac031bb4145828d246957fe0768c7cabfb09ac11055fb804e0872afcc3ef0f494a36331928cabef1c8498055f5a256454c2189138a5eb176426392f4abe715242c455f184165702af7c7db030a1bb41e251218cd64482af6c4bb247557ae0c29562abd309141bb55e7827a163aaf2c10d0aa5578e19183bcabc307942d6865aabbf23b442155dd8b561e1aa14c1e728515576aae830f28e1576e2d587830f0e09cc2c5925d277e0e62aecd44b08e611542c448d98f061aac3c382730cd24c3c3dc93c3277e0dbc47c88d90682513434255d7a6f22322aeac89d11bd574e1368220aba30c3c3f655cf8e1a4fbaae6c6ab0f11572e1c085930f0d572618d8748ab8f07e434255c584f20e9aae1c1ed04854c562979314ab830c7492d834d02be047aadfc2c50582082c141802cab7b0e3c95954a58f365292addd2471acd56de33695b6ab73) (ReplayFast.packedGroup 6 0x144601b80e700e5027625080d1099a01dc04e852a8a17142c28886ee94ef0f24200890e94d30fccac045f794d2324c64485f30bee31d2534cc771925145653b851514d218042fe8a6c94d31454545860318e914562f785e70bd629a2289c5130a2a1bba16cc2d905ca1bbaaa5c575025554760b0811eaa1b093c0f58206a59b09cc135867ea083547408d503f89ca14ea77cc08905b2031a779c0f100e53bbe16e82450046031a76ac07b0165245648a8f1303223c6a0ffc70703fe1e92161c2bd058603a40534ead886e10b4744444388863a242248e9c813f034c04f4443887e110c7434e6b810e4bb2729c04700c20bcc1844dd1819a3742728c1431c9f03dc0944e3d8e8a071c0e1837e9aef35dc77184a11de938de19b953a9c5b00ec01b82c29bf7034c6f9c079013137be334866f2ac137ae0aa80fd023d36e627380a69b6b00d40198e649aef12a42528eda9a071a1c75f4ce599ca068c0c88ddc99cb37bc0c68e2c9973034c06d8db498732004abc4a9f806200d46fa49ef80320184053497380fe031a294c80d025507fe54f852902ce07fc1f989730dbe1b9c3a186e90cd619b438387a3286e181c326952d13de0e6c5e783a10b6e01940359377014e01fc28e849125992f0e726818d1c6127be6b486690cda11dc82086df0dce19ac2d587810926145c61c89ef1c7e39647268e571ca22f0c72749ef829619b433585ab09261e0433484771ad218b465c8ee31cca3b8476d8ed904b6036c4f74cb98dbe1b9c336866b0b56124c28b8d690cd232e47378e691cce13ec6418cd2997319b433585ab09261e043b9814b0dbe1b9c28b950d19723bfcadb8eeb1de6096c33886a9008a036cb304cb98cd232e43388ef5190613ec7764cb99a96188c6694c398dbe1b9c28b86691c0637846fa8e011bf237dc5e1c67109f6334a294ca9f1aee14a255ec8db10f20eb24dfc89b09ad14a61f98a9f12e6592c334866d286e11dc0ff8d691d5a14a471f8e531cb239346ef86710eee1574681452987e62a7c5e78ead07361c1c4b9964b0cd219b4a1b84770f46181c6b483f1078e26fc2948bc31df23b8c2ae8a908a530684294956f1b722af46df4529831a06842948abd1c792f3e037806d07412af6334866d08ee1ddc686844f0aba36c41588e8c937f19a433684771bf6380c6f08df50eee2f0c3388d0d08762f3c2118df28a533be46fd8e37031a2f0a0ffc70712e62e6c1f98a9f02c6310c6b4862d07e21b7c37386690cda1e8ca1b860708ee592c9f78abd0a521fa428b81ff1de63b6c6fc8ee50aba15c46718ced0c4e32a23f4c66b0cda124a294c7432bb649741cd41ff8cd219b423b90410dbe4fbc37387430a2e162465c85290fd237dc733814f03fe15cc70a81c503863b346e787b109fe32ca0ffc9bf03fd1fa627d8571195114a6334866d08ee41047008eeb1cde053c02281ff0aea38740e281c31daa375c27e8c39080632ca0ffc4a718e62eac6728ca903fe14a43f44cb99bd632e4770855d1c0132e627d8571197137ae6fb855d1db132e63348b9f18d229f481f8cb8957b19a433684771dba2af46bbd64d0f05320e6378467195d2af66b48e6b0e8619a4335866d07363ab41d0925d1df2099433884932a9635da54fc9730e0e2af454f8b9b8c9e1e8a54fcb9b0e0e25cc55e8c431dde37ac1f883f30f4650dc3038a9e988719443d14b9b9bd62af44b983f107e61b7c334866d0e0e1e8ca1b87870c0e11dc6a693ef153e37ec76e844b1d260ac41568db91cd6133419a8b9d0f822e6a54fcd4d153e07040de8c43190610d47084c43886a3b5254fc6df27de3534334866d08ee1e1c6218c830ef610d454f9551038a376c2ae8e12aaa337cc2ae8eca953f1d0c5d88cf51a260e0c3128bfd24ba2a7a641c7870e86049c2c585730ef62a7e334866d08ee2a7c6748d2d176e40fc6414c439dc2380471d877b0aba2a4c67a81711885360e2df8e1a9a9b05740924c5b875206d4411887a979f554432f86690cd6316c6bc8bcf1a9a360c18881710eba1514201876724ee0ea29b1c12b26d616926f5cabd12e619a433687070f4650dc32784770f0e3a94b3d96671a1a35f42338c9c957b2af472383f326c6590c1588dab031e06847158deb296703fc0915363acba3ae43c28bc3acb62b1a55ecbc32cba25cc1f883f30cd219bc33687070ef21e8ca1b87850c0e11dc9b18125024601c407f821d089a19a471f8e4d1c4219c462d8abd02e235329b1c6690cda11dc3bc9647089a0ab471f8e4d2c9219c45e74bc3acba113472c47ef8fde078a4f7c4fb259525ce1f986690cd61c1c4b987732cca27bc9b18bc32966396435a89ef0e0e0fcc4b9966526c62f0ca598e5904e25912a59c7730cd219ac3379651296607a4038815702ba087435a96552ca63ae4b1cc38917112f0e9b189ef2cca25cc1f987070d3e2f0c7239651296631f4b334bc38cd219acb1c86a107162f0ab1cc38b17894d8eb32866b1ace27bc38383f32c7225cc3b98ead1cb25994b364ead8cd219ac558c2730d6927beb32897307e619a4383963d15623ab4b4089ee9ad319a4337936293df19ac4f7877307361f0421d8d69084658fa756c9732cca58f4558968307e619ac756952d2cda2f141c58dab034237aab36c6692d012ac6334866b15661a84558563dad0659f4b32897307e6)))) (q (q (ReplayFast.packedGroup 6 0xf0abb1c3c50dca1eea870d05921c206547b75761a38a16fc86d575f844e169aba7c75908ce5d3cbaec5452ea95d6e874913d031e3df2bacc32b0646048c1cd905eaeaf068c0d38f2aaeab12cc2e357538106029aba8c1a3034e3c62ba2c3db2e895d3eaeb8678ae9b12e496b574b81d202aaba4c6d50dc613b298ac70526295d1e1ef87d8ae8b045c82f56bbad760f0aba1c3df07b62b82b88c6ab0d31493e380867d249e19faa0dc20f0059104e209941aa7831064b8846838d56510433f868308aa1c042395085a78242140d281a91e393ad675a8b22ae83419487481951ef95cbeb978bdd070630bab9fc04d091600b2b59c3d92d655cf61328244ae771b8c2ec573981d62a32b9bd2a905d60bcc134971eae6b09c41854eb585ee2df2758ceb51d621fb2b99c71f047a07dcae9869888bb11743a457318bfe17a4647572f87160e245c7572d8a8a171ab95c049008e0762b94c34f1bd64aca22ec45d0aa5532ea658bdaae4f584435b867cae4b4bfc12257238f22151447e57218e060ab4998867ead1f19fc35b94232d1d5c7e071830aae3b03140eb524f841e493ab8dc6852c220862b8cc323082a0f1296bc72525ad5c5e143841907895c5625986d311b64cac46492808b8b1f742e2571390f221ec42488230542113c0db525b810202a2622c31d188a03fc92d955f069d311618e95c1043601c4135811f069d21ae13d8313044e0d8c168885510d52f865f0840307fe2ffa5f0cc45080e2f82b88c28725695c3e05e8518ae1b0a1411d81f6a5ef1d1c19092f70bb15c2e2e985d50aa25c26263802cae0f08fc0fb57058a9e13142e85703841607da55ec27b0e261e4c55e570198822a440b88cf2adff1c1c58056fd87b20bdc13b93d4adf7152492e55e38502578ab7cc549279d5bc63c7871704f6103c46d887911920ebc39c85c6ac8b008c13f82c2923b213448e55c586220f44ae255778cc6591288ac267222953a63cd94e880bf126402f4e5380ca394a9f3c79b27cd4fae02693eaa57b12cc95e535181f64d42096c49d0259322603d8c88826301a4098547584e655daa15c5ef28e9505e2a29416a45f1d64a1551f5a3ea48baad9c3132de14d0e024934299270344649556181a2558263bc4a518ed552e0a4954a9c6f093c71b4eef81c63bba115c2550455096612c95b2855f03a4157561784d6585ab4ec2672d395bde3299648aa77093ca9d4dfb831e37ea952c15f254956161c79584a51b1c4494655078c02541aa9cc2692a713d0e3b38f42921b050c486490b8ece242a483c263120d23de3c988f691d700e447548d584de2352295c07f0a55570e13095c2adeb0574ab9497381be25ca954c03b25515bce39280c505e55bc613c840d074d5bbe20b95e2ad8b0c84b6256ed8342417ab75c6270b895ba699683acadcf49a43d956e5985231842058b7aa66b09bc99a42af84d20abc18556e384e21ae22d3c8fd10ce0d8a2d1c15f2cc101762d1805d0b4d56ae07580aa9df3129433880a725121324147846f2b563be2b61c3c92d855b8602081490fcd3be612a867103d60812045c0e3018e3be404556df8d261242b6ec6db0a395b6e2d5858e8ab703e40a781990ab55b660748a8cadaf03bc0f456d581d6139cab756cb8ca65b2ab69c1612d46047ab68c01f08e55b3e13896cd81e20c2a556c5e1154a2a2c2f98aacad9703bc63e4ef384e23bca047c08f011a1bbab64c0ef0a7d5b1e348850d09215b1618f802cad870c4453b967f06754d0e0ab9342a8b71e6ca2d56c1863e0c8498256bf895e134aa40c3e9061e52029d8c58f27621622178c66d0cd61d0c248858885d30bc437282e8ad7b1aacac156bb8dba1ea2277c4ef09d9083610681f6a8370c8ca0d410382ba047cab981030bad5ae61e983a8952b039c546c0812511178654685dd0bc6178454a4cef954a33bcb5bc6011a89580e3a39602ad6b0a0c0485225a00e48a427e922489df1c2494484eead6708048ba4e4f81ee393ab58c1c10ba92a36b588ab70bce2a32b58c5ef0bd233f2b57d311117a16a2953c51926365a44953871d0a395ab62df8a98ad57123cadb8492813701dc04d56a980e201bc0f4409b8196026ab53c47308ea1c0433f56a583d608a2b51c01b002605840394c9380f6324a3f7c7ef013520b6988882d03c536e60758db8ad43059cb4042c58c9e0aee0b285ba821b0aec36e82c482170434085566f899a46ca236c51f090904b62ae8453025a59bc236569f82ca1442452c8a50a595a763498246905320a40f1568d832a5a32b4dc2192c4a0872b4cc4e9014d5a5e0b387810b6d5a5607380a6ad27039c944569188aa11cab47c26706ed5a3603c809aa6a305149a8812aa08309cc0394e4f82864104727568b8db61482b44c0cb01695a1e03f80df014d5a16229857709010da61b48748ad0709b494b568184e60e82b3ec0ff2a3959ee009801b00e559b60f7832caccb004400c8072acc34adc08f565b86861d2261cd34d1871595603685baaca301b4037836906820e62b24c0ef0a71591647e88e10d1d590e95b8120ac7f13a4239405f808a114c02f563da46209f4a7f561786860872aedc53326d156de38e8698ab43052cad0557986924a7a041c083010a1bbaab0c4ff016955461309616992713f405a4c89859602ca63bc4530d0e120a295c0df2511) (ReplayFast.packedGroup 6 0x32446288c150a86165c04b83892faa36dcbb48eaab0e71f04c238d6eb0e31f04a5f8beb307a0fbcc388c150eca0e245898d6f0f724fbca01944918a261845b78d6707fa1c344355871b05a1b7c9f78d6eb0df06140bc5543aa8618aa5f1c40708062f8a97cc6630e224be2a0dd825283561b61a28748a7bb4f742c8548b84ee0bdca45586ba78a4d82c34c7c11571619e3e08b16b0cb1ce42b5583f923e210a6b2c7c1192a359455c927f179552fe3e094beb06315243cc858b03966056c0a923aaed35da4055582d8f321524ae457a7807600e41a954bf9ade60f4933c7b50f492fae3e0926694df610c3a78b9717d660c45374a35946a0f841ef8ab6a4cf35bcc1f9267307a2c561f7841d297d23be3318713044e23ba51acb1507c628d2933c7c12f4d1f3610a820f04890c6620f9266862f0c6418b87cd105e080abd3cd6f18a25e9cc32983d30860fccc165865b07a31443d287070daa49f43a787932eb230545898d431ac61d9418993910a8a198493b58639626618617b8b6eb0bf0614b8b585d844e1a3a9ccc62727315276462949caf1f0f343a7854502e25e3ac1dc793248660eac2dc1710bd2232ac2cc66929a5615e3049360a567107c9595855a4d24e02c21d84330a71f046b74b3b88122ceac28c1d903aa021c063584f8f821f146ba56b78bc25adc556584d92e6074ac25c40308022dc2c24c26306015f662c5858f0e7e1d0c2a6854b009a5f62c21d8430f8a4ff46b6584788461ee2c21d843307f60fc3a78bc71a86314455a83db0f221514c228c152a22216cae886632892359ac22c4170f715e9e5e38d432f4e2ad2c21c7c5307e35b462898418e0a57e2c1fd83f0e9e350c60a8ab50a8a05c41e6978f8bd25e3ac1fc4211a862ad45b78171079a17a4be5887b0fba5fd49878cceb07b1f146b6580db01a0f12bb1c41d030a5d8ac1dd80711f95f66bec86eeb073116c24757ab897213c2bacc4230f755bbe1f882812dde5d641cd9838af4f0f342f481710a8a1d3c18897ab2f4d60e682f94b30785578e1f895e2af1f1e4c3b283ff06265e3cbe3579f811e5e7ac1bc1ad1e6960d6bb495968d2f5cfc34b5459883a5162c19c42310e960c63b2982f861e51c4a88582d9922350c5898c51156a17fc0b897a311922334424882526565f222bdc1270af560ae42688ccb0532c643508b1aaddf0a04b7755d18eca5742c11c5dd304552c638381ff2961609e37f8684b04b00f401d8684a837506cbc25639871658e2c11c619273148be2a2922ea73b108c9ce57918a865e42414c18d105160860f682beb03f198c38884b711b504ee09d854d021d52f633194bcb03b0c8c20a971903023f040be92ec905b01349f2961d021d168613b82f70541167e2cf85a11059606e57a82f7168d60662fe85e7191d605eb5e8d80b02b4bdcc09c6e70e915fde18987552fed604620a9606b01f0614b02580d85020fea97bc31f25ed602eb628748b0131d543c685432f29601e3678737074d5fde2a197f6b00b16acaab5803871e1e228d4d7cd235111ae338846ab003179ca57572d8bce5cb2bffc1951ead5ff623396beaff71c9428e57f9830a5c62251c4a32d5d5d36297974c87830a1c20c83c0a5f71be438c92faafef1dc493d57f582e25e2abd6d26b118615140b897acafe7012c026869cafe31bb415f57ef845220fe41f880cafdb07e40fb578b8a8a5e2abf5c27705415fa60b594fcaf9b5f348e147ef83da091203cc07901a6063c3f757e7886211248ab57e581f20462414c0f9029620a2bf1c031006a15aa340c7010d015f860dc833d10ba207abcac6632f295e6621981b4aeb75cbc1cd979920ca05ac6a6812502465d6c0369676afbf4adc091570d864a5c32beec4c10ba94e4e014802b27255f6e4588860afb30a24142802cafaf130496b57d58f260c4c9c8877124ed5f4e11d9584afa305c4be5568f863621d4983834704825a3c35857cf883e229abe6c433225d5f2e200827b07555e9e1c597a6af930f3413c82a1079a025ca308437036d5f1e1ff9476af8b119c6c255d5abaa5edabe1c3cd080209ecbde57c18ac65efe45888f4af7b05c4bd197bba65a0eaabdcc5490e915ede2f294faaf6b16b40b457b3827a0752238c02b08e25c6abd8c32700595ebe46292432f5b171c36883aaaf57566c42d57a98e4a130437757a78622543abd2c08103155e8e0b8975ca0db45140d0906cab37230c935959aaf4314ac176836d05dd5e7e085818aaf3b01c435c579bac0a5c1493654f3aeba53cc0dc56e9add25d72874c18d21d15e3ebc788770b8e1b3447f5799a1d252cc8325797842e5e0c01282c2af2b1db447f47d3906e1f4a489d605279e060c0bf8912ae070c7cb8157938e361a62bc8c5970acd5e3e3c988c7119a23fc99586cf075d5d762f2975caf1b15142f4978b896e171ab81c27f2e055d9e25c9766af130a1411e81f6af0f00ec01b810caf0b11cc3424a39879a0f2c51c578388e65192bc0c52f09e712e4279574f8bca5d3abafc6632ebd0a8604b86fd05415dfe27f91c4aefb414486d81951ed15dee8398f8903424532bbcc6fd11b55dde1378300aeeb06b40d7914caee7057cab95771832e430abb7c281063a0fb41e1576d87da5162bb5c4b70b915da6037806d073d5d9e297851caecb580497a83c28ba7174c2ea87470dda)) (q (ReplayFast.packedGroup 6 0x1a62c0ec7c9309d5ea620e9606af1f1e54ae445a187be1682235c4a508d55dd60d0977488e31c042384a39879e28e2bafc7992f5132260678c888263018c09857238ed26292b83c799312d52b63ac94aca9631e54a5856178dd260729adc75926b556be1929706a97b07bcb0b5481a52e01cc0238518a483010cad748dd8eae520233bc6f70cee080446e49e58d423602484c7c502d905bebed979082db639c0b6816f0cce2b24a24876507120ffc1e68d890fa6500c5bd47d3862662149d046678c0e19963da87a282df05b4baf87c10eca0c4c3c98d9319422b2c3e485ff0b2e181ca198d810cea150c3d186db26c234ea0b6c7c512123564484816d0e6a63a4b91975f0e9e1e4c1c48c8b261e500c9f78cc516d252f4386827b274262bcc67416db1d25e3c48497232ebe1d3c3b283130f260e241ff983b1916219c2ff83630cea05b4a0194bc82db279418983ff0d7a1e4cc678279012e4e4443c88772e26212447f816d02de490433286670fa563a61e6978f95522426bc798e92e4615143a783130f265124a018909148163a61e385450eca0c4c3c998e90bca19d4bc78abb24fa2b22c74d78f2ebe29cab91c7c11ab65e3c56546758e9e1984be084670dea19d2a5ecaa916d2330e08b96c292134e8443b94bd158123d69fe8d5a8eff15143a786612e4623d43f689091162216c3bf8cc30ac55d7e3e2975e8d9f231c46688ff26561b3c1d6575faebe639e3e48596aebf63a4a01943731ce51246ac93cf0a821ee41fe975eb1cf51242a298e6b1d350dc3e08d92b1cf0ffcbafc74f0eca0c4c3c983892ebd639652585ff17392a8668f85e91541638e47b8b80937f148c4df58e18c2e05c4a5758df8a8a150c69058dd8dfe60921cfc06b007600e4034839f06a9636e04b8afab1b3496c05484c72475635e062926ead7f149cb5f556981ee55a2c6ac27b074d5d7e5bd975f1b11633ec678b0cb1a70f341e78aceb1a32c3c5378bc0b19f29bc5de58cd8dda62dac65cd6d0c363562c64c3c9067162e61e698b8a98f490c46294c6b18f02f407957798e2a5de29b1c14926c51f4e01987d32a196316b43851cad7305c4b5c54c7a98e1722c61c6610dea1e4c38b827b11b559161059644b18317c42fa8a72b1331e54c4c5411a8221ecac2ad8a90c4e6152c5fc8f10e2e5b9a1e8c3d115be0f4c51b43d187a20f5452458bd8b2e33eac5bc725316d62ee995892b10f61f742a386250f661b242e458b982e251dac5bc0c505d962d65868171146d62cea198bccb16305c4baac5ed2ea962bebbc88788ceb23cc3bb8674b15b12342c858ab8e2a2e92bfac5e92fe962a638a86270f65629ea0385d4b14b1c5431487b296a71c5c5a958a383961642c50c27d05d95146a28887ab13f1c7c34c45b78b6e195a5a9c71516a562762c9865aaf83198423397c0862b199c18a87ec8afb11ec2be58898a921e64c4b98890b11626e0aa813e95d32ba49f758998e4a52c2c4bc66b2f716256935890eb127180455a433b822e0f4c19d5325874e4c943cf57918e9e5e42c48c26f2559570618e835301fe5702c47c11721156236243845eb1171c546675517aa2e245aa1dc67d2d2250eac44c31f25ee122c936588787aa56cac42c22710ee4d541b14eaf8bd23abac3ec9250f65507e08b87ed30f902ee03780bb283d620e2a485d902f212ec30a57f78c020f5cbfb588182b204fac3fc6c50f6561f642d833ab0f71e4c13c9778b0af12ecc2b5779895e5de2c3cc26704910a760c292f52bdd0a4e39b8293053a236ac3bc8b10acd4ad61f792b50dba57e2a52c3ef294961d6047818ab0e7176ca195871a5520deab4ac0812d2961a61fa927c8b1b4f942c6586787a60f5456e584391fe231c2e057b1818a1c94bb4d2d70dda0bbab84c69f0d155bbe3cf86c12e593abe2a281170e9e0c440b883d31d5e171c36886cd24ee0eb2b3cc0c503b152fe37282c0a34f1d1c69384c50bb13deeb8297090ba13bbe209961304891f363e683509d5f0c443a788c7119a1f74456885d2656159c19d83ad0eea1b3c47a4eab89764d8264ac8c3295d2fae1318eee962360940394abd8cc62af22cbc7730b2e2c4464a87c117d658e4c1e8d6f178e3aac55a4beb8b2e325414097f917d53aae1ed81172ddd325662887c1192a36dea018d6e9acb59fc1d44ab9822e2ae2693c3252f613256588874f178e2dbc1c596c3022e2ad2588c59714de60f2571c1c90a312b4e38d8d6694df1c1c1f987a48b2f165cc33859715a62b8cb1c94bf07ea0f1cc21874f14de1f045e58c95182e0c3ca888117012e17fc3b2885f10b621844248865104616840dc81bb16e205ac0ee843b06ca049c20c81d494df61a42cbcb1315a62b8cb1c8773073652fc1fa83c717d6610c58885b3156a34942a185971d5e3aac53780971ef65d2ca9091a7089e44ea588c7b927de0ed4574c6e324752b8e5898ae3297e2b4c1fa8323078e2facc21874f15d22c44c2f96790bfe1f045e58d2716e2045c2a185970b42159c458884a962361a4574d4bf15a661141fa4ae3a97e2b4c1fa984530ce2faca5f8ad307ea61142a4985930863592569d4bf078e1d3c3e09871307a0fbcc398db715d22b8c58b8b050eca0e241ff83130a8660ec4338363280651245698227162136dea5f983d0e9e61c41f798730ee616ccc218ab51a4a) (q (ReplayFast.packedGroup 6 0xfc43d445b78b6e3644c9693fd325d64c61928748a80f501c9b0592d993a64c40c18ac72e0a3434c968d8f28661e8c23b8707015217fca1987a31afa1c1c23394c5163d64c62db8d91314e64be3df8d8eb25b16dcc934fa78bfe025c0548fa6a32b0ddc0e5837a8bab0f341d445b7a78a199c6c7970526c217546868d37261e1ee49f7944919b21c8c6c3849716f211fc0e084230b6e309c5638071044e18041249194b2571eacbfd53f7896e63ac9fb8506b25306847c059278f7e3642a63ca151426611cbd48c2718be500c9d08b78875f18942a398bb298e0ebc49199258d961ecac76c91111865d52bfdc7b91b215dae2a3976aae0f12e4bfd51a7b1da5c1c91d84c7234d1f4e9c5844b0fa54b6e3b692dab0171e6437384c73015604e3cc98130bb160563cc85493029648e25798c3124d64863b387b2b23f1dbc3e948a98a8a22a2c8ec66b091a1c74c5687490d3a04f408396268d83130c060852089b71cd4394872f0e6e49ea26ac4db0d821352c8dc66b0cd21ad23f5c6610dea12bc3f544598d3a1164247538b88164e84113938b05a16466ae1824304ca0d32c8bc26d04356456194828b078923be13b82f711dd4b6e38892dab227131422f56eb896e5baac88c75d022e0cf2a92c12329665492c87c6030df20fa2a55c3ed2ede0c74a55977328256436040802cb2171c5c20487b2af731e64bdc487d8e721cc4207887d2679623e2f4988e9ae716746b985951a7d64260ea9907810e0762c69d8d314ce0f8c6325905807600e41a856578a62595a9aed35f26b9640e13c97bcb203179c1eb97acb1ff185c30e8cc8b1fb30a44848c60ae775cec3dd58fb8bf62ab21ddc3bb2c011a263898688b1cf1984c7358f98c0a12ecc7c84f50a6a2a32c7cc4bb0c0a13b2c7bc09309ed50d63b19434b1eb31940b68c30b093038c16e9848b1e71c7424698ad03921482836d06d1f0563b690092ce8afb049c2be459d8b3a165ac73c6f72641639625798c2b14b1c5c5ad58778e3e2dea63dc0e92add29d653a8a930c0631eaa62c0971f2d17c62f88543298957562a284670bca15aa8fbd1f722f553162ca856291b71e3c38a84af11b621e449394c5074d4b5623395d5295949de3c7831324ee4b5297dc60325f55da6078853a94eb17f43008a74aeb74c3c66c56998626521aae8c5fd26b64dcc3cf54698e3a08fc28e8517018251a2accc4870b21557631296e712054af647895d729594a762498516a4e703b41854eb18bda3ac292fc4c131ad3ac637e809725793a7e3ae925e9d3717bcc754e45818a124c9374e29b046045c2a2929c920b0a14baf4857827a1c94062841f063207647148857047608d472295410b1602343a382ef120a0de2722c16500e5215e20f8857260e5bcc24382891a4d38a6062872501de03b4bb44da98046009c0c54d71901620f4acc4c4b80ee02ca53cc749021617340c548f3a4ea07523bfc7bf15911d96c0e8d710f7e35ca3a7c2b12db119de25986fd012e135c25094fa823b057408e46759e9606bc816416fa6b6119caea407980f22f6a080c0970dfa49ca03cc30f0aaa01e41e3874f06ae1dcc1cd8389312e1d943e4859702de1dfc33a94330202299c55f83f10cee28ea080c3c72a1e216c47981010a8a17a47584101878e36a433b8a7907e204046254da99a9e5be46974a7996165be458748f3822e0f1cbad85ff186e32641f8867715e919d618783c70c16181c565950f10b6356c3c885450cea1fb46a68125024652cc7148e4500da00840c780a71b511dfec4b80790aaa1f242cb830f078e1d3c1c4876506ae1a7c3bb877f0bb61e8430586071d363a7c53c8aaf0f2215144798abf25c650ec0fc8ac50cc6557274fc1172a1e218445885670ada15142308c8f285a119c6a74e9b94ce313c08b950f0a8a37a6c3b88608eff625c03c85550efe0fc4631477f96461554a19877700f205bc3e48597061e0f1c1c48765159634ec6c0927f19425be46ad87910bd21dfa47acf77159505be1878079078e1d3c1c488f51596045c0b7950e91eb155456585e90bfe23d465046758a8a1e4408b8f771bd251c22aac7c51b250406b7c8c4e80f301e43a783570ee60e6c1c498970f8a31945ef830f159e0f6c08b8f771d3e3a6c82f885b024652cc08095d1078615142a186ed1ac21f6c6a04079b12e15545ca807909920d5c3b9839b0712292c33a830d29ce2b84c7783df314919d62aa80791496625c5ca83570ee60e6c1c487650cea0f7ca738ae08ceb1324c728a4b23c63a7cb4c85970c0e49f45e08bd10a8a19d2b4cc7730b3a07848f082c522653dde1ed950e8aab0c3c03c84c90e9e0d5c3b9839b071249f456583db022e3a7c74d950f20be216ca968d4d024a048ca5995d123c244cc036802121ca15540c78479014e3dda479c6610a8a1e44479937929ce52b41008a3a80f301e43e4859724a229e203cc3570ee60e6cc798079173a4944c7340798e9e0e241ed830f022e478c74f905f1d36543ca968d4d024a048ca59885b23c244cc036814100424394ae8859d00f21554c76969923b963ce2fa859724a23282c78c3ef0f4d63be054925b051a0f0ac76cf7503223d2aa2ec28728b963ae2a38623270163a60b59716ac5b05c42f186192c5953ee2f694fab14b025c7ba58978f82242468858858966236ac27d2e32aa2) (ReplayFast.packedGroup 6 0x61490b44ad80f23442232c46509821f6a232c54908ca0614256862113ea27dc90b44ad830a15244dd89bd242d11963d8846489171f04509446589165be43c785491432286c5648d0f030a1f6cab1981108ca5d9425684c719b630a420c83c70e2a1dac2fe83ed17b21d7418783832a22216c43283650f82049cc028a128bfb2dec64f8ac9164202a418193ed012e168437e82771b4a577a245c60730dd119650d829c88c701240268590884326f44dd802c873b088cbf642d18d3e4d6c6c04275812e3282112c0b1015e06143df8d371446287c20a84192eca30ac5be94e3301e32846888acb0eaa1be41e386030f3e246448b884910ba168459183ed17b60c3c1c18f7682271ec483e40b1816202bc63187bf18c102c64d680af18c602c43039705022631243148c3d2fba31040c1822514d209d462c839d08ee1c14168439d95d6298c98a8c3524b60e1e2ff846729890b4623b96210a5e5e04295851884eb181c53493fb0aa25c1437f941b31f214bcbc0852b254d08965318c41172252cc08b94331882316423a9315186a17fc2339080822702c4303940681633144a8280af8f7210749878c3d04ea314430e8c4905a23184c2b8a63186a14dc0f08527278a10746249857186a298c2a489ad135626a44d38425167a108c5f283fd0f3248ec4f881c102fe060c0e681cb193a31047eb858b212e5a4405780b12cfa456c819846708c6119408b8113022a243462c8b911012203437f868528361f3c98887490686122c112838725090b463dc841d29ae09d63dc841d0cce3184168960504ea2ba462442758f7210743c68425167a512462e83fd08462f9461a86f9261e30f425788ef15d6089c3b786630e3226b44d492db11c223a444b888f0fae0e744368275271a2e4497b981327de153c36a9783188231643aa85fd28624fca168c7b9083a109459e842317ca512462e82270ede198c3338c610f1a4c3c61e8719135a26a41fe879913e207040bf81830396298c1f1936711c223a43eb87df10da4df49c68aeb17224e2c2b7847f0f8a108462087550c02150c3cf88fd0d861be4379830d05a230d462c8a79089e493ca32956d22c14e2e62498051b214d9e5f2876f25b61a3c624847b19394b7e2488590a5bb168459052b1b17a284a90bd2f5302547f697687990e92153caf8802c9f271f245094d918f8a284a6abc1852ec61d1cb9d4d3798c6288c50f96068a134ac429d85090ddd336638c831307fe1dc411392db11c223a492187df10da4e8496f92dc98bf191c90b4421a6ce317c2108d570d76507c20e8d910c42187c69b924919b128568fe8f93035a41f2509d36718be10846ab8a1514265ea49c5541fa6ce317c21081851aad4fe61ea809728a22b1a9c5d50b0d754d9e35d8b1f2a15361e31684f90c3a149c29b92289a1b48ec37187ba993b1524c514c278a921304c794b7987fe487258fc4211aae611ca019449184e2de46c39497193a531c53b9391079e2c7a64ec40b044e1c4c189887910ee21549aa92dd08960d8a5ebc3112d712b1e1ea945e88431aeca8586bb17ae2b1ca4d936716f210846138c9d18be05c4c5c887b0fba343264ecc9d26cf4d9c9848c5e9a1b1aec56385e31a194d9e35d8ac70bc605c41e697cb10f61f74686d4af1a193a865e795969b1f4d9c96d4bd78c325d6a58fcbd7163e29bc6c74c9d88362de23e9c30f0eba0e0c2d346d38e264e2a35dcd6b07cb0f9456345b78ed262ea1f2c3e518be16dc6ab8171079a1aec3df8d8f0da621ec3ee88230fa617a468647d38b6e355c0b896eb19b21f4c64e97a31a191f4e30587052f02024c0db81dd28291b4e201950328c22f5c5378b1e8d773644bfd83e518be16dc6ab842516f21b4c64e86bb286e363a35dc42516f205c42118c2704f60ff41e685ef290651249fc8d87292e1aec3e946d38b6e355cbe18d0c87cb0f9420a992b1b221b4c58f95e3325d1b4e3698b7907ca1054c958d91081216dc6ab8ea119b2189c14782f706064712750cac71d420f94b8c8281163e0a3420a99150da62de4c958d910b6e355c50a8a130606102417b91c52ec218948e18d372f66193c9314ea187ca1054c958d91325e1b4c5bc83e5082a64ac6c884092bc62c7c18183df05ee46bc1f78bd71a1a52cc08b90508da70f94a7e8ac702d6104c1e38415325636442db8d57142a284c3df8d8f2bc60fbc58f8bd70da633643138ea1119a209468694b30bd2045c0dc8097193a182cc474ea18b6e355cbc68d0c8da753f40be8287082a4b84b79823b046a4c1418580f125ad0f9636983e5280636421f2d92f0da610645638c270ed616dc6ab92b529ce2f5c58f830f07ca0e6c20383831d4234346bec7910a8a1d74a0f46d3b24e1efc6c78b79184e104438b876b0b6e355c3c886d30bb6182c6868c9d158e1514a0884b330aa189466c8d371afa2c7c18182f704ee1bf447785a1012e361c421871d091a23b436080a91b4935f65638d0d184e29bc1f8828117ae0e6ca9283832e891b4e5bc94331afa50dc64e86d3325a2c7a369c6f50b6e355c25986610f2209dc369884d0b422b1ac99c75d1eed649e6c8841d2ff50fae37d83eb0f3d16de50a8a130b6e181c6c799332f52649ac99c5b7158e181c6c78c5f07ae1efc2db86071b1e181464e86f92906176c3cf891124d6531c6c8592d8e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x44e20a87b902264f4c9868265064657bc09e88a70742058c0b3815f0d1a07ec77783c7108a24cc3e087c31ad524ce0b588e917ba35ac6af8acd1a26045c2f181e1206a06d431c8c95103523a63e48d6e908b059c0b195e1108a0764287858e914f044c20a87b9114e0c8c7e094a510a31d9431686bb0f8215523b2c7650f8660743e38d94851b0a340c0971883f7229c19184151f824c349e9813d02ce1a340c0817d03f521160b393c2903b03b4bbb468d882a4c340af8167114e4f4c13283231f8204f41e2894902760a340fd4597b1f6178455685f519ed16362cb8d6a83f708fcb9f858c8227229cb0b93d3082a4c3413283232bde04f43cd93b52b7a07ec34695e32c86207409e95bd0f7e1f0c4998ab71a8a2f24b5b860f022e044cc47481d8d1a1054af181fb114e0c8c9da930d27a620743df87c319f9207613289328d1b10549e9930d04ca04f4ade881d0d1a0c8c7e088a72c2e534c2a593e72e3206042a6802d047e08ec9da89332aa207ec11185db060650cc4aa47df908a2142346c68d103a105498683232bde3f049e9822304ca229cb0b81fb027a56f4aa893b512661e6ca6993e72e32152c0c0854d005a08ec11f894b0f426114306895725c61a1434f84df0dde1c34add8f4311d21f7c3e1893716262dbc3d8937c92af0c0c4aac7c3126e2c4ca7887b130c245da4a5d433027a56f43e189370f6253c48bf49379626359c5b78767247920763468415027a56f41fd468d914e0c8c20a8fc129d107eec228d1127a610549868265114e0c8c9da8933126e6114b0b813d2b7a57bc3cd81fb2bc6590c5ef8d611aea183c2f08acf022e078483e90370872565c076905883f707ec9e98415261a09944538323276a24ccc22895483f7257c4ab83d927a6105409e95bd2aa24c3413288a706464ed44998937308a585c3b982231f8257bc2b7879b1b26590c9f394d32e32152c2a6816b030200b411d823f06063ad44ae803303f6360497186ff28661a1434f94750bb6183427184df2ab61bbc064870d0e4e579c05e847b03b2077434689fd1296402c82b9055094e0524b57468da48e54bc346811711c220740da495f92ae4f4c20a813d2b7a55449868265114e0c8c9da8933308a585c7e0879b04024f9ca6997190a9615340c0802d04760c0c75a895dac8640f44a581172a5d255e20a813d2b7a61145ed495595c22c5a4a5cab917952526b8b991504890efec0683be928700ac11f8490927f1b54b6e4937a7a610549868265114e0c8c9da89330f7252a2499c13d2db616ac92e854b0f064a5ca1496de914f28a4a0188a70f7e287a453ca290826500c9e98415261a0994453806907420fbc5128a2c914f252451494031a6e05ac034806727a61054986826506463f0409e95bd114e25544ab89371286578c58887c3126625344a582010dee50dcba7893e914f105498683231f824f4c1328a29280604f4ade895d114e005cb6d849125c2019c50c95e306152576033959713f22614af18b11130625744b687c312bd26164c687c31309260e50387c313d5257601c803b04023d744c189cd13f607844ae4983807200ec3e1843b138a257608b9028929328a4209940327a61054986826506463f04af7894913d21efc4f395e307de25744c18b1113be26c43e189da9363270ca1b927f13612c4603480670dfe2c426f2c5f51c5128a620a930d002a4f4c13282450f6e3794191806907425e9c1f78a2514521f145164a258f821efc512508186120afa7bbc7030d5619fa6f2c415261a019c09e801527a609941228de5002a4f4c20a930d04ca0914033813d21021a4c7bb5081a7a610549868265027a019c00a82451eee1e04af34f77a99a61426f2d5972db616acb0c4d3780ce00549e98415261a0994191813d2e2e0f1412281d50dda34dcacb4da585ee25d269bc1d500ce00440ed80c7091a513c329858e95c32b843e48b2495c34f4c20a813d2b7a5544570896d2c2e0c8caf78b0f261a0e041118fc129a64f9ca748a3b0a825c641e381e10bc62c0c0b581810eba045c9f281b52b5e5c34410881f163a2b5c47288ad10ba1c4c2b38f770b261cccb848782993b545c3cf49d78622231c466885d2656632421a83a693570d241cc48ef8a3219343d188978daa5a2a447c52f0a3121b62a484628e431c8425c85208faf1c6cbf944598e3e090422c94b08c3f5c14936970a8ba7151c47088e7118a22dcc7586410af1131e01d968288cb119430f86251a851196692861b1a35089613b932681631dac203938c815f1e6405780b1044a119426385d31a72286450d87690c3e18a46b68cdb030a603cb0398110982558cbee97652c020ff420c8c290a821d0c68785db078e2dec56487d707da2f643ae8117061e0e0ca88885b10c2219445883650fb715cc2b347d78e2e327c59085a11086213c9be87c10446089c5098d890e3a1bbcb88870a8ba71f5c0c285d30c0e1f6c30f89d713b25d923edc9f513ee5d923ebc78f0f320f1c1f883ef0bfa06143eb87690c3e18a44fa89f7156a2c4c5e38cfb199e4bd4b03875d022e150cab1985f082a1d0c1819861182a5f7c6f2982e8faf1f0c69245fd8c0e0614c5344c79b26288c50f8acb030a581cbb28415083234441e383f107de30ac5be8b2317b61d74a88885f109216849fe8ca088cb15242328a23143e) (ReplayFast.packedGroup 6 0x36340ff8b1d05ee1bdc14f81f91559214e33583390cde0b1c1258559084e39e411389fb13f1156605d86e90e8a19a433589e90ab20f0c1e38853044e35ec5628a0f03fe0ac4bb78d8d17aa1d4c379830f070638ac6d5819d032a3272471c3830402397a429c66b0cde0ce4163824b017639d41c183890e8a1ba42ac83c314222b145668a4b0e260fb451d937d10a6238c439869f0f092846335866f06720b1c12585591c4a02ec73a87450dd20f0c4f48a0f05625dbc6d1972f032a378ca968786941f27a416383028ab319ac3378339058e092c05d85591cea39e41da81c11cee10fc7204559858e0ce43358559044e283c74949e9858e0ce43358a110ab2089c5078e9301761ba43a283c517fe3a1c1af89e91c152ffe3a286e9078a19ac11380bb05960bdc58e976f17aa0e0c6e58a25838e591a508c66b0cde0ce4163824b1ce619ac3378339058e092c05d844b1ce927ee33586691af609ec18986e70e861d4c37993250bb6174419c866b1aaa179c5ff49f998ba089c59f49e5b1ea3452435c76f0e26102c43540bbac9e02ea4d8c6690cd6284c4f28d8a895712942558edc93573994a868e7a92f719ac337961a8d77124476c46739db219c47334559933a2844113897a877b4ef41cd40bbac9a0ce436f86e70e8a1cf4334866b0cde02ec9438d69068e0d2c135821b03fe15546ee87830b5634449f585591dc63b247018eed0ac23bf4326864f1dea396477f8517077915663358d8b0ab2340c73b455995960f8c6c943bd834613ec54342bd84de5b320b6c3492c9502eeb2686e70cd21b5c15e80bb04de287c51183bd0ab23b244d8878302da4da43ce8d112c16342a2acc6691b02288c50f866b1b160ce433782470dce1d1439e86d7156e1a843438a130f064da42d580f101d2582c9f589fb19410ef66b786691b0202ecb268f930f06059c95d952f03c223d20b6d64d0f060ce405d826f277a0af437387430dae39c476488d50692380c0b6864d0f463bf427a85d1276e329a0b6cdbf1dc61e0c2d583390dce197c33486d709e23bd42668bef194e326463f8c872bf227e433985592faa30da05dd64d06721b5c05d878307361554a8595f90f3a30ac35d8c6302da344205dc3bd2c9a289475a844f057a0ce437387430cd21b5c50f8d8111ea02ec6c994e30c9e194c27685d11a22342cc0c89c28177059c37486df27b61d0c3a2873d0dae19ac3d287a30c9e565c03780e701c202ec0e081c513564fa2512c669144928a632687a2877b593433481ff0aaa1e0c1de8a259d322b846c043bd82ce07fc2aa86e90dae0afcb2683810cd2113c5118d811b26538c2d58d111a76150c1de8bdb072a144447aca291cb10ef60ff8d930f1a19a46c08753067230ac3358d8b0ede197c187873b10c623d215ed64d06721ba43a286d7078e1e94735835307364ef413782bd144a0ef41e181c11d7311142238e429d2705f47494e6b9cd6019401c86d7078e1e94374874531a60f0c07f8e9383024bb2512c3c72a662892735c339078e1d140af83990dae1e9437498d32b820f0a72ec3e31595342e6c08d93194233f63ac8cfc93d727ac74949579b02255c5ed4bff9a16089c5ff4e3f889e3932714c0ed2b2d25e619c86e90e8a19bc3368979167225ec1ff8b3f25d20f126eed4e31b2536165f78c7f194a242461b4bcb979635d60d0818f1bb93516138991a938b19a433789c49a6f36c42678eda99fb1bccae84cf78f8a2c9264ac26704892f2e9d58dde964f3adc2268e56944b19a45938bdf18ca0f2c5128e6097933a1c72f82971b552c46c878b4695c339743388e8c957319ac336858509252ade72d86711cf52ab66f58350945b1d14335866f06f2241cab24a29ace638fa512cd8504022c9a4fec0c10a3927ee7728ed9099a36ca4fcc1ff286e2c0c2338af493d7379c2ae8e8c93d30714b2349e78cd219ac4aa49df8cd619b424849db9d72112c74c444388863924723843d1c852736334866f055a2716134821a92af08045914339943e0ce4b0b8c6286730ce44ab89858cd236043358d8b0dae1e1450986a12cce3ae42aa87a3089a3e4c72c864f1add255e19c87452cba255c4c1c377038a0dea19cc95f0cd236043358d8b138a0ce44c28bda867327144c182f50702257c3348d810e860ce459181ff1b262b2c4e68ec30bf6180c2f78d6f19424f3c6ad49cd8cd236040ff8d930de60cbc188875b0702257c2ed8937193927164c182f50702257c1d186691b0226c41c78bdb138a0ce6188875b04f208049ea93ad0671270e73686711dbd26c646a826f0cd236043358d8b0d62284caa786a11c0615546df81ff061603b472c81a11595260e1d186691b0219ac6c5898313861ac450986a11361270e4c183a3071e0fd41d189c2936319a46c089b11ad22f6c7388201138b2c8c4e1c1ff07ed26c674c86df0dd20e3c1a38e710aaa07fc5918eb5052e5e846df45558aaa284a4c1c95f0cd236043358d8b130626161c78a130d421ac4764495f87960f3c4af49838cd2360437486d71ad22f6c15e83c927062c8a4afcb2303fe364a4aec1051cd5255e334866b04ce1aca4aac06f0d65252e3e08d6a92933e4c5894937a9963442499cacd2cb22f72453c8a70c96192491348a7a2d6191c8b3484597ba2f443508bd48d1b2f7c56781171a2907ee82d87b120a1)) (q (ReplayFast.packedGroup 6 0x10c334866f04b200e40aa84ab107a1a8c2268e4d01da0574090838d10de21c441c8229000a07ac9888e6504d254e46d880cb1b9a011c03946a382a2051c7268e130dbe3b849f780bb0f62266a255c15504b200e412980430dce1ba4334866f06be0d6c7098ecb009203f497689db039e072c0488e4d1b9a38c4a9c8151087a3b546da947e82ab09641c082230cd219ac41e81551c2655941af849f1dc61e1460e86a31845127e334866b275d055601c804902aa0be47718d451de61e1c55c8edb09363b6221ec0cd0853073c6e6425984b2113472642f98956127c55c8ed884b30e0417c89db04b10be63a289cd069e37ba12ccdf5029a2a7c1298223008639940f58335045220ec41c883110de26ac1c6825905f21f543528ee282430cbc6f78e65066a37d40f592750242384c07a835f028e263441f812885f31dcc6a2425984a610f473281eb08963a3422682591c9a20e44c689b10451096641782f910de10f4732805704a6113472682591b9a032c6d884292c2a00844ed838d065e0cd44438df493b70d7c4d8c35b1c26266e0e28eca88530a3c158953b06623af212cc44d1c9a20bc21e8e6503d61ba43a2804708520a3c0ff953b04b20cbc1988df51d7a279c1fb81c7078910a6023882f05f221bc21e8e6500ae094c374874513363b2c1ad8429071a3af419783351bea279c1e283f493370b84181497985620c0a17cc2f9087b25e474680cf01aa10f46e68db11d7a0adc2954979939a110475e42f987163994a9d82f9107a3a32475c07f2c2920f63b986692dc61de4771483380fe029223ec9cd138a3af414781a7013100366e680cb012600fc006896f1336072c0e08e131dc2393407b81451bea202c3fb883d08fa25e473d480b80ee19ac33696890d7713e428186ba88fb00bc419847d11d63a9223ec80b0e8a1cf4335825306be08b43f3812f0ade11f44ced3eb1db1266e07a8e3101f203ec6fa8e13007201249f148ebaaf23af4475929f1cca0cbc14d953a931b094c1af822892f325bc07a80930cd619bc025824712f6255c0358ea51d1a4f8c0e084491c9925be765896d8dbe257e77087bb11c71ec405d4853880e2cba167c66b0cde0b1c167824b1cf50d6606680d91b910ce63508a1285f7382c07e8de68177214c17d840501760bec1fe8978817702ec17d83fd06721b7c374835913f60baa1acca0f0177214c17d80bb07fe257a05dc1ff05f60ff405d87450cd219bc95a821f06b2238c4c683d892bf0bec21a885305f60ff405d83390dbe1ba4202843b08722cfc7238e8712ae0bcc73a81c306c238321acc85305f610141ac48e38dd21d1417d83fd078a214c05d895f11c625bc4b68e9292bf19a450383d890a7257c50782fb07fa1b7c374833912be255c4298b3905e619a460f80bb0e8a07fc57389c5133a397c100843b171e391c1a88a5b0a5605744cd8daa933b10d417d499b812e4aeca1b8bee92bf0bec1fe80bb06721b7c374885316720bac4af87851362276a429c3391336267417d83fd0dd21d14acf8e9307890bee19c8c2b05f6214c507c0bb0aaa27e6334866b2c55255e335866f04c6091a1ecca1100961b7c37484192676284217dc85301760ce436f86e905f627e41ec8a0f12ad27e6429869f13f12636c82898c94233a4c3a29716941f0ce44fdc95f13f302ec3c2855493cf00e4337866d010e03fc0164985876a0fda42cc6f31b010f6636f86e905d6257c76b42fb85f619ac337833904960f6442c844b1d1639cc0e2835f1c15216605d964687b302ec75a8e8686b32b5c3348b75017619bc10f88e316590bee4c2835910a62e043348b750de61d4c335866f0672092c1ec83c701760a3c1f68a43165a0c3c1c18ea31d0e39d41da82511c56279c72381c71b96033c644885905f5279e0c9818d1939261619c80bb084e3a8c2258e8a90a70f6419c81ff10a60fbc4c284271d6a0c0c7454985930a02ec19c89e713f2257c3c249f981761b7c374895705d5279e0ff80bb13ce1e124c2c9850712284a4f4d89719bd26161ec885301763a8c4fc83ef0672109c05d8339130a257c4f44985817626124f4c1ff0dbe1ba4334866b0cde645c9d789e893f307fc5914957944a0bb2429c85312ad27a65e4852b05d9255e33481ff017619bc10f89571cbd279e4f3973490a702ec429838307122f7436b87a30f0e112c2268e8b1c960594888485386b227a41c1885293d30f640ff83f492bf19ac337844384ce091a1ecc3d908863aea429c4191659211632787868887110c70780bb1d3a07142268e488887110c05d8e9d06721d14334866b0cde0d7c73b8247250e099c1a68ec90f0a2112221c0bb07063a721ecc44310a607fcba18a4b07b228ea429c85317be0f6c567485387c60f7452545599c12387c3438e148887288c3a283590dd215641e18443079e318a221c7450dd20d642ac83c3067219ac05d834d250e1b7c4af8b3f18ca07fc4e2844305da071c17545599cba257c05d8745320a15647498b3e8ab302ec3a29905069e03fc9768087067219ac1a692870dbe1ba417682f3138a07fc20c8c6486b30ce4335866f058e092c2ac84271cf2089c4fc83591d760f3c1e58d8d03fe2c721acc66b0cde0ce4163824b0ab2109c73c822701763a8c1c18bd513f209ec3348d7b06be38441ac8745078e635443c884910a6) (q (ReplayFast.packedGroup 6 0x36770807b1bea1d0c3a28edb08fa167c72680db001a38c4c09812f1c260514351855b26a220440c78191118236c475e84291dba5474307816d004207fcb0a9646825f01ec6f58df4801b167c726847d1db63b8403d8df5007203fcb3e8edd02a60e3421488b90fe6201c006804912ba4bb46e680752ac1003676e815300f637d407f87431c26162cb38812f13a60d5c18089e70019167e23e8edb1dc201ec6fa86df0dce1d0c335866d02ba07a4070859f1b9a147471884ff092206f476c85911c2615dc65b447d9db63b8403d8df50e861d1431e86371c9a3b74b3e847c801b00346d8459f80f637d43a1874502d611f6c09847c8ab703ec351812a8957057407381e888fb1b9c36b95ad0c1e183401081ff09e251cc944443d828a10ae6f58e1288533b6c770807b1bea129c1de86a3071a03f470943bd8b4a16742d4438d9dc201ec6fa80390dbe1b9c335866d0ade1a8c2b88e131db2012424b89fd25d90c06337866d006e6432167c26305ba4bf212fd6871b6104861678e8c80f701ec12f8e4c80f701ec752866b0cde0484746807b059f112c7524121824239ec483896e84bf01ec12cc44d1d49027e334866b049a097c3598ee281370afc1fa407b80f63a3404f8e3e813303ac0728db11b9a026c03b8098813f027c127c6df04b101ee04f86df049e01ec726825983821f5203dc09f00f606840d28db12daa3b7a127c09f02221d14334866f049e36c4a9c874f1cca3af41a983371491093e04f824f01a6032c72681bf1b99093e04f8259269a1b7c127809900ee373477093ef01761ec40e68eca84a7167cb57424f84a601ea04fc2cf013e393412c934d1c62093c6d8819506023a3407c807b10021b7c373811900ae053c0a1968d1be63b7470984c9051e5bdc55c8521018a2072167c259269a38c41278db1032a0c041678e8c8603035404d8df2859f027c726832f1ad201ec07781631c62093c6d8819504b24d3437486d704de0e6416780cb1b9a0c040ff830929fa4e22180d8491c790b3e6f98253851e0af204fce31049e36c40ca80f900f60964400934d029637ec1298119051e026c75e832f1d1a09bc078964d013d093e718824f00f603ac12c88012b2e194c3288edd0ab63b7a129c0f904b220040cb8119065e0cdc6b48e64849f01ec0758e3101f209644008e4d1786052c08c832f1ad2399419b8ebd1c7e3a34137964d0562027e18083bd29fa0fd203dc07b1d1a38fc4b782531cf601ec746825104b220c41c68043059e00c40e08e31038a071c7098dcd028651fc644409b8cd219bc14782972abe399203dc2591062094c73d838d059e4d34018809f1b9a01ec6d88077085239340b1896f0856026c04c8d37051e3b7c4e2881d1cca0b1c12792bb038a193c6258e131dba5b843fb442b832a07047184429813e373403d8db100ee096441882531cf60e3402182cf1db64d34018814b08fa0684732809b049e1f9c41587f7016a149c0f1407b813e373413782591062094c73d838d00860b3c01886df0dd219a4337953901d23994127842905621d3c1808e31058e0bcc03d842b1c9a052c3f387f7016510ae0b181e92a421064a1b83f8885319bc33495391cca027c13782531cf60964418880102221b7c37487451d7a0d4c19b8e37051e58540408e3101f2065c08c814b02863934709881d11f20bca04fc2591062094c73d838d1002011c2158e65085239340a5809f006e01fc97680f510663af419b81a30231027e01882531cf60964418838d0856399412782cf008610a4726814b0fce20ac9a686e70dae36c427881a1087a0a3c0ff809f1a6e3b7c30a862d03c510f6071826f061510ae023826f04b24d34334866f007635a410d9539068e0cbc1478db11d7a06b461c8df3028638c44ae8e12885309bc12c883104a639ec1c682cf1cca093c21495351d9600c40df81c31c62384c07c814306c24902214ce7b1cca093c0f5816304de0a3c101832f1c7a0e621c6cedb0cd219bc06e80d101ae3a346e68db1106654e44758ebd1cca0a3c71b4253859e3b6c13292fd04a603740688e8d05ba3732129c38d12f60dc4709814306da3b2c129803126222034255883c871b099497e82c7071a20343fc84291d1a0b746e680b709f213f44ef8ed8885325ec1b68ecb0cd2095c73292bf068e10ac75e4259901209641c6c38d12f50be63a2873d0cd63b7424e966913390b3e334866b087a3b6a12cc2591c26050c07b88090d4a04aa12cc8391d960b3c6d8825908510b3e17c8e8d04de056416781110e8a19a4337953911aa4a4212cc7f504b2032c62542f990723b2c17c80d910510be673d825110723b2c021803105f221bc3f142f98cd219ac17c94251dc521be0a58829838a393212cc8391d9639ec12c8e8d059610a221ec4a71aee3b743c08ab084b320e476582cf0fea09bc47c832f2c6202ec12c81cf039639346e68ee11c6210f4aa68621105120fe2038b34907b10e4746483987fa25b2167c6df059e0dbc3eac95f1d950b3e1ab8809059d1a9677086a38ade19ac336857709263b62255c26f0cd619bc123838d86e20d5c167ce511c25094e02180411cf60dc470941218242094c1ab835f04b2384a129c83d04a509660e281c31d960b3c6e642538702088c3a2849f0f0a260c77186690cd6308c19c8c1c82ab1f0c05d412184a6) (ReplayFast.packedGroup 6 0x3a8c13792aa86032104180842d1cc65a9473c43019cee5a9473042fb808a0b3c02b8059019239b474181eb012a031c16382e11da20d84127d7ef02510256093805700b6003427c850f049e3ba4095845300fb20344468480808b036406d8359008a3a4403f807d1b723a5203ec0d906b2011406d8e91012a011c01b807f25da03d402b800d05f615846f396371c4e01f427c850f1d2e3a3c31a85bf0aee550c095407d81b2036c748800d05f615846f3804506b2011cb1b855f0aae18f40648095006e01fc02b866b0cda031c24883d91d2e3a3c2ed87430dce175c713812703ba197c33585bf060215dc0ea94030b22311c03e8d19083e02ec60087671d7249da31ec1a50326379cb1b8e2685f703641ac804501b63a4404a81df05f518c62bb8cea85f7176c023803700fe4bb4373874305f63a2c0e68e270bae3a5c2df8a8a85f710cc7568e8705f605b46f342fb824e1d0c3a281111c9e043c1ff817d14b90256023803700fe4bb43a1874505f6382c04f8e2730263a5c0c680952b421ffc40986311d2a16fc0bb8137039e2fe41ff8e8a8c63139cb4340959c16027c3a287433026011c01b807f25da0bec088800d08c215844f58e9509ce193404a951a887f3aa421f8ec08087010c178966a8c5f2b0c54785e7154d078e02481e2808b03640698da6808701140218e7c8bf7036c6e845a58dbe1b9c28b89728b3f2a8430085e7153115ae07d93628ab7018c0f444ab8ef2284a23ec777142510f620680ba8857050cab443718dbe1b9c28e43018b7e15dc40b42f9a84a1e1a178c37112f5097e2a1856a84b349544864253a7de02ea127cefb1dd215dc70d41fd881e02ea090d2b913d9040e77b81030ae215cc70a41039dce15dc70c409f80920414180407b9bbe39540d78d9e801b593c04f800d1c6201ecb3e8df4801b093c3a186e702d6175c0908dcd1dbe003431686df0dae19ac3368ee10b7e040c72693ef0f4602ec35d80cd0dbe1b9caa687fd10fe18ac2b787bf0fd2148465f4103813e0034329810282433b840fe824f0dae1b9c09084ed008e01ec6fa89e71c623b7c0ce825e83fb093c76f804700f637d44f38e310b7e1b5c373812109da1d0c2eb96871a6e29b2090c6df27de3b8405d87b11d9604840e78e128243003404f86531c9a011c03d8df513ce38c4770824f1dbe064c072862d00721a8c9a880d91d1a4cd412c409f849e3b7c03d8df5013e008407f8e3103fa06740cf8db11d7a05b4052812083fb3b74127874300f637d46f58e1303fa1b9c04f80ff0bae38c476f8ee10b165ab20fec56f0aea0bc204fc24f0e8601ec6fa8deb05f2384c76e8edf001a18b437395ad1c9a59a43f48ed90aea027c71885d701f6064c54c93630bca179c53594371541027e76e824f00f637d46f58e13023e59a43f48ed90aea057c752809f2b5a393417c814900823b7c006862d085207f46e68a89128a03341294103849e1b5c37384ed1dbe01ec6fa81030f461452127c42b1c9a25bc0e2824f1c6200342158e4d0c9e3b743288edb094e1b7c9f780bb1dc218b470986a30292156c40888c10f8216a2127c42b049e3932215c07b1bea10f4718967d0852373421584ab1db65b547708db110161fdc45d8deb08f912ae03d8df5087a38c4b3e852303ba196c006443d80f637d46f58ee1087a10ac709855b1022230423ecee11c261a8c76e800d0c5a19a433582f90b521dcc3bd87771d4a2ac4771443d801a18b403d8df50c9a37aca8e8edb1c26008406d86a326a206440c78ebd1b62113c0528e8c885701ec21e8df4871b011ca4c41fd80f637d40d581a91d7a36c43a795791d1a112475241e381fa4bb2097c4e72b550266a3981e880ef1b5c3d1400d8dce1d0c770800d1dbe174403b8e310b7e02646d8819d0c662a9204ccee1001a3b7c03b8e310b7e1b9c3a185d100f637d401c86d70cd619bc3368099008e01fc2959687005a07fc27680fd1c261a8c09796750b2104be68b8a990bf6347a04cc07b1bea37ac03b807b1bea12ac0e940778dce1d0c00685d11dc201ec6fa86df01fe10a403b8db12c6e0204024804d08c6062c709852126021a8c9af89ce80ef01ec6fa8429012601dc37386d7001a13d46e68edf1dc21b7c76d851d1a6e18c427f8c6c80ef01ec6fa84291b9a032c0068edf1dc201dc07780f11c9a3a3431a81a910161fd43f9934d104e02640f181511d4901de03d8df5025e058437386d7001a024c27a84291b9a032c03b8edf1dc21b7c29c84f90a422ae470980b50fe6209c0fe81e91c9907f631a81a9028a078a097c00d1dbe3b8403d8df50e863b741c6862f2dea37ac726858b03522a6a04ac1ff0c21003604a800d1dc201ec6fa812f03fa18fc72641fd82c25b5a097c0951dc218e476e40959dc200340978edd071a01ec6fa87430e8a02542de98132daa36c421481fd1b9910a602389e6871b15bc2b882f18fd23b620fecee10cd619b40fe82f1196e125c2818ed883fb3b8427c880b119e18aa04ac12f1dba0034770807b1bea1d0c334866f1bd6183c1c68e1305f2162c0ff8db100821a8c0a483bd13a22a6c6918b05117a0254988824d03fa086c732412f801a01ec6fa87430e8a0584b3e9813025e5b5c726412f80f637d41c68db102c216d42b7967d1c6204bc069935108550e36273860c825f063c30684e71b61)))) (q (q (ReplayFast.packedGroup 6 0x58dc6fc8e37051e5b6202cc0db00fa385c022800d0cde19a4a9c8e6900b219c477a85fb059e39fc023803700fe4bb44198ec101921d0c37487451c6a0f0c0878191013e3b3c1bf8361074a293204fc271006e1d0c335866d05c21694249929702c2162a02bc0db00fa19bc02286692a7239a42fd82cf1cfe011c01b807f25da03d4419805701921ba43a2882f106a201404f8e172b4e040c1ab8ecf05c20734063930f0786556204fcec1006e027a02cc0db0cde0114334953900fa39a42fd82cf1cfe011c01b807f25da03d44198ec100ae02947678059105e20d440281031c2e027e04f81e319ca37e419b81188207015c1b095a680b307ac02c8205051e5852052c045014a09bc03e85fb008e00dc03f92ed01921d0c3a281cf039a4ab408740a580fa036c02285fb106610fa03ec66f008a19a4a9c80cd001a19ac24f807d1bb2371433880a51b9e046c0818dd302be012c4ab890706ae04b417887891b9604a43be8cd508fe04f4696412d9ba6373c0ee800d1b8604b46e0963703a1057e066807d0206374c0528dcf001a011424f8dd90cde19a4a9c8dc50ce219ac6e3868702be1e0c6bc415f893e1ddc6ec41299ba63764334866b0f12372c3be8d788207033403e80a51b9e0034022849f1bb219bc33495391b8a19c401b80c90cd604a46e181031b8e1a1c5009335145a372c1af8c188253046c00680cd00fa02946e78453008a127c6ec866f0cd254e46e28671006e0324024815b266a01cc6e582631b8e1a1c094888508d6132429d412983d6016c02c8841106e2344116950d070a1a9a08dc07d014a1b7c37385208207012c4ab9335145902960068045093e033403e8dd90cde19a4a9c8dc50ce2032402687e913be375c081863f0149040e066804500fa003424f8dd90cde19a4a9c8dc50ce22ae46e9800d020615746f58dc0820719a468040a5806e077436f87430cd2370c2c59335145a372c4ab8dc706be304c0e997672add01f603e80958a1e277a03ec6d7008a01f43a796d50f52003402396370e861b9c2e8809f006e01fc97680f5059e127c33786692a72015c3358591014a13e408180950236376c7008de11bc637dc33886870aee34a204ac0951c35046e02b805b001a19a42b081a502361ffc4028889110604a46788d050bd611ba094c00d08c219cc63b8ab68207387c7388eff1c063b249ca8eed0aee0cdcab440a58e86027c2c886d7008a1d3c3d4800d008e58dc37385d10e8a19bc334953906a605ac01b807f25da0b3c06480c702fa0734a01837f0176029408181291c063bf40b98a46825300343438df71cce3ba42b08ef8820700343a283531bc6396c73b8e83066e291a052c66f008a19a4a9c8037001a11843358c5d014a040c4e181df0c5d040e33593950c5e3bf2052c6690cd630646948d49081a1dac18983ae80fb011c01b807f25da0114167849f0cde19a4a9c804f01921d1403e8103018e0b1c170892102be277c09480a5280639bc4718e62825303d400686e70e8619ac7028e071c1238542ac8db903d6114c1158c5d0bae04a441d40a5801a057c338807f0192040c0638045008e00dc97682cf0e861d14334866b03c604e4c0994030fd202ec05281771c02378c1038df682ef01fc06480c7280602ec3a28743302600343388047006e4bb407a82cf0cd219ac0bb833710663b1c73b8ebf040f4cfc3438d48814b0294672417780ae016433481190ffe201440988352a1a081c7128e8500124cfc0ba415f808a01fc0648103018e0b8424f8ed72806238c77f410380fa011c01b807f25da03d4022849f0cde19a4a9c86df09f2143c081815f1c3e073c3dd88e31dad05ce701866f0cd254e473883372ca62354764415f8cde0114334953900fa13e4287815f059e003436f86e90e8a19ac7128e231c0a38cc63b81eb039e1a1c44887bb078a38bc62e88410176103c115415f8cde01143349539093e01fc023803725da03d403e84f90a1e040c3a2874330260b3c0b981cf02bd05ce00686690cd6381c2ac8db90ce2360c6a4415f818a19bc02286692a72127c03f8047006e4bb407a807d09f2143c08187450e86604c0ee86df0dd21eec0ea83c5017604dc0af87b11d99057e023803700fe4bb407a8045059e19bc3349539009e057c3d88e7882bf0034229866b0d0e31dc62e888b0252398c207840d166504a600680350cd219ac0f586710f9e05cc6a441038e8a1d0cc098045059e013c00680350dd219a43358e851cde38ec70e8eeb1dfe07ac22986710d0e31dc6a4888b039e1f3c1e2817318ad01f6022807f008e00dc97680a50cde19a4a9c80f51b720bec167805700b60324006815f018e13e428781031d0a39f4229857700fa04aa081c7430e8a049c08780f5008a015c06481772ce204a4081835f2d4609bc75b85771d4d05de022805b00b2203c404880d106e205444683590326155c7758e671d7e16fc0f5817707960f241014557801a114c2408c770aee127c77f4359801a38ecb428e328603114c240415f808a01fc023803725da1d0c3a28127021e0b8418080f5008a0b3c0238057019259c4094856f0fd20d641b0835f1d4609bc0af933686b303d473c8e7d06ba552c73a8e8104de5a8a180c04505c20b1c03f80a5008e0b3c33786692a720164407830106b239e42168e7686b300dc064836106be) (q (ReplayFast.packedGroup 6 0x40c033806b061200e41a983f72f0d00f6311942a806f01a44dd82e101362594033810300d6026c1828069099214ec2168011018e005c01e82772892124402b810f006e0bdc8e9812d8a06473a01bc03700763c347ee82971fc9043e37e84af131200e42658a1914161e343ab83e725f21e7a04dc42d27de1b54235406985224c3c50f40398206019c03583090072043c0818067006e00ec01e80691b4a0f14b59898902e61e944d48705079614fc4da8f672cde46c2034c039006e00ec08689648073026c087806900ce00e40f4810307e64dfc1f78037002600444b889a512b224f40f082f708a63d240c580970532267a04dc42d2892026cc6e806b0d65026e01c8103078e10b4096809b270e1e141c0899512ea282c1b6c3ff323d0bee0d0818d1e6d04b6081801500d61edcbc9824306da04b204dc03907de10b4c23809a80730bec3d0842d00720fd49f7846b8206019c01b803b00d61b94840443d8f461c1c1fa42fb8f461ed421641df84f61b4a04dc9a9163e265448489c8807301ac034809b074210b408180150072536419184170e3657a201cc10f00d2019c0f4810307e24dfc035809b074263743ce8037007600f421e86b503be10fc01c9123221a3d2c89b82970ce20bea01cc06b00d2026c1d0810307e24dfc087806703d2637421e86b503be10fc2278039006e00ec01e904d1eca46848b981a10ce2253221fd141089e46b204dc42d2892026c21698dd00d610fc20b86b3277910fe3dc842c813710b40818067006e00ec035843f0846026a229c039006e4e9204dc7bb06121b54372809a887f01ac9de98dd0d6610f6a24842d8522287a214c22725b5015e02b8fff200213ec7fe410f8522287c08798dd0026005c035866728921acc9bd85530f0a1e549f787b90daa1b7c3d283690e920f961a093bc821f043c1e2d8dd1409043e08782e1820625d2087c3e50206019c03583090e9a043c17b82e087871e44b8a42e1807625444b28a6f25e226244d489c90716330a087c2e10c16043c4e484671369043e170860731ba00e401b8013002200f47b590530786043c1f7818b21ba06544a843c3807a01a403583a107861ae48e642e1b1ba0b821e1c03b007a1de48d0867122e50b86148806b0d72287c4a882e10d42512450542e1807200dc7b9905d035e4762148c2e1078a0f0cc6e810300ce00e401e806b12ea28144a8830905221d6c4b289c929ce119c08b89a920a6112cb6143c5878a0f0c4b28a6f13110f1614882e1878626d4a1b82e08523040c147937f07862544170829113910f0e3df8a18874b17a49cc439fa0a20e367b481a1224d0e1626791c686b300ec01e868086a7040c0338037007601ac384828121010cae11380b0840f0c3c1034129940a04a44da42fb92d663744b041d1923e216a081c1d10f7e28640e887c3020650dc4fa422d889a0cfa081d8dd03a2272401c8013002200f41708a05136a119c17d8965045a040c537870712a226243d181170c0e278c0c5817120390bee4e481d1136a0b84033806b051e0c2c4a88291b1ba28142338037007a49fc2ff83df012e1f644c48f831f2e3dac1f7860708720a444d497bd13c50bc637e931685c31f0c4fa42dd8ed649da14cc705006e00f425d860909e908b64d4810312c908ae17792c305d1081e3309352840b0a648bc41fd8de21bccc128a0483d740d47aa81952195043e087839e83c7443419b913283bf077c4c583831331077e1c4838b12f90746a018a1e82ef58bc2e14175a06e5ffc866417387de4e9a0afcf1b205e063c80c412d86366412081c3f1020504a63809824823704f42c593c30e8e5f3a087c31b2f4d040e13e87071c5903e602580490e8e0dfa07ac0e5013d02fe1339574814b05f41959716813f143c29d409585ba144c5f58695011501f698794490929016e3ca879b07ed01662c985230ca9015e02b922309fa488202bc50309fe487a027c5970bc233ba022c0370cde19b41c6400f80b6003406980cd008a015c65c8d97093e0b3c6df8da3012a36cc2298687001e366c0278d9d01f60164242851f2ce1016604a8db30aee36f2027c00d012a36cc22984291b3236f42bb846d1219003e0698057008a32e424f8dbf019a365c1678da3012a36cc343804f008e2574007404f801a19a4335803b009e27fa007c05701a601140668d97059e368c65c849f1b7e02546d986870dd21d143358d9d001e36b41e18c5d074a027a027c6711b41003e007803903c6015c0698045019a365c1678da31972127c6df80951b661a1c00689cd1b4219c40e786df0dd21d14334866b1b5e0f1462e80bf0f7607f45b9400f81a6015c6ce8045019a365c1678da31972127c6df80951b661a1c023800d0dbe1ba43a286690cd601644e68da10ce2003c4ff81cf25da36bc1e28c5d026e1eec21e8c18801f015c0698045019a365c1678da31b4207ac0068cb9093e36fc6cc80f9031a02546d9868708a6013c02d803500ea003c3e88893103231dc24281750c4636f202ccd9d1b3206341678da3093e36fc37487451b5a0f0c02c807d013f073c6d7407d8cd60e9462e86870182277c6d94059859e368c24f8dbf008e19ac0e78daf074a24f462e92ed0d0e04e43f48db280af011406d807d0bf620cc02382cf1d8239fc02b809f00b2073c2168ece813f19bc33495391cd2) (ReplayFast.packedGroup 6 0x258c45994ab104a218c4c3822d03750016075853a800709ac1cc4001820200041e383e3128e24bc1f083cf07ba24c449d89352ede062418e8187121900060808001129e18044e34001929e040450489c70c5a000c000805100aa00bc01a80310eaa0cf42368919122e244448d937911ca22b49aa926b10465f8c087825f037206ec39887390b5222fc45c884111a2201c409812b02f6001402a8053089a10ec1b298d5074e08a436186cb0d162514354446d8eaa1e7c37c89b2867b00bc018833d037205acb0289e0867b1d5440f88ad2fc615049e789e085471d542f3894d287a5032080ca1714260404151846d12c61e941e387a30c0e176ca1b802f006600d40188a6f29ce1d6c4d78981128e268c3ae8311067a217c430889b104622c426a81bb021e148c0ee989c8eb70f1c01980310eb624ec4ab89348eb70f1c4d38569805e00c40b8881b12a206e2151c101005e00cc018895b0e0e29bca7387a30f4a25fc4d085db0c0e0f1c1888941138205c440d97e08203271c2b49437136600bc01980350dfa04042f2875b2f6e226444f88ad109a25343ae87d9078e0a8c13c89a707de261a3ecd27d14050406019810124fa1e9c30389dd2e8e251a080c033078e234c08087d9129d04060809433140504061e38033006a00c42ed8607128e268c08083ef115a21744c0875d30ca0cf2469c3c70dfa0a3c0178033074609e415188471086234c93594ad2722280ca19860707ea52e44c94679880e61522b4c9c70b56164c0198035006225843ac86f70cf2237c45885690a8627524b0ca030b2650dc01a80312866176c303810f115e226c01780351366253c4f086fd29f5257e062851892bb101cb91495983ca079c039480d882220324abc3110a8a1d74bf197db0679254640f8545115a5f8a40dc72d0e5600bc01881710372566c40d494d8a8a5f8a443c7090f3212ec302953d110d251601980350ea71d4c33c493d849600ac248401180224cda1ecc01107b124860088e9292270044c0a490d802247f2483c011301523ae00891a68c3f004430f43bb80220eea42bc01110ad23a6008946891c70044a40469780221a5a46ec011311123660089764919f004469348c1802249b245ec0111ef50a76008829c91770044a5248a9802260c2416c0111059224e00897d891230044c08488d8022585a445c0112e7d22260088912910f0044bcd48858022581a441c01125ed21f6008934290e30044b60486f80225b1241ec0112bb520ee0089602907300447794835802227c2419c01126ed20c600895be905f004497a482b8022498a414c0112a81209e00893e4903b004497948198022484a40bc01126d12056008934890230044982480f802248d2268c011254113360089296805b00440164073802201ca265c7170fc10e16265838523a213348e4438589a20e12265cf6f1eda132c7b5480d844e2012405c753268d20262d598052be6072c9004805a5b64bbcb914801849251bc133878a8fff07949dd47f98a9e152424b42458e461c6c12247f58992361a18bc033062d170e25385c2859f1e444544095859e02523f3c62327ed0ebe3b483ae8fcb1bd4bfe47e38c5a4d723f0c7692ab9165e2fa85968fab1cfc1ac47d18f3651723e7c7c111d11ede33799308f6b1c5c43e47a98972595a3bec7592ba905be37a816e8eb71bd496a46778bda19da19dc75d06751d3e37a974e81ef050c07b430189320c02170c31d05c1030e26180c28e9b039cacb46e9883a355a35dc54b31191ae6305931482770c9c09d46b58f2e2362353c3df2e251a963ac97c0862f0c4418b46a386365ca2350c78d11b91a1e14297328d0317b4a7946738e065e5a32fc5e931c118f63c7977886770c4419d46358eba543a2fdc7911d5d17ae2f497ac8bc35f9cbe6405f806a017a2ebc04b1ca504661ff98b881ef03dc08c452988ae11d2005c14301ee15dc00585288b8718dc01b45a5a97254541f7967d29bd165e3ae95228adb1f0c4fb451b8daa1b6c28d4565a16e13f485d455fa2d23f6c27e91628ab34cbc9e7455791e2575c9ad451f8a3e3e8424e8f9a8a3f126c2538f9c89030044820400b8ff2223405a800b0901133e01780d70fc91216135834b2bf64a92237c6532b1911b650b870712c511ae00887830f0e09cca2b445386fa52ec1bc442d802248c477943e7818a1c9420c942e878b0044392848d0d3a635c360823d260a4f9409c8590877b5814b43435982c259821a9c0110b56215c08d4305804a00a40c542e187da0d3214cc0e52afd0a46a9d9339191107f6384828301460afa0b9c0110e8e118cc46802c8253052409540c38512030c048410f8ada1cac2b241039fa2445c165912281370044039933504e21e12035c01101e23bcc99a878480d31c7cb5e97112aa21a0a033c1132ff2154a01cd8b9265a5d5201bc14f0ae60ef49b5890c802f00440249370802b1614b1180290925004e3aa85e7281e5cb2008c10312ea00e401b8011270e3642008c067085a4c3ca24803903fa1e340098011002a005c13d83cf080226542108a0b27464e82033c9a905224c2450f405784ee0f5415087e1274100ee5708e98807300e450c4037806e26d402b896500ae01a434f83590206019c0358309131200e401d8a051b4a0fecb594069806e262417089b500ae25949c7812880af))) (q (ReplayFast.packedGroup 6 0x278e3c189e30d5601f698787b900fa07149e149e38f061e1ca249424882f278c20b92670cf71e1c3c1827302c60d1c1cc867b297a4afc4f388f90f71279e211837e8cf71e1c3c189e70f4219ec2154499893215aa4f3c7a328661e9c38383472ba5278e3c381630f065484c238a6f2c75105e20b80ed13bf500caca48bd8e0e0c2a20bc7870f0609cc0b1879527de1ee4a2486d50dca1b7c3d282bf082e0d043a4944b0d0a1aca2b5c5030ad50a46825905520863c8c7da901f052e0a4220bc399082e0fd2398d30f2806058cac881650f7231f49f79449308e071c0e2806f00c2039c36a86e50dc64b041cc946f0f4a02442c88341068e07dc41345f181da039c9878785038a10749f794490daa1b944aa92c10f4a19ec2f846d382ca48ec306442b885619f22f8c591057e1d1c1a883f48857058c3428347308e58ea190ca6f06410f763e08aca86430c6c52b83dd13c650dc3c98a37152229cc13c86fd272221e443d932b0fba24ac1908acb0cce4c3c5548a83303e5124560432193c624245098953063e0c843a3876b08562aa430388bc885750dc53989df315226bc5418a9d0b561e1ca1492af072e0e5426643dd956a25d41a289e313be0c6c197830d07ba4ff452b8a3714e64e4437e887910ee4de444d88e5115a4d5454898c10da61a7c3c292e30f060e0455d85930eb2119c08785630be210ac39883648da72a44c608a7314ae4d6c55d86ff0d0a1a0c230969115825afc4398a8324be29021eec975068a278c18d879314ae28dc554939104f20f2c43c87c315964c3ca018a83148212dc17b98e70da62aec1ee8ac092eb3e4c55a434592ea29bc3e08345142525d618d89e713d6296a1a2c7410e8a1d1cb2d834512e9279e3a087450e8e596c1a289e714de25d693e897493cf279c56689eb868a499a4f3c9e312122a424f1c31d14c5277e4ef831d0636293420284071482500c53349df8636277c1ff8401280628f24efc3ff13bd27863c286af00e5277e18d840314b527760c599130059276e2a3941d31d51f462d5865a87b30f643e849d58eba53da4e9c66b2b91274632b8655139f058c07784808e0709f433487030ddd27362f39801258e50324e4c71f2961004602380108ad7032c005412981f6129c2b5859d0251271e15282b30a2514a633d94bd0a521d220b2c1650b6927164da8aea83df19a4342971b004e07bcaaa49c392fa19621d7c171075d270630398a6937752344dd8ac11a122ddc5e9833b2cfe4e824ddc3130f26198c1b68a4116b62d84595833b0a861d74a3849b595aa2b941b68b1a93672acca1b8a709363406c86381a11e7926be31288f09337008c4cd424783e6091a4d5cfd722360b2c89549a98326063484549a786220c4c5c749a586222f6a4d1c76b0ece1da460148e3ae1e238a4d0c195031e40c24cfc0e300e521a6189876b10d251da4ced60903b6075407080729337008419649998c0e195a4cac5e90b89256e38e895a9327012c13380728b8b0c442a281712b3608a214ac2950f0d08b60b883d30b8a08b24c6c75924b25d724c5c1ef043d262608587492886062a4c3c7a713074fd430649818a8e151457e497f835a069c81c497d8a6601ca14dc6db0daa4d9214ac58f0f061234a124205ac1a081414a829b1ee108161028f5e928318943138a7c913322647a79143035a40c244cc941034622624bdc64b0c9248a24bac31f322e1e124b8cf8b20ea06848a7496fa40641d42ae920a92db1894586496b8ce22c624b2c5730251258ea6d8c5087870f541e1496192c2482431f914892c318ec325914e86c71dac1b146f78dee4b924adc6ab309d14e6326853882434d7c090495192a2255e324864b242925468aa864722a51f8eb32967b031501c603885b4824304843f18d46878709e437e83c2894b19c42529548929f2fa41878b94929b0c741f796ba928f4b3c09e80bf06f925163ae8de4928364a4835493bab0a4aa49c24935863e086a498c5492525174e3b8822708fe174c96d492f871e1e12486c7552ddd241e13d840f0755237e262890691a7563429e88d180da0e6245fc71330b9226681881a71e39217e0d68f4a9083090c13282670f09206e2a284b308ce52b495e881311be18dc44e84d29027119ca0094ac900f025c340468f8aee1a3a3f7c26d04e60d42179ce45083e1bb4408823b2de5090612082f28fb31c3ca4a475b868e0862106c27f041916a6137826b021904a60a485a926d604a23a9cc2724911b2636486c530851ce617b8b428aaf19a43a4424fb266045cbcc40098aae5114917400784a235c43fb80b3000e002412746cb82c216d2360c4c1249a5b54c6246a983aa55640e942f38e3a1a7424480c5083e0bcc1448285119e00b409b97ce8ad3103ca8c44d5896617b42e0446d8d561e12116c17104590f7635592e2867b05c4563422d925221ec1d4873904590a8e3879920845b05dc1d58733324908a6455885b0eba045c19d95cb0acd0626bdd978a830f083cb92417b84c21fba095c7c919bd0406c8488ce80ab1c74bf99303091a08fc09e86c1104e1642029c7913109014605480ab0042533a019c5970eba150cbdf4001820200040288a03129e00cc1f185ef00a500ce01980350de61d4a029d3731015014602883e3129d01464a785ef005e00cc01889c70eaa15a4151894d134e) (q (ReplayFast.packedGroup 6 0x40921aad109211606348b7434586aa0d141a7434dab86092c18f834c89db12e428d84ec925b5b640d94129825224b45628f35035e404a562c19d03323c5249ac4c32d69084e10995a88e6356a410982b70e61088649a8220954306645504ab9804607c435f4ab7a8066132559d6772b592ac62f38cb10bd233222f3ca7b150a179c53f4a81aade074a3f8c7f1150110f621e83f6947b1e041ca8347147a0f9222bd86d08ae17c6ab88784819717c40654aada89615ac2394a8195024f8252dc6130cb128b6516818f031a3c62501ca03203e296c8644a039406296c0c78f229407280c819498ba6de01ca198c33113152a9eb1a878494331b9436a82bf143259b2552c0d701ba03447824a6194c2448a532c1ff021528ce0378398897b12f48a941b1836206ac0cc90c48b3f167c54443e1947228cc1f08a64866707c412142fb85f64e92198c333209a0cc481e492d925a04a40c981a91e2517c606c85f0954306bc0d88f3a953f1c2413f82be953754dc1ef8ad8951f4d042da4a81888e11048914a7d804a124a538c191031a41da536c2b12e9529ae18583090e4652c21f2c74907ca1e12533d12b089644e20bac0e3013504a6094817494c310d48934a55887611348cf41ab834a06ac0c990188d271a4c1bd46a18cc21a8225ecf8f034241e20d3ca55097a3c5c0d3904e94ab44947a481ad205527fe14b9112828f051c1af44bd8342068c7b34151abea27fc0a84091897a0242518c31d31dd28961f183df15d910ce2198a550352069478b4145944a051250fca1f14c2409a17dca3105f6063c78b4a6183423d1a096c12d1fc9296e0c681a11e7d29567b781a120b1293636b86e709d9292e36b86e709e924d61a7893506a9291e1da83f8866f065c86640fd81fa626a199c98b066e0ccc8b94a4580c616d21afc35f000d0b6e16d830894870c7c1a84a3f8b9a183a51ec4572d4d28ee0ad851e848b10dc8f441ed83da091220bc2b3273d04a64969023031e3c9a07bc41701ee04a4c1b901294630bec80a4a2d9e72068480b4a25aeae3e340d09076943f06340c78f2a94331b5437286df30da0afa508cbcb1b3e35d46cc818d1b39267e138899e886744bc219902a941f098c123419b83364322505d06f031a43aa504c6db28f5281e36a94be8367282c5038a091e2a06cc81b4a0b9416069c0d181ab1e4d282ebbd81a503523c6a504c1b12eea3d5a503cf4d2eea40ba502c41d03b105168a8903b035a3d6a0a1c14502850ae681d8f5b032a4342154c2a90571280e0ca8f5294030e0c5fa49ff889210dc8f34433835e3d22218c433086211248ac4433a38a10cc898498ba2ea467419a904e8aaf262cb36855693fb1b6cbf841f383e6092a0f1c1e3205240b4198902e93c745a47eb850322bd00c61568302805f00c401a802f1e3d0356b4d957d13c5034e06980d48287050c80481472059034e06c80d281ab034c06e80d51ea50d760f9837306590d6e1ad91e7216a0d7c8c8435b86ba42a41ad909e86bb0d741b0918493f712442b5c66d2725037e06f807f0ad527d635b86b104da609a4f8c51d13db146425f8492828b052c0a249e7ad3600ac0f696aa9317262c10f89e38cde1d224bdc04b04c601ca0f1c1e306660cd4887414d8c7e25ea0a1c14d0296050c849499f808e267a069c9e301a6036c7b649e39e92035c8954915902249ba065c9151f9e032c7a449b384120d420a8d1a5086646fa0a2c151028a4032134c26904de0d4248ac0d3019a3c12401c37b25521aac3e647f1888a4f823a6c71f2fe5053e0a5814e8e6303cc039467b852e2c622f8c0cf01aa3c022b5d403018d053e0a781432131054e0a281532021147e082813e89fb0b241668faa88ab1154016449d8f82331a180c4fd192656c4180436f86de6202215c0af08c9105e07b81a712290a46015971a82bf54dc52283cb146104a60cb819b1e2903de9cd815e800f0b2c003400b8a06002a03ec27b031100de20b943728064fbc3ca86df2b6a1c6c98793f5078e1c143d195910f72611c0e3841d038a03dc1488787085601f41c0874d2b2e138c064851f006e04a47878f331f4a3e744f38f248253191c09489fb09fe13f47cf40379e623e847918fa30c7200da148c417286e4fbc371870518fa17c4a3940f78f72105c9f7809301ee5b2c2f884f681ef1cc40498417286e1ee40e29403038e611c9f7958b0f2a1b7cada871b0e0a1e8cac893f509921e1c3c189e30cf610ac40081632b2e58ec27180c9065e0a4424e968d032a1fc440197e501ee053c85c449da202440c87e8fcb212212742b547318126105ca1b87b9038a10749879403038e611c9f787950dbe56d438d93f5078e5644264852309ee4b042f8878707021cc431d89fb09fe13ec4f647318b1e024c39889f10c8e26cc4fa89fb999a30ec5a7836d17e127d629184fd1f6e065487f49b395362a0453089b3147e336452a49f18a4642248829225032a2a0a398c129200d17c63ca8417286e4fbc36f95b518fa49c439885f093db3f247d99003032a18ec55a41298b26191c2c789f113da3f247de8573025127c67e68ab493db15c427d8cb688571e1c3c1827327de1b5438d86b308561e924f5c64f0cc9279e27d800a8da73d94826819521ad12667bc8feb23e247bc8f6849920c1105e20b86650c9e56449f786e30da5) (ReplayFast.packedGroup 6 0xf1c4ad83f314321864c1189e1119a0e0499589b5067a4e4452b4a1996a22fcc66b8af905ee077a4adca1912b60c4c1888b8a94331a7c3c089390c32278249ccb5117e62e9449c8cd693c34f2c8d5844d2261256e2a2878527b20e04a64895b3046275e5a88bf306da335a4adc793118e2334995980731aa23fc5bb876f16691f4e6268c3d18ba2cf45f287910a8a608c33182270ede23243e988551722522c1f98aea86b70d6c3e38d0e86b7043c1ad854910da0fdcc16826111be5ee40bf936107f2176c3e3816b28061e5c1e38c6116f62b24be581e110f6208c0db809314324fba1adc10f261e500c1e3895b06b6013c3e3807d959231845bd8d5919b65b940b8807c86b7108c1ad49a794ee4cb4c11495ba8061f1cc23944918c22dec5ec8c291b120e0c1b646158a9218542e846798ed619e240fc1d9076a074a37bc39500e50ec62a2937530450dc602481d286b704f4ade410f86e25ee4087829d876221b414e410f98020dc4bdc830d27fa0d6c43686f7156a314467d8c910bfe043c5e38a6f305a220c5898c1502d6621c13c8803812e1bf4353410f99f617fc20183c7022e043c0b5950318b621dc42e844d0c69043e67d81170bfe21b42a48593247623ac92486e3098a30543b58aed10b6218443288b1016253840878223024e119c5f585911ac61e0423692008def1f0c1ad437186b630042c986cd07de044ca7787c3156a350c5e38c150bd215143ae811706e11b36a77879506b21bdc53785df0b5e0f1c3e18ab518a227dc6a18b13182a100c2f481710a8a5ebcc43827900720624470887b1922333c3ee85c70d9a0b743ac8d6310061e1423693f10d3e56ec039890b0a6211ecb8748038f0228f4a4f46f7878e10f42ed87c3156a16066288cfb1a8617145e3435b94460d6c6ad97b90b020ec414e458198020d6c6ad985719425ee46b78d11159617d40f08c630b0216165118a6f305a220c5918c2b02d60ffc9fc458198020d6c6ad97b9061a615c65085491ade344456585f503c2288c3ca8359078e0fd449b8bdb087a1c1c2c0813d11d61edc1938a7f02d6060c2e781b502e6207c66e853710ba64cc225852720a916066888bdb0eba318c1868ca10a920f1c2c98c2b155a2bb41c183ff10b62184b61926b104622c45be83a90376043c13e975f02d6024c23382bf247636045b993dd0d5658921adcd6f1a222b2c2fa8c010b2615141ad83ef022624dc5ed8c2b0eba0dc66f48aec86b734442a28d6f159617d4600879506b20f1c63185c502e22f6c53785df18560c4c1ff81770c7630041e38d1118c635bc56585f50b8a2f6c5378b2304f205c43ca83590bbe30ac18996e919421c142a283ff02ee2fd425c858118fa5b2c58f806f28e6528496b970f06e2091c51e84270b0a0d6a2efc13d1005160625c8c01078e35bc6888acb0bea318c2e28bdb14de2c8c0b881e10b5e30ac189939107fe21dc43d8823036e024c2ef858131ae109c75a91268bbf29bc59185450f22288c3ca874930da0d044d387850a622ccc4f095bb1b021d64a4345c19a22318c6ad8ca117b62c8c2a283110eba1bf413c85c113ae49ac2ef86f72b76256c6c049d79446300a2efc6630f2621e443b805317fe1c4c5be45c18eba12cc2a28d6f0bbe2fd42e08009282e360423089d70dfe571a601d39114ee30ac42b8b7c9803538ca724bff94460f1442b95bb2d3230aa5fcc40308122cf2401c38f125e200cade4bf597ea186c3138cce97eb35bc30c8cdc8ad349142b445f38be6624a3dec9f714461ef450d4bf18e3e5e7a0d5d7b90a920ec41fa81b10356109c2e7810b03061edc967841711161c9a28dc1d903ae5cac2c1813d0a3626220bac04702e92fae34c92de979713fc27d8fd485af0b5c17186ee979348c4c4c94fe80d716bc0354b4f89de2d3a5b9c139027a2dca5e1d0df1eda065482a4b75a1ea3e3c0ca90788db31b6437584f096e761b4b36445788ae13c2599d3030a62264a597d8830c1d2c7e0708c7c9637021491d4b05a6da14624fdc58113f527fec1e8d6a934f3d4c4ff912a85e317fc178434da8de0d3216dc26305b526363c8981e917b09c445e45e58bca26324a7c9a7129d1b06360924895db0f6ca894ab381ce2aca570c7812d41054e0a58152922716acaf9475b84d61d6a130c86d1225084e357821283db09840f646bb897e1aea416c02710592b6620f968e959b50dc29d4ac589923e9a558c7571939275e1e489d6955f064c0c78dba954714641b8851d009a21c254cc1d92e5604140164a878dc21bac2904a7fa8965a442c84a6581de14f2398d42d2da21cc222bc45706a21d1cab3886e9353614c6b54803883e0c6c40193849317039429e49418f2a0fc44a043718a320dc49cb494194ca062a2f3c79b2945146e3cd83b712421d22277c4ef0c42186c5a644ef96da18645aa443785963d8a218c4b909dd0dd62f38ab10c0217bc6554337883e58a217fc431235647ac21b913e85fb0bf44a08a7f0c522a6217ecaa3155e188c54340dd8cda19ac37386df2539036e06e80db01b2474a06ed13101ba45a2079c0f3131506c617f82fd00e506ae0eb81d306ea109a0cfc51b0362067c81b81912045067e0d5819f202506c628d81b103460cda28dc51b205e06ac839451b836245340c690ec86ab0d5428d90cf033240e228dc9a9034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec8d749e596e2100462a49b39eea417c0ca90e489db13b453e843089771e6436d86e309765d4a453c153029e40d214ed1af1f02476c930906b053a45ea10cc26b04310a46036853c84db5b3415e9592829b053413641ef852207ba0a6c14d114d09b60a6916d0c764592110c26d044119ee8fb917b0cf63e024d5cd110b2a34ea4d2c0f91031024614480908c83190462f42cba3723fd4165918e92b7587cab185190e3a153c24948a78c8e18e48b4488391060d3a417c9232e451f4e2328d6e819b03348968fd9227642640a3911c87a30f4454d475b8ed21dac528473190721e2a06cc0eb2add033639880d9019a3f9a398d12d019e3f62396c23d05d91bde3e08ca28db31b7417646cd9a8632446b18cfb08ca53c495e46bd8eb25f52322c311079260ea319c7c11a3917ce4aa853e8bc30c6c1c79871296d166e6b98ced0b36165468945c58a861a922c2c585114d146e13c88da8a03140428d45c1872e1bda1f0c3e11472289228dc51b0c7218fc8b544a584b612922c2c6430c8a19048b245018c66140228dd22d0c9245ba280c6410c8a45b227ed3eb11c5115e5c0934f18c910de87d907f032a3e52042c52b015256ac042851c87bb0f7450943b19426318cc4b8c2a875b1b6427b979e874f0c7c4d9435fa00a474c8f8919906be42ea152c2a520723d640ca90ce866b2e5c57895c518650b4e650852719b90b367d19087032a440a164c2d3066a0b241668f02866b10dc78542d385a6065419a82c9059a3f0a19acfc705964352169c4fd20920b2c7d842a5854a40940c78f28854b06840c68f44853b0cd414b8ada82ab17840aa913c84a704f420f837c848b31442018d6e82ab178412291a8821f35743e08d6081370e241c58b82807727946ca403180621d0c2318155006201dc018815500761b7c30493ef0176003433487c304a502663738835247500ee0aa803100ee16bc01886d70dce593c0aa860d0132176c0ff86df0cd219ac33793ef021e02ecadd8cfb1ac6350c3b3965d0a8a1e143ad88f5089e10ecc2a8ccf0f52026c01d425399f6358c2338c9083571e04b23415580621b7c0878d6d0f7e094a087c0310dbe01f69f78154806301f4bdc8549006227dc08785e7105d043e14e803113ee33ec03e97b9061a043c2d78c51054a0fcc0d895ff156a2f1c5b781170eba5b0c1c18c15308e2f1c67d875d156a045cb618383182a29dc43c8855080227dc17a8d6f0e2e0b4c05697b9064e15243cc87b730ae04f4475861f14fe07640c185cf02e606aa152c3031b6e3144589827905ea0f1c20183a710f2212455a82a127fa324214ec07d0062043c2d7886d0a921e6417a83c71ada0ec462883f905660a940d88b6f29c60fdcc1688df182a1bbc0ef8ad280fb043c1d6807d05390eb614e803129ba4c246b7435b808e013428c429d8062314467d8d43053a0d6c98786bd199d0d6e018829d0d9a35ba14ec0311a8633ec62883c71ada1404a71403180620d6c14e97b886b7043c018835b00fb57fc1f883ef075a1e6c03e43b1b0de0614597435b80624c241ad43ad88320c0a03ec5af02ea146a035c171031100c6035810f00fa16bc0ba8037261e1e5c17a83c70b26500c1b993ef0f7251249ce80310cca0acc1f9870d07fa50842ed87850d3e4ebc3428461155a4ff449c83b1075a31021d8c3c70fa616142a286190762115c39681768b0b2da460581df1aa1115e1d881710eba29221d6cb5b17f6077c684407d80d61e5c1ac810f06e60ac415985af261e4fbc3dc958707ee1b8c03e886d15d25ee430a809b0306072cb28845680fb611c9879403078e013c3e3807d1a1d0dcea01830280d701ac3e18d1080d71f0c1ad879506b2043c2d78a2318c6026c0768373036201ac9fe97b93182328456583f503c21612035cc63144616bc04d80ed06e606c4591827900d605d41e38d5b0bba170458281d719ba05acc118189119a0ffc9958c2b075a177c4d245c19ab6288c2d781b1164601ac63181750f2a0f1c2c982e3083e30ac9c8887b0fba608c66e9707154617021b9cc6314460f1c1818b7d05660fcc20087a3159624dc5ed85db03c20c442e2903118b6356c213816b11d50d6ea7187c31b2504060808378821f0dcc1ad810f0b5e0f1c6288cfb0be64c3c01b8ccf0d7a350c9fe940315d21ee4bdc8c910a6e51245b7816b039a0c342578d672f962af443c86f50dfa23946b18b130e621a7cc23887318291af61e394030f722dbc33283fd04f6176c0c48171156917ce1ad89f719f631440878797078e35b43aa85011a861524a0183f716de098446f986d080209ecbdc81830c2a0c342f9886f264a583c3798d628a0315143aa930f199e1e4ca0198470f7251245b78c1507fa359c13d93a1044e0c4c3b786bd0a010d6e1ad8373a612043a1adc95b021e0d6c01b930f195e28649fe8ae90f72500cbdc8c790a6e51240e68b5b0a4e2a440f089ab06e607ca50cd30f195e310401b83c719e61864a01984728922d6c4f08bfb1a120e041b6495b821e0d6c987895b27fa14dc3dc930f28062ba40e6879728925ee42a48037078e611c0e58591092215ac1f98341064228f450c81e12766299c27f89e0947b02bc4f0495b821e0d6c01b930f078e500c9f798470f72512436a870d07fa1f4c4ad8b69181635441b6838303be26d617b98ce92b7) (ReplayFast.packedGroup 6 0x249c4928923116a490c18b980717b2085c64f96050ab205acbe397cb298230a210bd3790a8618a438a8769095e61ec59082171afe4d6cc61869f30ee511a351d2690b95083e1078682842f085c7bb45cb8c462b6a2b4c54702e2188c3a88ada88e30f4c2b44459a8821aac341846d287209ac4f3442b8e26091219ac60d03de11c427482fb02fa154c2f342e59a4a0b9407c421f8ee2089c202932925b503e655a80f91add03f6113923c81f303f41d18c0101f20fbc9e0842b14de2c4c1819863261503e660080fd074634942158bc70ed203e46a1854719f6539c08b85e90d461c1422c821f182a0c3c20385cb0f65087e95883a308561054191888d29a64ed40928335050e0294033802b08e2087ca789044866b2dbc181986306691a8e30694330d9903e63b4878f19f603e42a1875d182a101c576830f10b6247cc3f87ec8b972494491949d059d1166c4594f507b312e41ec43358812414207cc415111a534c07c883a84fb0614b048884848b16843ef948a81fb314407e83cd04890976120845881fb35bc692894b18024ff407e825d04fa33ec19a84030ed252e41e68c91162630542ff86fd04f2025c18993910d4e21e443b932b02d621249aa892b05425c8c2258ccf06ca0314beb81272d92074a19ac27d19f630043c99867178e0c4408b875d07ea150c3b487950f4a49f436b97df1bda1cec43194f1322109f607e8c01066a2f8c537827c8ae329a44e4874d0b96237a13ec70703fe09f4baf988b0ed228643d98cfb12460c5c5e3433598021c1c0ff80fd04fa5d7c12e841f08b20cd41c783f30d450cd6201988b0ed228643d187830f66176c67d869f124e247c2a188e504522f149468ba2862f150c32240fd9296349460093fd16de0cd421388f904ba0c5c1819863238233ec8e285710ae646f4851969101fa46ec2ae9050862f0cd447c8c0114de535467d83c7062e21dc42e8bc715da305219acc0104ba2ddc5b7876929ea23e43d9883130c652e413d89232486249c4249867066a243c1508adc90631e540ff870716e629a41f9978f29be15442a785cd1bd656d4b3088e903a6018ca7f897310612dce38388f916e52dde5bb98630606300447c879504ba2864a5c825d07ea619c8d78e89236a5f7c2b990a1039607140e780f72b56256a5bbcb6f18021c1c47c825d143223a45b9cb730f4523a626081ff0f2a0fcc18d838f30065e3ca6f94130aa237acb30837b00c6519c474963296e7176ca6a83c719f6150c5e38b3bb12a08a2599c24105e513ae0b884ea963f17b4a4949038a8e1b3c481475186221d443674b0582e216dc5eb46cf8f261b3a56dc1712ed52af62a398b0955b10f43d34a7186261d74576927910b529461b6844b03bd0c5e9d0890f1711095e12b8316948b112c17d4a2d945a2c124f9c31b06fd27961c4836c84bb09742d948f991f227924dcc9b90322065c81d49b9a04e068c86849b1a1e229c48a849a188024b12322c75d0c8923e6c258b3a902733947244569881e15a4487424f8622093ca8146a5b21660fc2d044eb8b6e0cf21aacaad2e45097612e8d2505cb500c5b7930f0f725124c238ccf083a359c60a8cd918a10b5e201985484bb2ad416b825d02ca300493880710d4a1e54185830903fe495c13e8deb1026563c09082a506aa13ac17182e503ad204e306812914da067a352c6a524e20974038830b061209f460081ff2cfa1e5416b816510265604306958f024225c427582e305ca0762409cc0124e20974038830b06120b5c0b28812848b34946b78cfb1a863144122985a90270fc438381ff0f2a2504bcf82e332111f4e72b8e01034236f2365c3b5084d173e20484ca894b26c44d08f4f031a3c7216cc1d711f2074a0a5c14b0949082e1fb83f9063e082c1a842d784ba059416b927100e20c24352925685af09740b289b924e201c4184830b18021c1c3d187990b9e0b5c16c81d90d4b056c2da425d956a1a9455e816518021b2ca04825d0f0205943e989e084bb01c493881652da6176c03892710fa60a9427389f31a4a35bc67d8d4313c2150c3b48167099a04548719131031a416a08ac44f087240e48b8916922c6615408a825d25a51b2e365860d0fa60d52352ca4510261a9455a48138e862942352c79906b2300455e816524e2629c2ed93fd0b262b6c2a0854f08e62c7c3c0942d1a4a35bc67d8c911ac61da43c787590d4a204c0fc8b330856314415294e701552cce1888313178e4e1460a4b1f8b6a056c0e9968705f64f1c2258b05a05a3d2c0ca90c295b749c40b28abd0bb2558c25d8a1905492af655a816515b62af43e94af1810225045464abd82ca2af456dc9e115a7059c2da497f9f46421c0d0916892e325fc4b84abd980259f4938816527fa55bc29f8abd0f4610cc38398632fae286255ed27127fa14fc0b585930bb62864beb8d2519f602bc6488b6f0a860f34be5887910ee212445685a1162629bc74f8bc6955b49144834aa388964f3254dc36903b10f964978785072a0f924dcc0bb137220d24bfc97f1eb2068c7944a7d8f5201ca533c52b01ed0406b95810094a31d1441a9812947b27b496b4a259fea479485991b9231e051e06781468fd31b7c3f485208dd708e4adb46e1a1c63dc40ca905a8cdf1b84375851c827f042409f866f0dce00844074a199ade34943148cce8cf7)) (q (ReplayFast.packedGroup 6 0x7940f384c106b6087432a95950c0a52e41fb8d4d046213341c887868463145c28c86d50dca071c0df968705824fb4bbe421d83ce1304327881724965ac44d2823084231e6401e82e506b60f5c22f9359043a109c1de816b106a05fc0c187ff28aa196432d851f2ae6173405e9687102e22641e383f907ee084c1088395074e11e41a889dd061a11ec1d483e510f21a7c47286eb1b250ef60eb81d51bd60ef4252425b879a241c12d4689aade52cc44c421d88be037410b83f7043a0e443c282710fe1087632d945526b213043cc835b102e5c3c10e847b09261a7c012802b27d6203c186816b0d1108c6bee924b0c3e1d1c11891948d130f341d4887911ca1bac5c08d411b1a1db434446eb9216362210ec06d017a5c3c092961f127e4a9c24986e50cfa0094015821d05864fb418180a9034d117e22f86eb0a5e1002375c71d2fe61bac3f3874d12b11fde38e97f30d9a25623f3c6eb03ce1c74bf988170d5a1b343efc233108256da375c65b08be1c74bf985b10dd6109c28f80bd102e1ab4adb82650f091ece1fb87f08a3f076428f81d68dd71c74bf986cd102e1ea452d445f8e3a5fcc37587b312b2117a3d9c73b0e9b1ab4adb82650f15117e37585330a5e1cec22f874d084e13043cc871d2fe619ac184820b0a1e5a1ca20869d2b860ccc377870b021a17c41fb420b89821c7429081d903ae12246f58017030655bc54c820b11311d365f3845688bf130438e97f310321b34ae6807308f204cc0b4874d0182143ca8f880f0c3e1bdc2e6845e8e9b074ca5c94b28e771c74bf9864d107a08cc30f46eb89821c74bf9961f0a2e030424486f70466256438e961f017a130428b97f30182122437b86eb04671ab411995b68def230440746eb902e196a366c6ad0dd5043e4bd96f2807700ec08786f70bda0f340b887c10d991cde20183ae8ac7107c062972b03ae158c0ec469987fe00e211bc2370d5a1a62366cd3d0d9a30b2200c73508020f346ac97d10e5e34e239ac3cd17022d8c5b58b4508062c7a397c87b0fba05c42db8abd194d1c9e6038c31166e303c20786d182e2132a1ebc03d261e0f5a367c13303ca0752366c40d11950f5e1eb87bf1a76318c61586cd1a2117c62e087868b8f05640844105820a062a2ccc40910a50f5e1eb87bf18c50f5e1eb857f8f7e15522b1c305020a0bca1ebc3d7007a0b942b187bf017615fcba68d8b1a76328468886f90c061d542a1879f122e2444c0488c3062262c45ed82171ab515fe3df80bb07ae34ec5be8d8b0802198c3b68d110c02150c2678bdb042e356c0b897d1320221ec48887dd1219158e172803d07ae09043df855916fa344469d8bdb080218042a18b3a8ab31c74bf9892f29721ab42d8807312b220f43d480bd0cb2587c30942418e9a0902292c5cb0fba24a4201972289b71f046ae44d98e6a1cbc39b86cf0b8d133e3c983110eba554a12dd477166d080e3aa86f90f3e245c456891911364de42a184af08ce33f43f294ad0ac61364292825b0406166441b84ce86ab1f1469f4255881e0d52106c9e917ed00f6106803d04a912a61e697d084ab318469c98472892500c66d8d8916f63364614403d841a00f462483d728065124c238d3116c22944602403d841a00f412a94032892611c62e8c4d187a2cf45f285ef31d6089c6c742559b221e343cb93ef28065124c23870d0dbe31743b68be5187a02bc59e8c4108fe089c3aa854325b655dc473830d116e4b443a485930ff220048cb403d85ca08346c8940328921ee4c2383fd04aa12a426d8559062600f466c8b688ab30f5c6058b350bde05c431192832fa1136e6a88c21062600f2254c3d717e6335c5288b5084ab4fbc36f86e30f720ff4c23944928060f5c3cb84a90a0e1d5430085432fee136c6108997166a1db423f92fb24f62fb4188860511121564b028b8b2d6209549028a4728a616c41ac820b2e0614d4268450797f62d6c66c8d0889532fcc3668cae84ab5ac432b420d841a34ec39d820d8a0e08346c942178f320e3cae4892f29720c6c2a787d529864e143f783f90be25194359420d85ca085c283855518c60f5c66e8d8b08fe1c443b68a1d14421dcc1068d5b0a8e17bc31184b71d361f9c4ed88c9118e1f7445088e5116a246c282928d25b615fc40584a901a209540a49548841b318c1eb8a231b1633743c680bb1a221d5430085430d9a30ac36895070f3e2c8c37c885919424f3c44488870e8e083411d87268da3246448b88e52f2a4a34188869f125e2f6a283c2170f7e122c66d8d8908fe18a438a8c61142e1da41e684032e46201449389251246228447288b524864a3434f82550fbe30a440693232f8e1b4428387b30a091f7e4978d0f062e2f623d9c4a901a2343c76a854325a21fdcb70857e8ea333146578b51081e616a10bc2171a761cee3df8d388d371ab43c242d18f8233a210bc2e5042e364c631855531a60b4466e8d5b0bde05c43118e9b25061f74be8811912362df4615880b302d0b4666e8a231a221d5430086cd18561a6c65086f90f3e2464488937924d60b4234dd3cf0c0a58142ac88890e8e08fc34d91950f022742366c3ff2fed0b463aa86cd16fa560cb5e82d08d9b1004c0392fa842f0b943df885118c2085c1e684030d9a5c8c49188c50b963562366ccb130b6332210bc769079a100c66d8d0f2e46) (q (ReplayFast.packedGroup 6 0xc4408b838b0ec664cc42d88610fda22c4330979130e6353a11bc3f9045a08dc1bc82d10c6605c42f497f505ae1f045db42d7919a4cac41288c710ba0f4c127423787f208b43b48237081e150c1be85e905ae0f5a11bc3f9045a0f4c18882370eba105c24e876908060c5cb9144178ed205c42f48902846f0c4439b87c119e908b655685db045a2f6c11683cd1a2226546ad422d845a08dc5da8d1b07a6265211bc237079a100ca498bbc87af0f5c5d04237845a150c3b4823708061914417422d882e32a46718bab0c4e12dc201822c882f105c1eb8bac882f0f4c201949319e5103e3e08bb0880333fcb9142119766344c67c8cb307a608421fcc60715590ebe0b885e908061f821bccca9173e32f41bc8cb486df07fc3ca97de862f0c5c4914255998a32ec57c840309d508de6628cbb174a100c582422f846e08bc12a8b5516da2d74bfa81710bd2232446388cd10922174412932b079a093c5968a6f286e2b5cbe48b4684ab0954a1b83af0bd20dbc38a8b4317f204fc5b043d7879a0ef6201949286df0f34201836e875f2d7c5a683cd08061da438a9723124e248c9218317300e2ca4a1b8a6f168261ec568425596922d642928b56845f08dc12a9437045d0e9e66083af199508be1d383cd045e5f0c6ad43af99be2ea43b185fa874f32cc6768cf90b9623343ee932b074e50dc63f43a799f205c4659871904f61e4c3f58d0724fa0f1cbe54255a86e0952035c5e900d50df63e08bbe86f31d7c2fd4255846e09542ed943306f20df42f485ff19150df6207827b06fa05c425b86270f6a0f34962437d881e31d46718cf132465c8a1bcc37d195a319c65586f5079a0de21bec5e90bfe31aa12ac237079a103c13d825506fa01ac68d840f0ed218a4b91949308e2248c9219807081e5c8c4938717191661ecc67437d84aa103c13d8751074d0956207827b04aa0df46398ce3095e05c431387b525890df620787690c52524c2388c750d4a0df21d3ccb52f7a31a212ac40f19561b446544237a7fa08dc5be82370c0e629c0c18aad16b62d445b08b4314de18a45628ad4846f08dc12a827b0c0e1e4ca198aad314e328466e8d8114de05acbe587190cc262bc59142558c0e50cc55698a7079a29bc0b5890710f221241d382551902639469543a798de168457c437d975a29bc57f437982e212cc2f6820b2de10dbe5a594931699096e57d85a118e108de1e3923e845f09ec6388c8f190e05c42a384b70c462682108c7630ad1082e39484d880730f5c01c8c60827f1da43129410807b05c434c403980724c3c01e403987ae00f4172813f04b600e4428403b850a1cb201cd74d0076145410880391a8230c46b0872f023105a639297f3061900e66ac8171079a232c6038c8519d6151401c403b80761c9406284c124be01340b486512d622564117861e82d3084401d925f009a13043cc85330e4a5d34062820b09264a3c0159705101e19340b4421197ce4d5a0b4c0c50e4a1fa4108928f014e08dc0e5816b009a343c1b7878b02d255ccb19870324621fc20b4c78b009a05a441c87f086df0e042e08b8d17b20f4c6b2833a846f59e46f58898842301341fc83f7082e62842e092990f15082e01d925f009a14cc392974d0f2608dc39d897d0416350461898d31a2a1dc42a183ff14e217c45ef420b818a1c943cc84c124be1fa41bc823717ce082c1b7821103a637ac07b4211a4be1224026872502d605fc46081cb120a08f4b88870b2e062e3409181690702175443b885d04210dbe06284c10fd21c9406c928b03a600841b7878686f30fe420b9619314100eeba697d700765d3406285192fae184c96b84bf06b61964249830d8e4a08dc4ac425b807a04fc17283d704b62144ba6853304820314392928f014e107c18685150c26158c0f2865329720fdc0928a150806634c3469072861b14cc12084c124be39140269705103219343c3425b807a04fc118c241018a28f210ed4ff107104fe09f8850842f1ec415242119a1e0cec5ec413f85ca00f41eb813f0a5e1004172803d027e14cc1eb82112d96286c235421185ca00f409f852f0a660f5c22f8211042e109cb9583bd02d6036410e82310b821e2c34f8c29061a096cc71430d90f223946c4887316f508c61fb8688843b1934b3e9084842f4d1422b4211898214bc299845f26b20844a5c83f7042e1e1c1c88819008e0b6210bd5952972036434494b3034e07349f68a070a42013440c8786842314bc32685b12fba492cab980d90e8606cc10b83f6827f0b9401e83d708be04fc1188211084e0c3410e8654861b4d640f3864f061a0de406081c3037e10c498d8d5902e243e487d908f21e617a4318430da6b2145439383cd0e6a2944189830c842308c49ac81e503ce0df432a94b90bb6184c1fb8d4d0f0e0e44266888f079a071c108868d20d50df611881e503ce0d6c22f864f103210041bc81c703860df44c9878486f34a9c2764351838206f41bc430d9a6636341d78d52802b146400a81d28463196410ec5db1b2608469ac83cd1ab2524c69c413f807a0b941ad83d708be1e64260821103ce07949ac821d084e08c432a88010c0a1e0caca830d06a2558c2a78787027e58ec0ed970301821bda1a8c1bf2ade587c49f85190dca131c15f430da7da0fe451c91ae8463193cbee9705037e124c28c421da6b2) (ReplayFast.packedGroup 6 0x8be6598b5515f6096c48e9506845b2b9c59c85a117dd080e02b82e50f7e356c0c2980f04fa106420a83e3045a08bc3c6824f165a2e745d98991131e2e3c30186f900f21d542a188d90ee2080c3cf424f845e1f1412b824f053e245c5884257ae5e30bc6528a7512660c3c12b429f98560c3c1c1821f049e245cc878c7f1936180422c880b1931093e42e824e842334446158ca1126e180410842578df22ac2116cbbb19da321c1168c08840724644888bdd062a0fec472828f04062f4422c842917a9093e6158aed1a2108be5d48cb318e22fdc116c601022e084637c830f07062ac2068c38b042102de11684d4815b061446c405780b24c3c01cc05718c6015c624805905ca00e402b80ad286e08bc1278725010a031416384f9186a31045758c4d0a86025c31289af1d623c4446480d1113602dc33b88a4849f30d459e8c4117f2313438b813e846f1894352422f988202bc11740ad989202b4082c48b18c502b638394370f4629bc2ed8607046e02b4127989909860de461a8c41020a0ff414f8769135e04fc46386c504ad0a7e2a38b9517d2045c3ae877115da216c43088c310ca22c426a87db29c10416b3c81052e39093e5378427188230d412787690c4a26bc2cc8ed3118e095e5c88be528fa0b3a127c4270e0e1e941e38a6f172a2fa459f894f022e1dc41c1959f1afa0dbc6f840ad846e50dc0568c351882318c59e87690c4a2fe4c5f42378e0e1e8c114c607189902b638387a30c0e02b202bc059261e015a087c2790542210c461926b2501015e11482e50072016402b81710b7a095c2f4824f053e5f0cbd188c9119a2124412932b02325f245738ad70482031451e8533046e043c621424f879a015c537824f053f50dc650424f8bd205c4bd188c7119a2174412932b049e2f6a12bc2291a2108b6c1585a0845308a4172803900b2015c12b822d286e0f342018c8132062c1a12bc057045a29bc2f48171079a100c2f5885b176a0c4408b9933089a316a116c057079a100cc2d420b89660f0c1ea820a84530b9401c805900ae08a467381711602100c2db94608453339c38387a5078e1e8c2ed83bd00ad02b6c4c8379046d015e1d4822d1ab6346c2a1876908061f045099437191617fc1148bbd319e015c5b480c5015a1bfc49f8d4b0a6619843ac810f2faa302a056c725018a1f04509943719161bf404b827908060f3468d87690f460e9c60583132b6621e443b86a710924d540b582a105ea112c1b183650446049c17681d30dda310c96b4057a86e322c20187690e2e168417b88471086015c45a884f18164df411294b9071e0c6c11180ad0b260dec2be88ee84530f343c983110eba49e4114422d8c0e5f74b8293fd247e50cc3d1818308ee0f1c36e86f10e0e0a6c054822d194236041c38b22845b5f740c1970524961544016847702d61d1c2a084030f82284c1688303045a0eac43c88771092215412b829f168617fc12a429f8e2e0bdc9be839d053d095e9bc8793160e2bcc56a896716321da42ff8467318619843ac94ad239212c425a825711fd0ea667986072fba4ff43d1816b05365bfc6888c7908061f045638a1310f20b4442485a116b50e9ea5c82410c9e158a1bec3052bc90b46b8284c105a10de6062865102d227b2186cd5f12123042168d7d71c8a1cec1868656846f09042b1410f818a1b7436d8337083e2f240874211977e0e0c606405980720b94108823728065124c238c5d05a230f46248b3d17ca1c4423f84b70c461db42a3822725b6238447388c5114622dcc7585050af2176c02c42d18cce313211bc21118c60b9401c8211091608dc6249437187a31043b485470bd261541fe83a5118e22d442e88ad0c4a30d433c842f086a2f9418b80091722316408b875d13aa1bfca68833e846f31046248c3d0c523134117d4370c0e629c5568a69030630d45628aea842300e417282112806611c117823705a25fd4466932b02e21ee49f783fd0daa1e941e3806b28ee09ec59a42d1a892199c168433babbe1682168cb691a36354466c8c0a846f51242838ce6845f500c6578667286e2d4466297c318dd08b613c827b15a9084601c82e5045e08b4108943714de337468897311ab605c4bfa88c9119a2124412932b16465f24650422f842208b4117823705a2346c0b885e90a8a5fd4466932b079a100c1d4873330a90b4638a83af05a10c5ea5c95bd0b2615ea168c71514de50dc1e684032e46249c4919243300e322cc3d8b0c846f29bca1b8403046e338c57e8c7302e2518413c85ed1005095604b86a6846f5c8c3518cf2845f29bc12a422d842208bc3038a69045a08dc1d88a23083e187ca1987a3050a5c3436a9736846f122c116c2110c0e29a4b82822f286e50ccc53847724b608b45918d811a220e1c650422db14e05ac3d383c72e0a11dc3d18a69045a34ac6408ce7070e2c1a116d70508ee29a411b82d108065c8c20089230626490c5638ae512d208b2168ccd315f231bc64180970bfe3e5a11bc6f11a0231e465796ff0cc2100c314851a845b187c20f97d2842308bc1fc822d046e55141088cc119da34fc6908bbb31be17ec2f497f5022e231c456885d0ace1dd419d4211aa8a551c10883a7079a0b440b885e92fea188c46388cd10ba22d4412932b049e2f7408c9435171e11ec23f923317a90b463c98bc11abe)))) (q (q (ReplayFast.packedGroup 6 0x87c0dc821106064fb411e820f046609f407e82368467015c00982e50162087c0dc8211047a083c1198b7b01fb268c6ac8c291a722c846c4862501f908ce1fe87d9301e30a45908d89193e09145bd420f837208449f68303041e09f4119823796c62cdc5b58625080e4712119c409238a35643128d38841f19aca2d81b904224fb4181879b041e08cc5bd82371ab108ce38e866b046508de6148d391642327c3b88236841f19aca2d871d2fe61e6c0c284c1301e153c1dd8085191a1bbc37b820f0e1508f610f8d9284675d9ca02852b038e073424482fb256e154a0dcd76d07da5dbc0dc8419030a07041a68d591b2630a469c8d890c4a51ac8c78447223d087e3df82e500ae004c058821f044a1552117c81125ad089620a831d0f364ed4ac28fc1125e1564133897d09f9087e3df85550f7e087a101c3fd04fa080a10fc0b10026015c10f82e5044a0f8c6158b23045e2464a838d10845f2c8c5be8a231092215412782570a5e362c3ff871d0f5201cc2e0869a844b0b9402b976d07da52acbb781b9030a072c1a683e31ab617bc69d8c2b1b022df46c5823d10161c4c1138919213a463c472868e8423106406292e104220f9a0dcd76d083219ac0dc421f8832031497083e72eda0846918826324e6147a103cb6d080a30420dcc71d2fe65db4bb792e702fa06040e681b90d3a5c0c12f41b987da0a0438e97f3063a570cc8c82e1058608cc1cb897d127d05a63d88898816321440dc82e50026015c6c980b1082a0c8c108827d077e3f04132816b16f635642048225099634e2058c0b11a7205a420c92e107ce5d3413e8a0f193e30a46c48d59077e17b4203870f045d05a65ec80b1279205a45bd8c291b123564195862526aa2494c854169abd615045bd878f1852362410f8d0e81631e3c335871d02d234e45ec8c2916f61da4187829f1ab2151c312990b124a4d5410380b11afe088cb88429f97b21e3c3cd83a3015e57ac687990b0a82045c3ae89252fbe37fc47f421f8eba087a132c41506460efc0be888d25c21c9420982f307f612fc15992a284b724dcbc8421f844e10443878663061e1da410f88fd2aee219c2bb8366847b1db43b88c24837306e42bf40d181a22e1c1c48bbe83731efc0dc41698e3a5fcc0b442118e3a5fcc448823c8373004c02b82e504b608445ed81b925c20f9cba68d3b04c632842a3923931d20a7a0dcc2e500ae004c12d82110bde0f8c05d878d0f362f6c3ab8d3b1b162df451185470eda0994615841506464ed41df964302d60a7c650852f1a2224dc0dc83fb06063ad482741b98eae02ec3cd92e703721e7c42c821327d65c3c03941b9922e246c456882313aa06e423098f6853f63b4c8742658cc60c3c1138383080a169a108cbdb1446084212fc4890059096e17280130e3a5fcc02b8bdb042216f42f7823d1a7630ac2a3877104b621643508d80847b1c74bf9841506464ed43668a7d0479096e355846d2e2209949de42119ab62244108423d8e3a5fcc20a83230fee4ed43668613138508461f18d5b301e0842101c409080e2cc20b4c0a5083203141f38169047a075c0c08a990912245203cd30900ad004e02b93090026364c02b8203002601e412f8d39063a5c5c0b585bd197e151c3b48cdb096e172446387dd116a24a4428825b12ba30a212fc0131a72004c03c822500f2004c02b82030ed2151c66d98eb30aa23345ec882507b619e421d8c2929fa05aca1f8d0e84b7105418b422f82d61f82101c0131b26004c69c80790026080c112c5e91a1d080e3b480790a8e004c66d985508122dea009c07900ae080c11287bf045e0c74b8b93c1078e330420c976d161605ac009422f99ba188c9e083c7063a5c5c0b584192eda2c8c4e68d10802712dc37d8012840701e402b82250f7e337412d820306aa2c2c11789192a0e33b2117c6fb16ca09dc17b84b701761e4442498e7131a523c6978d3503f2097c341420399ba17bc3118e9b0fba246c14f8cf7040608ba14fccdd1d361f7448d829f15ae541c5ae429f99ba3a6c3ee891b1192239431180bb0bde080c1f1880b1632097c5738429163a5104c1c945a84bf0c743cd8415125e0e3ca5c95850d560d643e6425b80ae337425b94ab2ede05ac12d8d2f07c61bcc009c01319d9096e74d87dd123617bc1f1880b1b01095e2028713291508be5bf874b07d5080e25b85ef0f221bec1f582030e5623249c0422580f21efc69d8bdb0bde1d5c66e8e9b1192231c3ee88e5115a246ca4483e90aaa216459189371a22097c23096250d3e1aac9468d8a843f1c5c208830f290e61f2101c3eb0e524c8203cc05705ca080c6ac980f04fa0ff420c841500f2364c0c2976f04fa105420c83fd301e2d4c66d821f16c632146758c07161212bc2ff85a1012e1bf43b5884310961a94427889d044a13fc26b421fae46249c4248c9f25ba2dea03cc22f1a822f7c6708d15194e2e04618868d061e0e0c3ae807915da17fc10f8d9510c2363445884592f8a097a117c3a3045e2ee45b18ceb180e2bb43b5885b123e02bcc85422f99b65c8c492885d1a1e2f645768c288407015c17282030f7e356c18e878d030a603cc2f976f045e0f8c12b825b0df6541c63f8b5d0c0612bc38c82770b421e7c421872911d9096e5818af50eaa1804a48425787c62464424824f9d6a2df465097eb1645) (ReplayFast.packedGroup 6 0xbc2019c62d2b763444331876d006506ee31681bb0a4e327a0ddc5370c2217dc91541b98bea17e463f41b5a36e051c8c640a595f22c1c2a38af315ca17b433c40158026029402b83c705ca005405bd4330bfa539ca1b9529040601a405b85e90bda31e205bc4b7286606d40db83a51192226c05b8c8105e234aa05bc3a50fba24a44668825118e2174464889b0e2a12dc3c79723087610d405b8b9905e262ca0dac62713022c649c088c7115a2c045798adf022e1df2052c0a505ca004c2ed80570bfa06940da848b1a2234ecc7588c7115a096c50941b5802a02942458cdc834b122c6ad40a580260b9402b8015014902de3ae81170c6a0cfc14981ba814b1e8430585db078e17f4a73879b034a06e403380a50e2a12dc31394790cf24e0446488c7119a1f7444d88ad104a24a40e881b7016e2e646408bed022e1da4b91990b08762d0cbf481b4816f51e43cd80970dfa02dca7d82f108c2084408b81ef1799084604b95270d0205ac1088c0529fa2d82108c43b027d06de313947927021f7449488cd104a19e46738c7917f65c8c04b80b708762d6cbf481b683a351e456f8b0115e6045c4ea877d08c207bc58c40a595f2064c6579479174a31bc47880b7022e025c4638b510d022174143816b15da5c645f9406995f232bc5d28c6f24fe334a033c60b0bfa33141018669161a33cc0c98bbd1a36322c08b8769012e1a945b48287014a01a46a8847f03a2302c14694d30152019c22d8f2083a32bb40e8895c84072c346798d4b177a49fc64541b98f360f1c6ad8cdd2a522c8c68898df0372025c5ed8d3b126e63ac3118681118e02dc0b5885d16fa2bb4a7e8c2a8373637c6438b9d31d6231c45689d508c207ba0d2c1252c962a9cbef41938326189c3128cba832733143148d1a82a305440dc81a50326405a0dcd0e920c90546861913d033240b208ac11520ca44f40d08f7c822b19d40d281a91e310056009805705ca089400083ef29ce5454afc927d02fa1b5c622802b0aa6516a000c2e50026015ca7380010372080c3cd822f044a084400a811502a208ca08ac3030fe20454b2587a701ee25c42ed816b04760bdc13b8b0c84070c1c36e87a48373539c3cd822f24fa54a20a8c1bf2626194449f931e822b1fc4b2581a680030b9402b801329ce000420a81150372085c0a882030915054610b83030f3608bc14680a909161054b9583b906464ed40a881250f4208da10bc79b045e0a3405484152e321b3cb0486dd024a085c0f3848b0f4620644224217842e129208ac41529ce06e408a420383ce0c8c446841506a22694a694115a9ce1e6c11783c7022a05ac1128d111646356c6508937100d05460be8323111a1054112879b29a6097c2a9802b08b605441bb8c950f0905469da83912e7a25f4571837e822b0c0c75a828d015210543679609322a049417d977d03ce10d4369821910325a04971952880030b9402b879b0026539c117801502a2000411983b509160844181879b045e0054112824d022a080c12291c5081220fa122c7b10c4a3da45838097190104563ec89a3022a10e410181fb28223e5404b8b008467122c3cd822f002a08441268d4d04220c0c11282330fb21b843d8823b040618945838d311902091460242338fb2268c08a820328f207ec21c96e709a907ee39c8af2822b08ec17b82030c4a2c1a000c2e500ae1e6c009822f002a0844112830300020ee41d988f304650006245805705ca004c12783b504220c0c3cd822f002a52cc0fd800105fe113c3d8913480030ed40fd8001022907ee0fd838d0f62056621d9130822b147c0ac881e80031e6c11283b52e5624840be83b7046e1e8412f89a30ee600042ed816b04c6144c28587810bce15041018277047604545ad42778b9e0bdc58342038fb235441018b6918162c341228c8a846f10cc21c8236849f0844181879b045e00541128233049e122a131c65b0cae1e84285424f824a592c553824e84670a9417d823b05ee25b45834015810a1c7400a415185ca015c00994e70f3608bc13180570026539c108815107720ecc0ea92751d6a0c0c17d422f845e08ca131d4e704223ad4181826307365cbc6a689372099098ea7382110f36093413183b7037e09dc1268c4327d6146213bd3eb112d098e11294e70422093413183031d6a353413b90e10bd217b463f427783ca193c3c3963b0f05095e37e82770675093638e97f312b21ab43ef415185ca015c00994e70422505402b801329ce3ad41818257076a05441cd972f14aa448a0a8c05705ca004ca738eb50606095c1db83b502fa02ec112879b296610cc3d0825f04c605443cd850b0a3e207c0ac8a5514c105463b980012e5605ac05d84f90cb6631c06987ff0b26205c51d851f049a144c13292cd028629540a892cb225109966888ca10bca3602131cb0f16da355460882070856323a12fc71d08ba1bba12bc0bb05f6093e3cd97de847b3dd4b76913284772da43128b60846f04a41da9084802b548429595ab24b6005432d42338e0a182c29786b909e64c6c295888e845f1c74382860b0a5e5d9c890852b2b45089630381852fb9004e07e8013041f57dc02b40fd85ca004c02b80b1041e03f210fc6fd0cc609dc389833a841f089442841b9850e4b8439285d7060602941f3823504765b3411740fd90a20b9402b80130162)) (q (ReplayFast.packedGroup 6 0x4c3c3dc9309308e092453281c5038e0fdc00a8a2504c618ec4ff440f859e5cbc30d862101a2492404d440b8eca4c243d9440184f601aa183c307099a4ec21f6c77904790fae8378f85034245221f4c3b705490f6e597819e87b32cbc094434dae560d320f5d3f50f4a1e9c30686db2475063e0c781ea87af31343138c3c87a7053409785008787139c6dc8b1b0c250ae650f82b8877f1cfc3a197de877b12f4325863b22b10eee0d08fa4877300c43c343899406191c32581ea859310dc164977c86032ae41254293a34a468c86b8fdf060246820d1c0b103460a4c0ca8f2f1e12051c7b042c985920e221dbc63f0c7207aa1d7d6fb0b161cfc3a1832c875328fc2c543a7808e163c2c593c30e7e1d0c101408b83a6163c4e3808a83e307c4c104389969e13bc5b3862716e1089600a83f72f4a15341c4419987362a840cc8225203216fc06842cfac7235aa11ec23d2ea20b3a1ced13b21ce063483141a3a01e411c7d78147209d06460c881a32ee109161229066859f0b3c89942d3822e0b4a102d20f22fa480c102896a851b476c14691ae86bb48ec04c84ba867f57b4c6c43319ec2411c0d09118865b044cbcf41539f320684841414982a605220fad62705d2050e13e833e827f15240e58591030a05fc1ae87990ad60cb421381f5316e627c24840078286098c003813f04661124198438d8d261e221c4cec51d8626221c3c02d104e566211cc58f009a20a2101c0c10a2609fc41541b79f1206dc87641af809a08e44ac40a5814a080c5d84199ae8206bc0ce81991e3106be79c81af202d0dbe1b780d08707258c201825e86ff64240ec89412e3d0de609e81350731085e10b8cfb0bd2350a1bbc3f50832618a1b7c09b0c4e5cba0ddc5ab027a04e40e796230a320d9c04dc1bb013628021b3cbcb13c50b46b95813d0699053e84d9131227e447c0a38fda8293053c45381492011063e1688f25031e4082168c1a1031a3d0212ec25d05a10d8e7838fad03423f421aac9fd0e1207f454f845509e10d4630981fd153e209a1a6d9090655031ea5089c9018d08361068c3e867f30ac631840b16f90cee27f84fb1fc50256156809503ed0a7e14f91b4866b02040c5801b065509de13b914a865736a4414813903150c5e21383031132069c13e8eb4862b0bdc58643078b5e01ca17fc6ab0cf901063358bf0807f010401f8fba85eb04f416b81d485e704f4a9f887485c35aa40338163027a267216bc13d083e6132169d42100061afa168ca0b2291098e8ef90ad2366098c7f742cf90be40b214fd1e1215e3fc40a3918a852742347e2814721a5064680b819120590a367f690ab028e461a143c5450cf10a068628fd3228a0c048a3427d8806166213bd07103423e1a131c1472311001e7e990952232001c892413f827e467212fc2d31add097612e81910346407a12ed0c9032e40ca00ac3db002906d67f981b52161096e4dc89b0849f63f4687424d967a2d6c4848b34848b44fc0d08f7e8477439482f818d226504960e980df01ed048e09281232a5a04c211bc7052d9224fa119d4a7178d080e1c48b8480d3478c872819920bd000600082030dd2500ca24984700d22e445958bb517162f4c66c82328407000403c80690002500ca2498471656080c5da8b8b17a62ef42e98233a61e2e92117c0371f2508968779075032a3e2a101cbbd0c2e2ed20ddc09b174d06de0ca907280d300040348f9300f104fe7f490a5000e460a08bc06f11a102de0ab81088163413c7b3819521b101a600083db261e500cc2394490f72107402c8069006e1f1c6148c61070626ea034c001261e1ee420e80590c5a611c1ed806907ee2584ac6958705220e643f8406980024c3c3dc841d00b218b49f786df308e01a43cb93fd01621e1c3c1814d052258ea058d7df03c218b42c98071016e4ef41c1878101620df44c440b798162fcc4a28bfa816340b486181172e0101a600080791f260004a019449308e01a40f0862d0f2e4c3c01b93ef0a6e1b8c36f814d2fbe49c40388a6b277a1a7c3c0893913c2187431d8ce7022e40ca052c38307162ff2034c3db0002004c3e380690dd2611ca24940318c230a46c48a5116f501a600987c700024c3c69c8cdb31fe06ea033d59702c628ca019c405167d00060198001016218b46ee403380021f0c0584015879a0f8c5c9400180660b9400a92510072539c93e952900660b9401c8001002a539c034848b24a249f43ca87a50f4e62ac36b86dd2fbe0c1c033820317322ebc5c58407027d01a624583db00660b9400a925124fa000401c94e70f2a1e9405b86d70dba176cbef830700ce01a4a3c80a50cf206dc5f6927f18350866030855a80671f0c5ed87c3043234ec6ad80331942240446388ad0b2e3442019c7c30432356c69d80bb006618b43ca870528121e94a738d11126e26ac5918597128a22bc66e8849044a2df475a83032dfa3604bef833502ca415a112c70507b1086610c803303c21f0c5ed83db27fa539c65081b91a2224dc59185972a62549a019c03304331f0c69d40338f8600cc10b8bdb18c6356c688817105ae197a10bc5e30bea33ca019c7c317b61f0c0f093fd03720f6c6318ca11446344449b87930622165c01988ab116649ac412886314ee549c5768b7d164609746154211a65a58b2101cbb5190254ac67341d1a592) (q (ReplayFast.packedGroup 6 0x40e089813d13320ebc1828262814b00040348007000a048c38395dd014a037e5cd813d24ba163c3a3934b035e4f0a068c77b0ef21f041c59107172a05c4c6840a5827a07540e982d7145a5ed450987790572267c5224005800a001c00095dd261e07d204ec81f24f900160348007000a17f41fc4005800a00049848220800b00140348007033227ac002800103321ee40e294492785026e831877720d10016034823327de1b543d1800104661ee403480072bba51249848123000a02940e5860b013619349e1409b800208cc9848069000e5774a01944902461ee400280a5060a07340e593ef0daa11cc24887a5078e06dc147809b048a0d8c04e849909fe275c61e409b813611342af809b089a0d9a052c0f7145a0fd422582fb2e425b8c25582b8800b000411993090f72512400281cb060a5e942a692de800b000411980df000e048c98487b927de5124a0195dd156e00140cf815112f2029406885e91545001636f8069000e182c002800700d2182c0008139024657743ca856f0cb6160cb11819114da1d242b596272c7e284c12689e103760a4c2278102837711340dd4191a4fa1ac412d8a130ef20642119c0010443001caee81f58916284c2568c2a83c7122ca9441998002001caee80d389160ec2051c0e50a75001e03487950002028c1ab813d0226048c0f18785033221b40da8787077223ac2a493fd259e1c1c37f817f03061edc12480bf128e496c11083d111160e1c0e693af0be6034c00341e381460556c238144823b030449a40a380d20004051811d02aa06fc0f182370369078e08e81a3a61e05120aac001023a4c3c034815502461e140cc81b50f0e15249fe95eb0ea61b5438386ff00621b042f997d7062d055608e930f014652cc0aa411d814601a43ca800103465aa410c81c1023a06fc3dc82ab033206d440a878707725a7c2a493fd030a05fc04c97b90e0e1bfcb6584790aae0f440fa829c8347028c034879500020aac0918199036a1e1c2a493fd030a05fc38380310a6e155c92d83d1047a0fac119844d03c5028e03480010346000411d83b90002028c0a294490f72071415d93c2814701a400080a303474c3c9248270814701a4000828124ea028c0948a2d01ee0a943d081b50345028e14f8001014600c4155ca13054f3e4cc5e429f800201a4a6a833f03321e9436a93ef0289028e03480010476028c1fa833f261209c2051c00100d21c1c0da94e703fe0a043ca87a3014658744cd8db9029a4ac2051c00100d21c1c0da823b05620adc155828124ea012495795f30b12183405184e7104e05340fb82cf1ad626a41ce940328921ddcc3c843e847701a40f580008323064411d428180d200041408123145a03dc15283b90347103c57481a28503074c55b96872bda09c60cc814484c704f42c7858b09221d1c34a934a8493070443a8327064a57fc0df96a9027a060c15d888b036a0cdc22941cf8bfa0fd491f41b7876a0fd20dac3b90f49068e06882cf0c32026a0ccc7870062261a0aac7cf1ad61f0c0f0972f126640b20a2cf93135101a6000815500d2012409a8145033216ac3c58271107225643e8419984c605140008069026a01240aa819901da068c2d59593060d068e03481b5033305140008069026a01240aa81990b561cc43e84199800201a409c9275028a0fdc00a813d0ade21449f787b90dc6072c0e7923b047603dc0cf83c30c26196c12e84e92c4611341404145828a06060d183f6828b05540008069026a4aec034927500020f6c092c1cb0f723002034c00100d20fdc9848199028901a60928155000201a49848181033357744284181ab1657fc20c83c12c26060411c406983da055409280ed000200540a295dd10a2500ca2493ef261e1ee4c2383090dc607040e393c308de48ec16280690136029406885e9241a481c27f8ff2828b0554092958b28063002092c001033257742058001033257741318001033257740f6815510a24c3caee944926624fbc36f8797024a06dc0a283ed142506de63d96f902165e920ccc00103320fdc1dc8262833306649878c00833307b40aa80010332067c0d98c01125a0204157940327de4c24c23986b054e0ad4161958725b20054182974912c209c423a93d913fd06660d1800118021e5ca2498472786183c2a489fb0b21027685490a71e5a3ee427f809c82ab00040aa95dd081610440cc81b5838a09220ccc2630822005414f81b503da0d740008179036e2144c23819883db048c00041b588220d74000815508220a7c6a6801503ce05e40348851280651249f7930f308e037c06880a50bd206d40f68300853f0054208800102aa0a7c091835d08250a7e14f835d8382092214fc64f0b1e01340f38d4d06ba184c274836f053e105ec238850853f0a7c0e38248853f079c327858f009a0d7414f436fa1ca417c8f091dd0aba5c0214fc64f1a9a029430984e912de0a7c9878850853f163c1b79403289224f414f877b1425104e05889b2882300040aa95dd0fe2102e1fb8263a6122142124c7b910a105560008263077205540d1d309180105560aa96a9043200041318123002a3004a0194490f72611c124940b038a07040e38511165e068c03440b1889602c20aac40b0fe20fdc4c281850c1e013c0aa440b8002048c597988302a2013c551426388165aa43b294032892) (ReplayFast.packedGroup 6 0x402285ab024600c41ed8015036630040009309308e61ac0278224802b00040178045000a16ac0b3860f0f3215244368099002a09bc0ba942106f22a6a00ac001008a048c01785ab00620f6c3078185002a001402d81a700fe0224987984711a50226000802f008a16ac600407f92c23004a0193ef140e618a02dc001008a048c01785ab00620f6c30780050306059c60093ef308e1b94169403f8c7644c2017c005000200bc13783790b1e013401f865b0cae03c4b34807300fe1e54305805b0f0622f4b1e850880b709bc1bc858f01e2027c137837900b6076203fc001000a00bc13783790b1e013401f865b01e201cc32b80450f0660142c586130a9653fc27284dd2d8e224a022c005082e0e6a01fc001000a00bc13783790b1e00fc071807f0f2a01143c1858b117a1d0c2a4854b0f4a569404481cd06fd02260ea9257011654d2022c07f0f2a00bc01f80e30002001413783790b1e0134022839b02265becc48858b0e8601a41fa89c702360c2203fc03f00020014017826f06f2163c02680450246162c1ec873f0e8e152404383a904720cac0d9828b07f60acc04a403f80020014017826f06f2163c02282d903b24a7c01f879500b61e0c2c587430a92152c03483c7036e0acc40f843d2f3e176cb63814d0b01016e1cd9319083e53fa01fc005005e09bc0008379018e0e6cc238764805f0014000808900fe196c32b802f008e039401f860b26f609cc2408379013e4ee201fc02f00fe195c32d80010112011402d81cd010e072411c9333300a59a41a69613007e0fea02dc02f00fe195c32d8001000a0224091804501ee284402d83f707f6044c079803f808e163cc02858b26f6184c2a5835109ba5694154402f80fe195c32d862d0002001404481230ee601142b780b11332182c9bd827306f20b64aec858f0b1659a42a596c7005e044c40f811724fa1e9414a903e805f00bc0a4879501965e7c38387a10dfe0f440d380bf04ee00fc198906d04a2128a058c07f0002001404480b101a204f4079c13501b358ec9bd40d18cae196c2c79333300a162c0ec966926f6184c2a596c709ca13749eb979e816301fc32b865b00020014091804501ee075c16c83f707f609ac1d989fd057e48ec272861280ff0004002808902460114058804701a21e0c13983790b1e162c3a387430a92152c03480d9039a021c03f823912820cac08b828b01e6140421994330d661a1cc3140f3ab4a1e543d0860d0a264454175985081b300040028089008a048c05880d10f0609cc1bc858b0a9201a417d82a503aa0edc06c94e706ed036600080050f0609cc1bc858b0a920114091812900d2176c15283b7078e1602068c3d9039a07241d49085087210ca058c0010112048c0228005016203443ca878304e60de42c7858b03b21d0c2a4854b0a9a01a41da81b7087a062c383860d03fa5e7c29496c709ed034604480b1024a031e0588001024601141d481d9130a06ca058c0b100090226022800500020e6c5e7813d0226163c2c5873f0e860efc063865b0cae0344287811b0532021c04480f707ee1e84305850881a3031c32b865b000200141cd813d0b160efc2c796fb308e01140e981d9083e0344309969101b2069ca6a80df89163ad206cc07f011a5bec0898da9027a162c2a5858f07ea1e8415f83af04d65b1cb4d40d1a86e2142063c00502aa0e6a052d07f03424562040c30d189d01160028001008a020403f81172ade029432d84e70cad029602280050002020403f81172ade029475583352612031c60040a5810201fc08b80a5018f55bc54694d530ae2bc2052c125075101fe09e81132df60292022c1ed000a0004022839b018e01fc29580b0818f196c32b84e72d0e0b64139937a80ff001400081ed008a0344b43807f281206040cf407f87365a1c384807f022e139c2708b2f018e1e0c1d381352c750346000800503da01141cd80b185b209cc3c14045827a0bd409d81d30b1e162c02280470a565a1c39f8709040502966d48238813710344344069930606ca003c777057100160008069000e0014089809b07ea029405881c105e6193c3d340b1800200140898069000e026c05281cf060a04f4080841f07ea0c0c3f840a580020014089809b07ea04f409180a514ce074a052c001000a04f400381e5014a094c20f8235133902960008069000e0014089809b07ea0f4409194372a4226cc18180b081370014003806900021c1c04d80a503822e6c17940a5800e01a400080a5000a026c38380d11452001c0348001014a5064002811301360c14a0a870701a211cc2c9813d0202073409180f281a304f432d95e70a1a0eba04dc007000201a400280a5024604ec06c8707286e2e6c003800100d20014052812328320a3cc2381132bba579cb48848d13ea122c0688a13126e026a068c0d11425036609e8707282a07540e98047017a0304b438387064a4d2c16d81f0814b01a43838005000e000406f80a500d20004002800701b2152430392cf0306118cb82861f119e250c9a540d9800201a400380050e0e02940818123286e054432680d92ed210cc225811482a302940008005027a044c1828101039a01a40038123286e1c1c0818a7f0b2603cebda98472bba05ac0ff87070f2a5354085979f12825e94372801901e6122c1328d5a81e7589434282ad01e5))))) (q (q (q (ReplayFast.packedGroup 6 0xc03341a180064e5a05bc003016d067e00185c6833b000c1f2419980065e3a0cbc0032b910646001979e831b000ca264181800624c20bac00330e905b6001836a82cf000c949416380061f520b0c0033059057e001835882ab000cbdc4151800629e20a5c0032fbd04fe001882c811f000c047413b8006563a092c00328b5020e00180828217000c08541238006598208ec0032c39046e00195b4820f000c08341158006534a087c0030ddd043600187488207196c0818535000204262f88850820716f430941018922163a079c2d12f6503ae3878d8881c705c410540dd804a00ac262880e81b3093c50940d7831e1dec51640d5817603463168012800f001c0c740c78006168a05fc4c1023a203a052c0a51f2902ee3bf8aca816357741dc409f8c5a166a022c5dd00890266aee81b4812b04f4959408b87a2057a01dc71f007501f601886b480ef1b1c36440458eb2206a007c62313b5000e36f93ef0176000c245400d84d25c7a001c6df27de02ec00186d70129000e00780032d96022a001c08b0062000c36f800f0c9e01f404c40038dae1e8c0068461149a000c36f93ef01ba027a021ca1b0f8e27da007c6df0dae003c3d2800327de01da007c045001e003423080431496127c46a878480e301c4185409f8dce1d0c2e8851505fa3bea021c00300850116045804500622a3c0d5808a808b02c4022808b013e1b7c9f7800f0dae1e8c058967d263a19ac33680310926000c3c080bf1d6502c6045800f0062000c36f809f27de02c205fc66b0a2a18bc2cf852f05fa4ea41ba40b18dce1d0c2e8800d008614bc17e8efb1c021584548409f801e000c0068461149a010e0068669006b2a4455d846714e5003e0458031001e05840b6967d0b6a022c36f86e70e8619349f780dd0bb2010a018c5ab0061003e01a800f13f1010e00182fd164d00d6b23800f811600d40458781013e000c334800f01322aec006846111ea597c3389662801f022c3c086df013e000c3b9866b0cda16ac9f7849301ba02ec021800f05fa181c3bf40358c9a00c4569400f801a00d472b8eff1c0239bc007814a813f003423087430e7a19a4135834701a902660018ab4812b1e94001877e80ef1dfc05d40038dae01dc3d280030dbe4fbc60040778dbe022c00193ef017600c403b4089806216d203bc7c305c901160b687848017139c07589ef0901000e36f86d70c5a022c2d580030c9e0262001c7450e86002c045967d302654b42d580030c5a003423086e70dae01dc32684f10c2657e402b400b8006003423086e70e861b5c335866d012a174427a8045013e16ac32984930f46145404481bf1b7637f477d8ef11dd206f46ea80d70015027e0018095008a003423086e70dae13d43a185d10dbe195462193ef0a2a022405d8efb03821ec4768409580061b7c04585ab0c9e19349f780dd01761f4c04a860703250256058808a8007027c3a287430116000cb3e98130b5618b436f93ef012a01440ff8612816316ac31686df27de03f2001c003013f027c045400b8942002c70d409f8b5618b436f86d701334fbc3d180fc8007022c2d5862d0dbe4fbc04a808b0b56000c36f93ef0c5a496c0ff80fc8007022c36f93ef0b5618b40018095a86e03f2001c08b0c9e02543a2874330261b7c9f780bb0b56193406e8a6d0006064c2278e56812b204c6728e21032e377a045c6690cd60be43c1407780ee367c72a819d1c41022637387430bb2145471c8dbb032a37f203fc3d5021d01ee030853e80ef2abc71c81a91b3901a6ae18a430485017e2ae805e80cf0c6c0844045ac8201ea00ac49b090622042964005a1ee3e440ca907a8007379c721818d1c4d000600080050006058c00a804500020014001959701ce0054077807700ce044c03f83f503fe00c4b7d8aad0c1a1e843c18795027a162c2a682191c52163c1aa8529075a0b841fe80e106325eac1e385db006e16043e1806880ff01dc00a8001000a000c0338113155a04f4acb80e101de039c714803702461e9493e93f529aa07ac49f860d14fe0f44afe81c12df62b84102867b070641bc3d8893680ef000400a80050006058c03b80458b56079c0224077800a000c033984718010116017813d01b100be2c7804d08d5005600280010736044c00a843d008a1e9c00ac0450002000c0028ea102c60e6c5e784d1308e044c32786070c1649743a39307083e122c6508d5b18c63444be18b7c800700040178015000601dc2d580310f4d01de001802f00fe005403b80050f2a00041cd811306b210f40d9407f802a0014017800100fe16ac1cd8bcf027a50dc02d40699ab633746318d1108022df2001c0150f2a001401781670002000c2d586070c160e6c5e783a1027a044c032805b00d21e841fa81ff10661b9413f8283065a209c1b481d480d30004002802f000616ac1cd9847002a2b843058bcf027a016c0b383a104d64b8c2d481e2800700bca9680150f2a0014000807f000604f40899847011200c43d280f729aa01a49fa86d707a215240bf818310da0da43db8387113207644c5838307d502260029427005d000e0008005005e005403f952d15c2059c1cd9421000600c4971810d0f4a03dc4b8806927ea1b5436b81852f7202bc23c93ef07a254a409f84030cf501fea13803103d653549fa925a80b75a1c5404015805e) (ReplayFast.packedGroup 6 0x52e430381a4802f002c00386071552001c303800b002e028c679848b0101028e00b8001000e182c1f793c10375026e18a8b68802f0004197800b000e182c30387950c5a29bc00b80390ade1f44aee937b2b560e040638397057a0e54240897d2bb20324072808b284a026c16381c9035200ec3d282a505f6074c1a0844f021a04747d4882700ea02cc3fe887f0c56140c64598cf012e3d4204dcc4d079a109c05181d7024e05ac052809b181502961038eb5073d022e93e8347304d005e0008a6f065e0fbca8a8a3127820c0c32d80172ad655cc0d389b516d1005ea1485f08017001c00580170cb6611c984802b1522298c509890914ad00aea24860b0f2a4c3c3c393ef0f0655ac36a94252c761e941a3818d304d005e052848b014a00ac00580070c16181c3ca85db002e52e43c1878702960e4c1c88a9101ae1f4492e813d12fa12042a6854b28965b6c07296c705b205d438387a1011625bc3138a8281af29cc524875d153a298c312876908060c4403b40179522151407995d901ae57743e8937b04e61e54a14897d0d76005c9dc8131052a1aa4b6386ff02e903ce539875b0a8a295c54e80d70c4a50a404e85f1149102960058aca813b1d74203830f00ef151403b94108057002c01583dc80671bf451b402b8016001c30594e70056044c20a83230b4a04549da87870722512c53980070c0e00cc005865b12fa0bf4548800980122aea019c7950dfe07ba015c60b14e6176c303860b00562b2c32d8033153a295c312840702a500ceaee937b022e58ec29d813527720a5407a809c8057539c1f792b52a2a019c93e816b02fa57040e5802b03f229cc0198295024a150405280d794ae19e454140a5952e1d3c55f40338aa60492005c0070c16181c3ca862d0002002c537865b289256ac98480570f724c3c9f7956b0daa048c019807d031e11f450982b92846035a03ec30503960402019c7a528921e1c9bd807d2849002e000800714de001c305803300023284005805da972122a005c0070c1600cc650848b000e182c019800b0c5a00e432d8c791942151400085db2bba0e541cb897d18de19e45f6400b8002001c1f793c10c1628c4019951500ce0c0cae0865b041206ec3f883972ee625f400581a718de189cc0d40338002001c537805d0356001c019862d0072182c30385db0cb6034c92e813d01e6512c2a5858f07fa03d40e9816b014a5d7436186f10dfa23340b48aeb26560eaa052c52309661e540b5975d1192226c05286ff285a5b1c0c840a589a6135c2338097163100ce02e8545035618b401c8001000e182c303879d0f2a1dcca5c87d126f65774ad5826d04e60e5c06385c12bb225f406480e500660b1c0e487a503520d041a382a505f6074c0869827089e04e42a594251f525e24016807501661fec47d87cb0c4e0f5c01e8bf2806718b401c937b0d3e00043e8826d2bba52e42a2842703ae05acbae88c926f221249ad803304fa03dc05283470c4e609c66940339d6a08b41cf803d006507263d0962907fa03da0d4c7950f4a06441a3871f304e255202ec1b50c5a06ac01c856f0002001c30586070f2a1dcca5c87d126f6577453795ab085a09cc1cb80c70b8257644be80c901ca2f8407b87a106820d1c08698270a821534a1281a9094a063c17d842700ba113c163803b11723ea441387f300ea02ca0d4cbe102d605d4baa871f1192109c1cf81a91d6903de316803926f6577400094b90f4a49f407b88990daa1b74a1281cb084e5b6c0dbd61905d906ae00385db036e06aa0ddc3ef14de54541818a312b82122c3f88eb50696069a0dbc00107de12cca7387a52a2a49f4378816b2b825d7432d81f91192148c3a7889b25d62c620d5c1ab036b122c68841ab8002001c1f793c10c16176ca73951524fa019c1818a3102d6570432d82090fe212141cb81a7001625f475a844f0c4e06ac57b41af919a4cac254406b87fe01aa0c6c787068206320d5c4b3012e1bf491b8821137e196a0b4c3c70f49054e08187dd12520a8c5488ac1001253e43c1410391e22a42033d27d00cd002e305865b001625c2033cc452a29002ea7395aa800f002c9849847280651240038067142629045648ac114c6295c1e789e480cf196c005944926124c3c3dc806702064a5440486130a6a17c41fb87f109021e0a081c00b000e4c24a249403308e4c3c5208a9d15822a0c5318cd914ad001e32d800b28924c24987862d00ae00043dc93ef11521b54081861309c6139cb9393c30d62072c6f580071425040e000800b0cb64c2431680570f7222a43c386130a6a170206acd911591019e07889de8017002c06a815280170354081865b0002002c30285351ac217c426d400b800218b407e865b00ce184c46e88512df61e640008913300a05b49bd92951012048c0aa87872d2248040e482732ed20d0c123800b284a069ca3182e902d23ad2033c00100ce196a0a9c77f159d0356081815301aa02ea051c0a303b106a66578d01188263945ad416982da03dc4b881cb02d103563df80d482db1e1c1a0815481ab035430985490f32196c29185db1942344437c875510a2244cc0283e32d221e7c48c889b035255ac66e84af0fca135c6c0809716464dec3c3946502da58ea0d4c8510a6617c400041538c0a1efc6ad410982a64572081c1030175019e29981088007)) (q (ReplayFast.packedGroup 6 0x1e54112822d94d21e8cb54927328125b240b686dd0daa1e9c1f78145046205941164231806208b60d980e105de050c32092150c86486a112c21d028908866508c63159600f4615421da972057c49d42198432486431c92148433191c31d921c80b30164118420fa492256a0ebc0af07ad074e18d81d28187083c0eb408f811e030a022c6f50089006e00d82e4802f193400b40038e82000a06bc64d01ad05ce01c8172827f008409f42158f2a057a03dc05900f5082e3cc811b039108262d5802e8277260c3074117822e5b3cace813b2b0d081e298801c840b053c3248147a336401c85e91d5028e47ca06bc651000d013e134830a8037500c5b780d70036314455a8001009e3054a248a511acd006e55a8001009e500c20e976d182a618c202801a81af2ad41f183cd040a035c6284205878e2ad40008c5328b228d2027c31b306633ec1c7858c80372ad4000940301ae1074374831d2eda006c02783032385080e0de81c51a19074e4e9923303a60904c1c40fb81f6259200bc651002d07fe00080ba83fb000456541f983f254540fe81f907de4f045ad840919e605ac54881ff19ce132c10b85ed24a231e20ffca9107de57049e08b5b0812044c5fd95c314de0c0c58082f707be46048d78227039a342416593030c4e32ba0fec1f9162a34420fcc001152107d6348810e83e329bc00041ef8792133a033c06718b907b631684651ab6185c69d41e3a7de1b542d58037000e1e8a0eac54900c618520e9c13d2f9d073e35782150cfd00462468010834b16cc2c2401380260692059c0130165035e00980d681e7004c07940178026005a003c013000d037600980dc817f004c05f41c98026220a0d9c0130be106c600989ce831f004c1c3415b80261bda056c0130159045e009821c81cb004c4ac40df80261702068c0130361029e00989d080f7004c5994073802611aa033c01307890196009835280c7004c46f40618026187a02cc01310ad0136009941a8097004c438404980261442023c0131079010e009881c8073004c408402d8026203a00fc013005900760098072803706043074019ad521ada009c047009a00e428c801b0032007400f842100c2010c00982e480870124025861d0085012e03089d8809307bc009c9530002004c5378047009a00e428c8061003a18b402c83ef00cd010e023804d007214644de8049022e254c000806100961f5c0e7815b141a265c8cb8361044e3fec21289768027254c03080130c5a010a030c95300c601840008049009a5b6c0e79309135a284c4cb89091395018603180e500920134b6d8039008e254c00080610096006400f806500f6193c0c787a3281229a436a86dd014e11cc4db830b05da037c1c2407b80c6012402696db12a6000401c801b0032007402381d3031e29bc32c86070316207c033406383de018c10c804700922812031c21900360064023804910da062c0e9403980c6018403d81e900725caa03dc0d100f6075432680e481a301ec01c895300c6018406881e92e550346000862d256a015a03dc95300f600e402680492e56194c2c780d080f7018429e930f0f7900e603080390a7a01ec0f740398c5a078c01c895300c60184026804900ca07c43f181c9076a06cc29d925101fa5b6c42841b392a618b40268049053606cc32687a503d906ce00c895300c20134023888f014e018c00d811f036507c6316895300c2061402b80e52df21524326924b0a75078e0e0803983c6018c03081e903c6254c02680490c5a194c328858f007107be2b68a2282b727640ad89bc83db163c07e41eb82be0d3a0f2d16d077642220f1c04706e1075e20e80588393018c03080470092019450287e2831f063c0e441d580c21e8c14d8acc839f012c024842313e5063e3ce87bf031d072651387c1145d063e51587c5145d056e23f8a0c820318649c040558ede22fa008c1c9020262b40ad85bb0e3a5fcca66930304ce0404c56815b00e601540c7970f0a62004423c95b9150e1aec2618107021a0694016832932390406a66930304ce1c7408085bb0f024fbc0ea8011112e073a080c5830e3a01543a993b90202145ca5086db03ad04069dc810083af4fbc9ff876482031cfca6693030e3a5e74a3384b90e02148408782e70201075628b86db039f026460041c9a99a4c0c133871d2fe616b44be88e283772cf457585a1186906ae0b893f883530bdc51b41a590de043203dc047009a0d6c390807a831f1234a20418da80629020bad4370dfe0bfc355944b30b24f62061c083018505b6a3687a282d300c40b640e38bda038a0a9c795032e1734534414bacaa00c4938413180ae03f495a8000824b042cbd2412384e6133208bc5651f7d040638e9303021e4bfc19940f781ee16ac07940f78b56039203cd51501f900e603c803881eb093450940f3800e195a072c04927a1035e20e800111760b92064c3ef000100e601c80fc818f512c0f740b3800e1972052d86303f6149c57c82f716a1028eade8142810305a41f040398002253401c407dac3e146438e849280571e7405d400f88fe003a005c44110d5001e003800b002e611c303860b00fa294c545865b00564c24555890914bd01f632d944928061e54316800114de4c24ad580570f724c3c181956b00fa048c04d82fa802f002c00386071552005c00580070002) (q (ReplayFast.packedGroup 6 0x1dc0139433002e122c37f95f9039e18b40638056811f049ca5c85ab00ad016603b8a6f2866181c5868033004e01dc37f95f914de50cc305854500b22bbc57a97c3007a2b5c57380658dfe57e493e862d00ae019404a8ad9015101660198545004e49f403b86ff2bf229bc1e394330c16176c3ca8af315d6100cbe1803d29262b545728b07032e152cbc28347012900ce03b8a6f16021bfc03b95f918821bfca1980270c1631e43038cf301c606d4688870f314a342435596bd2875009e548807714de50cc013800b860605b40054027a86601dc565927d0dfe57e453780170c161e5401381d300b228dc5318a7300662a0c56082790cc603e2013d43300ee2b2c00b86070bb6009c5548a57050e2a0a013c6ff2bf250cc303860b0f2a031439292d7011e146437684bf2d220134a169611004e5a7407298b70322041c92b4077a866005c0fe809d000250cc93e83f50c0e182c2ed8a6315222aa45248a7308060c443ae87c11426084c0638a9d0ed2189403b40c781ca1f4204ed43303fa005c116848b2866181c37f800115521ffc04e8625153a577408992cd07310276a19860703f22aa43058a7302ea2b04387876724fa0fc42ed86ff0f2a504404e840914ae290403280c7022902a61a392e2806b63c40004015867604b2005c00b002a193c1ee878301a6002c30583dd002a02a407286af08f200d48e540a98016034c1ee87730c0e036c00a864f01ae176c31687b10f5a2a4455485450c4a615454e8a832bba1ffc0f380a90246146206dc00b159502a60e381bf038602a200ac00b1596001c06b800b0bb618b4069860b0c0e0f743e880152d2e2aa454e862513c100565548a91153a18948e980db020a18943b48a730b26150c9ef922f118e1f7455d88b5125250b42bc82a32e4611cc228801481a702ec005d44928061ee452093090846002a007c0071552164c5418ac1153a1db400740a9a1b646fc8e080fb2145002e5318ac10016295a031c16100c5002e00581de80c702a406b986b30de018cc0280d280c702a406b986b02f24d842a481bd01e616ac031823e815302a409a86590c0e04dc98481ff94261f1406c4137826a196430381fe826b02a409b81350406181c023823f80020f72101c137026a07fe0548850826f02a40de820313822142054c0a904c22ba44e081fe826b555c327986a803b03bc00e40b793e21464938961880731464337838f06364fac0b2838c8007055c0e181c510fa1464337804b000602dc09b958527d608fc34a8038809714642438587026a04740de80130092012c12942659f2a3e3c31b8f9084c741ec83c863720fd0976af98251890e094212dc1690c19094e28e86e5191909462a492490306004a127d1ff0382453a093c3a3091609341e687c3080650dc06b86071816322c189876b00020cbcc67939104f221e443b884926aa0a8402b844b0fa20d940f38127041109360238aac84935dfc7f040c394262c04575890915c901e60008057018605f403c41338682043201cc6cd00720074070851c823f537c09b8133023d09163e18eb48483000411ed51503824ad211dc3d307d108de34f958330510146a90925b2b56014412e420192122fb2022c201008908d630e8c8084671c940474011891a004428c858f038602ca118c0f3029a0b92116c001149103ee25380fa844b06cc0a2421d89fe13ec7fb421bb1b631c20d4c6d50db1058e8fa8a1282b3056466286171975056630e86191a3503260648056820b10e40ac41038f922ad2054d805037a1f42029cf311f4215d47cd40478f461e9c1f780470daa014c9f78104808f040c3d186d514d2011c9f78b22808f02a402387a30daa1e9c1f7940928661e5402993ef076232846c081970966150468882f1259262c2054c047015218b43d186db0daa1e9c1f7810300ae4d849f78d5a82532c8c33398ce8207122c029c047015218b43d383ef00ae16ac9bd80a70161011e3d383ef281229a4a198a7314c62aec51b8661008e295c9c8887902522a0c98783dd00a62aa40b4924b153a2a442a086bc80a71e8c3d383ef28662aec5348a37008e295c378940914e6298c9c8887902522a0c9878acb10f61f7413c866100a61ebc081412984f219843c984af0c7a639c0c68aca808f1e9c1f787a314c629a451b827928662aec330940914e61bc436a8047150603e4bac8aca81f30f1c245840311b60e3c31480b11539011ea048a73261e2b2c2458a6928121e8c36a80a9010a50cc3ca831b125e52e40af80f90fde11e4181816d008e0e1207cc41f127502a63d186d501524fbca7640a98f4e0fbca04879501524ac41728031016205a4a5c822481533e4c3d186d527de03e43d383ef281229a4a1987950352087418d838f125e065ca5c8163270a1fbc10d92a900460dec8ca80a9038a04a210ed5050f861e4c6158ca11b0234ec68881b906261dc42ca85c4835300c4058816929720d0408685412a121f0c11040f98f461b5453494330f2a03e410e87bb028905b60d48a4081f31e8c36a87bb0f4e05140b6803101f254bc0a287a702da00c407c9409045a08c40f087c30372455a118c1450f4e05b401880f907de1f0c61583ff18c505b60b68ab50f46051436d87a707de50243ca82e526c202c4112c341021a150460a8c911a8600f4628416d8a0218b40b68a692866) (ReplayFast.packedGroup 6 0x1440268f852412086c30e827515de2c2c0b0826115ce07041ff91f8809b0f7c1e68aee807b4ff400083f3000e00f402698d9015656ac033d2710299013601e8001003a001c12f83f303c2001c29b8f5304ea2c8a01ec029007a0132032cb7508722f0a029c3410f0d00f60038001007a0594a5c404d803a00041f980072c9200a401e816500ce54841f7804d01ba123c0298c7118f23204032861d0b2a071c9124053800e025c12f805280cf2c0c57d806715e90136a9081b902d60704032804d16062bec033cb0b0a4e1874234406598e231e461b8c8117de18742ca8b78809b078404b923704ca208444d926517ee0ffc61f403d8a92098401881bd0b1500a60f08001003a001c01e828f07be00a4c2b816131b206e403c8d85041a025c2939265113e209491b952702d604440bc804d05765924029cfa30c723e82026cf530476595429c4029807a0f7c14781e1003a001c2d9809f0052494c8a5952124163e1c04b823518e100a600e812b000e027c2d981e1005201348b64029800e16cc04f93fd00020fbc01e828f003a1e54a9096490052125499789d31b0a025c2938fa080530a3ca90806503861f240148d3f012e149c0294065a44a01363e4861d1a7d00f600087c914de2c92014c7c319490076987803d0982001c3ca822d010201dc026801d00e60974172806900de02f403392d72e1e14740a184270e3a255c4a884930006039c076802901ba099450395ad00ca098c0d6824f215647ec2e191f880cf01a405e806d0f2a00f4033822d00ee01cc12e801d009a02049878609000e5b24ace851f084e497c3d281a92c324a6a034c067000e182429f8067000e1e5401e822d00ee01cc12e82e5003a0134040930f09824b5c0a1842712a25aa400181e92b16057400389512b2e5aa4304826300d20d140e4956f037e09940d6828c80e7007401e8067045a182426080070f2a1e9436a80730a7e56e4128927080e7130403b801d0f4a1b540338609007a08b45378085009a020498780070f2a4b5c49f8143084e02f463e80df02be22641a2405b840a18fc31c80cc803b019c03b80070c1200f4116879504b60134040930f00b61e1c1ca83970266067c2e686a900e60074070820e80b7019c00380770c1200f4116825b05ca0fcc0268081261e052c10a85b500b6519cbeb405b8156001c63e8143084e14fc1de94ec809b01dc01e8067045a1824003879502c2065c18d838f0aa2153c03d805b011e1e84a5c814b0a7e057c2da807d270a4efc060837b009a4aa2047c38f06361e54a5b811f03d617841bd86ff2b9a061a02dc067007a08b43ca8077032e17342a7838f0c12130438383f32c8a02fc08f820b02b6028402d4081807a08b403cc3ef015901de00381a280cf00f4023822c80cb2a740b691c1214615cc8e2405d8f86618a02cc00729d900f61978001000e2ad43e1930f159500ce7fd821d1ff2140c908402782ca086200bc28f065e005c013986918b1009e01386e9006500d601f912a8067001c3069433006a2aea013c32f051e4fd498483f4802f0e8c147832f07ea49f40008aba801f001c0a2400b8f920cbc0008009956a001e00480070cce005c2ed9449001600dc98781e3001d002e00380172892002433394030f72002c52083fd15222aa453793090a8a29245608a1314c6198c3b081ee802f19940034009800e199c3d5800900020cbc53794370252322c58a9449189a35443c98663261e4fbc662870d0e4612bc12b8b68801350dc0008a6f002e002400394490c5a009c0f18056804f1e445099847261e500c061948501ea009c62e821f1869009ebe18200802f001c58a80008013001c33381f918f2310400481f11601002600395cf01c5001e00b823f000e00f4a1b8a72800f00f400b8059000e07f454e8033004e18940044007802e16ac9bd95dd014e4decaee82730b56001c0f3837904110166548803d8002005e02c8047002e00f4327809d00ba011c01e864f00b2005ca1b8a6f006616f43168057019204c403c95f92a2a28c40e6951d127e064c4b8405d807a164c02c8047002e50dc5378033004e1e54548800b15760c84539922f0c4a189c54e8a830342257a01ec0810c5a01940238007047a015c0ee80590bb650dc5378033004e540401e8c41186a2bac2a284b3012e0bc40b78895113e1a7c461884d26f64f7c0dd833900ce075a01ec40300ba2bcc58085452f8617ac01e8ad511ae2b949ad94b9046e284a02ec66104f201dc63c85450eb20b7402e8bec8103011c003823d00ca077402c85db286e29bc01980271632325c62c8077880606aa032c027157600cc02c8a6f008e2a442a2800b0cc21d6403b87a12782298c51b83cb00c901de54887590cc257e40408a3700cb298c13c82dd00ba295a02ccacb00b2318c023943714de4ad41f79515146210640e0800706063ad4b3e81a680b350dc6508a6f0066009c59184b31a2236040e897a2806700cc2fe8607247e011c21e40339ab600cc2fe80590bfa011c5379437256a0fbca8a8a31002e10640be81c10166002c181809b2a3a069a019c7c100ca00cc50980470c0e18b40478aa880cb0fe402cc001155100ce019800107f2297a019c229008d009e04a80590066009c03b86ff2bf229bca1986070c16318c6ad8ca100fe151411080651d6902763e8848a812b)))) (q (q (ReplayFast.packedGroup 6 0xd4085818b010e0134003940306060494987801b1b521ee49f7814d2892611c0e586d52cfa013c02d824b0f4a04cc0ac814f0c9625fa01ac05d008e00f4006803501fe547401f95790f0d00d6030800d009a001c03480352e72019c546403580d201040308009006a25c2020c0690016003402e87950f42014402d819900a6010402f87250321017e00382912af501060348051001a1e8401f805d00b6066402987950082067202dc00b06f901060068a3b007e002c3ca878102160644020818a80a70184004804d060601b2020c00d010e018400580091b52001c3ca80410466110c09081d912fe0b8c325814e80a301a4118803f00ba52e43d0806900c2002c00683051b52013403581cd03961b2c0a4804100a21e2c1a3961b057a032c02998cd1c89014e004800b000e048429b849700bd0106006800b0f2a0102028c795000e045c02e803f00a61fbca5c800d00d61b2c00581cb039a1e840308da908861acc02887250a6e138c045805a80a3002c028800c80d701a4035405f83ca132427186490212442c81c805f22c501ae02e803f00a652e400687950f0e05440cf990680d3018401f800b0012003402e804d000e1e540928069007a1e840c885df0f061e1c139860d00d609b4271808b0d661c7c036c143084e09141cf406b80d20534030403da7ea00f2034c04f007d018601f805d000e002c00682e5009e1e1c1cb878304e652e402387950216062c04381250c1a04ec099854100d2081c28c8061099901a602e80470012002c003813b078e33ec026806919a22c5c6a38c55182e09e4035406980ba011c2ed800700da305433c8cce80c31c1402687950a6208cc18198c6809f0174023800b000e00c409d4035801607b200ecf9300350036006805d0016001c09d8046801b0174023803500c201a4037804d000e48c4044801d0f420134003830300ba002c3ca8053009e003417280b100521e0c1a3860d0a9a152c048801f2f120a144aa81f701160b7c26f810e80df0184038806880c300d4026800706060184a01814480c301840268007006a48c4044801d00ba0024026838900a603c40274061806a0184026837280c300d4003814500ba0d24003879502be1e2c08b814c806b0184004804d0016001c0378035224a4fd40f08c911626314403f8d42806b017403780470bb60184004804d0016001c01a8b1318a2350c958827900fe05c464890c10876113467d801b21b6435c0c4838f072a0e5c6678427018a081cb83403580ba011c0308009009a078403982fb025e00d2039cf9300e301743ca834902be1e1a037c009009a5402030c06f012610e4225844f009a01c40308aea80e30bdc0388439089e111402e80470bb60024039817128a20cf2039c2f70872002c039406f80ba0024005806f079a113c225843900c20bdc03c817100e701b4039950880f3431479a90c3052e0d1c85f407380120134005930f2806026c5a882110679018600483cd00ba011c2ed832f009a002c003879500c2633cc5a8b130f8643148618b2306820e3c9878ae515f2043418986190a8205da037c06f05ee01c659e800718a21f0ca018c6280df0134575406d8016001c6a14069800e4ac2030c04d000e252202ec0010011016602e8eb4808b01343ca80ab25121c14041401d809a5d2c07497350e0a4fd446a878b0132007201fca13000e0a9a01ec00700161832004c009009a28da004c03d00120184026800b000e1e5455a8a8919e607e452e8a9700d22a4c987824d130e29ec2ed83f5016218641c78133149e15049c8932d270100260048705007e01840228a9d01320e043d2804d07ea00c4a5c83c700b2500ca248a411582298c1b68a56808b4c2402c40098012002c55440098012005e003800b00d9002600487c3149200245398045002e2b2a036c60d008d007602680070039018602c87b9007a002c0308aa880d3001c08140619596108c20e8547000e2ad4026824d0bb64c3c2128a41146e295c5318a8307964e84996810080a31e540c8404d83e2001c55a952f14de00040038a6f1492539c55a800b1552298c548930f28062a0c4d38a40807f001c4ba403d800e53aa014c7950219002e01487c3001500a6003803d18a2001c0148b13000e07c455a4029800e2ad400082e50016100cc2b92b104c205540b5831f00c2176c0b487a50de23244563827904a9002e003800b003600a201ec007156a01e40004029800e35bc005c02900162b2a00ed27100e1002e01e818d045e1ba400e800b2892611c9f7814d1582295c36a8a8314c633643d280311539002e117801d000e00fc5488a13001616741168a83064229cc0c08a9d0b661fd201fc0070c12615c0d2402d82ba37acb7a899c805300a4117800114de4ff401681e1003a001ca018303014a00fa01ed3fd003a001c29b402d8dd2078400e800728064ff418185372892611c9f7814d22561b54225950103f61e944e2814b012e02ac7a9402983c20074003803d24a614dc12f8029229207c4028804d1ea606140cd4029800200f49298007003a00a412f8537048201a4383964500da01bc01683cd18c501be0009253000e039c55996952b2e0722036c0072d520004929958b01a257fc714963d0ae219cc3598788805b1c1c003801d24a614dc16094b514120a0c01681530382050c8fc40698002) (q (ReplayFast.packedGroup 5 0x7140e380350016003c9e1893f2e0e4ffa007c003001a001c00281c50b16152c3ca811b0382163ca9f813f0012071cb54804d24e600ec38f801f051206da004c05d00061e540068005038a046c213831b270a0e3ca6f934b006205ec1c6858e800b000c2b78035000e0034b54804d24e601740058795000a00243dc800f2b7a00b400a81bf152a36a4182810b003e01d4046822b028646fc12490a31fc24144552825901690056003800d2d52000c002800f00ba076c4ce80e10b5e06ca004c035000e0034b54804d24e6002498797b100b10026003800d00ba00240708c7d0f720892004c00503b60014004805d008e002c6d48003000e1e54027858b0f0608e44c3858f2786010c04687a103e9001600280098f72003a002c03f001a002400396a902ae01240de804d24e6001400a84390dc10056002805d000600640038009001a00fcb54804d24e6055c3ca811d006e012401a81c3009606f403287b10c7610e400a8cd0800b000c00c80290b061e5402e811d007e0024003800d2d52055c02480350386012c0de8437000a2dd40198637199d006600c8007001a055c0f48003027a04e4b54804d24e6017418f8243048e4b0c05c888b009e4aba00cc03f001a00dc00480072d52055c0248003027a00d43ca81c300ba012c0de804d24e6002c17481430591000e003800d2d520084001801902ae06f4024802d008100660108027001a006401b80072d520134939805d2b7a050c01281bf00460ba2012c0030042001c00696a9009a076c4ce852b02ba0102011c0070042009c0068019006e050cb54804d24e6002c3ca81bf1b5258a4961819080070084013800d003200dc01a80072d520134939805d00065ec40514021801a006401b8035000e5aa4026927300ba07140e3802100721464213872525ae1bb417680b72532565c63e8788804300343ca811b000e0034b5481c1008201240a080e72b2e0134b4980210046009401e8019006e002c09081c7038a00d4939805d0aa60664961804523a64014067835e808b001c00696a9009a49cc0e281c7003200dc005812103820104ac480e72b2e5a4c011803d00ba0094010855303324b0c0a3864705c90106003800d003200dc005812100120b9401a82cd02ca191c8829089032a3e92013c00d000e0b9401a8026807f001c00696a9005900f60738044803301dc003800d0b720b94005800f2892611c00c983502b2058a01ac007001a2994987800f000e0034b6580ef2b2e1e1a006c05d0016001c3ca800d007e00d4126930f007a14dc38284e303221c6c02087870f06022ca124041809e017a01ec00d0012002c02e8795007e) (ReplayFast.packedGroup 4 0x8c2a48799003200b40188621003e4924926818302fe009c000815500260c7c0b9803f090e063c2718ae280931f0c00c4023804600840249847003100ce181803323ad008e011804926120062024c0490f5618b4025402d805a009a023c001004d008e0118047009700e40134047808e008e987801f002e008ca01801d19b2512400740498f8600c2017d847000d00b6316800100c600e2005d30900ae002c02480298076012c5318009153a00a4c23802e80534c3c01494032892290466c802c809700ec53183cf009500263dc85ab0011012ea0198472892290452b8a511581012655a87c7004d011e3168004801300240794045883a5db400040438f0e06c43c14041802e0c4c01040038006036201fc00303a900f600180ea8077000c05d4039800603f201bc003319500d600196e48067000c9f64031800635b2017c00314b100b60018ac28053000c542402780062b22012c0030c1d008e0018d388043000c614401f8006336a00ec00316f500660018d92802f000c630401580063562007c0031b1100360018d0e8017000c06a400980060024c2381c5083a079c01781fe8013000c2d59847083a07fa003c00310a1001660080038006005c02e400380ba61040018007001a00dc00e4003800e0514001804f0012001c00680050006))) (q (ReplayFast.packedGroup 3 0x3601180030012006401084070ed6004c00a98a9124623140138013002a0e940064007804603dc001c0072612000a016c013002a008c016801f0c4e186400c80310f7210742118009000500b6987800700264c3c00c8037004616aca14802703660002009c027005a00c400080490f32008c2a4819700261ba4a01826102ce005c020810b003a00d40b58183063e4cf443c88e5007e1c6c34b403f803a0084011800f03e6089c02a919308f6628a016c02300c6011a009c027015e008c0099403003a09ec987801f0e320e8c2a48799000209840cb816b004200d447b887910aa2394a24800f044e015428182d48027) (q (ReplayFast.packedGroup 2 0xc0098217005a01140128032800f009c00180310026005400b930f2806007c00e81af2c59000e003802f0005001e00180230b5652e40234003800e008c001800900320084203876b0b5600b4009801526f6010c34f800d003e0044013800f007a0a8c493892311ca490c439868b0232007411183e7002d) (ReplayFast.packedGroup 1 0xc3e380030002002c01c802a8003000c6c88005000200a4984803a8003001400085ab01ee079c0d9400580360012001c003000a001c20d8007004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35443 : (runProg 6 (evenMask 217) (s35443,get4 s35443 0) p35443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h56 h64 h78 h79 h96 h100 h106 h111 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35443 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R Z7013 u111 111),(R u1 Z4 1)⟩,⟨Z882,Z4676,Z7739,Z882⟩,⟨(R u32 Z1555 32),Z5473,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2367,(R Z6158 u111 111),Z2367,Z2367⟩⟩,⟨⟨(R u65 Z206 65),Z3620,Z7148,(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),(R Z4852 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1787,(R (R Z5676 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2609,Z6430,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z421 65),Z3839,Z7383,(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z5153 u56 56) u106 106) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1990,(R (R (R Z5775 u56 56) u106 106) u120 120),Z1990,Z1990⟩,⟨(R u117 Z2785 117),Z6716,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z639 79),Z4281,Z7568,(R u79 Z639 79)⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨Z2217,(R (R Z5859 u56 56) u120 120),Z2217,Z2217⟩,⟨Z3098,Z6839,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,Z7063,(R u65 Z28 65)⟩,⟨Z916,(R (R Z4719 u56 56) u120 120),(R Z7800 u111 111),Z916⟩,⟨Z1597,(R (R Z5499 u56 56) u120 120),Z1597,Z1597⟩,⟨Z2409,Z6234,Z2409,Z2409⟩⟩,⟨⟨Z257,Z3684,Z7228,Z257⟩,⟨Z1100,(R Z4874 u78 78),Z1100,Z1100⟩,⟨(R u4 Z1831 4),(R (R Z5704 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6497,Z2668,Z2668⟩⟩,⟨⟨(R Z490 u106 106),Z3881,Z7421,(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z5188 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2029 u111 111),Z5795,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2846 117),Z6741,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z663,(R Z4381 u106 106),Z7635,Z663⟩,⟨(R Z1446 u96 96),Z5365,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2258,Z5974,Z2258,Z2258⟩,⟨Z3204,Z6869,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3505,Z7087,(R u4 (R u1 Z90 1) 4)⟩,⟨Z961,(R (R (R Z4780 u56 56) u78 78) u120 120),Z961,Z961⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R (R Z5547 u56 56) u106 106) u120 120),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2466 64),Z6298,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u79 Z322 79),Z3732,Z7295,(R u79 Z322 79)⟩,⟨Z1126,(R (R (R Z4894 u56 56) u78 78) u120 120),Z1126,Z1126⟩,⟨(R u117 Z1911 117),Z5724,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6546,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z546,(R (R Z4009 u78 78) u106 106),Z7442,Z546⟩,⟨Z1315,Z5250,Z1315,Z1315⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z6774,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4557 u106 106),Z7655,(R u79 Z734 79)⟩,⟨Z1497,Z5396,Z1497,Z1497⟩,⟨Z2316,Z6030,Z2316,Z2316⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6917,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3569,Z7122,(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R Z4819 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,(R (R Z5582 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6362,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3786,Z7339,(R u68 Z365 68)⟩,⟨Z1163,Z5087,Z1163,Z1163⟩,⟨Z1959,Z5752,Z1959,Z1959⟩,⟨(R u117 Z2743 117),(R Z6618 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4166,Z7470,(R u68 Z587 68)⟩,⟨Z1358,(R (R Z5281 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2154,Z5837,Z2154,Z2154⟩,⟨(R u57 Z3001 57),Z6808,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4633 u56 56) u120 120),Z7692,(R u32 Z774 32)⟩,⟨(R u32 Z1515 32),(R Z5421 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2351,Z6114,Z2351,Z2351⟩,⟨Z3341,Z6973,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,Z7038,(R u1 Z13 1)⟩,⟨Z892,(R (R Z4693 u56 56) u120 120),(R Z7756 u111 111),Z892⟩,⟨(R u32 Z1562 32),Z5480,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R Z7164 u111 111),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1803,Z5680,Z1803,Z1803⟩,⟨Z2634,Z6454,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R Z7392 u111 111),(R u65 Z428 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5163,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2004,(R (R (R Z5779 u56 56) u106 106) u120 120),Z2004,Z2004⟩,⟨(R u117 Z2789 117),Z6721,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z645,(R (R Z4298 u56 56) u120 120),Z7591,Z645⟩,⟨(R u32 Z1401 32),Z5320,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z5864 u56 56) u120 120),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R (R Z3102 u122 122) u123 123),Z6844,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z7068,(R u65 Z32 65)⟩,⟨Z938,Z4726,(R Z7834 u111 111),Z938⟩,⟨(R u32 Z1607 32),(R (R Z5504 u56 56) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2418,Z6249,Z2418,Z2418⟩⟩,⟨⟨(R Z279 u78 78),Z3691,Z7242,(R Z279 u78 78)⟩,⟨Z1107,(R (R (R Z4879 u56 56) u78 78) u120 120),Z1107,Z1107⟩,⟨(R u4 Z1837 4),(R Z5708 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2692 u56 56),Z6510,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z514 u15 15),Z3885,Z7427,(R Z514 u15 15)⟩,⟨(R u121 Z1279 121),Z5200,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2034,Z5802,Z2034,Z2034⟩,⟨(R u57 Z2916 57),(R Z6745 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z667,(R (R Z4406 u56 56) u120 120),Z7639,Z667⟩,⟨Z1470,Z5372,Z1470,Z1470⟩,⟨Z2267,Z5985,Z2267,Z2267⟩,⟨(R Z3208 u128 128),Z6886,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,Z7098,(R u68 (R u65 Z116 65) 68)⟩,⟨Z968,(R (R (R Z4795 u56 56) u78 78) u120 120),Z968,Z968⟩,⟨(R u32 Z1623 32),(R (R Z5555 u56 56) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2473 64),Z6310,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z334,Z3738,Z7301,Z334⟩,⟨Z1134,(R (R (R Z4899 u56 56) u78 78) u120 120),Z1134,Z1134⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z6562,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4018 u78 78),Z7447,(R u4 Z555 4)⟩,⟨Z1326,(R Z5258 u106 106),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z5823,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6781,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4574 u56 56) u106 106) u120 120),Z7663,(R u79 Z742 79)⟩,⟨(R u32 Z1501 32),Z5401,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2321,Z6054,Z2321,Z2321⟩,⟨(R u64 (R u32 Z3283 32) 64),Z6925,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,Z7126,(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1734,Z5654,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6378,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3792,Z7349,(R u68 Z372 68)⟩,⟨Z1176,Z5108,Z1176,Z1176⟩,⟨Z1968,(R Z5758 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6638,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z595,(R (R Z4176 u56 56) u120 120),(R Z7476 u111 111),Z595⟩,⟨Z1368,(R (R Z5288 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2160,Z5846,Z2160,Z2160⟩,⟨(R u57 Z3011 57),Z6820,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4646,Z7701,(R (R Z810 u78 78) u96 96)⟩,⟨Z1519,Z5430,Z1519,Z1519⟩,⟨Z2355,Z6125,Z2355,Z2355⟩,⟨Z3355,Z6982,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z7048,(R u65 Z20 65)⟩,⟨Z901,Z4708,Z7776,Z901⟩,⟨Z1571,Z5487,Z1571,Z1571⟩,⟨(R Z2398 u78 78),Z6198,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z225,Z3649,Z7182,Z225⟩,⟨Z1077,(R (R (R (R Z4864 u56 56) u78 78) u106 106) u120 120),Z1077,Z1077⟩,⟨(R Z1814 u100 100),(R (R Z5689 u56 56) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z6470,Z2645,Z2645⟩⟩,⟨⟨Z440,Z3873,Z7402,Z440⟩,⟨(R u57 Z1242 57),Z5173,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2013,(R (R (R Z5785 u56 56) u106 106) u120 120),Z2013,Z2013⟩,⟨(R u53 Z2818 53),(R Z6728 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z655,Z4312,Z7599,Z655⟩,⟨Z1429,(R (R Z5336 u56 56) u120 120),Z1429,Z1429⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z5870 u56 56) u120 120),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6851,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,Z7073,(R u4 (R u1 Z37 1) 4)⟩,⟨Z945,(R Z4752 u78 78),Z945,Z945⟩,⟨(R u32 Z1611 32),Z5508,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2456,Z6262,Z2456,Z2456⟩⟩,⟨⟨Z297,Z3713,Z7253,Z297⟩,⟨Z1116,(R Z4883 u78 78),Z1116,Z1116⟩,⟨(R u53 Z1877 53),(R Z5715 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6517,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z523,(R Z3977 u78 78),(R Z7431 u111 111),Z523⟩,⟨Z1299,Z5214,Z1299,Z1299⟩,⟨Z2060,(R (R Z5807 u56 56) u120 120),Z2060,Z2060⟩,⟨(R u57 Z2921 57),Z6758,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z671,Z4482,Z7644,Z671⟩,⟨Z1474,(R Z5379 u106 106),Z1474,Z1474⟩,⟨Z2287,Z5998,Z2287,Z2287⟩,⟨(R u64 Z3221 64),Z6892,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3538,Z7109,(R u4 Z149 4)⟩,⟨(R u4 Z976 4),(R Z4804 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1659,(R (R Z5568 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2495,Z6326,Z2495,Z2495⟩⟩,⟨⟨(R u4 Z341 4),Z3756,Z7305,(R u4 Z341 4)⟩,⟨Z1151,Z5065,Z1151,Z1151⟩,⟨Z1942,Z5737,Z1942,Z1942⟩,⟨(R u53 Z2735 53),Z6586,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4034 u56 56) u78 78) u120 120),Z7451,(R u4 Z563 4)⟩,⟨(R Z1338 u122 122),(R (R Z5264 u56 56) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),(R (R Z5828 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2950 57),Z6786,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4593,Z7674,(R u79 Z752 79)⟩,⟨Z1505,Z5407,Z1505,Z1505⟩,⟨(R Z2342 u111 111),Z6078,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3323,Z6935,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3585,Z7132,(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R Z4844 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1744,Z5662,Z1744,Z1744⟩,⟨Z2576,Z6394,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z379 68),Z3806,Z7360,(R u68 Z379 68)⟩,⟨Z1180,Z5131,Z1180,Z1180⟩,⟨Z1973,(R Z5762 u106 106),Z1973,Z1973⟩,⟨Z2753,Z6658,Z2753,Z2753⟩⟩,⟨⟨Z609,Z4198,(R Z7486 u111 111),Z609⟩,⟨Z1375,Z5297,Z1375,Z1375⟩,⟨Z2194,Z5850,Z2194,Z2194⟩,⟨(R u57 Z3015 57),(R Z6826 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4656,(R Z7720 u111 111),(R u65 Z849 65)⟩,⟨Z1535,Z5457,Z1535,Z1535⟩,⟨Z2359,Z6133,Z2359,Z2359⟩,⟨Z3375,Z6996,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,Z7058,(R u65 Z24 65)⟩,⟨Z911,(R (R Z4714 u56 56) u120 120),(R Z7784 u111 111),Z911⟩,⟨(R u79 Z1593 79),Z5494,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2403,Z6214,Z2403,Z2403⟩⟩,⟨⟨Z249,Z3674,Z7197,Z249⟩,⟨Z1090,(R Z4868 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1822 4),Z5697,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u123 123),Z6486,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z461,Z3877,Z7413,Z461⟩,⟨(R u57 Z1254 57),(R (R Z5179 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2025 u111 111),Z5791,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2822 53),Z6737,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z659,Z4358,(R Z7620 u111 111),Z659⟩,⟨(R Z1441 u96 96),(R (R Z5359 u56 56) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2246,Z5958,Z2246,Z2246⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6860 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,(R Z7079 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z952,(R Z4766 u78 78),Z952,Z952⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5532 u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 Z2460 64),Z6278,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z310,Z3725,Z7278,Z310⟩,⟨Z1120,(R Z4888 u78 78),Z1120,Z1120⟩,⟨(R u117 Z1900 117),Z5719,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6526,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z532 79),(R Z3988 u78 78),Z7438,(R u79 Z532 79)⟩,⟨Z1310,Z5221,Z1310,Z1310⟩,⟨(R Z2078 u100 100),(R (R Z5812 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2928 57),Z6768,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z677,Z4528,(R Z7649 u111 111),Z677⟩,⟨Z1481,Z5388,Z1481,Z1481⟩,⟨(R Z2293 u100 100),Z6010,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z6906,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,Z7114,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R Z4811 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R (R Z5573 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6342,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3776,Z7333,(R u4 Z351 4)⟩,⟨Z1158,Z5074,Z1158,Z1158⟩,⟨Z1949,(R (R Z5747 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u117 Z2739 117),Z6602,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4134,(R Z7458 u111 111),(R u68 Z580 68)⟩,⟨Z1343,(R Z5269 u106 106),Z1343,Z1343⟩,⟨Z2145,(R (R Z5833 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u57 Z2954 57),(R Z6790 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4608 u56 56) u120 120),Z7683,(R (R u79 Z756 79) u111 111)⟩,⟨(R u32 Z1511 32),(R (R Z5413 u56 56) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2347 u111 111),Z6094,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3333,Z6941,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3594,Z7139,(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R Z4848 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R (R Z5668 u56 56) u106 106) u120 120),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2585,Z6414,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7366,(R u1 Z392 1)⟩,⟨(R u32 Z1196 32),(R (R Z5144 u56 56) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1977,(R Z5767 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z6682,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z623 u15 15),Z4250,(R Z7509 u111 111),(R Z623 u15 15)⟩,⟨(R Z1390 u123 123),(R (R Z5307 u56 56) u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2210,Z5854,Z2210,Z2210⟩,⟨(R u64 Z3070 64),Z6833,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z864,Z4666,Z7735,Z864⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5465 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2363,Z6146,Z2363,Z2363⟩,⟨Z3386,Z7003,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R Z7019 u111 111),(R u1 Z5 1)⟩,⟨Z885,(R (R Z4677 u56 56) u120 120),(R Z7745 u111 111),Z885⟩,⟨(R u32 Z1557 32),Z5476,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2368,Z6162,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z207 65),Z3637,(R Z7149 u111 111),(R u65 Z207 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4855 u56 56) u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1788,Z5677,Z1788,Z1788⟩,⟨(R Z2610 u122 122),Z6434,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z3840,(R Z7385 u111 111),(R u65 Z422 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5156 u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1995,(R Z5776 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2786 117),Z6718,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z640 79),Z4282,Z7578,(R u79 Z640 79)⟩,⟨(R u32 Z1395 32),Z5316,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2219,Z5861,Z2219,Z2219⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6840,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z7064,(R u65 Z29 65)⟩,⟨Z917,(R (R Z4720 u56 56) u120 120),(R Z7805 u111 111),Z917⟩,⟨(R u79 Z1598 79),Z5500,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2412,Z6238,Z2412,Z2412⟩⟩,⟨⟨Z264,Z3686,Z7229,Z264⟩,⟨Z1101,(R Z4875 u78 78),Z1101,Z1101⟩,⟨(R u4 Z1833 4),Z5705,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6498,Z2669,Z2669⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3882,Z7423,(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1274 121),(R (R Z5189 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z5796,Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z6742,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z664,Z4389,Z7636,Z664⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨Z2263,Z5978,Z2263,Z2263⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z6871 u111 111),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3527,Z7089,(R u4 (R u1 Z91 1) 4)⟩,⟨Z964,(R Z4783 u78 78),Z964,Z964⟩,⟨(R u32 Z1620 32),(R Z5548 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2468 64),Z6302,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z323,Z3733,Z7296,Z323⟩,⟨Z1127,(R Z4896 u78 78),Z1127,Z1127⟩,⟨(R u117 Z1913 117),Z5725,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6554,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4010 u78 78) u106 106),Z7444,(R u4 Z548 4)⟩,⟨Z1316,(R (R Z5254 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u57 Z2086 57),(R (R Z5819 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z6775,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4558 u106 106),Z7656,(R u79 Z736 79)⟩,⟨Z1498,Z5397,Z1498,Z1498⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6919,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3570,Z7123,(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1717,(R (R Z5583 u56 56) u120 120),Z1717,Z1717⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6366,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3787,(R Z7340 u111 111),(R u68 Z366 68)⟩,⟨Z1164,Z5095,Z1164,Z1164⟩,⟨Z1961,(R Z5753 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z6622,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4173 u56 56) u120 120),(R Z7471 u111 111),(R u68 Z589 68)⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨Z2157,(R (R Z5839 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u57 Z3002 57),Z6809,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4634 u56 56) u120 120),Z7693,(R Z780 u15 15)⟩,⟨(R u32 Z1516 32),Z5424,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2352,Z6118,Z2352,Z2352⟩,⟨Z3351,Z6975,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,Z7041,(R u1 Z14 1)⟩,⟨Z895,(R (R Z4694 u56 56) u120 120),(R Z7760 u111 111),Z895⟩,⟨Z1564,(R (R Z5484 u56 56) u120 120),Z1564,Z1564⟩,⟨Z2388,Z6186,Z2388,Z2388⟩⟩,⟨⟨(R u65 Z214 65),Z3644,(R Z7167 u111 111),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1805,(R (R Z5683 u56 56) u120 120),Z1805,Z1805⟩,⟨Z2635,Z6458,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z430 65),Z3861,Z7398,(R u65 Z430 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5164,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2007,(R Z5782 u106 106),Z2007,Z2007⟩,⟨(R Z2805 u120 120),Z6722,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z650 u78 78),Z4302,Z7592,(R Z650 u78 78)⟩,⟨(R u32 Z1407 32),(R (R Z5323 u56 56) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z5865 u56 56) u120 120),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6845 u111 111),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7070,(R u65 Z33 65)⟩,⟨Z940,Z4728,(R Z7837 u111 111),Z940⟩,⟨(R u32 Z1608 32),(R (R Z5505 u56 56) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2423 u15 15),Z6250,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨(R Z280 u78 78),Z3707,Z7248,(R Z280 u78 78)⟩,⟨Z1110,(R Z4880 u78 78),Z1110,Z1110⟩,⟨(R u4 Z1838 4),(R Z5709 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,Z6513,Z2694,Z2694⟩⟩,⟨⟨(R Z515 u15 15),Z3886,Z7428,(R Z515 u15 15)⟩,⟨(R u121 Z1280 121),(R (R Z5204 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2053 u56 56),(R (R Z5803 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2917 57),Z6746,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z668,(R (R Z4407 u56 56) u120 120),(R Z7640 u111 111),Z668⟩,⟨Z1471,(R Z5373 u106 106),Z1471,Z1471⟩,⟨Z2274,Z5986,Z2274,Z2274⟩,⟨Z3211,Z6888,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3533,Z7101,(R u68 (R u65 Z117 65) 68)⟩,⟨Z969,(R Z4798 u78 78),Z969,Z969⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5558,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2474 64),Z6314,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3739,Z7302,(R u4 Z335 4)⟩,⟨Z1135,(R (R (R Z4900 u56 56) u78 78) u120 120),Z1135,Z1135⟩,⟨Z1935,Z5731,Z1935,Z1935⟩,⟨(R u53 Z2729 53),Z6570,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4022 u78 78),Z7448,(R u4 Z557 4)⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨(R u121 Z2123 121),(R (R Z5824 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z6782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4576 u56 56) u106 106) u120 120),(R Z7664 u111 111),(R u79 Z743 79)⟩,⟨(R u32 Z1502 32),Z5402,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2326,Z6058,Z2326,Z2326⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6926,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,Z7128,(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R Z4840 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1735,Z5655,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3799,Z7356,(R u68 Z373 68)⟩,⟨Z1177,(R (R Z5111 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1970,(R Z5759 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2749 117),(R Z6642 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z599,Z4182,Z7479,Z599⟩,⟨Z1370,Z5290,Z1370,Z1370⟩,⟨Z2161,(R (R Z5847 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u57 Z3012 57),Z6821,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4650,(R Z7702 u111 111),(R u1 Z814 1)⟩,⟨Z1520,Z5447,Z1520,Z1520⟩,⟨Z2356,Z6126,Z2356,Z2356⟩,⟨Z3357,Z6986,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,Z7053,(R u65 Z21 65)⟩,⟨Z903,(R (R Z4710 u56 56) u120 120),(R Z7779 u111 111),Z903⟩,⟨Z1590,Z5488,Z1590,Z1590⟩,⟨(R (R Z2399 u78 78) u106 106),Z6202,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨Z228,Z3651,Z7191,Z228⟩,⟨Z1082,(R (R Z4865 u78 78) u106 106),Z1082,Z1082⟩,⟨(R Z1815 u100 100),Z5691,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2649,Z6474,Z2649,Z2649⟩⟩,⟨⟨Z447,Z3874,Z7405,Z447⟩,⟨(R u57 Z1248 57),(R (R Z5174 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2016,(R Z5787 u106 106),Z2016,Z2016⟩,⟨(R u53 Z2819 53),Z6732,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z656,Z4337,(R Z7602 u111 111),Z656⟩,⟨Z1430,Z5338,Z1430,Z1430⟩,⟨Z2242,(R (R Z5871 u56 56) u120 120),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6852,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,Z7076,(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,(R Z4754 u78 78),Z947,Z947⟩,⟨(R u32 Z1612 32),Z5525,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2457 64),Z6266,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R Z302 u15 15),Z3715,(R Z7254 u111 111),(R Z302 u15 15)⟩,⟨Z1117,(R Z4884 u78 78),Z1117,Z1117⟩,⟨(R u53 Z1879 53),(R Z5716 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6518,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z525 79),(R Z3978 u78 78),Z7434,(R u79 Z525 79)⟩,⟨Z1300,Z5217,Z1300,Z1300⟩,⟨Z2065,Z5809,Z2065,Z2065⟩,⟨(R u57 Z2922 57),Z6759,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z672,(R (R Z4497 u56 56) u120 120),Z7646,Z672⟩,⟨Z1475,(R Z5381 u106 106),Z1475,Z1475⟩,⟨(R (R Z2289 u100 100) u106 106),Z6002,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3237,Z6894,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3539,Z7110,(R u4 Z150 4)⟩,⟨(R u4 Z978 4),(R Z4805 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),Z5570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z6330,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z345 4),Z3757,Z7322,(R u4 Z345 4)⟩,⟨Z1153,Z5066,Z1153,Z1153⟩,⟨Z1945,(R (R Z5739 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u53 Z2736 53),(R Z6589 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4036 u56 56) u78 78) u120 120),Z7455,(R u4 Z564 4)⟩,⟨(R Z1339 u122 122),Z5266,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2131 u106 106),Z5830,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2951 57),Z6787,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4596,(R Z7675 u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1506,(R (R Z5408 u56 56) u120 120),Z1506,Z1506⟩,⟨(R Z2344 u111 111),Z6082,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3325,Z6936,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3589,Z7133,(R (R u68 Z174 68) u100 100)⟩,⟨(R u68 Z1016 68),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5663 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2580,Z6402,Z2580,Z2580⟩⟩,⟨⟨Z384,Z3808,Z7363,Z384⟩,⟨Z1181,(R (R Z5134 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1974,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1974,Z1974⟩,⟨(R u53 Z2758 53),(R Z6662 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z619,Z4226,Z7501,Z619⟩,⟨Z1378,Z5298,Z1378,Z1378⟩,⟨Z2196,Z5851,Z2196,Z2196⟩,⟨Z3052,Z6827,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4657 u56 56) u120 120),(R Z7724 u111 111),(R u65 Z851 65)⟩,⟨Z1544,(R (R Z5460 u56 56) u120 120),Z1544,Z1544⟩,⟨Z2360,Z6134,Z2360,Z2360⟩,⟨Z3382,Z6997,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z7059,(R u65 Z25 65)⟩,⟨Z913,(R (R Z4716 u56 56) u120 120),Z7787,Z913⟩,⟨Z1594,(R (R Z5495 u56 56) u120 120),Z1594,Z1594⟩,⟨Z2404,Z6218,Z2404,Z2404⟩⟩,⟨⟨Z250,Z3675,(R Z7199 u111 111),Z250⟩,⟨Z1093,(R Z4869 u78 78),Z1093,Z1093⟩,⟨(R u4 Z1825 4),Z5701,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2663 u123 123),Z6493,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z462,Z3878,Z7417,Z462⟩,⟨(R u121 Z1265 121),(R (R Z5183 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2026,(R (R Z5792 u56 56) u120 120),Z2026,Z2026⟩,⟨(R u117 Z2843 117),Z6738,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z660,Z4366,(R Z7624 u111 111),Z660⟩,⟨(R Z1442 u96 96),Z5360,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6863,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,Z7080,(R u68 (R u65 Z64 65) 68)⟩,⟨Z954,(R Z4767 u78 78),Z954,Z954⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5535,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2462 64),(R Z6282 u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u79 Z315 79),Z3727,(R Z7280 u111 111),(R u79 Z315 79)⟩,⟨Z1123,(R (R (R Z4890 u56 56) u78 78) u120 120),Z1123,Z1123⟩,⟨(R u117 Z1905 117),(R (R Z5721 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z6534,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z535,(R Z3993 u78 78),Z7439,Z535⟩,⟨Z1311,Z5228,Z1311,Z1311⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5813 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2929 57),Z6769,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z678,(R (R Z4538 u56 56) u120 120),Z7652,Z678⟩,⟨Z1487,Z5389,Z1487,Z1487⟩,⟨(R (R Z2294 u100 100) u106 106),Z6014,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R (R Z3263 u111 111) u123 123),Z6907,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3563,(R Z7115 u111 111),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R Z4812 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1700 65),Z5574,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6350,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3778,Z7334,(R u4 Z352 4)⟩,⟨Z1160,Z5076,Z1160,Z1160⟩,⟨Z1950,(R (R Z5748 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u117 Z2740 117),Z6606,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4149 u106 106),Z7462,(R u68 Z581 68)⟩,⟨Z1346,(R (R (R Z5273 u56 56) u106 106) u120 120),Z1346,Z1346⟩,⟨Z2149,(R (R Z5834 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u57 Z2955 57),Z6791,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4622,Z7688,(R (R u79 Z757 79) u111 111)⟩,⟨(R u32 Z1512 32),(R (R Z5414 u56 56) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2348,Z6102,Z2348,Z2348⟩,⟨Z3335,(R Z6943 u111 111),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3595,Z7140,(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),(R (R Z4849 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1765,(R Z5669 u106 106),Z1765,Z1765⟩,⟨Z2602,Z6418,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R Z7367 u111 111),(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),Z5147,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1982,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1982,Z1982⟩,⟨(R u53 Z2762 53),(R Z6690 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z625 u15 15),Z4252,Z7522,(R Z625 u15 15)⟩,⟨(R Z1391 u123 123),(R (R Z5308 u56 56) u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R u64 Z3071 64),Z6834,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z875,Z4670,Z7736,Z875⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5469 u56 56) u106 106) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2364,Z6150,Z2364,Z2364⟩,⟨Z3388,(R Z7006 u111 111),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R Z7024 u111 111),(R u1 Z6 1)⟩,⟨Z887,(R (R Z4678 u56 56) u120 120),Z7750,Z887⟩,⟨(R u32 Z1558 32),(R (R Z5477 u56 56) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2376,Z6170,Z2376,Z2376⟩⟩,⟨⟨(R u65 Z208 65),Z3639,(R Z7155 u111 111),(R u65 Z208 65)⟩,⟨(R u117 Z1062 117),(R Z4857 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R Z2611 u122 122),(R Z6438 u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3841,(R Z7389 u111 111),(R u65 Z424 65)⟩,⟨(R Z1231 u120 120),Z5158,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1998,(R Z5777 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2787 117),Z6719,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4286,Z7582,(R u79 Z641 79)⟩,⟨Z1398,(R Z5317 u106 106),Z1398,Z1398⟩,⟨Z2224,Z5862,Z2224,Z2224⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6842,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,(R Z7065 u111 111),(R u65 Z30 65)⟩,⟨Z928,Z4722,(R Z7824 u111 111),Z928⟩,⟨(R u79 Z1599 79),Z5502,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2413,Z6242,Z2413,Z2413⟩⟩,⟨⟨(R Z275 u78 78),Z3689,Z7238,(R Z275 u78 78)⟩,⟨Z1104,(R Z4876 u78 78),Z1104,Z1104⟩,⟨(R u4 Z1834 4),Z5706,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,Z6502,Z2680,Z2680⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3883,Z7424,(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1276 121),Z5191,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2031,(R (R Z5798 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u117 Z2848 117),Z6743,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z665,Z4394,Z7637,Z665⟩,⟨Z1450,(R (R Z5369 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2264,Z5981,Z2264,Z2264⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z6875 u111 111),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3528,(R Z7092 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R Z4785 u78 78),Z966,Z966⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5550 u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2470 64),Z6305,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u79 Z327 79),Z3735,Z7297,(R u79 Z327 79)⟩,⟨Z1128,(R Z4897 u78 78),Z1128,Z1128⟩,⟨(R u117 Z1914 117),(R (R Z5728 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6556,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4013 u78 78),Z7445,(R u4 Z551 4)⟩,⟨Z1319,Z5256,Z1319,Z1319⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),(R Z6776 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4562 u106 106),(R Z7657 u111 111),(R u79 Z737 79)⟩,⟨Z1499,Z5398,Z1499,Z1499⟩,⟨Z2319,Z6046,Z2319,Z2319⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6922,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3572,Z7124,(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R Z4824 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1723,Z5586,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6370,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3789,Z7343,(R u68 Z367 68)⟩,⟨Z1165,(R (R Z5098 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1964,(R Z5755 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2745 117),Z6630,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4174 u56 56) u120 120),Z7474,(R u68 Z590 68)⟩,⟨Z1364,Z5284,Z1364,Z1364⟩,⟨Z2158,Z5842,Z2158,Z2158⟩,⟨(R u57 Z3003 57),Z6818,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4635 u56 56) u120 120),(R Z7694 u111 111),(R u79 Z791 79)⟩,⟨Z1517,(R (R Z5427 u56 56) u120 120),Z1517,Z1517⟩,⟨Z2353,Z6121,Z2353,Z2353⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,Z7042,(R u1 Z15 1)⟩,⟨Z897,(R (R Z4696 u56 56) u120 120),(R Z7763 u111 111),Z897⟩,⟨Z1566,Z5485,Z1566,Z1566⟩,⟨(R (R Z2396 u78 78) u106 106),Z6190,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z218 65),Z3645,Z7178,(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),(R (R Z4861 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1808,Z5685,Z1808,Z1808⟩,⟨Z2636,Z6462,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z431 65),Z3866,Z7400,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5168 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2009,(R (R (R Z5783 u56 56) u106 106) u120 120),Z2009,Z2009⟩,⟨Z2806,Z6725,Z2806,Z2806⟩⟩,⟨⟨Z653,Z4310,Z7593,Z653⟩,⟨Z1418,Z5325,Z1418,Z1418⟩,⟨(R Z2239 u123 123),Z5868,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6846,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z7071,(R u65 Z34 65)⟩,⟨Z941,Z4730,(R Z7843 u111 111),Z941⟩,⟨(R u32 Z1609 32),Z5506,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2454,Z6254,Z2454,Z2454⟩⟩,⟨⟨Z281,Z3710,Z7251,Z281⟩,⟨Z1113,(R Z4881 u78 78),Z1113,Z1113⟩,⟨Z1871,(R Z5711 u106 106),Z1871,Z1871⟩,⟨Z2701,Z6514,Z2701,Z2701⟩⟩,⟨⟨Z517,Z3891,Z7429,Z517⟩,⟨Z1282,Z5207,Z1282,Z1282⟩,⟨(R Z2055 u56 56),Z5804,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2918 57),Z6753,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z669,(R (R Z4408 u56 56) u120 120),Z7641,Z669⟩,⟨Z1472,(R Z5374 u106 106),Z1472,Z1472⟩,⟨Z2275,Z5990,Z2275,Z2275⟩,⟨(R u64 Z3217 64),Z6890,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3534,Z7107,(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,(R Z4799 u78 78),Z970,Z970⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5562 u56 56) u120 120),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2491,Z6318,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z339 4),Z3741,Z7303,(R u4 Z339 4)⟩,⟨Z1137,(R Z4902 u78 78),Z1137,Z1137⟩,⟨Z1937,Z5733,Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z6574,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4026 u78 78),Z7449,(R u4 Z560 4)⟩,⟨(R Z1336 u122 122),Z5260,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2125 121),Z5825,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z6783,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4586 u106 106),Z7665,(R u79 Z745 79)⟩,⟨(R u32 Z1503 32),(R (R Z5404 u56 56) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2328,Z6070,Z2328,Z2328⟩,⟨Z3317,(R Z6929 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3579,Z7129,(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z4841 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6386,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3801,Z7358,(R u68 Z377 68)⟩,⟨Z1178,Z5113,Z1178,Z1178⟩,⟨Z1971,(R Z5760 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z6646,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z605,Z4186,(R Z7480 u111 111),Z605⟩,⟨Z1372,Z5291,Z1372,Z1372⟩,⟨Z2162,(R (R Z5848 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u57 Z3013 57),Z6823,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4652,Z7706,(R u65 Z840 65)⟩,⟨Z1531,(R (R Z5450 u56 56) u120 120),Z1531,Z1531⟩,⟨Z2357,Z6129,Z2357,Z2357⟩,⟨Z3359,Z6992,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,Z7056,(R u65 Z22 65)⟩,⟨Z905,(R (R Z4712 u56 56) u120 120),Z7782,Z905⟩,⟨(R u79 Z1591 79),(R (R Z5490 u56 56) u120 120),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6206,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨Z242,Z3671,Z7192,Z242⟩,⟨Z1087,(R (R Z4866 u78 78) u106 106),Z1087,Z1087⟩,⟨(R Z1816 u100 100),Z5692,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2658,Z6478,Z2658,Z2658⟩⟩,⟨⟨Z453,Z3875,Z7409,Z453⟩,⟨(R u57 Z1250 57),Z5176,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2022,(R Z5788 u106 106),Z2022,Z2022⟩,⟨(R u53 Z2820 53),Z6733,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z657,(R (R Z4354 u56 56) u120 120),Z7614,Z657⟩,⟨Z1435,Z5339,Z1435,Z1435⟩,⟨Z2243,Z5872,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6853 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,Z7077,(R u4 (R u1 Z39 1) 4)⟩,⟨Z948,(R Z4761 u78 78),Z948,Z948⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5528 u56 56) u120 120),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2458,Z6270,Z2458,Z2458⟩⟩,⟨⟨(R Z303 u15 15),Z3719,Z7259,(R Z303 u15 15)⟩,⟨Z1118,(R (R (R Z4885 u56 56) u78 78) u120 120),Z1118,Z1118⟩,⟨(R u53 Z1881 53),Z5717,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2716 u100 100),Z6519,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u79 Z526 79),(R Z3985 u78 78),Z7435,(R u79 Z526 79)⟩,⟨Z1302,(R (R Z5218 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2071,Z5810,Z2071,Z2071⟩,⟨(R u57 Z2926 57),Z6764,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z675,(R (R Z4498 u56 56) u120 120),Z7647,Z675⟩,⟨Z1476,(R (R Z5386 u56 56) u120 120),Z1476,Z1476⟩,⟨(R (R Z2290 u100 100) u106 106),Z6006,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z6895,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3540,Z7112,(R u4 Z151 4)⟩,⟨(R u4 Z980 4),(R Z4806 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),Z5571,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6334,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3763,Z7323,(R u4 Z346 4)⟩,⟨Z1155,(R (R Z5069 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1946,Z5740,Z1946,Z1946⟩,⟨(R u117 Z2737 117),(R Z6590 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4042 u78 78),Z7456,(R u68 Z574 68)⟩,⟨(R Z1340 u122 122),Z5267,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2138,Z5831,Z2138,Z2138⟩,⟨(R u57 Z2952 57),Z6788,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4605 u56 56) u120 120),(R Z7679 u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1508,Z5411,Z1508,Z1508⟩,⟨(R Z2345 u111 111),Z6086,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3327,Z6939,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z175,Z3591,(R Z7134 u111 111),Z175⟩,⟨Z1023,(R Z4846 u78 78),Z1023,Z1023⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5664 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2581,Z6406,Z2581,Z2581⟩⟩,⟨⟨Z387,Z3809,Z7364,Z387⟩,⟨Z1182,Z5137,Z1182,Z1182⟩,⟨Z1975,(R Z5765 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z6666,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4238 u56 56) u120 120),Z7502,(R Z621 u15 15)⟩,⟨Z1379,Z5302,Z1379,Z1379⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨Z3062,Z6829,Z3062,Z3062⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4658 u56 56) u120 120),(R Z7730 u111 111),(R u65 Z854 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5461,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2361,Z6138,Z2361,Z2361⟩,⟨Z3384,(R Z6998 u111 111),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,Z7060,(R u65 Z26 65)⟩,⟨Z914,(R (R Z4717 u56 56) u120 120),(R Z7788 u111 111),Z914⟩,⟨(R u79 Z1595 79),Z5496,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2406,(R Z6222 u111 111),Z2406,Z2406⟩⟩,⟨⟨Z251,Z3677,Z7217,Z251⟩,⟨Z1095,(R (R (R Z4872 u56 56) u78 78) u120 120),Z1095,Z1095⟩,⟨(R u4 Z1827 4),(R (R Z5702 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),Z6494,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z487 u78 78),Z3879,Z7418,(R Z487 u78 78)⟩,⟨(R u121 Z1268 121),Z5186,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2027 u111 111),Z5793,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2844 117),Z6739,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z661,Z4368,Z7633,Z661⟩,⟨(R Z1443 u96 96),Z5362,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2254,Z5966,Z2254,Z2254⟩,⟨Z3158,Z6864,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,Z7083,(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,(R Z4769 u78 78),Z956,Z956⟩,⟨(R u32 Z1617 32),(R (R Z5538 u56 56) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2463,Z6286,Z2463,Z2463⟩⟩,⟨⟨(R u79 Z316 79),Z3729,(R Z7284 u111 111),(R u79 Z316 79)⟩,⟨Z1124,(R Z4891 u78 78),Z1124,Z1124⟩,⟨(R u117 Z1907 117),Z5722,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6538,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z538 79),(R Z3994 u78 78),Z7440,(R u79 Z538 79)⟩,⟨Z1313,(R (R Z5231 u56 56) u120 120),Z1313,Z1313⟩,⟨(R (R Z2081 u100 100) u120 120),Z5814,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2939 121),Z6770,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4540 u56 56) u120 120),Z7653,(R u79 Z732 79)⟩,⟨Z1495,(R (R Z5393 u56 56) u120 120),Z1495,Z1495⟩,⟨Z2295,(R Z6018 u111 111),Z2295,Z2295⟩,⟨(R u64 Z3267 64),Z6910,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3566,Z7116,(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R Z4816 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1703 65),(R (R Z5577 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u128 128),Z6354,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3780,Z7335,(R u4 Z353 4)⟩,⟨Z1161,Z5081,Z1161,Z1161⟩,⟨Z1952,(R (R Z5749 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2741 117),Z6610,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4158,(R Z7465 u111 111),(R u68 Z583 68)⟩,⟨Z1347,(R Z5276 u106 106),Z1347,Z1347⟩,⟨Z2151,Z5835,Z2151,Z2151⟩,⟨(R u57 Z2956 57),Z6797,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z758,Z4625,Z7689,Z758⟩,⟨(R u32 Z1513 32),Z5416,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨Z3337,Z6953,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3596,Z7141,(R u1 Z192 1)⟩,⟨(R u117 Z1053 117),(R Z4850 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1773,(R Z5670 u106 106),Z1773,Z1773⟩,⟨(R Z2607 u122 122),Z6422,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z3835,Z7377,(R u65 Z415 65)⟩,⟨Z1209,(R Z5148 u106 106),Z1209,Z1209⟩,⟨Z1984,(R Z5772 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z6694,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z637 79),Z4254,(R Z7528 u111 111),(R u79 Z637 79)⟩,⟨(R Z1392 u123 123),(R (R Z5309 u56 56) u120 120),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2213,(R (R Z5857 u56 56) u120 120),Z2213,Z2213⟩,⟨Z3072,Z6835,Z3072,Z3072⟩⟩,⟨⟨Z877,Z4671,Z7737,Z877⟩,⟨Z1553,(R Z5470 u106 106),Z1553,Z1553⟩,⟨Z2365,Z6154,Z2365,Z2365⟩,⟨Z3390,Z7009,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,(R Z7028 u111 111),(R u1 Z12 1)⟩,⟨Z888,Z4690,Z7755,Z888⟩,⟨(R u32 Z1560 32),Z5479,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2377,Z6178,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z212 65),Z3641,(R Z7160 u111 111),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),(R Z4858 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1802,Z5679,Z1802,Z1802⟩,⟨Z2623,Z6450,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z427 65),Z3854,Z7390,(R u65 Z427 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5161 u56 56) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2003,(R Z5778 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2788 117),Z6720,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z644,(R (R Z4297 u56 56) u120 120),Z7588,Z644⟩,⟨(R u32 Z1399 32),Z5319,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2230,(R (R Z5863 u56 56) u120 120),Z2230,Z2230⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z6843,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7066,(R u65 Z31 65)⟩,⟨Z935,Z4724,Z7833,Z935⟩,⟨(R Z1601 u96 96),(R (R Z5503 u56 56) u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2415,Z6246,Z2415,Z2415⟩⟩,⟨⟨(R Z276 u78 78),Z3690,Z7240,(R Z276 u78 78)⟩,⟨Z1105,(R Z4878 u78 78),Z1105,Z1105⟩,⟨(R u4 Z1836 4),Z5707,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,Z6506,Z2690,Z2690⟩⟩,⟨⟨Z493,Z3884,Z7425,Z493⟩,⟨(R u121 Z1277 121),Z5192,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2032,Z5801,Z2032,Z2032⟩,⟨(R Z2857 u120 120),Z6744,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z666,(R (R Z4405 u56 56) u120 120),Z7638,Z666⟩,⟨Z1469,Z5370,Z1469,Z1469⟩,⟨Z2265,Z5982,Z2265,Z2265⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z6878 u111 111),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3530,Z7097,(R u68 (R u65 Z115 65) 68)⟩,⟨Z967,(R (R Z4789 u78 78) u106 106),Z967,Z967⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5551,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u64 Z2471 64),Z6306,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z330,Z3737,Z7298,Z330⟩,⟨Z1129,(R (R (R Z4898 u56 56) u78 78) u120 120),Z1129,Z1129⟩,⟨(R u117 Z1917 117),Z5729,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),(R Z6558 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4017 u78 78),Z7446,(R u4 Z554 4)⟩,⟨Z1325,Z5257,Z1325,Z1325⟩,⟨(R u57 Z2095 57),Z5822,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z6777,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4573 u56 56) u106 106) u120 120),Z7661,(R u79 Z739 79)⟩,⟨Z1500,(R (R Z5399 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2320,Z6050,Z2320,Z2320⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6923,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,(R Z7125 u111 111),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1729,(R Z5653 u106 106),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6374,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3791,Z7348,(R u68 Z371 68)⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨Z1965,(R (R (R Z5757 u56 56) u106 106) u120 120),Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4175 u56 56) u120 120),Z7475,(R u68 Z592 68)⟩,⟨Z1367,Z5285,Z1367,Z1367⟩,⟨Z2159,(R (R Z5843 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u57 Z3010 57),Z6819,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z793 79),Z4642,Z7699,(R u79 Z793 79)⟩,⟨Z1518,Z5429,Z1518,Z1518⟩,⟨Z2354,Z6122,Z2354,Z2354⟩,⟨Z3353,Z6977,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z7043,(R u1 Z18 1)⟩,⟨Z899,Z4706,(R Z7766 u111 111),Z899⟩,⟨Z1568,Z5486,Z1568,Z1568⟩,⟨(R (R Z2397 u78 78) u106 106),Z6194,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z219 65),Z3647,Z7179,(R u65 Z219 65)⟩,⟨Z1076,(R (R Z4863 u78 78) u106 106),Z1076,Z1076⟩,⟨(R Z1813 u100 100),Z5686,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2639,Z6466,Z2639,Z2639⟩⟩,⟨⟨Z436,Z3868,Z7401,Z436⟩,⟨(R u57 Z1239 57),Z5171,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2010,(R (R (R Z5784 u56 56) u106 106) u120 120),Z2010,Z2010⟩,⟨(R u53 Z2817 53),Z6726,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z654,Z4311,(R Z7594 u111 111),Z654⟩,⟨Z1424,Z5326,Z1424,Z1424⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z5869 u56 56) u120 120),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6850,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,Z7072,(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,Z4732,(R Z7846 u111 111),Z944⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5507,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2455,Z6258,Z2455,Z2455⟩⟩,⟨⟨Z291,Z3712,Z7252,Z291⟩,⟨Z1114,(R Z4882 u78 78),Z1114,Z1114⟩,⟨(R u53 Z1874 53),(R (R (R Z5713 u56 56) u106 106) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,Z6515,Z2707,Z2707⟩⟩,⟨⟨(R Z518 u15 15),(R Z3894 u78 78),Z7430,(R Z518 u15 15)⟩,⟨Z1288,Z5208,Z1288,Z1288⟩,⟨Z2058,Z5806,Z2058,Z2058⟩,⟨(R u57 Z2920 57),Z6754,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z670,Z4481,Z7643,Z670⟩,⟨Z1473,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1473,Z1473⟩,⟨Z2278,Z5994,Z2278,Z2278⟩,⟨(R u64 Z3219 64),Z6891,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3536,Z7108,(R u4 Z144 4)⟩,⟨(R u4 Z973 4),(R (R Z4803 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5565,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2493,Z6322,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z340 4),Z3754,(R Z7304 u111 111),(R u4 Z340 4)⟩,⟨Z1146,(R Z4903 u78 78),Z1146,Z1146⟩,⟨Z1939,(R (R Z5734 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u53 Z2732 53),Z6578,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4033 u56 56) u78 78) u120 120),(R Z7450 u111 111),(R u4 Z561 4)⟩,⟨(R Z1337 u122 122),Z5261,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2126 121),Z5827,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2949 57),Z6784,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4592,Z7667,(R u79 Z748 79)⟩,⟨(R u32 Z1504 32),Z5405,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2330,Z6074,Z2330,Z2330⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3581,Z7131,(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R Z4842 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1738,(R (R Z5659 u56 56) u120 120),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6390 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3803,(R Z7359 u111 111),(R u68 Z378 68)⟩,⟨Z1179,Z5114,Z1179,Z1179⟩,⟨Z1972,(R Z5761 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2752 117),Z6654,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z607,Z4188,(R Z7483 u111 111),Z607⟩,⟨Z1373,(R (R Z5294 u56 56) u120 120),Z1373,Z1373⟩,⟨Z2189,(R (R Z5849 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z6825,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4654,Z7712,(R u65 Z845 65)⟩,⟨Z1533,Z5453,Z1533,Z1533⟩,⟨Z2358,Z6130,Z2358,Z2358⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,Z7057,(R u65 Z23 65)⟩,⟨Z908,(R (R Z4713 u56 56) u120 120),Z7783,Z908⟩,⟨Z1592,Z5493,Z1592,Z1592⟩,⟨Z2402,Z6210,Z2402,Z2402⟩⟩,⟨⟨Z248,Z3672,Z7196,Z248⟩,⟨Z1088,(R (R Z4867 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1817,(R (R Z5694 u56 56) u120 120),Z1817,Z1817⟩,⟨(R Z2660 u123 123),(R Z6482 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z459,Z3876,Z7412,Z459⟩,⟨(R u57 Z1253 57),Z5177,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2024 u111 111),Z5789,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2821 53),Z6736,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z658,(R (R Z4356 u56 56) u120 120),(R Z7615 u111 111),Z658⟩,⟨Z1436,Z5356,Z1436,Z1436⟩,⟨Z2245,Z5954,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6859,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,Z7078,(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,(R (R (R Z4764 u56 56) u78 78) u120 120),Z950,Z950⟩,⟨(R u32 Z1614 32),Z5531,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2459,Z6274,Z2459,Z2459⟩⟩,⟨⟨(R Z306 u15 15),Z3722,(R Z7275 u111 111),(R Z306 u15 15)⟩,⟨Z1119,(R Z4887 u78 78),Z1119,Z1119⟩,⟨(R u53 Z1885 53),Z5718,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z6522 u111 111),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z531 79),(R Z3986 u78 78),Z7436,(R u79 Z531 79)⟩,⟨Z1305,Z5220,Z1305,Z1305⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5811 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z2927 57),Z6767,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z676,(R (R Z4500 u56 56) u120 120),Z7648,Z676⟩,⟨Z1479,Z5387,Z1479,Z1479⟩,⟨(R (R Z2292 u100 100) u106 106),Z6009,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z6898 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3543,Z7113,(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4809 u56 56) u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),Z5572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6338 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3775,Z7332,(R u4 Z347 4)⟩,⟨Z1157,Z5072,Z1157,Z1157⟩,⟨Z1948,(R (R Z5743 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u117 Z2738 117),Z6594,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4046 u78 78),Z7457,(R u68 Z577 68)⟩,⟨Z1341,(R Z5268 u106 106),Z1341,Z1341⟩,⟨Z2141,(R (R Z5832 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u57 Z2953 57),Z6789,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4606 u56 56) u120 120),(R Z7682 u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1510,(R (R Z5412 u56 56) u120 120),Z1510,Z1510⟩,⟨Z2346,(R Z6090 u111 111),Z2346,Z2346⟩,⟨Z3331,Z6940,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3593,Z7135,(R u1 Z176 1)⟩,⟨(R u53 Z1027 53),(R Z4847 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1763 u106 106),(R Z5665 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6410,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z389 1),Z3823,Z7365,(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),(R Z5138 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1976,(R Z5766 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2760 53),(R Z6678 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4240 u56 56) u120 120),Z7503,(R Z622 u15 15)⟩,⟨(R Z1389 u123 123),(R (R Z5303 u56 56) u120 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2207,(R (R Z5853 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u64 Z3069 64),Z6831,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z859,(R (R Z4660 u56 56) u120 120),Z7733,Z859⟩,⟨(R (R Z1549 u78 78) u96 96),Z5463,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2362,Z6142,Z2362,Z2362⟩,⟨Z3385,Z7002,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z7062,(R u65 Z27 65)⟩,⟨Z915,(R (R Z4718 u56 56) u120 120),Z7797,Z915⟩,⟨(R u79 Z1596 79),Z5498,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2407,Z6226,Z2407,Z2407⟩⟩,⟨⟨Z254,Z3679,Z7221,Z254⟩,⟨Z1098,(R Z4873 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1828 4),(R (R Z5703 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6495,Z2666,Z2666⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3880,(R Z7420 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),(R (R Z5187 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2028 u111 111),Z5794,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2845 117),Z6740,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z662,Z4374,Z7634,Z662⟩,⟨(R Z1445 u96 96),Z5364,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2256,Z5970,Z2256,Z2256⟩,⟨Z3183,(R Z6866 u111 111),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3503,Z7086,(R u4 (R u1 Z89 1) 4)⟩,⟨Z958,(R Z4777 u78 78),Z958,Z958⟩,⟨(R u32 Z1618 32),Z5541,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u64 Z2464 64),Z6294,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u79 Z321 79),Z3730,Z7293,(R u79 Z321 79)⟩,⟨Z1125,(R Z4893 u78 78),Z1125,Z1125⟩,⟨(R u117 Z1909 117),Z5723,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),Z6542,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z543,(R Z4002 u78 78),(R Z7441 u111 111),Z543⟩,⟨Z1314,Z5234,Z1314,Z1314⟩,⟨(R (R Z2082 u100 100) u120 120),Z5815,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2940 121),Z6773,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4555 u106 106),Z7654,(R u79 Z733 79)⟩,⟨Z1496,Z5394,Z1496,Z1496⟩,⟨Z2299,Z6022,Z2299,Z2299⟩,⟨(R u64 (R u32 Z3268 32) 64),(R Z6914 u111 111),(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3568,Z7118,(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4818 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1706,(R (R Z5581 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2507,Z6358,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z361 68),Z3782,Z7337,(R u68 Z361 68)⟩,⟨Z1162,(R (R Z5084 u56 56) u120 120),Z1162,Z1162⟩,⟨Z1955,Z5751,Z1955,Z1955⟩,⟨(R u117 Z2742 117),Z6614,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4162,Z7468,(R u68 Z586 68)⟩,⟨Z1349,Z5277,Z1349,Z1349⟩,⟨Z2153,Z5836,Z2153,Z2153⟩,⟨(R u57 Z3000 57),(R Z6803 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u32 Z772 32),Z4626,Z7691,(R u32 Z772 32)⟩,⟨(R u32 Z1514 32),Z5417,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2350,Z6110,Z2350,Z2350⟩,⟨Z3339,Z6971,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3613,(R Z7142 u111 111),(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),(R Z4851 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1782,(R Z5671 u106 106),Z1782,Z1782⟩,⟨(R Z2608 u122 122),Z6426,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R Z7380 u111 111),(R u65 Z418 65)⟩,⟨Z1211,(R Z5149 u106 106),Z1211,Z1211⟩,⟨Z1986,(R Z5773 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2784 117),(R Z6702 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4273 u106 106),Z7535,(R u79 Z638 79)⟩,⟨(R Z1393 u123 123),Z5311,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2215,(R (R Z5858 u56 56) u120 120),Z2215,Z2215⟩,⟨Z3076,(R Z6836 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z879,Z4674,(R Z7738 u111 111),Z879⟩,⟨(R u32 Z1554 32),(R Z5472 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2366,(R Z6157 u111 111),Z2366,Z2366⟩,⟨Z3412,Z7010,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35443 ok35443)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35302 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 1153018272770555942) (lf 90117)) (node (lf 8412526037914533249156) (lf 1080976068271767582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 1117019159478976596) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 1153003977508569102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379454317793767374980) (lf 3178841) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 8486430111093989425198) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 124804099866638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007367613317292) (lf 675621313334919188) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 11677319175) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026295952) (lf 8855419042361449857082) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384967) (lf 1130506871569350692) (lf 14564384967) (lf 14564384967)) (node (lf 8121131061) (lf 7010456384819777716246) (lf 8121131061) (lf 8121131061))) (node (node (lf 221205) (lf 963883579015348302) (lf 221205) (lf 221205)) (node (lf 11511308765289616048152) (lf 136355548954736) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101288655) (lf 666609716033650700) (lf 15101288655) (lf 15101288655)) (node (lf 2089211) (lf 1153040262198132762) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1204363) (lf 3440941) (lf 1153025970023153712) (lf 1204363)) (node (lf 2751782949) (lf 1135026961187029022) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 8855473103149164445786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803241) (lf 7305631307199385174030) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 119858847760436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756131000460) (lf 124804502519828) (lf 129756131000460) (lf 129756131000460)) (node (lf 16040911055) (lf 6493974571253223391252) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286613) (lf 139651667968076) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 1044959919931719728) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 6125057705276382412822) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636831121435) (lf 1135024762163740677) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559979) (lf 1144026463994544204) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288977) (lf 6493974566855176880140) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544902529086) (lf 7969786161343779700768) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 188423) (lf 3391803) (lf 1153030368875036732) (lf 188423)) (node (lf 15637749925) (lf 119858310889516) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 9298276032309361573990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 7010555459613533536270) (lf 1941675) (lf 1941675))) (node (node (lf 113811198697611) (lf 3391859) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155279) (lf 8855446060660679245876) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 140754333909014) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314353) (lf 6936768486617095995412) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5973155865) (lf 15033475168) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025301) (lf 16643981396) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 104460249071678) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66527500640313) (lf 855766397941694486) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805772432) (lf 1135033558995271782) (lf 10805772432) (lf 10805772432)) (node (lf 4094124077) (lf 9372081008709192351820) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 1153029266142167052) (lf 1876069) (lf 1876069)) (node (lf 141304224751841) (lf 7305766425083811184672) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 598057) (lf 3408207) (lf 1153049061244076102) (lf 598057)) (node (lf 12550758539) (lf 9371783754641110941742) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 8560145012202737745934) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 131953878499386) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1022407286104293408) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 7305766418486741418004) (lf 2007219) (lf 2007219))) (node (node (lf 6107389979) (lf 17046757502) (lf 6107389979) (lf 6107389979)) (node (lf 16577405079) (lf 139652607492186) (lf 16577405079) (lf 16577405079)) (node (lf 8389353557) (lf 17181925456) (lf 8389353557) (lf 8389353557)) (node (lf 141303956185305) (lf 7969714100451206758426) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 29140078338083) (lf 13690830878) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564735) (lf 9371981930616901648462) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 666610815545278478) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 6936804530807277813808) (lf 155659)) (node (lf 10846892702916925472774) (lf 1080977167783411742) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1613893) (lf 1144050653250650196) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 6936669404126758780942) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3342681) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 1135002771931168814) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 140754333843470) (lf 7315529805) (lf 7315529805)) (node (lf 7584211023) (lf 6125012668180596998164) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 1116988373152940039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 9298194943326812946490) (lf 1482931) (lf 1482931)) (node (lf 119311441649815) (lf 1022435873675477028) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 7969687076654419230742) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214764557) (lf 119855693643860) (lf 2214764557) (lf 2214764557)) (node (lf 12416622745) (lf 139654620758136) (lf 12416622745) (lf 12416622745)) (node (lf 17114603727) (lf 5903633720499123699724) (lf 17114603727) (lf 17114603727)) (node (lf 141304224719037) (lf 6789140497428692369440) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3457327) (lf 140749300170800) (lf 1597587)) (node (lf 3288670245) (lf 1144037459110920222) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 8486529217773582450784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 1153009475066789902) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918813498284261508) (lf 3309929) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994343) (lf 131953475846196) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 140752723279892) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040714415) (lf 7305631310497920057364) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 981886982408585274) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593222676) (lf 123159127523406) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426865689) (lf 1022424879901212728) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 6789149499130388987926) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044242358287) (lf 1135026961791287386) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399583387) (lf 9298140910026889052236) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821465) (lf 7231844329804901122060) (lf 17248821465) (lf 17248821465)) (node (lf 141304358887615) (lf 7010591498306157215776) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1153049060572987452) (lf 1237127)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 1022398488668962828) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 7010591488410552565774) (lf 1958059) (lf 1958059))) (node (node (lf 927837190414786694) (lf 3375481) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015105904783) (lf 8855473082258443518004) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553310987325458780586000) (lf 1022413882771505178) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731837104) (lf 6936804515414115024916) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14563877015) (lf 15301927012) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454455960) (lf 124807723745348) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 141303956300009) (lf 882787995705966614) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 123156108083344) (lf 1144052852877934716) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810925) (lf 8412679181188222074958) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678058756990325784612) (lf 1153049057351761932) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 1157564759124410608) (lf 1153025968949411872) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1384583) (lf 3178833) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 117659421818926) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 140752723214348) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 891790796914212878) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 918836584202731578) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973385237) (lf 1022420480244023328) (lf 5973385237) (lf 5973385237)) (node (lf 2023603) (lf 8560172037099036901396) (lf 2023603) (lf 2023603))) (node (node (lf 102264984453258) (lf 981896877879017548) (lf 102264984453258) (lf 102264984453258)) (node (lf 16577454247) (lf 136354475212896) (lf 16577454247) (lf 16577454247)) (node (lf 1024091) (lf 140753059471464) (lf 1024091) (lf 1024091)) (node (lf 9445854497302812360920) (lf 1153011674895384602) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88253503491431971867082756) (lf 14630469662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 1035945568885194836) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563297027211302) (lf 5682272792713718054926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 8560081973902582349860) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 7010609521500759752752) (lf 548883)) (node (lf 11342766243) (lf 131948912214046) (lf 11342766243) (lf 11342766243)) (node (lf 97926681079912863791333380) (lf 8855446079352376918102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 693632413309550606) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 9298167915131978907694) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 1022407285298987028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 7010456383720266088468) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 963869285364187188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 117661435084876) (lf 1532083) (lf 1532083)) (node (lf 16577650887) (lf 1022424878693253158) (lf 16577650887) (lf 16577650887)) (node (lf 16712114405) (lf 6936696430122569564182) (lf 16712114405) (lf 16712114405))) (node (node (lf 270349) (lf 136347495596039) (lf 270349) (lf 270349)) (node (lf 136901614280873) (lf 9298086866831360507980) (lf 136901614280873) (lf 136901614280873)) (node (lf 17114521807) (lf 6493947545257412608012) (lf 17114521807) (lf 17114521807)) (node (lf 1153060609606975676) (lf 7969732118148251156512) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 172037) (lf 3309873) (lf 7969840217733447778360) (lf 172037)) (node (lf 7046832169) (lf 1135033558256893982) (lf 7046832169) (lf 7046832169)) (node (lf 118211393167559) (lf 9298194964217533874272) (lf 118211393167559) (lf 118211393167559)) (node (lf 909387) (lf 7305649321597894688782) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 7600977391653600460852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893197967) (lf 1022405086409916438) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992464) (lf 1153009475469443092) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 13825064965) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 138552290541646) (lf 103915996995749) (lf 103915996995749)) (node (lf 103972048137830297449857048) (lf 140754334187576) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2040055) (lf 6936804516513626652694) (lf 2040055) (lf 2040055))) (node (node (lf 10551681742394114621454) (lf 1035951068523839584) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 9224227824150620029082) (lf 8855464088253328293964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589619360) (lf 1153009474932572172) (lf 140752589619360) (lf 140752589619360)) (node (lf 17114718399) (lf 1153022670414479392) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 204807) (lf 3195205) (lf 972885277557784644) (lf 204807)) (node (lf 11745468587) (lf 8265060173910305767468) (lf 11745468587) (lf 11745468587)) (node (lf 5973286981) (lf 1022405085738827788) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 846754800640425998) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 3473785) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 112162668904506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 1130507970409906202) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 8560117993903508357140) (lf 974931) (lf 974931))) (node (node (lf 12416458905) (lf 16643981317) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 136353804124246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569883) (lf 140754334285892) (lf 14698569883) (lf 14698569883)) (node (lf 136905775456441) (lf 6051252716781923729434) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2886000675) (lf 1135002771930857502) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021045) (lf 8412697195586731589710) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644037) (lf 6051198666989325418510) (lf 134705812644037) (lf 134705812644037)) (node (lf 1157563659344281824) (lf 1153030366995988512) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1384581) (lf 3293521) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 131953073193006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1022401787338113038) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 1153040261392826382) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 1105950) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 9298086856935755857978) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 124805307826208) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 972858889278717972) (lf 1859795) (lf 1859795))) (node (node (lf 981886983751221386) (lf 1026932874152804428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1107989974287270054) (lf 131956697071716) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8389402701) (lf 7010402336126691033100) (lf 8389402701) (lf 8389402701)) (node (lf 9445854497302006923448) (lf 7010609509406131847194) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517413499043) (lf 16107044894) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 1008926169741606996) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 6789077437138304417806) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 8560118002699601379364) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 7969840213335401267248) (lf 1138823)) (node (lf 15503515811) (lf 1135024762163740702) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 9150621006130030886998) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 6789122473134578204686) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 3424613) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713499443340) (lf 1022420479438716948) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114734831) (lf 8559982885914686996500) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966248267908) (lf 1135006070465789957) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824083) (lf 126457528238156) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 1022420481317765168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 720658409120333846) (lf 16443547829) (lf 16443547829))) (node (node (lf 499733) (lf 138547525812308) (lf 499733) (lf 499733)) (node (lf 94905178124558541550665770) (lf 1026932871938080844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139653010899150) (lf 7969687071156861091852) (lf 139653010899150) (lf 139653010899150)) (node (lf 1720444884832141422) (lf 6789194540624220913696) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1220741) (lf 3227961) (lf 7969849227131725791292) (lf 1220741)) (node (lf 12416524455) (lf 102266124582956) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 9298240002412830916708) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 747675608838094862) (lf 1958125) (lf 1958125))) (node (node (lf 81604190059559036492267526) (lf 3457393) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 1008905279020630068) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040714383) (lf 1022424877619511318) (lf 16040714383) (lf 16040714383)) (node (lf 132507192074417) (lf 738671708118220820) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410069) (lf 688135) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 15033172052) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043033) (lf 1022435875286089788) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 7010609507207108591638) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 1144037459580928096) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 9150621000632472748108) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 846753701128798220) (lf 1876195) (lf 1876195)) (node (lf 141304359002337) (lf 7969840204539308245024) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 335889) (lf 3211591) (lf 1153040265016705092) (lf 335889)) (node (lf 11745452195) (lf 9298140892434703007788) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 1022420478901846028) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 7231979438893234110478) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1022435873004388378) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 846758099175309332) (lf 2023669) (lf 2023669))) (node (node (lf 3959676955) (lf 16912539772) (lf 3959676955) (lf 3959676955)) (node (lf 12819308695) (lf 125358956118106) (lf 12819308695) (lf 12819308695)) (node (lf 6510305357) (lf 140754334302278) (lf 6510305357) (lf 6510305357)) (node (lf 141303956283577) (lf 7010483408616565243930) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11476983971) (lf 1008908577555300382) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 8412724217184495861838) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229124) (lf 6936642382528994508814) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 8560262115688654241824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646737) (lf 3408215) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 918829987132964910) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 1022408384407977998) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 6124994653782087483412) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 138547525812254) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1008908577555513402) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788950) (lf 140754333990944) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 5903651740395191353366) (lf 2007157) (lf 2007157))) (node (node (lf 4093911067) (lf 1135019265209892940) (lf 4093911067) (lf 4093911067)) (node (lf 1107989973884518550) (lf 131956831289446) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 696397) (lf 5903624713299868942348) (lf 696397) (lf 696397)) (node (lf 1040507) (lf 8560145018799807512602) (lf 1040507) (lf 1040507))) (node (node (lf 125905692598437) (lf 927853678659469342) (lf 125905692598437) (lf 125905692598437)) (node (lf 5570601027) (lf 1035953265466703956) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 7305586271203111387150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 8560145024297365651492) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 8560118003799113007142) (lf 155653)) (node (lf 8412526040113556504708) (lf 1135019264605519902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 1135033558256894036) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 5903651735997144842254) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1006739467) (lf 3211609) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 9298086850338686091310) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1022435872199081998) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 11678048302) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 9150566947541339553850) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16577667287) (lf 1022424878559035428) (lf 16577667287) (lf 16577667287)) (node (lf 8389566565) (lf 7231817313704694988822) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093861901) (lf 1135020364855738446) (lf 4093861901) (lf 4093861901)) (node (lf 1405189058262794264) (lf 138554572243056) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114603739) (lf 8559955859918876213260) (lf 17114603739) (lf 17114603739)) (node (lf 2056411) (lf 1153049058291286042) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335435) (lf 3457325) (lf 1153029268558086192) (lf 1335435)) (node (lf 3288670247) (lf 1144034160575987742) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 9150621008329054142554) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052579048063176) (lf 720654011073822734) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552835723) (lf 3457383) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 123157382692916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 972858890016981012) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 6789122476433113088020) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044749778950) (lf 927843783054671877) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 31339638464533) (lf 13825114190) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882121) (lf 140752723509296) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 6789140491931134230550) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022421519) (lf 1135024762902249558) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 8265123241897275113548) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288929) (lf 6789122472035066576908) (lf 6510288929) (lf 6510288929)) (node (lf 17249067255) (lf 8560081971703559094304) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 319495) (lf 3440955) (lf 972880879511273532) (lf 319495)) (node (lf 12416589993) (lf 123156845821996) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 9372063008604333998182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 792711605111881742) (lf 1958115) (lf 1958115))) (node (node (lf 783705509597364358) (lf 3424627) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458762415) (lf 8486529193584326639668) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434513) (lf 1022405086678351898) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 7010555462912068419604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893333) (lf 15033171975) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 16912449620) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570648) (lf 1044959920871243838) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164312) (lf 7969849206241004863510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123156108083344) (lf 1135039056553410672) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860077) (lf 981897974504915022) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 972854491232206860) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224686305) (lf 855771895499833376) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 1044953867785797712) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 112161863598126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 124803965648908) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 1153025967741452302) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 3383707) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 136351925076026) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 1022408385615937568) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 7969849205141493235732) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 927853682484691020) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259543) (lf 125359358771296) (lf 12819259543) (lf 12819259543)) (node (lf 745557) (lf 1044959922616074328) (lf 745557) (lf 745557)) (node (lf 141303956185273) (lf 8560009910810986151962) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528894275619) (lf 13825064990) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576082975) (lf 9298239990318203011150) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273252903) (lf 7969660050658608447502) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 6789194542823244169252) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 7010591507102250238000) (lf 286731)) (node (lf 10847144904496058220550) (lf 117653516222494) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042054213) (lf 1144052852273938516) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227497) (lf 7010456380421731205134) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 8855419035764380090414) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448781) (lf 1022399588717477908) (lf 5436448781) (lf 5436448781)) (node (lf 7584210991) (lf 6493947549655459119124) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 9298239979323086733370) (lf 12550840499) (lf 12550840499)) (node (lf 14430134471) (lf 1044959919126413348) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 1153006177068728342) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093911061) (lf 119855827861588) (lf 4093911061) (lf 4093911061)) (node (lf 16711622837) (lf 139654889193596) (lf 16711622837) (lf 16711622837)) (node (lf 14698602703) (lf 7010438364923710062604) (lf 14698602703) (lf 14698602703)) (node (lf 141304224653501) (lf 6936714450018637217824) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597603) (lf 3178801) (lf 1153040263674527792) (lf 1597603)) (node (lf 3825541157) (lf 1035953265466703902) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 8855464099248444571744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579047833768) (lf 6493992582353198022670) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 136351522422836) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 140754333892628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9372026984762097385646) (lf 720657309608706068) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963853893275631750) (lf 13690830853) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447603) (lf 125358150811726) (lf 103916265447603) (lf 103916265447603)) (node (lf 103971162662587912732344344) (lf 124806918438968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 6936768487716607623190) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636696870935) (lf 1135026961925505114) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911276699) (lf 8412724216084984234060) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272225) (lf 720652911562194956) (lf 15101272225) (lf 15101272225)) (node (lf 17249067199) (lf 828750297735561248) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1368199) (lf 3350935) (lf 1153030369009254462) (lf 1368199)) (node (lf 3154485291) (lf 136350985551916) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 1022399588180606988) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 828740402130911246) (lf 1859787) (lf 1859787))) (node (node (lf 927837190347636870) (lf 3408249) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015105872015) (lf 9150620987438333214772) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901283135817486237712) (lf 1022418280818081818) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153054011731804336) (lf 7010591491709087449108) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805780629) (lf 15435874309) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 125358687682646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 1022435875822960708) (lf 1794139) (lf 1794139)) (node (lf 141303956299993) (lf 972859988790345750) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 123156108083344) (lf 11543085086) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 8486466157483194499150) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076771388835266596) (lf 5534689832924518449166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1157564759124410592) (lf 882793493264105504) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1646727) (lf 3211601) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 119858445107246) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 140754333827084) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 1153030365788028942) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 9298077849736501100602) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 1130506871300915232) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1153029266679037972) (lf 2056419) (lf 2056419))) (node (node (lf 119857170497674) (lf 981896878013235276) (lf 119857170497674) (lf 119857170497674)) (node (lf 16577454231) (lf 138553498501216) (lf 16577454231) (lf 16577454231)) (node (lf 6510256205) (lf 5460875833932270125068) (lf 6510256205) (lf 6510256205)) (node (lf 9445854497302812360888) (lf 6936768489915630878746) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274378863047984037892) (lf 15033171998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 1080981565829988436) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 5903633721598635327502) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244303) (lf 1153018272636338212) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 7231970450385677025328) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 136347495596062) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115941660810297348) (lf 8486529212276024311894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835916005) (lf 7969687072256372719630) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 8855473078959908634670) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1022408384810631188) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 7305604288900155785236) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 1026919677798285317) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466531) (lf 119860458373196) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 124805710479398) (lf 14430036119) (lf 14430036119)) (node (lf 16712114357) (lf 7010483406417541988374) (lf 16712114357) (lf 16712114357))) (node (node (lf 499745) (lf 138546787287045) (lf 499745) (lf 499745)) (node (lf 136901614280857) (lf 963882476215369804) (lf 136901614280857) (lf 136901614280857)) (node (lf 1144037465285902542) (lf 6789095450437302304780) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1153060609606910140) (lf 8560027928508030550048) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 303109) (lf 3424565) (lf 8560136028093227171896) (lf 303109)) (node (lf 7046897705) (lf 1135039055815114782) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 9372081019704308629600) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 1153011674090078222) (lf 909355) (lf 909355))) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943849737030778894) (lf 8265060178308352278580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040714439) (lf 1130491477466808342) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 6789140490831622602772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 13825531982) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995733) (lf 139651802185806) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509769) (lf 1022424880169648188) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 7010591492808599076886) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551816850933027127318) (lf 1035951068658057312) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9224227824150619963546) (lf 9150611993433217990732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859683) (lf 6936768482219049484300) (lf 1859683) (lf 1859683)) (node (lf 9445881521099734106302) (lf 7010609512704666730528) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335879) (lf 3260741) (lf 1044942872669454404) (lf 335879)) (node (lf 11611234467) (lf 9298077842039919706156) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 1130491476795719692) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 7969840194643703595022) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 3187075) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 113262180548666) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1153022669609173012) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 16644087928) (lf 14563942553) (lf 14563942553)) (node (lf 12819308723) (lf 138552827412566) (lf 12819308723) (lf 12819308723)) (node (lf 14698504347) (lf 124807857963078) (lf 14698504347) (lf 14698504347)) (node (lf 136905775325369) (lf 6493974574551758274586) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11208532131) (lf 12080021534) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 8486484171881704013902) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705812644005) (lf 6124985643284297842702) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195139) (lf 972865486348484640) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646725) (lf 3342673) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 136351119769646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1130488178395004942) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 1153049057485979662) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 112159246352414) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 9371873833230728282170) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 1022435873407041568) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 140747421122580) (lf 1859763) (lf 1859763))) (node (node (lf 981886983751221386) (lf 1026932874287022156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1107989974287270038) (lf 136354743648356) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 794701) (lf 639588118269378572) (lf 794701) (lf 794701)) (node (lf 9445854496202495295672) (lf 7969840201240773361690) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125905692565667) (lf 16643981342) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044462) (lf 1135026961187029076) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 6936651389728249266190) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 846766895268331556) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 8560136023695180660784) (lf 1204359)) (node (lf 15503581351) (lf 1008926169741606942) (lf 15503581351) (lf 15503581351)) (node (lf 918844288368394372) (lf 9298194958719975735382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835899593) (lf 6936696425724523053070) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 113261777895476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 855765299705135124) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194319) (lf 1153006176934510612) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 1144013270325116980) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130506872374657072) (lf 1777753) (lf 1777753)) (node (lf 1135043461982748852) (lf 7969714098252183502870) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 499725) (lf 139647037456468) (lf 499725) (lf 499725)) (node (lf 94905178124558541550665754) (lf 1035940071327039564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139653010866382) (lf 8559982881516640485388) (lf 139653010866382) (lf 139653010866382)) (node (lf 14093884496544902529086) (lf 6936768493214165762080) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1153025970828460092) (lf 1351813)) (node (lf 15637749927) (lf 112161729380396) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 9298276031209849946212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 1153012773601722382) (lf 1941731) (lf 1941731))) (node (node (lf 81605370651179753903570950) (lf 3482023) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 1080962874132299828) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 1022425977131155478) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363505) (lf 6936723450620822208532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972893717) (lf 1106004) (lf 5972893717) (lf 5972893717)) (node (lf 134702859493557) (lf 15301640276) (lf 134702859493557) (lf 134702859493557)) (node (lf 136904298930377) (lf 1044959920737026108) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023655) (lf 846759198686937110) (lf 2023655) (lf 2023655))) (node (node (lf 2214846489) (lf 1144037459715145824) (lf 2214846489) (lf 2214846489)) (node (lf 33539064504365) (lf 9150666036628746534988) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 8560136003903971360780) (lf 1892579) (lf 1892579)) (node (lf 141304358969585) (lf 8560136014899087638560) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 598033) (lf 3260743) (lf 972886377069412422) (lf 598033)) (node (lf 12550791339) (lf 8855464070661142249516) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 855760901658624012) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 7305766415188206534670) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365777) (lf 123157785346106) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134467) (lf 1044959918455324698) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 7969840197942238478356) (lf 2056437) (lf 2056437))) (node (node (lf 6107160603) (lf 17046683653) (lf 6107160603) (lf 6107160603)) (node (lf 16577454265) (lf 131956025983066) (lf 16577454265) (lf 16577454265)) (node (lf 8389402715) (lf 124809065988176) (lf 8389402715) (lf 8389402715)) (node (lf 136905641238745) (lf 7231844337501482516506) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013854883) (lf 1080966172666970142) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198964) (lf 8855446074954330406990) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229092) (lf 7010429358823966933006) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 1153040262600785952) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384601) (lf 3424599) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 8265060175009817395246) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 1022424877082640398) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 6789077440436839301140) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 963864887317676076) (lf 12013707411) (lf 12013707411)) (node (lf 797232803100295312) (lf 1135009369000935482) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419007622332438) (lf 1022408385884373028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 6493947550754970746902) (lf 8389599349) (lf 8389599349))) (node (node (lf 270363) (lf 1144026464464650316) (lf 270363) (lf 270363)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (node (lf 1024085) (lf 6493920523659648335884) (lf 1024085) (lf 1024085)) (node (lf 1007707) (lf 1153025968546758682) (lf 1007707) (lf 1007707))) (node (node (lf 125906229502117) (lf 112155823800350) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 1080989262411497556) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 675618014800035854) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227927) (lf 6789194543922755797030) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 1153022670817132582) (lf 548869)) (node (lf 8412526040113757855876) (lf 113255335444510) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161633475) (lf 1117024657037197396) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 6493947546356924235790) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812062219) (lf 3227993) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511141) (lf 981880382318870574) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448837) (lf 1044959917650018318) (lf 5436448837) (lf 5436448837)) (node (lf 7584211047) (lf 1153003977911222292) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 95666572001326) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 9298140900131284402234) (lf 1466419) (lf 1466419)) (node (lf 14564384919) (lf 1022425978070679588) (lf 14564384919) (lf 14564384919)) (node (lf 8389566549) (lf 7305604289999667413014) (lf 8389566549) (lf 8389566549))) (node (node (lf 221197) (lf 1144027563976278094) (lf 221197) (lf 221197)) (node (lf 11511308765289616048152) (lf 139654083887216) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101255887) (lf 1153002877862707212) (lf 15101255887) (lf 15101255887)) (node (lf 2056379) (lf 6125057710773940551712) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597579) (lf 3522861) (lf 1153030368069730352) (lf 1597579)) (node (lf 3825541159) (lf 1080987063388209182) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 9298194960918998990938) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 7969714093854136991758) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552868493) (lf 3506535) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1022435872601735188) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 6936696429023057936404) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893331) (lf 102263641767994) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 117661569302606) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 140754334122032) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 6936714444521079078934) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121431) (lf 1144031962157006934) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648939) (lf 8412697194487219961932) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510223393) (lf 6936696424625011425292) (lf 6510223393) (lf 6510223393)) (node (lf 141304358953151) (lf 1153018272367902752) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 581639) (lf 3473723) (lf 140750105477180) (lf 581639)) (node (lf 15637815465) (lf 125355869110316) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 9298276037806919712880) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 1153018271159943182) (lf 2056431) (lf 2056431))) (node (node (lf 927820697673220230) (lf 3539315) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131403519221903) (lf 8855464075059188760628) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 1130491477735243802) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107210014896) (lf 792714903646765076) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805780631) (lf 15033491552) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 17046683732) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117012018962432152) (lf 140754334236734) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466164280) (lf 8560145016600784257046) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15033704600) (lf 1135043454599921784) (lf 15033704600) (lf 15033704600)) (node (lf 8389107771) (lf 1080977167783460942) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076773038304280644) (lf 140746884251660) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141303956250849) (lf 7969849211738563002400) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1187975) (lf 3457359) (lf 140751984590928) (lf 1187975)) (node (lf 1417261) (lf 113261375242286) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1022435872064864268) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 882783597659455502) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 3408255) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795126824) (lf 138550948364346) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48933972369477) (lf 1022413883174158368) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 8560145015501272629268) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 112159112200268) (lf 120409073868947) (lf 120409073868947)) (node (lf 12013854871) (lf 126458870415456) (lf 12013854871) (lf 12013854871)) (node (lf 8389353549) (lf 140752723837016) (lf 8389353549) (lf 8389353549)) (node (lf 141303956054201) (lf 1153009475872096282) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 55528894308389) (lf 688158) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 1008923970718318676) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 8559955861018387841038) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 6936768495413189017636) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 8560118009296671146032) (lf 548875)) (node (lf 10847144907794660253702) (lf 119852807913502) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 55531042086981) (lf 8855419057754612645974) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 7231817309306648477710) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3473755) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 9298140893534214635566) (lf 130304812916909) (lf 130304812916909)) (node (lf 7315497029) (lf 1022401787740766228) (lf 7315497029) (lf 7315497029)) (node (lf 8523735143) (lf 6789095454835348815892) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704687637) (lf 12080701492) (lf 5704687637) (lf 5704687637)) (node (lf 12148170915) (lf 113263388508236) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 140752723410980) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 6493974572352735019030) (lf 7852433461) (lf 7852433461))) (node (node (lf 270357) (lf 123154362794068) (lf 270357) (lf 270357)) (node (lf 16711622825) (lf 8043708269816829296716) (lf 16711622825) (lf 16711622825)) (node (lf 17114554583) (lf 675616915288408076) (lf 17114554583) (lf 17114554583)) (node (lf 1153060609606975724) (lf 7010501426313609642016) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1117018059967332382) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 9298185957018279116896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 6936714440123032567822) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828891447050372) (lf 3391851) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994319) (lf 138550545711156) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198023) (lf 1022401787874983958) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 7969714097152671875092) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 13691297868) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 131955220676686) (lf 101716973740197) (lf 101716973740197)) (node (lf 103972048106303450790821912) (lf 1044959920468590648) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130791) (lf 7010555464011580047382) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636696870927) (lf 1026943869269082208) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911211163) (lf 8486511192379956658252) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821409) (lf 7969714092754625363980) (lf 17248821409) (lf 17248821409)) (node (lf 17114783983) (lf 7969822190140798730272) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1630343) (lf 3547567) (lf 972881979022901310) (lf 1630343)) (node (lf 3959791659) (lf 138550008840236) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 1022401787203895308) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 1153022669206519822) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 9150666023434607001652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298487312) (lf 1022420479841370138) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1153054011597586608) (lf 828743700665794580) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12416393365) (lf 16107044869) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 126458199326806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 1044959921273897028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956299961) (lf 140747555340310) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1335331) (lf 11677319198) (lf 1335331) (lf 1335331)) (node (lf 8389107757) (lf 9298122896727891165262) (lf 8389107757) (lf 8389107757)) (node (lf 134706081112293) (lf 5682263785514463297550) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157564759124345056) (lf 891800692518862880) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1187973) (lf 3244369) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 123156980039726) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 972855590743834638) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 927843783457488954) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704818709) (lf 1022424878290599968) (lf 5704818709) (lf 5704818709)) (node (lf 2056403) (lf 8560181044298291658772) (lf 2056403) (lf 2056403))) (node (node (lf 119859250946194) (lf 1008918475643289676) (lf 119859250946194) (lf 119859250946194)) (node (lf 16577257623) (lf 139653010145376) (lf 16577257623) (lf 16577257623)) (node (lf 8389402709) (lf 5682236762817187397644) (lf 8389402709) (lf 8389402709)) (node (lf 9445854497302812229816) (lf 1153018271965249562) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88255274414891845003001860) (lf 15301640222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 1117010363385823316) (lf 17114325179) (lf 17114325179)) (node (lf 135805324288199) (lf 6124994650483552600078) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260687) (lf 6936804524210208047140) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 7305757426680649449520) (lf 1138821)) (node (lf 15503532199) (lf 138546787287070) (lf 15503532199) (lf 15503532199)) (node (lf 97926681115943860034904068) (lf 9298185951520720978006) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136905372803303) (lf 1153006176531857422) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3375461) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 9298239972726016966702) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1022413882368851988) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 693635711844433940) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 1026919677798285319) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 123158993305676) (lf 1466515) (lf 1466515)) (node (lf 16577650839) (lf 1022435873809694758) (lf 16577650839) (lf 16577650839)) (node (lf 16980549861) (lf 7231844335302459260950) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093812749) (lf 138547391594580) (lf 4093812749) (lf 4093812749)) (node (lf 1116994424494424216) (lf 981896874993287244) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123159933796558) (lf 6936669403027247153164) (lf 123159933796558) (lf 123159933796558)) (node (lf 1139548161054703804) (lf 6494001599448057430048) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 565253) (lf 3522869) (lf 1153024871048380472) (lf 565253)) (node (lf 11342766245) (lf 95669054717996) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 9298194966416557129828) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 6789149494732342476814) (lf 614443) (lf 614443))) (node (node (lf 43432789794827) (lf 3408241) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318524510375) (lf 9371864822732938641460) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893165199) (lf 1022418280549646358) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510795824) (lf 7010501419716539875348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893719) (lf 688133) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 14362001492) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 1022425979681292348) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 828744800177422358) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551816850933027127310) (lf 1080987064797626464) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 9224218816401005428890) (lf 9371972922318135263308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 1153018271025725452) (lf 827491) (lf 827491)) (node (lf 141304359002361) (lf 7305757417884556427296) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 139269) (lf 3342661) (lf 140750642348100) (lf 139269)) (node (lf 12550774955) (lf 9371864818334892130348) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 1022413881831981068) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 8560136005003482988558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 3219847) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 12482936890) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1022425977399590938) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 7010609506107596963860) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 16912449541) (lf 14564139161) (lf 14564139161)) (node (lf 12416606359) (lf 139652339056726) (lf 12416606359) (lf 12416606359)) (node (lf 1126020317460381850) (lf 1044959921408114758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956283625) (lf 6789122479731647971354) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11476967587) (lf 12482723870) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 8855419053356566134862) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108474179749) (lf 6493920524759159963662) (lf 128108474179749) (lf 128108474179749)) (node (lf 3416479) (lf 1044923081460154400) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253521) (lf 3375445) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 138550143057966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1022405085873045518) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 5682272796012252938260) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 9060384798) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849681) (lf 963872580610719802) (lf 132503030849681) (lf 132503030849681)) (node (lf 65426915254295) (lf 1044959918857977888) (lf 65426915254295) (lf 65426915254295)) (node (lf 1728691) (lf 1153040261795479572) (lf 1728691) (lf 1728691))) (node (node (lf 2214813717) (lf 1035940073541779532) (lf 2214813717) (lf 2214813717)) (node (lf 1107986675349635222) (lf 138553766936676) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1024097) (lf 1152999579327774732) (lf 1024097) (lf 1024097)) (node (lf 2056315) (lf 1153024869035114522) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436579) (lf 16912449566) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 1080987063388209236) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 7010438366023221690382) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326229) (lf 8560136017098110894116) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1153024870511509552) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1080983764853276702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 9298239994716249522262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 7010483402019495477262) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3020038157) (lf 3359079) (lf 3020038157) (lf 3020038157)) (node (lf 8707655931444491223180) (lf 12080283700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049612) (lf 1022424877485293588) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175194287) (lf 6051252713483388846100) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256524826167014998022) (lf 12482723845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 31339638579237) (lf 136353133035596) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 1022424879364341808) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 8560009908611962896406) (lf 2023543) (lf 2023543))) (node (node (lf 18144022454295) (lf 1080981567373705302) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550600218) (lf 1117004865827668044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139652608213198) (lf 1153006176397639692) (lf 139652608213198) (lf 139652608213198)) (node (lf 1720444884832141374) (lf 7010555469509138186272) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1613957) (lf 3309881) (lf 7969876248729490063420) (lf 1613957)) (node (lf 11879653541) (lf 11543412780) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 9372063007504822370404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 6789194530728616263694) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590043142) (lf 3539313) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 1116991671688134708) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 1044959918186889238) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347177) (lf 7010510426915794632724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825475609) (lf 14362402902) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 15435874388) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930329) (lf 140752723607612) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023639) (lf 7969840199041750106134) (lf 2023639) (lf 2023639))) (node (node (lf 6509830175) (lf 1035953267681312868) (lf 6509830175) (lf 6509830175)) (node (lf 4094124085) (lf 9298239989218691383372) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 1153024868095590412) (lf 1859779) (lf 1859779)) (node (lf 141304358969569) (lf 1153024869437767712) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 335897) (lf 3342663) (lf 1044943972181082182) (lf 335897)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1022421578413490188) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 855761999895183374) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 3441021) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 125356808634426) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 140752723329050) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 8560136008302017871892) (lf 2007267) (lf 2007267))) (node (node (lf 3959644179) (lf 17046741118) (lf 3959644179) (lf 3959644179)) (node (lf 12416508055) (lf 136354072559706) (lf 12416508055) (lf 12416508055)) (node (lf 794715) (lf 127558583386192) (lf 794715) (lf 794715)) (node (lf 136905641238713) (lf 7305631313796454940698) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8338730055520019054755) (lf 1116994970222805022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150198956) (lf 9298167932724164952142) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003056068993060733092) (lf 7231790287708884205582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 1153049058693939232) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646745) (lf 3473751) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 9298077843139431333934) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1022425976594284558) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 6936651393026784149524) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 1144008872278605868) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328744) (lf 9298122885732774887482) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384979) (lf 1022418281489170468) (lf 14564384979) (lf 14564384979)) (node (lf 8121131109) (lf 6789095455934860443670) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812111373) (lf 1144026464598868044) (lf 1812111373) (lf 1812111373)) (node (lf 66524279119913) (lf 138553901154406) (lf 66524279119913) (lf 66524279119913)) (node (lf 1024077) (lf 6936642381429482881036) (lf 1024077) (lf 1024077)) (node (lf 1007675) (lf 1153029267081691162) (lf 1007675) (lf 1007675))) (node (node (lf 6641602578041397330052) (lf 981896874993221662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 1117018059967332436) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7969669057857863204878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 6936768496512700645414) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286727) (lf 3522847) (lf 1153024869840420902) (lf 286727)) (node (lf 1368103) (lf 1008919572671741982) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1135039055815114836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 6789095451536813932558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 1008901980485746734) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 140752723230734) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 5903651739295679725588) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 1008901983103090734) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 9371927876426256826426) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 124805576261668) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 693636811356061718) (lf 8389566517) (lf 8389566517))) (node (node (lf 499739) (lf 117656804573268) (lf 499739) (lf 499739)) (node (lf 12416622761) (lf 138555109113976) (lf 12416622761) (lf 12416622761)) (node (lf 17114603735) (lf 5682272791614206427148) (lf 17114603735) (lf 17114603735)) (node (lf 14020088513050675347516) (lf 6493992592248802672672) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3408175) (lf 972874282441506864) (lf 1335443)) (node (lf 7046766631) (lf 1135030259721961502) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 9372081016405773746266) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 8560009904213916385294) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774698310208405636) (lf 3228009) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349391) (lf 126455917625396) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551622) (lf 1044959918052671508) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718383) (lf 7010483405318030360596) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429659287) (lf 963872583899070522) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 119860592590926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426865737) (lf 1022420481854636088) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 7010501420816051503126) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636831121423) (lf 1008926172358901850) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399648923) (lf 8855419052257054507084) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 7010483400919983849484) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067247) (lf 6936804522011184791584) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1171591) (lf 3506491) (lf 1153040264479834172) (lf 1171591)) (node (lf 15637881001) (lf 126455380754476) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 1022395190134030348) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 6936804512115580141582) (lf 1958091) (lf 1958091))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 9150611980239078457396) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901350691461298487368) (lf 1022407285701640218) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1085498367919587504) (lf 1153018271562596372) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393367) (lf 15301640197) (lf 12416393367) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 119861129461846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9150593986187843141784) (lf 1022425980218163268) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466033208) (lf 1153025968278323222) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15033704592) (lf 1144050653250650119) (lf 15033704592) (lf 15033704592)) (node (lf 4094074925) (lf 1135020364117213262) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280612) (lf 1153040261258608652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9482770506747171700960) (lf 8560145022098342395936) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1253511) (lf 3490127) (lf 1153049062452035672) (lf 1253511)) (node (lf 26941055131685) (lf 11677630510) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1044959917515800588) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1153029266276384782) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 3441023) (lf 11879456911) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 139650460008506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973385285) (lf 1022418281220735008) (lf 5973385285) (lf 5973385285)) (node (lf 2023635) (lf 1153025968144105492) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868939) (lf 112159246417996) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819161239) (lf 131956428636256) (lf 12819161239) (lf 12819161239)) (node (lf 745549) (lf 140754334449752) (lf 745549) (lf 745549)) (node (lf 136904835801273) (lf 6789140494130157486106) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528894341157) (lf 14362001438) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705567) (lf 1026938369496236116) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 1153002877996924942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 7010555471708161441828) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 1153022671488221232) (lf 286739)) (node (lf 10847144907794593103878) (lf 123151745450014) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 9298140915524447191126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751488355205487591464) (lf 7305604285601620901902) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 8855446057362144362542) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 1022405086275698708) (lf 5167947789) (lf 5167947789)) (node (lf 7449927759) (lf 6936669407425293664276) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 98961684070407) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 13690896460) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 6789122477532624715798) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093911053) (lf 126452897726548) (lf 4093911053) (lf 4093911053)) (node (lf 16711622809) (lf 8412643151291691417676) (lf 16711622809) (lf 16711622809)) (node (lf 17114554575) (lf 5903651734897633214476) (lf 17114554575) (lf 17114554575)) (node (lf 9445872513900345131196) (lf 738678305187987488) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 106501) (lf 3244337) (lf 846777890384609336) (lf 106501)) (node (lf 3825606697) (lf 1117019159478976542) (lf 3825606697) (lf 3825606697)) (node (lf 118210990497987) (lf 8855473106447699329120) (lf 118210990497987) (lf 118210990497987)) (node (lf 892971) (lf 7010501416418004992014) (lf 892971) (lf 892971))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 139650057355316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 1130488178931875862) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 8560009907512451268628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 13691314252) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 136353267253326) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048137830297584074776) (lf 140752723574840) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 1153018271696814102) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696838159) (lf 1026943869403299936) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150620029098) (lf 8486529206778466173004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345441441) (lf 8560009903114404757516) (lf 141302345441441) (lf 141302345441441)) (node (lf 17114783935) (lf 8560118000500578123808) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 139271) (lf 3178821) (lf 1153040264614051902) (lf 139271)) (node (lf 3959808043) (lf 139649520484396) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 1130488178260787212) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 7010609502809062080526) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 9372062981116543303732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 1130506870898262042) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 7969822183543728963604) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 16107044871) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 131955757547606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569931) (lf 140752723673156) (lf 14698569931) (lf 14698569931)) (node (lf 136905775456473) (lf 1153049058022850582) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2617548835) (lf 1080959575597105182) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 8265123242996786741326) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 5903624714399380570126) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157564758855909600) (lf 7969885240535582031904) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1253509) (lf 3260753) (lf 1253509) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 125356003328046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 1130485979371716622) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 140747018469390) (lf 16980517101) (lf 16980517101))) (node (node (lf 792721505079378060) (lf 245765) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318524526737) (lf 8043708259921224646714) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974708232082422267924) (lf 1022425977802244128) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056371) (lf 1153030366190682132) (lf 2056371) (lf 2056371))) (node (node (lf 119859250946186) (lf 1008918475777507404) (lf 119859250946186) (lf 119859250946186)) (node (lf 855785096216887446) (lf 126459138850916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 794709) (lf 5903597691702104670220) (lf 794709) (lf 794709)) (node (lf 9187586568371679461560) (lf 1153022670011826202) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88255274414894044227608580) (lf 15435874334) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866543) (lf 1135024762163740756) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805324288167) (lf 6493929531958414721038) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178773) (lf 828752496758816804) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 846773492338098224) (lf 1204357)) (node (lf 11745419427) (lf 1117010363385823262) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 8855473100950141190230) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803301) (lf 6493974567954688507918) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3391845) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884109) (lf 102266661453876) (lf 130304812884109) (lf 130304812884109)) (node (lf 129756131049668) (lf 1022418280415428628) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194343) (lf 7969687075554907602964) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966046916740) (lf 1116991671687872519) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550824099) (lf 125358016593996) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 1044959919260631078) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 7305631311597431685142) (lf 16980549813) (lf 16980549813))) (node (node (lf 172045) (lf 138546787287047) (lf 172045) (lf 172045)) (node (lf 1531963) (lf 1008918473160163404) (lf 1531963) (lf 1531963)) (node (lf 139653010899158) (lf 693631313797922828) (lf 139653010899158) (lf 139653010899158)) (node (lf 2089087) (lf 7010510433512864399392) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3178809) (lf 8560145035292481929272) (lf 1155205)) (node (lf 11879653543) (lf 98967589650476) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 9371981942711529554020) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 7305658328797149446158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43433863667727) (lf 3441009) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155307) (lf 8265069185507607035956) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 1022420479572934678) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363561) (lf 7231862348601457147924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214797333) (lf 1089620) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447589) (lf 14630469716) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043081) (lf 124807186874428) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089207) (lf 7969822184643240591382) (lf 2089207) (lf 2089207))) (node (node (lf 10551816850382935736334) (lf 1135030260460388448) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227823600260169882) (lf 8855473095452583051340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 1153022669072302092) (lf 843875) (lf 843875)) (node (lf 141304359002353) (lf 846764696245076000) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 204817) (lf 3162439) (lf 8560262135479863541828) (lf 204817)) (node (lf 11611234443) (lf 1135001672419541036) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1022418279878557708) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1153024868229808142) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 117660227125306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 124804905173018) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 7231970434992514236436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 16912449543) (lf 1269787) (lf 1269787)) (node (lf 12819308711) (lf 123159932829786) (lf 12819308711) (lf 12819308711)) (node (lf 6510305365) (lf 140752723689542) (lf 6510305365) (lf 6510305365)) (node (lf 141303956283609) (lf 6936696432321592819738) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013838499) (lf 102260219002910) (lf 12013838499) (lf 12013838499)) (node (lf 103916332548268) (lf 9298140911126400680014) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705543946405) (lf 6789068429939049660430) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178761) (lf 140748226428960) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384593) (lf 3424597) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 139649654702126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 1130491476929937422) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 5903633724897170210836) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 136348502523934) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 981886979388637242) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419557713788998) (lf 140752723378208) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056518695862450) (lf 1153049057888632852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214813709) (lf 1117004866834595916) (lf 2214813709) (lf 2214813709)) (node (lf 1107989974287171734) (lf 139653278580836) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8389304397) (lf 5682263784414951669772) (lf 8389304397) (lf 8389304397)) (node (lf 1024123) (lf 7969849208440028119066) (lf 1024123) (lf 1024123))) (node (node (lf 99517413531813) (lf 17046683678) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1135030259721961556) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7231799294908138962958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 1153024869706203172) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 7969849220534656024624) (lf 1597575)) (node (lf 1384489) (lf 1117012562409111582) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 9298167939321234718810) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803273) (lf 7231844330904412749838) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167751181) (lf 3408231) (lf 5167751181) (lf 5167751181)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 1022425976996937748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 6125039689778361270292) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 12482723847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538930286629) (lf 138552156323916) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882133) (lf 124806381568048) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 1153009475603660822) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022454287) (lf 1117010364392734806) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559987) (lf 1135019264605585484) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 6051252709085342334988) (lf 1843297) (lf 1843297)) (node (lf 1720444884832075838) (lf 792721500716531744) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 122887) (lf 3359035) (lf 1153029269363392572) (lf 122887)) (node (lf 12416524453) (lf 117659287601196) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 9298240003512342544486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 6936768483318561112078) (lf 1941707) (lf 1941707))) (node (node (lf 113811198713999) (lf 3359091) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 1144013269855010868) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 140752723296278) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347121) (lf 6789194534027151147028) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972959257) (lf 15033171973) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025317) (lf 16107044948) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454570696) (lf 140754334220348) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 1153024868766679062) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164884619280) (lf 1117018059967332359) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570860085) (lf 9372026965513663807564) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 1153025967607234572) (lf 1859747) (lf 1859747)) (node (lf 141304224751857) (lf 7231979448788838760480) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 598041) (lf 3457357) (lf 8560262136579375169606) (lf 598041)) (node (lf 12550758563) (lf 102266258800686) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1022424876948422668) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 7969849201842958352398) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 3473789) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 126456320278586) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 140754333941786) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1153024868632461332) (lf 2007251) (lf 2007251))) (node (node (lf 3959644171) (lf 17046683655) (lf 3959644171) (lf 3959644171)) (node (lf 16577405095) (lf 138553095848026) (lf 16577405095) (lf 16577405095)) (node (lf 6107603021) (lf 17181728848) (lf 6107603021) (lf 6107603021)) (node (lf 136905641107641) (lf 720660608143589402) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 1144016568389681182) (lf 1351717) (lf 1351717)) (node (lf 138551150149804) (lf 9298194954321929224270) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074083391570215076) (lf 7305577264003856629774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 7969741127546529169444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646761) (lf 3490135) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 9371864819434403758126) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504331) (lf 78071970005006) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 7010438369321756573716) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 11677319173) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 8265123232001670463546) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748119) (lf 1022420480512458788) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 6936669408524805292054) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093861909) (lf 113258758045774) (lf 4093861909) (lf 4093861909)) (node (lf 1405154423310975000) (lf 139653412798566) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101288663) (lf 7010429357724455305228) (lf 15101288663) (lf 15101288663)) (node (lf 2072827) (lf 140747823775770) (lf 2072827) (lf 2072827))) (node (node (lf 8412490009117514285188) (lf 1008918473160097822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 1080990361923141716) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 8559964868217642598414) (lf 1908841) (lf 1908841)) (node (lf 3293463) (lf 8560081975002093977638) (lf 3293463) (lf 3293463)))))))
set_option maxRecDepth 524288 in
private def p35302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ec8d686210f021e844e4853d0102302c07587810f06309c327849d0abe2f023d0d1ad0ece185431085ff12e216d48dd91c70a7a14d45a991c90e4e1dd43278645008e012c02689c1238212ec34687a12352260a8e4d1c5010203ac67c819118d521ae43587e391aa1f8a8e3cb6b235a1d9c31091bb0dde1b8c8df91c5237233e28e2c153238703b404051c18dde1b8c1f08370a37f0124025837492e319144b891bd8c2e1b0a8ddc6450c3e1b0a4b8c9711a7e46ec3c28adca3770f145ba51b98b4a35828d7c80f0fb125c632289710d91469629887dd80c61f7444349718f0a469c8d291ad12e2187c32791af093a108a8dbc06309a246ce8d987daa36b22148d9c8c710d946c617c8080a35f31ac6b0864f093635442438b1692e33584327803d006e126c6a88c6b090e25c28d6c6450d8546ae3c283dc9023231c40851a58dd619143c286db0c2e469436285db050a0f628d4c8e9107e46320b7c155010105b60b7802102d9469e14583dca34b1bac37187130c2e1dac19b85daa3470bc48d0c69d05a5467e099814109f1223e1ce888f0a99467626c84030875466e1bc837101fe051c0955199a31e155432a84e109be095c129802ca2b31e043539158911f2124426888ea2f31e04399869f0f6523868bc87b290f7233c43d48679126219a451c84d109120fe45d88a28f37238441f87790f361b4c1cc509da13a235a8cbc07f0605465689d8654a3271c943468798a323039c062518f8c961bc42aa518d884e17928c5c17b23130634748518784860e528c2c51306f1460e2378496a29b118c040506d8f0a41ac1da906d062e0c648a651818cde1f3a8bfc7dd00c541ae3c2865304be09848354839918e20e241ec891107945f62f88628a2f719c436151798dd20eba457c6870f3118de4578636a2ef19cc8bac47922cd236626f802c8fab1f5446c5173897e1ad28b8c25b0ca945be8a586548f3f1de43cf516d8f0a09840b383b4a2d701e403e81c2a2d310e40e3507d8d221e7a2a1c69b21b514fe3c2907c85ff14fc03e854285fb0bfc03b82fca2cf1a6c32a516588f611dc0165163a24e45863bc87250d1a1e6a2f4c5b70bd1457e2dd86a108721ce42fe515d88de44ca382c7051579456e3db87b2a2b30fbc3d9515787e21eca8aac23b046a176a8a9c5bb0b7e08728a8c8db1115453623f914ca29f025c0b2914d88fa00b28a5c47508e200b284dd09b11154526014816aa28f1bdc8a2c097080a041c016514387a619f414d514185760c0289fc6010bcd44f689288e6a27716f42df802ca2731c9c3cc485f9176217a89bc67b0f2544d683788b2a26719fc86d51318d0e44be3bc879aa25b16e438a86750bb544ae12d82d2a25316e433c90daa24f445c4705125919e2282891c24b05ba0aba456c8ad0c6d448645188bb10f9447e150911d81d60c02889c7a122260aba153c62f0c6a1ad415384a8a237135427b47998ef21e6288cc1550729445e47188d6905322ec41451158ef2093c1f282b30f42444e41488bb11d1444606580c9004201d4095510f8706018c41d87dd91621f72886c3150dee040c1b9510b87f610f2884c04b0bd60afc10e4351807608d40e98200868f0d1c3708350a20f03b40e540a7806e0a2c053510581fa03ec37b510386160eba880c73d025543fe34e80af014e19c4046825d0ca943f61848372822300e41848315022143ee01c87130231071e39d81c6a1f313f428186f6a1ef43dc7cc82331f4543de11782311f5d43d68798fd908ae3f4a879c45908aa3f527e6c44b08aa3f32878c039029a02022f9c5bb0be61952877c719069543b60e981fea1d70d2c1a387130e32090431450e9809a1004237843aa1cf012c12882530439439611b82350535438e33b86710c4d4386677844919e1437e2568401087541a683490dd087e0fec24b50dd88b6125a834c4ad20d1436e3c282550ca9436635090d788de19527c2c22304523e1286ac231045a3e1a869c04b04720202868c0f90221433e117837ea19b05a40b583ad2197154c32a50c981f2053408850c78f0642b405490c584a219fc855c4730ca90006114800b000209a40f490ab05c5430e288850b0ded43060a881c0a17f013422f8080a17b3f743578fd6a1770a2c18150b9820e00dc08950b78b761e0439986f6a16b0a4485650b381f20cf408850b1a15a02a433f829aa15f03a40e050ad806e029a855c82d101f2354407485782a20722420c8d310ad200e42088db100542a61f180b70369429e07580a8a14b1dfc33a87150f1d210e46188cf1085428e07b8116a1431de41f3908b21061e8284fc0750a814276471883ea1371f5447242758cd609d284cc1fb0539425e3bc83e50d26093c3cf9083073941ee2da870b0cca41ea84ac30b069d424e2dc85d8a1231cf437b508f8f0611cc2aa508d8efe19ec23987950dbe1552845c77907ce05641e0824d0739422618886f6a10f1c1c33483c90f0d42163c28311075d420e472908191b6210213ac09f04e941fe1838398a0fb0c4412d83aea0f7079c2e5507988c618aa83bc7e911a621a283ac63711ca22b646d88aca0e70fec22d8711083d41c63bd8163073941be47188e0a0db155437a83b4a0d7155426f84e10059071e2dd86a3043617f20e2c1c500ea071a834c4010885189603a807b0605188e311807f0c49) (ReplayFast.packedGroup 6 0xe6e3be839a8a9b1dec2a645c78b6a171a2e4c5b50b91172e2da85caa3f301348fc51f5808e47d28f4c67323d1474e2de91d2a3671e048d949798f0225e28c8c047232125a62dd8968a41f19c46a841cd8efe07328cec04d2339468e12891a2a20301248805109846e4422053c0eb014d45562dc9154a2170134885514384aa450a89bc77f226d48363489138a2071e1488150df809a437a876c23521d9432601c90c8a1a300e4868520b811242d210ec04b043910fe026843e88870134221443d809a10f221dc04d0875110602684408f671e043d941ff807607fa1dbc785076d15563c185548f231dfc3c840ad806e02b2054c037015107762df81dc880f16f420341178072045a089c0390225031e02380c68197011c06545fd8b7617f2851c039214504ae024812a8193011c06440c3808e030a062c047018902ae01b80aa815f00dc057411580720452904c0390231176e2dc85da8bbb16e42ee45fb8b7617ea2fcc5bb0bf117de2dd85f683fb00ec0fe420180760802101c03b0405107601e841c883700f420d4421807a108220fc03d083d108e01e8422875f1e141d743b18f0a0ec21d9c78507650ed63c283b4a10f1ddc84345df8b72177a3cac77f0f291e4e3bf87928f1f1dfc3c7478d8efe1e322ecc66d0bb132ae3398caaa31f1e0c8c751538096454a839c03d20e5481e070920588922022049c0c30122024c32a5203970629d416e8a4ca40310fc2de84030ded47fe326826104be1bdc26dc4db09ba00b28fec029004212028fdc68d0bcd47e6200843ca3ef1b743728768a3eb024c06251f384b60fac16951f1808e012c16851ef8cca079c13851ed8b7e1934100829ca3d711a425e84a8a3d30be46a851e78e4a1c9c60d51db871e476a8f2c38f024e0dd23b9cf6d02ee36d23b8c7710db21dca8f1d1c30b6147860a981caa3a711742308406a38714ec8e14ba9a3a62e7c2b18ba8a3bf05240a3876ca3bb14e428c51db871a02028eccb7d084e2d4a8ebceab1b9e12947544f5b9b4e065c7534f159f8238742528fc29c3f387c78a81a91eb5475600c801b02d5474e2bc856717e547464fa81bd16d532be424884d195d472e8378894a38b1984381879b849e0f9434987770f3546ee38186610f0f1ddc3c351178b76445a8d9c72b12f146be3959158904722ec41151ad82fa330a8b1c5ab039141fe127907ea22f185439689689ac309ec32a4d599d6236c40be8f649aa31a6c364479b8f0e445c3cd4865917621926a2cd311b4a05f47ab4d3182ea06246ca4d0f8d2e1b0a660c77722c61e1a657c8ed22c132ae01b803b05e2094414e4c6b84e226a644c88cf1041265632486c8908b20a4422498987b60a82421c8430dad26060f38cfe92f31a643d949698d2e17e2450c72f0a6a1da22ecc5b90bb1218e45088cf10c5176638886170bb125961c583de839b073401b803d0c9e127c3c1896912ca26a42af899492cb1e0c2bb8964913722ec44d496992f225a42b0896592ca15944c447e9807e234c3f480ba92e31e043c282c107e5221634685e48fb7231c3ed80629013133c3bad1b300c508164e683e513a9073665786db0dc646ec8d686210c8a1b244b88205130232cc30a85ff0b821dd437786ad1ac233e444287671012020429c8149029e32ac6a88d590892429c0188cc1008234c409e8d6101be19143648d4504ca0bc463581cd238a343c115832300c646bc0f451c58dde1b8c8dcc35106e9429e38186610b6a0d341a581df0772171c3c38d679132233c46e4d458f0a35126a8c6ef0f0a1b6c21f802b18d60bc40ff834d1a8b0f641e18d3e98d71bbc371821d06e92026698813d1ac2037c07580e705ea31ac6448083007e351405d87e911a620248dc81be9a8b1e043c281a707e63512442cd610db61b8c6598cf901be1cfc3b68d6708aa04fc2d384cf10da231c44285310a5e13c4853843f00520fec6a884eb1956053408950a789e21e0c3c0864f0c8a35642798cc1028e020407384bb0b3932be36d86e3237646b431086450d92260465986150d5a1cfc2518d6119f2037c657876d1ace04fc2d390a70882474407391caa14f35846b3845509461bb437184f10a5e2214463886d09a2429c8e8851901ce051c04050a7890610f488580251aa2121c8538c6a995f32bc29c808101ce14048e84caf89461e0c3c0844123a2039c040853d0b2531ce15d821c98df32bc6398513033a31ba657c1a3033e144c6574cb3a38a47043b64c77998a31dc28981a91965473e44087f791a61fda8e1c53d010147060a891c2930319143278047009a12ec8e08767239e47444c048c191b6230436b51d19ac235642528c8893031bb4024804d0dc614644c08d6709e635628e7c0491981473625284f313010f0e1e18a39077e28da1e1c3c307922a5a8e5c38f0101472644187f191aa1fc28e3c55b238d2e8e5f885771745471e2b28561172d470602580490dc61bbc1ba51a981e6047a102c645040a1b22890c839105d3406024804b06f130ce5af8b6b0ab22c7a605c70b1187233c46186d68f43231c44243bb91a61fa2102d1ad12e246ec37186db0f421db41c786210dc61b6c3b6838b040a256404042058b821e1417c820515ca1e141ec8a4d155a0eec0f38d008f431e848d48c0a984f1ca427b91210bc9302e3c08783184e302c2ab8c32a353)) (q (ReplayFast.packedGroup 6 0x1e4075849b06a61eac97f90ff07f61f2c979877f25dd4be63d592f8a1ff116c87f52f98bc219c497f92f8a6071c948b088a52603224447352ff8b0a236a97cc50b04860134338846f21524be41c490dd01014bf60e781e8a5f70a1c0ff52f986a61f2c2f082430ce211bc1ca807d25da10cc97992f4a5ef0ef41e38a38a5eb10cc3bf846f092e4bbe97790c2a5e71c54978c41f092d4bb687f84968a171eec3b18759071e1a6c33886c70486013423790a925da10cc218808101d60bd424d850b07e64ba4977c5b9083d4bb633885e111b542a601e80370935200e1f1824f2152200c1ce52eb84aa4b8c95d52e98f0a0c4484852e7829e4822972c255076549a60a992690a814b8e37083b4a5830c4496052e186320ed296fc449227d4b7607480aea5b7039406452d98d42195296bc231227d4b56044816aa5a7023c0b552d18d2644ba967c1a91c394b3638b83d106161e3c32083b4a59702dc70e52c986220dca958c31107da4ac495952c786220fb41d852c5895a1462961c07506014b061f5825b076d4afe8e7852ca57b1c7c3ce48e1820e138c012816a87df0fbc47052bb8cfa0f4c3c7529b8e624a6a95cc21b06f121ae43580a0a56f03fc09552b584960ac28f6c38b23d94ace39b83ed0f654ac632483b6a5371c4c94d52af83be10242ef52ad80ea044a858c69321614aae0ef85c6a553119431652a783ce1c2c2e352a587d21e72950c3e925414a8e1df88c6a5431a4c3cf51ed861247b294fc7170f1d233e39b86a7119d4a76189821ca5370e2c3b6529986120e2c1a4529784a20a7a94ac25105a54a4e38c86f694b7094432a46698cc219a452d529183f60d3a34ac30b23fe440a255c46d0d2a12aa947c3a70ded4a367e483a31ec94a2e8b28654a40b1c649025289a3fe0ed2943c7390ded4a1633b92838e32424a940c087005949fe39685fc95271a4c549527d8a3e13e293dc1fb0bb549e62ff85f8856302dc34a82b0a4ef06740d08f42a4eb1f6c3f5527380fe01ec2a452718ca60a7a937c67703fd49b62378594a4d701dc03d81c2a32b17fc2ed48e18d4e096c470514782ce05941d691948f4b1ea43d2914721b549a603c81c885d74484175526782b20e6a932c30b0695498e1d1816ca4c30a4c32a522f89aa48ba92fc1fb0cf2177a92ec677083d496e1e88794a4b31aa432a525788c2151a92ac255075d494e18586f6a4a31dd4265524f8122032a926c2552205492e04590aca49307c414d524782a20202922c3ff0835490e841879ca48317fc21285f6a24f449c3c3523f8d4617da91ec1d703f948ee1fd843aa4731a7c399845d08ca17da91bc19d1e8d48d67eb8fd1094a38a2919c0ff220148c6207884b00c548be28f84f6a45b19d438a878ca457024c25d522998e61d0c913c893119148963bc83e7060e44bc46088e4a4470dec1a451dd8cea4772910c08f0185487e3ea88caa2a305542a448a58dfa180c3a2487f88da135c44f88a522a2219c43f854d095606a427d521d90621f6290dc14d0229486612d83ae8dab0f9c36a8634a42f0c1c1cd52159df2484e7ae84f31ec1484604780caa40f441408a4fb19fba3f6c3a08fb0a247198c891520583f60d228fdcf4709e6413a8f6c7130695479609087f70fa5477638a9092a383023c06251a98cf61e32446c8651119466e33d878ea33338a40d28e00a31b08bc887515b8e1e1daa8abc2450c4d44fe3ec883105d5448e20685c4a22b13cc7a75113848a18aa888c0e7019143fe1fd843ea18f147c3a150bb808a481a853c04524091dde3bb90a6a1671e0c8cc488f8efa223a153c695054d42c63bc91128127011c0494c778b7247b2613c5b7184d31be6378c76a0ff34048cd507d806e43fa834c037218d34c601b90b098e71ca48c648e18f022382471c6932229236e026906891ab16dc8fd48d38e5e4792467c78122ad23360c58d30918f1df483f48c5808246a2442c5b7110922fe0258c729177090c8e048b98e5e4772458c68b224522ae024911091531e048ad4119806e0462453c14d2165227607590ba873b1df41ce45c58b6a17122f2c5b70bc907ae01981ea83db00cc0f641e9806607a2208c0350821103e01a840e882700d420940a1805e0282090c0410241047e020811e82470104091411d80820472087c031021d02e601f80b8817700fc05d40bd807e02f2105c043041508260218208841f010c1074415806a10520f7c03303dd0836021820c88570114215442d808a10b2214c04508511e763bc879c8bcf16dc2f3489791b6225a3efc8e30fbd224e471889c90a722c4429481b9162206a409c8b110251fb645887ec90df22c4437485b9162216a426c8c7114d206646388188ff7231c3fd4835909a20d2412c84d1049201e426880690ff224c43f48059126201231bc8bb0c6d226645d88b89123233c4664833919e20ca43bc8cf10ed215646788989097212c42a4889909622aa439c84b11112176425887290a3212c42e4849912222a2418c89110612076448881c80272354009481591aa21423f0c8d310291b5e46286d68fbf22fc36b40638fc2018a3ecc7df00c51f5e3ec80628fa71f5c03140138fa6004a36ac849109a23b489746d38d0a16dc89f463587ce058c1cd86d50ef20e7431a86d30c6644bc472888b91b6222c2a6477b8ef241f21ccc77d0731) (q (ReplayFast.packedGroup 6 0x4dc29dcc74d0eb21bda9dbc0e909394da607691e091934da446452bb8e1e4aea9dac6970c2a1b0a9d9c66f27630f4494f51278e620dca366d1270f311b2e36686390d9531ce2db8c72a75f1edc95953ad835e386a9d5c69925654ea60a2812aa74f1bd42a8906b076d4e9689d9088a7471c3c3da91a8a4531a242db860724514e860f89374a73f1544836539d8e6242229cdc6090e854e6618f85c6a72f02241d95395843200b286cc5bb21b142263c29088a72741bc8c953918f6e1e3a955d2ab0b8d4e3e11e82faa71b0c2439e83728fc71f8c416538b861e44141a753898e8a4e1e44888b69a1f184468753858f8646a29c1c6130edd4e06213920d11d22194253537f8f021cdc993537d8d0e197426286b0a6f71cec37b53638d0e1c7c3049363225d488e47488e7113622442e3874503be488a9b7d36f11d14de62bd8a66a6eb0c2c9ba537788e6125a9bad0950692053408948b5912e22d2421c84311cd4dce30485c725561d129b8c6090b894aae44b88ca917b226c9554825904a22f29b7c8990d654db6373876ea6d71cc41c590fca6d341bc3cc53678e0e0efc3c35365829e150293dc67924f51a563c28694a6c744d43585361a6c2052409584ff06c64d7a9b0c10102064d7e3ad874f0ded07a619181e8a6bb10fc21d90e925b14d6e08181010ded4d6604380e3215a02a498380c326af11bc3549334a6ab03940e0535389d64d46079810ea4ff18e4323849a8943189c93f862c8933128431f8498a69f0c5c12f83b4a69b052c089534b8cf2176a40fc851103d435e20f841b0cee435a9a4c7e104120a940615347805e036c3e945078bda141c21f53458c82194c24e41e583ca104a9a1c45f0be2438c86b843c8247018402e84a5035e10a4091934190a22002418c4eb07ee103a173c7d910620b9a99fc8cf06014cf603a8546a67701fc03d8540a58701ec961400f823a003c104533988be110299bc6390c8e127299ac67f14b54cce30084108fd302143f4533181ee044a997c30924a14cb639d86a3043617e298fc63f0ca60a6a7e0c67d0e2e1e521bbc22b00660104099917e86df0ddc374836e9f7f04ec07984f3024110d67e08fbf1f8a140421a530b820a02241d38170886b4c7c7df8fc5086a11149858544a657041437b53298d421cec2fc532786121bda0ebc1d704014c961208027220a0d14991c5d304014c862ea862ca63f3f1c22b8fc2a63b03e4089531b86c20d5437b4fc19f8211247e1531986ca1bda989c5d5083d4c4604480a8886b10d47e28fbf88aa3f0a21ac061088a05540a78fa91d4e4c449898fc30892113c22b8fc11f7e3f1c87f84350be217847cb841f0b8217547c68323039e07b410587e110194c5e3fb8120a62b19e432a82810bb54c4e9888fc3088a11242278fc124763efa988cfc3089214047e0530d862a00b2438c8710fd54c2e3b08fc8a613174420f5307810e038c06253058de61b941ba4399a25e420c1cc52ff847a080297ad16525b14bb611f81fea4a31cc41b8514d81da215a75bc1a30262320c07a87eb0ff6047a604c03d229900468bf80630ffa21440908011085125c6111820a908722443a2450b9086231a263c7df119110c66b385c480ab0154338869b098e1b1c4b8869b0ce2131c36387ab00aa11bc85484bb009a142c3e287590e9a3adc604878525f20fcc21882f523b53026026824308de195415b8c0906a6430c900450b8d3619c426386c700aa142c75bc35b06ae25a2285c2430f5611bc97f87cb0efe195415b8c0925da142a604c07908b60bec13e849a8a1711bc46d84970866107a263c46f0ce21a6c3b182470a1612ec22f8c0908de1a6c28584bb08be10d430884c69a2f034c0688f9e9a2b053419c83949907021405d4c7981be035470b48718ff60472266c031006a00cc75b44c78ce211bc978405b898e016c266450b8d3612d428583570e7617f2285c047048e1d8c1ac87ab00aa19c423790a90d364c1202ac46f0ce216ec2dc93090a1619c434d86ad0d8e16e42de846f260e0154985484d88aa357202ac4a308de16ec1ab9307096a4bfc64182430b7216fc24180eb25f64bd439f88710086215c02a8c8519ea357468580d5027e1154019925080ab010c22c82270c1e2134424886d00aa33c46838c81027e00cc06887d880ab132c02b80551a2921c667d8d131a2e31e4116845501aa183c265884910e14bd636e85bb25fe1eac3e586f3261a013437286eb25ea4802928c22124a14c3623790dc9a2b494406a80df18e9320e12185b90b7e120c6ad8d151ac6089c22b8c8301aa132c4368819261a4bec684930f839e082a986c5b90b7a4c2e24d845b083d4c1e237930b0975142e338846f0d36178428584bb260e16e498486c72617039c16080c3010e1272984c763048e18a42318496a60f11bc34d850b09761eac02385e10ce242a44b886c70ec6091c1ac9305a60a1e1432886ed0dde1e0c1f98357017e030424b846321e218a42ea841703ba00b40b68108a60b195404882c90186038c24e497181ce0b044b88092a5f31e0c2cb52ef8a3a14845a0450b8bc219c434d850b25de1b1c123845f18134bb43144acf80ea030a55fcabf159e1c346044abf8dfe1c0455f48858e4a458489e8884a5db16e423787ab25fe1f2c38a877f06a6430c97652ef8a161784338846f25f2) (ReplayFast.packedGroup 6 0x91c2dd8b1907a60f541dc86e50de62a8c5b28adb16da0c1c1b883e122c22394840839b02b227aa9f9c0210151331e6658cc7064632329f8c5c319d94fbe42987fc997701140208cbaa7db037489f53eb8b862a929f4c55d166d4f9e2768ca4995f16e42dd8be90c062f9a58cc0130e7e0f542dc85bb0b7e19f458c8e67195e26fc8f081cb00fa01ec0a582010c52192c2dc85bd083e125c9f393e91a9634246ad8ca5090a170c2768b98a7d31d042d08d2aa7cf35742d08d629a5f35a46b287411a5d2c66009873f0cfa4f5458c93e70e7e16ec2dc862327d235a29f3c6430b7216ec36186c905ee11943144b19a7aa004c39f83d50c8619f458c854727ce4fa4363828b13594fa69f485b90b762de43018b70a7d316e42dd86070c122dba9f3c5a51ab94f8e0de89f0a1c31b9437985bb0b7e08741f883728a8f16e42dd84650c5201ec123823b0a8e14149824b198e7e16e42dd826519e24f8c55e90e119de011458c86230d824f7c31486ad19ca338403d821f048e0384019854719ce14146588133227d2c669f185b90b7a33d420f8cf10c9616e42dd849719da121458b860316314f963d587cea7c733c432585b90b7e01fc2328461040233d424b8ced19c2170c2428b16a7ab4f849ea8cf2a7c316942d18d5aa7bf16e42df824104014f76086840d19394f6e17c86c8a7b316e42de841e909321243ec4abd8b7616f4280843e905b35946af85a719ed004e00986dd0cfa1e3441687bf157946fe37286f3237d4f562d08cf09c6700e47194abd8ade2d02416c67d00260f542dc85bf105a254c7338caf137e072c03d814b040215bc2dd85b90c4630145fe8abd180218046858ca7064634b2657c06d00de072a4a9c5bb0b72188c5bd895316e62e0430085b2905b004c416856f126d20b636e867d0f1a1ed400983d307aa20b24d8c14d2411250e031884b082920b64d885b90b7620b44b08b7716fe250c5c2482d877216ec4168ae116f22aa4183855d16b6463c0ab89f123260f9c4c8c8e521020e6a4a1c6010b664f543b18942905b26c441685ff0ec6231c9ea8943852231dc4a1496d822a03dc1ba49438ade482454e8e71037a2792463c5b90b7601ac0348626905b16ec2d9856f105a180459e482d8b722cea385c3e5195e231a2d9ccf502f6063471d8cdb194e019c868401387a60f541dc85b90b7619f41328b69132249ec3df896d128a2d8c5b28adb16ce18044d893d50516004c1fcce3b19e9004e5b38aa30c9616e42dd80130c4e118c0f1c49702bf2c540aec5791671004e2dd8b650b722d8c4a1893f0c8619342d9821f0476004c1f083e5059e29b2009c6010cb21a34392870b060e1de48b088e911ce239444d8899118642042e285c70d621acc1fc88c70736078c07082e302be0574009882ca7ab4f5471d876327b126c673389b092db16e42dd807300e200dc313896ca7b31b9436e89ad0ede31dc90493d7831a064462449b18dca1b744df89b0a7ab33d46288c77030a065c66190d1191d26c64d881cb27a731dc3b753d18b7216f49e7c461083d26d667e85c31a5126c64df91e0935b26b4628817b031a31349dd8c48935b06440c2819719864eec647496d8c9616e42dd803d136226b44da849f0c0225b4633848f1a99399e733815100da072a9e6c17b031a33648648ca49c7705ec71d521da43a0b8a98cc189194d4afe1ab876aa4f71b748bec67d0f1942ee11f82009ce3339c6708323191d399e4df88569c9b129485d4e3b99b606340c88ca718ce38ce07c8c89811244ea63bc5b90b76271e03e807b0c4d26fe03b80ed01d231da4c8cb6d16d21b7433e87b50f19245e38a8794922b1a1c38f912e921f1c6493d45f588be17d2484c3950e7e1f7695f8120809f01040278e008a5b1f7429545178fb220f486743458c721904169405388960fdc275842d0a5a216c44340518cf2424a027c0431c760114735804f06ba393402887130e32014c738851708be116c73983451ccd145e38c8713008638ec0228e6b0a1e399c2fa8e73068b1d0428b89911c6613ac1a28de680a70524284845d0a8901460218e3b06ba393402780451cd6428c6f380531ce20524284845d0a8a41cc388875b1cce0d440288e7280a7428c6f380431c760d74726804f008a39ac48484eb1cce116c0294909808638ec48783231c660d442e987111ce61d044c84053a146379c02780451cd641cc1fd850f0ba2014c73945f5847645f228bc7410b8626fa287c3fb083d100e429888680a7013c0218e3b06ba39343a08991122e13ac1918e671c66175c20f40519c660c8c2e18914809f010c71d80451cd6322402781490a1211742a2804906da0d941ae876b0be24802027c0431c760d9c027835d1c99013e1bd804f1c52010c71d80451cd63224643814506da0d94886812b0a1e145c37b404f808638ec0228e6b1912321c027850f0a2e4c62027ce71279a010c71d80451cd6013c0288053080617c42fa8e7306ce0d7410d8e6322f239343a083831212271c41c83e9101606fa201c0431c7601147358c89190e100c1b3836d06ba4434095440380fa10fc201836d263117d62f885f50ed14f362d38e6ea797440498c53c983a607f29e3c0eb21594f1611b82450bf54f0e188873b06e54f0618b825f075d4efe2ef824121254ef633f82a0a777053c86853718dfa)))) (q (q (ReplayFast.packedGroup 6 0x50caa35c713061643e2a34c0170036020200ac0150032020287dd0fb0225519e8828112865b0cfc19686f6a8cb01d403c8548a8c74d6ca21546187fa1072a2fc11521f743ec882545d808a0fdc918545b848e18a2197c115065e0d0437b545987f643fc21d94578d4217e2a2ac3392191514e045808d0ca9514628291c6a89f14142a0531388c64c4a9e4c2352791513625280baa89706a4641544987ee178c21554478106121c05053db8ce64f6a8e3c149256d3f0607190ac90d700dc07480808997113c06a8487010621ac2654c3387aa3f025d4c3ff08412e8e5d48c33174615b42b88b949753471c61942c5975215ec2b4857d17290ae615c82c50ca918be2228079109e20c424180a884ef01ec03e85f10c5509be137862f04ed4c862319320a88b174c1a85443829214140955441808650fe3ec943d907a0dfa105c043089a178c3ec881d041550ee03c80772873107c0158200a86f1434081812aa86b12c48fa5433829e044aa18c4b50875427e03c909ea85f166c23c8554a85b091c11f85daa85712d48e0542990b645fc0028428a84f021405c5425868226c2466c8cd1aee05e46be54238e2e1c541004c5998b2063c0bc8c4ca8430a6c15080eb0151227e32685b90b7e5044054807701d6080414d4897912e227aa0fd0e5117e0dcaa0ecb630c022d92a0dc11702260cf40a7876ea833023c89d4eb781a23adaa0bcd3b02f2336aa0acc9f191150463269410a82712945944cfd808e019416b8300992f0f9c4e94c91992233f46938325192d32060688c80a8230a84a01829ea81f1abc6784bf9871642ea5ddcc9919612ee63038bf8973b04bc079811c958b16ec5628b9d081a2eec563c60117712b163048603176e10345ff4ac38b7216ec5618ac70c0e2b129e6d3cd1a9a113c6ae540d8d82188aa05c13f026e3292a04c0e3010e030a62ccccd02ee3162998c64d0de616e42df86dd053e0a6c7199330a80f349c0bc8ccaa80b20e486754038b7216fc97f540182260d2a67fccff06954cc61a5820099ff0dcc64cc14326612b36076814b03952b2e5668aca992333fc64c831f192133fe190832319fd4ffe07481caa7fb01ec0fb9208802719f436e80130f294fe669b85a71a714f7601a80331a054f3622b84531a9149ee93d818b02f2323293dcc9902ea33328e7c14d2639399e06b80df18c5335601081129833306462c8189193130660c58c18993f006403280a899270cf485d4c8b9aba169c6b140c7810e031a62bd30705a130660c78c48957b117455e41e388ba1522009c01303c616a493d4c1799e205d466b41e38dba19f40f1878c9827327c2798c8a83d701dc03a839483c7078c00983d50b7616f43e081eb102e10fc2c2843c902f01f403f839483d70f540f18e6700261f043e183d30dca1bc40f585190afe046c851816d19aa323c407c181198507ae8b091cf217616e42de8265182e338467a8cef045a306467185e3039e304c10584f3102e32c4407814703d60e542e1807f083e33b260cd16119ea0d7411c8cb11a2a13cc64784e918ad305e60c9161239e335427980411926432460b4c93a39e112c09f90bb04ca4f5c01b828b0b66304c2f1818d0b7616fc6508c951922324c06f82310d5e00cc11c821d054a0b9a60ccc19031a432464f4cd599aa43249eb803701124f3402480ff22754f360c68c8a99ab06340bd8c8d214632b260cc17b19a9305e0c6817b13623232609c5b90b76304c60c8609182d2dbe3038b6ea6c719649b151cfa79a33ca733c0130b5a49ea62bccaf1739078e36e867d03c61e324dfc06d137d078e0f185ad002530060a5920897fb18045c04b9d8b7216ec6028b9b97fa18046004b99973a2e6c3018b9892db047c8e7852a83c7078c67383d512d926b63008b7a92db06440c6817b18ae325c9fb8cca83c7004c1ea867d04ca25b411993dd27f204f40f18e67135a0a44145818d192232540198ca108ae1abc4a793ec9ccf1b744a9c7c30f19078e00981e30f8649ea0f1d3dd03c6004c1ea86e50dba254c8d4876b1ccd254e3e08952a7f34f744b6801307aa16e42dd8cf7191e1f043e1819718a20a441458e7119ca4fe45658ac7159b180456653f98b7216ec67886af158a180c56453dd92da004c1ea93dd19ee1f043e189530e824b9c67953dd87aa25b400993dd0f821f0c0bd93f912a54fee07c8116a7f326b43a093f725ce33629fbd0d100ce38ca9eec3d50dba46a4904811700ea008407c80a919ba05dc6344e678b7216f42108b7315562c749ee8b4092db078c1ea896d007216ca58cc3bb017125b667a818d194d078e00985b90b7649ec3e087c30c45004e32585b90b7619f4009873f1632078c9fb81c519ea25b4314846508c633cc6788ced092e12142738b9692db078c9fb83d51cce071467a86e50de601ec11d896d03c60f5458c8e6727ee071467a93df1ce22a8a9fbcb19002616e42dd93f5a7ea2d92733cb190b762d940f1867d07aa399c009873f22c233d458c85b927eb180c5b151618b7216ec123862900fa0e5285dc5b90b7e42ea4d6c1b9135a0644632874118ad30ae6158c290c1230ba615c6030c0e30aa0f1c1e31632004c2dc85bb128225145b18b650c0638ea0f1cb1900261cfc2dc85bb0cfa458431484630c96078a8b0c0130e7e16ec2dc86230dba19f43c687b70476) (ReplayFast.packedGroup 6 0x1860138029293e3efc3fc87f1025e0df49a985c10636080202ec12f0082014c0108463202e404c9a3862f1b65014e013821f00c204047958103201208ac1198fe52036014c22f846508c6405480c901300ba3b041a0831b040217041be405d82023cac08190090466406c029845f202a119480c84f308c6404c1fb901700f208ac7f282251ffa018402e80f10042346468d932506d2048480887fd0246216c71f842909460312029c103201208cc80d822b1fca08947fe81011e56018402e8059043e03c40148d191a36014c07c80fd264a3dac36c85ef26f60a94398873d06d218a421f90110b82175480a81ab20260fdc08e87f90ffa20543f68411284e120c71f9479090f36cc243901680a7040c8048233203608ac7f282251ffa087c01380291a32346c76093132026528c10093230b82014c10e831510024fbc9af86f70e7a526a9f7c2a5020640241128ffd02023cac02e805901e2346468d86e7020e44347b582cb1c7e06a443894269003040c80483150466406c0808f2b00c200a468c8d1b20320df480a90c306590df627583f71f7e4fbc20940538052040c804822b1fca08cc80d931320263b041128ffd02023cac02e85e10be240544009019068213cc1be8052900300a4081900904563f94119901b2626404c1128ffd0be240541fb8027043e528c10086130bde17849918ec11a32346c400854502a63e6ca5386f7020e4e2aa53c105271705d47b5480182064024119901b04563f94013821f0402173c99181fd044a3ff40808f2b00c2017407880210036005c68c8d1b09e2136c216938b0dee214414f810510023dac08f819d1f3652960a9886aa94700a4081900904563f94119901b2626404c76082251ffa0404795806100ba03c418d830f069643ac38985e10be240541fb83412032526c278842d10b21fc4276810ea93715140a99499831a3e6a9bdc027043a0c549bd538ba1ce17bc18a86f6a52717ac10e869d0c5517362ea8628868313cc030805d26a613ac3f787f30fea21044298873068214aa256c0212159100e201852a83cb50ac71f41039a3634640818fe504423ff41af83150042009c00b801b005208b480d81e50be20cb426d86f70eba17d42e885cd0e2a117c21e858b0b0a12b424b8ba283cb040c7f282211ffa0d7c116901b062a0404795806100ba087c0788d191a3640540f2838f07161d743b3910520323b04279890909d64e2c80941e5a02a040c7f282211ffa0d7c116901b062a0404795806100ba087c07880210036005c01380291a32346c0f2815508ca186c27884db02421bdc3fe930910b6404c1fb842d0bc218a4949946e83cb40540f29018868301841fb8429081e12f480b41e581e20404795805d09e604843fc88150fe2040c7f282211ffa0d7c116901b062a0d049c5901307ee526c030805d26a613ac0f2538b8052346468d8463083e174488294990ded0d060818fe504423ff41af822d20360404795805d0052346468d831b27161c641a08ec126a6404ca4ec463083d040e0808f2b00ba03c401481030e760d7c39e8ffd044e406c30d9019065a405427981210ff21fc440a949d06360cf47609353293f4c4c809549d80c2087c01382010b82175480983f7082613aca4dc9b11d810cb622f843e8207346c68c83150206526c37b8027043e0cb410085d720261704388901b044e3ff41ab901102023cac030805d01e2008488c9019293a4054a4f811d034a06bc7cd8e3f01ca528625a80c4a93f009c10f82010bae404c2e080610ff220542738415090a405aa4ec3f709e604843fc8815082613aca128ec0a93703f4a4cc10729273b04a48c1811ed501460fe8051040104962a287652039040e09281028c3705543b3861a824b346468d93251d8200a418d832d07160e2426e810726263dac80981252032186e2328544824b0404795805d01e200a49a987ef0fee3efc08e90150352117ca188e3e8207346468d93251d820c5410f80270402174c2ea86f7202613740838f6b02060544a48410382023cac030805d043e03c401483950c261d9c30d9019087e13ac80a84f31211040610f8d191a360404804835d06c23ff411382212036040c7f241018202346468d8225045608cc7fe8fe520360db409248318906132e07480a8824b51149ad4101843e03dc4188347004e04041a5871903fe0994014949320364c4c80990090e260c6c76080ff1ed60494265949182ea3e6a265c2251ffa17d480a821f2922006c00b80810c5a21ac07286ad1b6638fc80b84a5099520c6a49901b1062087c68c8d1b06ba1cec7fe810304423f92a4bc0e9215920c6418901b2927089c1198ffd06ba4022418c31b01ee3b04030805d043e03c40108d191a36524c9ad87190e2620c43145495818a38faa49c0f702021b641b0834aa923018402e80f1004220c603c845f08ca118c80a90172032404c275810f0fe6214c418948f8906121c0548db28207040c013935b065a4c8aa46c1a3033e3cac07f8f6aa5270c24949548b87f6116c20d548988c21502a43c449085152160a980e50391520e41e87fea9034d6c095436386c60dac37b51b38f7646caa3fc45d087551f668c8d1b034651ee9ac8e3ea8f3021c07180a8a8ef03dc095547586b60d4c37b5473848242faa38c5af203951be1238394a8db0224698543381f2)) (q (ReplayFast.packedGroup 6 0x42b40548e3f1fca12dc25784950bc30a0432a4061894603e47b58041000a01dc02980f10042018480a9429090d005e208804100a603c400b848683db00c4020800500a600a42f088130822005c8bf901308ae406c11d8241048e3ff47f29009039e0c8c0f685c1293917863fe80f102410a8e1518077262249ac241859f0991141e020805301e200a4098817b1ed6041c08280f91d8200c480b80df02064792243c7fd0241104e0e78208802f00d4227917e800b005c07c8f6b000a05ec7cd41ef88ba0202091c0852899040e22284570892406c80a8d191a36113c22a901302464062002c0170036052c002886b020636ca091d3090a0e1bda081c0f9030a3daa002c079002e052c00281ca80bb1d4c3af9104800b0014a389018800b111403c801701ee3cac02080f91ed6014c0788021026a001480a845b202600d403080b300b901860d48060800b005c07b8f2b026a405c07884f30206001498b80f71e5604d422284868207005c80b81032026118c80d80f71e5613cc09a844500f2010402980f10042104c440880d268e36cc85682651802168418d852f0e82402419e8fe50246180c0f7410381ee3cac279844500f200841fb85e11082040c21445e1806a03dc7958135090f010402984110fa5104e00b80f71e5603c498b4341835a513200bc017041b03fca4941e58b5a0722059d01701b603546d98e3f00bf12d498340179e56010400b901b0166406422c805f1d8200c402980f103ca4054279818d1f36083406691e4841b405c00b901b0166406402f8ec1068201f4106434188b2014c274834083cb3cac01081e500f2116c80b9013291e104405990191d8213ac02080172036116402f803100a6009c8bf87d70fe620549a98415063617042e182011fc90d0602080310682104c7cd434181be0d02209c04100621044296859f0385104668c8d1b01b60354a3d8db283cb3b040c681e51f350d062d3852c83cb07942788f2b041b005c80d80b32032116402f8ec101e2006c27481971b6621ac0a890090e821f720f2cf2b0082005c80d80b32032116402f8ec10062014c01080290876128c1a081e5041a1f6c4369431202e38fca468f9b032e16846d9883109910836014820c868300a40208017203602cc80c845900be3b0401880530ffa45fc106d431202e035471f41e59e56017c1a040b3802e406c80b8457041a3e6c06f81e5202a117402f8ec10062014c01485010876128c0598f2b01fe3dac25a8e3f007e523493a8c828167037c80a803100a603c401480410fa61fdc05941e583ca405a1bec7570e964d6a1a0c0f102390796760820d1f36079479580ff271507960228053002e406c226805f1d8200c406f87d30fee03c40f2420d8b56071202fcec1025e3cac07f8f6b00be05f46d9405f9d8204bc7958139201204ec80c81371f36017c09680172036008400d80e910d6117423090152026405c1fb81031062083442c881509da103a106d44906ba3ff2055c3230709005e760801729320a8c00d80ab09d24062055c4652949005e7608017293101768bf87fd0239005e760805d01563cac00b820d0547065c6d9429985321904151420d825e3f9402980f10042006c43580e9215a054c0a88d3104ca40648048323021e1fbc3f987f710264bf47fe90e70be23efc80a40ab803603fc7b5817502fa3e6c6d9814510d5017603c844508be11942319015202e4064809813b00ba02ac795405d88ca4064231901308be40541fb9017088a01e401084f300ba2104a43810389461294a4a40ab8062014c0108d191a3603fc7b5817d1b664d640548e3f090602aa00bcec1002e3cac07f949081570354a2e4061a94238fa00bc1012026005c2279016802f018480a81012026117c760812f008200c4029801b004e02ac00b8075019a1f4c3ed87f70fca0d040818f9b10d603946d990171c7e511c13281fd03fe0c3c8774017825e01040188053002e42fc10687fd082245fa106c1531f36040e22f80f100521404059d4311c7e523408e40ab80c24054080901308be3b0401390190166170405581fd041a173c2e084eb08be04bc020803100a603c401080291a32346c1be8415109e20543fb87d702060a04054935d09e20482081c1031b650df601084830152121a106c4eb025e0104018805301e2006c06687d300c61fdc4258415041a07947cd420d80ea21ac24341e5831236cca3e811c815702cc2e985c11d82018480a8101202613ac09780410062014c010801706360c3c0fd935306961fcc429917f082a033424190bf015605446d980d71f3502ce03090150202404c22f8ec1025e010408d803100a603c4013820106360c3c9a987ef0fe61fdc3f0917f019a0df4875834b0bc217c436f8ffd0212047410680b303c90df600b80cd217e05441be410381b6405a030c061088e040480940619d8204bc020803100a6018480c84650202404c1fb85ef00c6212c08185c109da104a081c027020608022f7c01b002e0334040841182a60df67cd80df202d0d06232804100a603c40aa94690c36033427891e482070c3c76080612032040480983f708ca04bc07880271a32346c0ff8103069643ac38985e10c5a19cc34b812309e20bfc19fc5a90d91048e09093410859040e18784650042006c00b80270ece186c19f862909b64a1a080c0292625) (q (ReplayFast.packedGroup 6 0x1d12a51c499093a00f48a545e98d1e109c43f85e8a0f3176c83c85dea94319e414285db0bbe118c889549f85ae039c181549b8dfe12ba2eed3c90bb94efe2ef93bf03f9500618892c109b2059c26f907f042e00b2976c089015922f630486fd0cb24dbc48a82d911d222f414d50958616500407c909525da0d2aa00c30b26ea07fc03d823f2801525633986c8a493094c9245493861207c4a43549184361cec99683710bfe0dec3a2548f84b6440aa46d211019602441da548784b2085c0ee547da65a071c22f919d21be1552a3dc6610e06171aa3bc21903b951c62399132a8d719cca2ec25505354d3e9c4934ea8b318244218914a89b091c316536f8d0e196448a860926dd512e12591eea8931ef439587b2911f095484246d184a219cc32a463182c61e7c3ce86330c621b444475447838e4cb49dec45f0875150e33984790a851f8634980b70fc244ba9cbc31107694bfe33f93bd25fe0a7a9c4c023004e05aa9b3d3890d654a8e056808b272d42769b3909d2545499e18383bd24cd2ee63048bb8a68708ec9a152f58b764bd2001c04100054a263c29288a28f1e148a3538b8c9e4e2a201c451080502ce22d80b28417089c105432f829a0cba67ec06919f94cc631d9330a5e719ec97953158b724c528ffc78523fd48060269200a86301d498e54298f0a51aa1a0c0d50681104638f8410913f18ec44f53818d224e02091c0d502454a4e11d9292a84f116ca2c542581aa511a106c575041950562d681c48ea711f43a95411806e50520f4c22b03d1229639088a4a7fb11842a2533d81d64cf2243c241090d494e120925297ef0f445fb532384824c8a151c47505454dc60a19476a643090499052fd84424bf24dfc63b137d4cbe32c9370a5f718eca0852eb87164cba639c68f18e5343e3368d0e9a2f0f4c9754c79847a4bea58cc0d51a2d23560708c788cd3196c33448c58e4a235245fc12f118922a611b88be914f1a6445441198296046244ec039114d20ae121889c81c72c64415401181c600429f7c7c11a353f060438fc0a7d7052c98e404f807e013a287c45b0a1d031e07180c6a4bf1c6492f523b88b648ea0e6c63d03994ebe22d910aa1db00ec87653958c2618443e7538b8206025c0b9537b87da4212809c30f20254a5e1789296a53f0f5494f535d8d324eba9a9c7370f654d1e2328548a30b071c10d9184a68311cc373855482df090c0b7533d847a0a1c18140c3829a030a207c5a1081d018620d8061083d173633d8794890f118c2e640c3a84a519a008c087260e1aa40614003802250a40018486a65701fc03c8300a64b010409a87daa50707f494181fea62f01fc03c82fb0d3a0c0a984c7110bb54a1e03f80790d521a6c180527580964e52935c6a90975494e2ea8200a45319cc363510181d614ba877c0e7244141de83b84c8a1d7007c20f501b8c72192414d501787fa106a80ac097012a1952809c30d0059404634d846f0ce219527fec1650059103e22784e7090a100e201840e9f7f1cd44bc4f6b8f0a494a795c2b901ce024a68dc70f2351309e36f86e70ed9307e0a581c085ab01e499e42cd85aa192416649178cea245a5fbd1030e2e2fc6320879490e3155426c859a90b30fa405b8dda83db07b424b48538e7a1462427c1f303b9210692e849c906f44ec83983fb0dee0c5c01647e18fc206d2418c0e5238120060a287f9a86e4adc2aa47e1900a23aa3eec14b02264c7407e85548ea7009401484df02d21552317c6e106e517be074852f811242b2078c55d01e1141e5f884b78af6307a257c7290a3e48a2208c6fb0d990a8e0518257013108362be857b172d07b633f90ad093104962138603184d03c62b4856317ed02ce861923a80bb4404a1b86f680a7144c0954017a2fe221c2974005800a3cac07b820c800b001403d807f1a32346c00b84f100a604bc09981351d82402480c805d0a89014e00b800500fe13c403d80b320321514029874b2039014e0929009002e13c4002807f00f602cc80c85450e7e01dc02980f10042346468d81ed047609043ad8ffd1fca441408181cf1d823dac1918381106e1fdc9a4811d035238fa0f6d01b024a005c278800500fe01ec05990190a8a0a8c11a84af03da005c278800500fe01ec05990190a8a046c20844af9fca4024002807f00f615140148d191a3603e40818ec1068e1c44191841f27d6404a151c12502360a8c08283748547001408d801709e201fc03d80b32032151415184118dbe1b84389920902110a8e00b812509e2001403f807b016640642a281ed8ed616a42a04125802e13c4002807f00f602cc09290188207041c99540b3802e13c4020800500fe014c078802909e6405421d80b32862128c71f901708aa040c7b580f91d8200c48bf87db0ffa21b408e80f91d820014a4682a31f35040e00b84f3202a00a4002807f09e210eca188e3f094602cc07881a910e2320a00bd017002e04d480c8005026640242838f9b00ee16ac42b40618cee176a00bc041000a01dc02980f1004200a40f68ec101f203ec07e8f6b0206104400b8061023e1ff43fb917f268e00cc6d990ad27fa3f92030c00500ee00840d49494802f104401481ed1d8203ec07e810301f23dac020800500ee014c07880211a32346c25180172026018408f87fd0fee1fb48bf9429268e512c01990151b66) (ReplayFast.packedGroup 6 0x29b405b83d3062209541da948d0cde51c461987930d2e2a8c9fd86b716ca04343018de4ab4b55fc337894512821c7c3cb85c10efe1bfc52195a5154604342bc81e7162a11cc4f595a92b562ca4438816702ca4fec1d1913b22e229b49088858ab571a6ca9d850f092d56a652186650a7e4ddc53684092b2e472c2e555a58f2e55fc39f95a38e2e0f448c0559b8d222642ac6cb672afe1c7cac680132b362a8c1de83072b51568639e951eab37568cabf558d8e3e56829aec4e52afe2d5cac68b6716da4d7456d558d8efa16d4abf86ff16ce2db43db88cf2b1a163453683e116921354391959b0e2e2a8c1de83070a151396272957f0efe2d9c5ab8b630cde16e438a95a515b60f44acc8aa3169204349ae8b6d0e4616e4acf88e7241a565c5948a6d08f245c2acfc51f09aa1bfc43b88912b3e13baad2d5a516cd5296a528374ab4b16e4abf87152b362db438f83970772569418d830707ae56a61cc8a6d2abe569a1ccc3e50d26093c1cc55a5ab4a2a8aad3c57916295696abf87152b362db4ad1c71f18665686521959d13d5567ea9490c6ab3b0f9c921d2432115566eaba957eab33136497455978d261e62acad01502d126460ac83e7132244ba272cb63122e55fa18ec6090cb21c7c37f88e911ce139444d88910b8e0c743a248c390de20ea272c6090b6a1c7c3bc86ff11d2239c44d889109ca230aac9c3ed15b5564639b958f8f661a942ca558d96da2d9cac5c73712f15626324829eab0f234486355858ce60a7210bc21706e1560e3488798918b180c46255818ce60a7aabfc57b16d530a63048c28aafb08bc28b44f78e46147c26a887b112213dc92090c6895f1bfc5b38b4916ca12bc59454a98cb218da913c1fd244e52a284ec3e321392ade07280c495672adc559530d86264c32560d04720921d0481a4ab7958212fc55b557b815a4bb40468554aaf31cd437b5577a5da36c2abac66f0f6e1e32ab9c3310ded55c6188916d258e1cdc9d2556f82ea3b6aab6c78309b21cf4ab4556b807600e41a755698e2e4c9a796c71726fd39067ce8f2d034639028c0c79123021e52ab3c0e910ad559634d86c6aa3b463ca8e8554aa7754ecaa855638b721c5484455618c124cbc2738742aabf1e0c34e90c4a2e31a748b8555da08e40fc2758ede8107020c06780a08da31a7436844b781e212daaadc4610a91556611b82faaaaf059c0b2913aaaab1c5c8d4480382b2200aa9ad535076d554e1d486548c231844363551d89be1384a8e8654aaa319c4a78554d82365532813c5a5204d553e1e9888eaa9b0dec87e554b8692030c1a754efa02a53ba0cac1951b1d552618883ed2a8f0f4c92a5505a68e1194a8255458d3e17da263c723098e431a52dc67d0026296aaa1c4610845454640b9150a4fb135493e51f1a322085c8a74cab84b61a7417891f119561e0c1f592c1059e059c0b282172276453c36855418ce254fe239849c89bb1d0c27385c4825304a426e8108aa7b1cf48ff553b9f8212eaa9cd453015954de22c8016aa6b09541ef5533a0261bdaa98c5ff295954be64c936aa95b1cc4389838b0edd0ece1db83b306160f7a18cc25b076e0ecc18b8319295a191c23f847d2322012c016536d8dbe4db2a96c4570fb554ae36f8554a74b05942a893a4aa5317fc2049092aa4f1cb42fb55258dc21ba43b744e58e861394997481b8ca60a72104c20910361ff2a91c7191ed554860e9821ca6f709549bd551fa20a045aa43c313290d547612e82590059546e0818168a9af1c2432e94d722454a663899298aa3319942e2551789b21bda863c6ff218d545639d85faa97f1bfca5f55138d5211e432a5511881a4cbaa87c08902e1543620f8498aa17086c1b855098e76086c1ba50c78e46431a412c8250d69541e03e950580f618b2a81c6590c121ac2a80c4bf0d6153fe34486090cb2103425f932f116b22d43584a2382c2288a93cc82911320abc359820724f153f610394fb86f60dc2a7cc69f0e6617e2a7bc461083521fe213887f18e553d6012802902d153ce1ff94f2a4fb1c8c93e54f388c6106aa78c46f093953be0818172a5231c6494850ab8ce242aaa76c1eb218153ae04f866b04e553a603d807505f5539e335863689030ff424054e583d60dcaa71d4712621493612a830b079e0ed28b9c3cf2499311634491729873311461c8603187d31063048c40892b124c24a8654a9c34b0ca5b53738cb24dcaa6fd45301514e5e12a9396a9bb15fc0b554dba842022415054d98cb2182499794d7916a1acaa6ac7df1129534e07580aea9a318e43238496a98719ec8c14bf197e20ed2a60d4c1031a530aa67c68b0d65533639685f88a7f0fac29f54cba77e489c20d5149804a4522a64c06310ba1322a63c079298b01f40e054c3a98206047a94f5b9d8613a480f4d7f9eb606340c88d7ea9833a2c0bd8ea0a97f1c8c28f8746a97b053c08a4437809a10dc016423984720872a5dcc99069948ae324864d0ca648aaa5cc625296f03b40e052b98e764ae261bc607186d52d604b8089093952ce081816aa963326487e4405880a138aa57cfc1266d52b637a83a70aa923663c283b70dee040c0b388d8a3230b3c8c882d6a9570c5c9c483b6a95318ac2ed54a78a8a05240aa836ea44f4efc03f8463244d52968aa821ca44f07f42ed45e78e421a1430385e7244e))))) (q (q (q (ReplayFast.packedGroup 6 0x585410d92191806449434691eeac2b094438b960106762bec178869d0ce628541f3871f0df21b8436c82d101621b1c95e85ff11ce23ac44888050e8a0dec1ba811b02b206da90cc20704362314601433b8e2e2d0c4f296130e2e57d419d88e50faa15f490c433bac021c7c8c9879d25420f8419d5219a9b21b848dd83b924325854587521987c20fa490c8a66ac2b1b7c847815708e65364b0091bb07721c7c36e86db079a064c59c8a3d0b02095433f8b23117a1f8459f86d114cd584e2ba856f2c250cee53386e124320cec59e53018e3e2504980939aac271c5c5a1561193ea15b44f2560f87c60e72b06c16d2622095414f56038b022d72b00d6030af65802a8cd1cb2a31582e31486caac1323a49504813902620ea517c601145d581e343879eac0b180463956038e261c5c5c3487f8e5221fab00c713168157fe5a0855716d1536638c94d9167557f634e8340aa170fac29f833b8676542a8a3c3ad228e536c0f8914eaa171b8436c950aa7274e4c46b55fba93a1b2aabec67122e153662bd94d8aa9b27b41f38adc8e8f141417f44f98df21b6443d889109f255343a354d98e2e1c645ba537591d2239c44d889126e92ffe32c860917fd210e38f884312813016070957c97ff1acca6c88b709ce22449cd4bfb97f630143018bfe97372ee45cd55f98e2e57deae095f5968615a459b55c18af6570261dc6070c0230eaaf9c07d00f6189c3b855f18c2e1b2a424c8490c1d57be18e8940a6eb1c7c9ba55ed88ba10faaf5c72f0edd57a6076830282e7023c0b955e78e621dbaaf2c71f0f31578e3df878ca2731ee48d448198d8e1b2c33787ca8ff7431c9809138801f1fec40c800eabc30a2c88055df89462022aeec70f0f19576e8158ec709d6408aaecc14b21a1575e3f9810eabab03ac18155d38ce21b1aae8c0ad25da09841da55cf804201d408a542184aa004c1e9866f0f0a450ca1082a12b9b1aeca2955cb8d3645ea92cc25b24b155a633886c8877f0efc557521fa43e46ea318c3e70c61328e2dc8ca2a2e31e148b855138efe55a2862c783218952ae12f94aaa1571e0ca8943418f0642aa042c085068118463368610aa4716e4a914a5b8efe296a891c709224551de1899476a54f199495355c98b5e4da23d2c7850f49242609a8908a4471bf49114837809a20daa20c0332881571e03b862c8d8b19c436248678af227f2423c867108d55163999544ab8b127424c933708e252748bd55c38ac615e45894c0f8ac6303aae0c56316bd56fe2b68b1eab7b15ec2bc8b1e9dd7139c77553878c124e6c9c395bb8d12130435855b99f8a068c72f55b79552297416e8a36ab6b2ddc3048b84988b197462255038d121304a8155b385e248a2ad8c2f10d8d56be34d84ba8d6b130435a4de58d0e1ac25cfc6911bc91f8e3f182e28cc7198c5cf55ad8f0616ec35190c48c231a5c308528b8d364a2a4b6c13512d954a635895290921198e2da86630efa1a4c1278636ab571c5c3c855a982b228729cdc6fd27352e3e26084c5171d2ac62628ab0a9cf1dfca73529f8cfa4a7aad2c6a9252918c631a90830c61565e128869d05e20b3aac9c60718e556361cb83d695071a4c541558784a20b42144c27905121952ab8c1831b612a0e3488a82aadb3a9c0c98ed4a56b0b7495a55638cee452c0168417092d558605b84aaaa93095417d55118aa6451aa73c6a914b54ec60b08a1aa6eb1bfcab0535d80364d7227bc69709ed4d760338114a55f0c2c1a780f926e94906343869117b547be473912ea16f009c0b4509b88d21ac492084a69e5b4c1c24e4de588d2539a4d4c6070bc9250638f88ae895f158c2574835a13644e234ac71707a21a5236bc6872271139680a8170895f139436b8835095e2d24464c6870e3e182446490c6898f0f8448a44afaafe2d5c25784c7106a139436b86090cb22db456d8aa31692552452192a71136561a263c717128225145b68adb07a255c2257c4af0efa20d427286d70c1216d437f8aa316920c1c26a84c6895f55fc3be88350dae13945b68b49095e0fc4536824f0d16182432c85b5218e234444d86372a224cbc2338b15081219ec24b44af906a2d5c27286ad0b1e12bcabf8717061220d45ab90b709be30cc6f248358e7e55fc27286ad16ae1b5c79689a9106a1a1c38f8aa3063a1e62796c4e5106a1a1c38f87970dae18242e08b570d5a55fc39f87cf194655b455183bd060e26444f54ca38b76188c6b449a98e2e55b431d8941128a4d7456d4875a1da0dd241acb570b1a2db23efc65905ba4a9c4d491ee8997022426546d7aafe3cb427286ad0e7e2d8c9d8901f2afe2d5c6198aa3060e0ef4086877d0e2a004c33e877f0dfe1cfc39b951f0b1a2d2417f84d50a3e1c8c65186d70fbe20d443a8327255e13ba796cf2d27632d5c27286ad2afe1cfc4a0894516c62b6c2dc87150cea56645a482ff0a3e1c8c9ae8aa3021a4ec45b687cf2b3e3bd447393fb2b2e4b0453653b195b625144a087372b264e9cab1535da7620f44ab887ce9e5b0e5cabf8b631e5a0f5c48b4f2daafe1394356873f1e5a407e3e7922c9e5b16e45ab957f2ada1c5479684df2b4e55fc8d487ab1bcb2d2428f873f05fe290c5ab84e50d5a163c257944714da0bf44f582dd07c6407a272c4e526ba2d5cac68b6715b65694ad3957f0026150c59489eb1956) (ReplayFast.packedGroup 6 0x16e42df86dd0ede570400987c103fe43b4a278374a81f33d4a078ce4a89f01ec03f944eab831b9436e95f4a8372e1437286f30b7216fca0d83cf068607fc876807700f608f41b881c107d60e8cae055f58f9a16a43b755c194ee293c16e94c0a837506cab5c6e50dba1dac2dc8d692b6a2e22a0dc6dd24ca1bcc32683b501f21b94a0d863b0dba1e543e4554b937e4302a9ad41f260954ce32585b90c7616f4a93c49d0841545e3b6846522ad542e6a181a70342321466d941981fe5062a80c76d29fb11943134c7d8b7616f425180b7084e110c63e42138c86193410982d08fbf092c3ef54fba9f63d940c28db0a9f705ec0c88d9ca8e751cc75881911b0951ce0c69472a9b32d842b48b8aa9531a1c32d8410a93315d4078856f17e552462578b68a8e7065c6d85459a87a4fa459c543d8ade158c5ab53ed94d60b7452053a1aa6a0ec29bac02b043210f29b7c75f21f14d8e1ef853ea5c7526476050658b4a168c8325091a61a4242970c61f0c42020294bc06b00ce1502948c69b009a011c23784baa4871a8c10d85f914b548be30a9526a21700eca394ddd9bbe442c6ee52198e1e4e72902d37123d947be33f9182a32b0c4c37b5185a2761e0c19d86f709be4e84016517b8572024a49bc937127602028a3c0a9015e19cca295125825e04c474341ef809a07ba1fdc46f07f612ea838d4370aa940f633e87949db708bc9f64e7d828e4ada612c3bd0c61301e33e83d304aa4b8c3ca48258cba1a2c16e882529d53016393912e97bf0cec3c1864b08fe54ca5a3c5b52951211612782b1108a41c2584c24f2c1d2bf62dd85b90c512bee32d87868bf317f42fc840127792bc612081fe951b0c5c12f83b69513514c0534a839cfa068c6ec4a599c9e3ecc0d18f3894af3cfc0d18e5694a7391c0d18f309463428c1b94a198f16465435943278e1a043419349d1822e4fec9704997879e49341859291239e48124c9c08900591be61e786f892d31e0ca8b49578d5a1f3a471c33b007600e41a6479d8676552a37cc33b061655ac37c44f988e6138a19dd5f92c0213e419d85830f39235e76d84ed2079231671281af1e3504963478124918718243018b78910b15845a347178d3245ea0b1c4d702c6153227cc717168613e419d85830aea2ce237cc6f92499172634485c8873b0ac4422839c8fff117c21e47e18ce64a5a3cec56f095d1e6e33893768f2f15b45c547138aee2d1237cd14722e5198e32984968677198c19d86d58af62d12332c723245d198e38b833b171518d61dc91ba8c67230c1bf45c98c125402294c603110913e638b95f489ef50f43ff44dd8a4a12ba19dc5292c020ceca6c87170cc62e0c29496012c260cec257871f09f213748c987990ac61a4438b84f72a1630942c08bde89ef1a4c541858115191376473889111d220fc44d84f90a52580419d871f29b21c5c37c86e10dbe1b6436a857909ee180c31988a5118a1d0c26e837b040e139c33283750b9232640ef8347079e0e8c52c908f14a513de19d88e70e2e570419d85292c02584c25787170db218d427b8b7c8dab1c5c19d854b2b8113e629484f906761c5c36a856316091b5629484f90e2e5804b09833b095e1c7ca6c86d90b0215fc5788afd0d22560c28f84d5024a239c27b8b088cc74dd44a04633a326255c47345298af60cea27cd6010e3e536437c86e10a5213e433091bb0f36104446e88d70d1a2244837879d07c20f9c4e6949113dd13e638b9601067614a43f0887b072e1c7c3cb84f907e618cc0e38425245e198c4fa8b5316be45a436a86911661198eb00871f06761c5cb0984af0fc221ec3cb839709f20fcc31981c7084a48bc31ac57f16a518ce38b96012c260cec25785290fc22244331871f29b21e7447290810c66180c86389f516a618d438946338e2e2df227cc7172c02584c19d84af0a521f8438f863311c625a427c89570afe306a4b4d6010e3e1c5c4ab8a310daa30924abc891224a5804a6c86e10db22314a7e88a491c7580438f87170c6614a43f0889111c6198c89788e5210227d453a824f02b20e72471d6010e3e1be437094908c671c5cb00833b0a521f84331871f0dc21b64319868d0d264af427c88e521020e740ac8a1913a2461451847e18cc6239c95e4529878a14a2331c3e713e914a638b852907822932294d6010676536438b831b0df20f14331871f13ea25544ab8b8307ce4c049b7945926c6149c2948c0489f3580428f84d509f1198e38b83c513ea0f9cb009613067612bc38f81590cc51c4e2bf8b5e8cc71b74ae095bd0326557c2c08a750fc22cc219dd6010e3e5364331833b0e26198c1e2833b86762b5238cc67f092d1c4e8dd88d720de1e741f389e48cc70cec38b8a1515f6198c38b960107ce295c38f92428cc71c5c50a833b15f60f9cb008993132e1c7ca6c831b0df2198c603930126de51649b1814108aa3012331c7172c020cec57d8a150e3e536438c87130ce647bc54492a511ce224433189691806180cb00871f0f2e1be437086d911c525a638b87130e325364b008a1506762bec33991ef1512198c38f92a511ce224436c89690bfe1c7c3cb86f90dc2238e1f994fb0e89198e38f92a511d220fc12783e7040e231447190b1180602c405b82d90d2e2f1c36385f50976119c2378662a3df1c5cb00833b15f628541f3871f29b2)) (q (ReplayFast.packedGroup 6 0x2d14299c56316c10f261a1820b079114260ac8cc287931bcc2dc86dd16ee1ddc5c542138dca1bcc1ba91bf0b7e16f410980ff00590ca6326863b05362abc106c3c9149d082e61b853302861b9436e85ff06521dac3e2876f0e7e46fc321863b0d8e257c0a4820d0a1221249e8820a909316e42df803b047a46c40ff420b8c8618ec2ff81430d8e46fc356864b0de616ec2df820b046e087417882f50c16020493588e3123642a44dc88fd130a079c4bd84bd1a0d082e4da85ff279a441c10545098b7616f4284843e841b1b942ff83290dba14cc3b781430ed61f145c584610419082e11993dd112604f44b280430416341c68280df0bc62122105c5c3039e35246a380df0415259667d85c31a210836325863b092e083245dc6e50de60bc417b828b22a6179c1b843c987922602194c5ff0c76050c32186c7065214ce2dc8b770b760f0e5bf860317110ca64b0895d0b722ddc1218143171617fc5fc838b071e26fc3e283c306520bc48a9807907162abc53b853311762b9a299c1430f8a2db42dd8b7f0a6606f44fb48bb8cc242744fb45338eca1f141c78bf90dca193437988570a66338c1bc83b70bc603fc095851319dd0ca616c837b186e1c0c5578a4f0792079c8438329220e3382194c8dd1066237c41181e704de062419443c3828617fc4df82430b72476c45d82f505f203ac8a98b770b762dfc3b281430f8a0e3c1c58bf917161934379896507860ed4842853321a230621e1c3c31a7234dc67485a716d926fe321863b0d85257e37286f30b7616fc1b988a92609224e9f88ce0905b4fe467445e78c9a18ec14e82f107e514ce2dc85bb0b7a338467185c30bc633b4677845b275e015420e440b8d0a1a245f0414382860dec5c285b90b7616fc4af840b07160e1c31185331712004c0ff8d0b0026293c2dd8b7f0e4216e45bb86fd0d0a19644af86430c9a179c9b3820705b20b741358a7718ce3f04168440b970a257c4b0895d0816050c4168013171614cc1c78bff0ec61d9461e89f71a42224c4df91da9a431b9437885ad0a3233d41ac950a9127116c4494c3d92be358c2dd8c3d1aaa43fc4494c3d96aa13cc65e8359256e16b46a18cdb19ea06844fb49bf937e16ca5ffcb8512be35a45c28143105a004c299840b0ece552c2d8482d955e42ec4af85b916ee16ec52781e71a16188c3b18d0c8817050c5c285b908161f343e7801307162fe43b18b7712be293c389caaf03ce342a205c143170a257c6b48b6d0b7216ec31187670a4e215c41641438286102c2dd85b90c4618ecaee85bd0b725274325863b0e2519a611d91528a4f16e42dd851780f201dc313440b828616e420585bb0c461f042ff8b850c9618ec5bb8b7f16da196434285170cd2215445b86b1098a149a334cb450b722ddc31d864b2246149a28bc5b90a2e050a205c5b9028617fc37985bf0dba102c5788b8b0cd22ddc5278703112610242e2885511ba421c8dd8aaf07720d22449c64b0c7618d2369c5b90a2f16f4a4e440b97162e140a1840b0b72192c31d865b16ee145c31acb450aee149e24b8b208a2f1c0c2ff864d0b7218ec2dd840908c6171431388550482237431a829a881716ec2dc81430c9618ec122915700f2118c18180130e25050e5c286e50dba050c3b5851682872e140a190f70b76102c98c8c37187a34b46858d6317fe34845a28141045630f432c870909ce2dfc5278b890b8a1c8417081e70a4e2254a2088930da52ffe16c85bb170a102c61b8b7f17121a143908bff16894c6620585a90f9d30de2dc8b7688172e140a190f7186e1b9436e873f0ede1f04205895f8b7216ec5bb860116fd102e4af8c850816071467a4c4394ee0b74527440b807e34b40a18d0b045600cc068813d0b72102c5bb495f9a5a050c685822b006643dc2dc8c431a42521467a813d01ba2ddc4af840b968a443c222840b27b23532621c60b05f930f63048601188530de2dc85bb26321f246b48d0d282e353c2e18c371879505e9ec807900fe357c1818d238d5e348a389c49717161c4c59050f78dca1b7400990f7002614cc5c24143970a16e42df81430406004c29993198dca1b7487bd5f50ed514ce3e485178b7216ec5bb8b7f0c02328a109c6f30dca0dc41d1808f04260fca0a1c03b237e1bcc2dc85bf0dba506c98c834b0a2e08f40ff801321ee050ca0b82ef01021b9436e93712ad61f343e485330edd505e37286f30b7616fc10e83f306e143de372864d0de618ec2dd85bf2a69182e37286f305820af41b845178de61b7498c834b283619342dc863b0a2e052cafc90ed215e0a7a28bc6f30dba4c641a5831b170a1b9432586f10b7233fc64c9305009643b411a915305964cc4305851727b2143c2aa84610a3249ac2ce460b8b7243dc5bb860b282d145e2dc85bb16ee2dfc4af895b168a18046968d2119ea353409e80dd0816145a98cd3192b8316e42df8285289f08f40ff53198dca1b74a27876b0686506c5c285b90b7e4c640ff80132b8157e637286f306e20dd40a286430c9a0fcc9aa82d0ab831bcc2dc86dd16ee2e245c586090eed4c6637286dd0ed61bcc2dc807700f608d40fb837103820fcc1098b7717123f043048cf52632319aa27c34328361b9437985b90b7e513c3e4801303fe43b411e83710f92004c3e78b850b5a503c1f982131f824f5aa27c6e50de6) (q (ReplayFast.packedGroup 6 0x1bc431d8555092e064407c941118bd00e64ae80390bce248c6a787b52bfd257601c85b90b761cfc6a7895d0c461edc491495d9a9a00e46a787ab0bce1b9449188a70aba257201cc0391a9d25762dc85bb185500e601c873f0f9e257401c803b0bce15742b380f10bfe192c2dc863b0b76004c24b8bab175a294437e95192325288e0e28cec92bb00e42f38d4d12ba16e42dd855d0ad230c43018c2c92bb257462f89b5193a190c31d86c703222b34676495d802600e439f8643118e534c40c40398072353a463c64b0c76125a01cc039118e1efc491c0f10bcd231eaff85e6807300e43e78d4e807300e46a685e70b7216ec2ae8b6316ca18045b340399a9e31dc29388c70c86192c2dc85bb0ec21d8c6a58d290282352422a89231a3a455c22f916b1a8e33b42d3803918f612eca0940399a92037c51189b5193a00e461b8cd3221e05e41158d332b82340a491cd490bce16ec2de822f01c2248c63d8c37221e01140208d4712ba32e261bc64b0c7600bc62f849728f1248e6a480e1045e26d464e86430c9616e42df80b1007e443c01793dd18be2bc488593df1c66351c25d924d19a612940b0892298330c6c8514bff80424d322f3c9b5193a2ffc00981c519da05ec0c88cd30bce317a5ffc507038a33b42d28d4897fb33548564be1808e00e24dac9b5031a33b24dac19718be03a4325863b092e26d2511c043007e288a4c9c5bf0b7a00dc4c94a2398f6344415ec237057a454a4dfc2c1244126d60c0819719a64c4462f498181d243024bdc151296d257625a85130885246e37986dd2b820d2ca0148fd85160bf246ec2450d82189a468c60317f91c4e389819d033e31b2465c3b707b9229637285b90b761b74a8b876a909b01ec0e0484981ca307a389ccb1035231d201cc0390b7e16f404780f9005918d60ac8a228bcf38cc032852e8b67310c5c245478b7216f436e91a9084113ae2758d5287f30fe467745098a12116422b8d5a8a1321346b144eb9aba178c68943f999c6178c67a43c38b7616f421f858b08790efe8c78ba2870f317c63284eb18910a8619c89b0841735a46a785c31a19050e4498cf48077050c31d803b0dba578c1054015802a42b2106c465041909b64c08213831205dc646420d848a2bf2105c20b041a238c01d80130b7216fc5bb820b041a2bc452781430c8618ec36487c316da09b41098aaf03ce341c68485a7038a3382109c26d0076050c321863b04161b243e18b6d002616e42df85bb041a2bc452782130c5201f423181cb0c9618ec24b93e1015e09aa109c03b0286190c31d86c90f862db400985b90b7e2bc44ae86f30dba01ec123823b03960d2410983d127c22b9c28489f684db00ec0a186430c76082c36487c30a8e08364248142841716ec2dc8b77078600ec0a186430c76082c10680ed19ea1b0c3e1826d19162db2106c20b0b7616e45bb83c3007618ec36e820d0f1a09b64ae89612b920fe2106c20b0b7616e45bb83c30076050c10687c316da322c67a81cb10ae05144af420d841626fc0a1420b8b7200ec2dd863b0dba50343c6403b8c9618ec01d826d17160a8410683b9171616e45bb866112ba2584136803b0416050c321863b07160e3c9708763155e1b2416c82f905ea293c53b81e7254e092c635420d92ba2e2c4b085b916ee09b401d8143070e2fe41c5838f25c22abc1df82f904190efe01d838704da1d8c46e4387971600ec136864b0c760a862f3863484db2e2c150803b041616e45bb8a4f04da42ec389426d8b762dfc2dc8b77054209b401d837b0de616fc36e838b070e2e240ff834f114a0ee490f42a1841609b465382a1077e0f3c0cc8d3a877f00ec4ae820b2a9616ca150c26d00760dec10586f30b7216ec36e8b7716fe0a841c58b89114a2344465889b0faa51ec8dd81df07720d3a150cae704160efc1ed8d3a84db00ec136820b067242ec68585b916ee2abc0f38a4f28aa336c4fb954b214633d40ce8cbc84db082c32686f31a760a8413693f7076a2e2c1df8ae684db082c01d90bb1a1634ec326863b04d90a861058d3b0076193431d833d1716342c47e826d98ce0a841368a4e91fb258432686f31c660ed41e28ae68bcf16e42dd82470bcd22ee1c583da8bcf118c314426b98a233941358ce086530aac671403b93ee26d498286f30dca0dcc01d86dd12f60d3447e88bb065246fc105814312360f7457383f30bce05641658e33137332b463881a3198526d601d86f30dba52ec4bd4985847608724bdc95d007623f445d8329237e082c326863b155e0f6c1ef829d13ee246c8518e7102f6331c07f8c8892371b9437985bb0b7e0dcc98283a307d6087411d8cf5197a067466d43298de616e436e834916ee0ca45c548bb8076257c45d86dd0de60d248518c91155d22ee4af88fd0076246c14588bb079e428c4bd8aae930346b4647497ba7ae39c24b2c46515f922ee0a1891b007622ea48dc95f00761bcc36e94bb07bd23f647e895f028a52da47ed41511b9238e03c807715f923760a183c98c8618ec364403b828600eca0193df109100ee01d91bf02861b9437985b90b7e1b741e4834b11ba257c11e80f703fe44ec178915306e20fcc8b694d891bb1bcc1e481df237e082c0a1864d0b7216fc4248af104824cc41da85b916ee2e2c573947b10aa23741e291ba9093190c31d86c68eef) (ReplayFast.packedGroup 6 0x3e241928fa6937f3d649678f12934319fc14e49239afa3a940bb8e8e910f04f476748698b1a05aa406c7bf2bb91e8639e833b061225a2369c04b00921bd437383788c0b012c02386530c8e0b5a2f3c23b08be17c4313450794ee127e1f38a5e88074b9c19d9466870f1dfc3c283da857b0c8c76e40f18c121a1c330871f115e23a4208884311364e6202cd49901e2141a02bc05900ae033400184090c961bc431d849725ba4c4400985550589073e14583de80b3015c13586f10de616e42df805904d633c413580cd01aa038463a8ce5137e21a202cccf101aa038463a8ce5010e0e1c7e08c7902120994201826b19c20af467181cf00b2033418d85e725f9100e4d8895e870f00dc2df85bd1245015e1c3805701b2036c13580cd19e2347c42b895e870f015c06d826b0f4233c2160c64b0c76127a02bcc4b00ae318406680030812192c31d8abd18ca127c631848509ce0354623942b13f6313406681ab0352317462384b518c6032407082c118a9015e302800307ee312c1358c5100ae102463180e118aa2034369859f0b560e1c632848509e6100a406c15112bd1b4e13586d318a11816625826b18a218142798c650b5609ac628814b0da703340e4460580060fdc631826b18a2052c02b80cd0006103c8b18c6484d709ac73345e7a6922032104c209023900e60c6817b192a38cc664400380724f44001450981ce26fa00bc231045208bc6858c931a59000e01c85b90b7a18ec001864b2a4d000e001801704d7037c06e88871a3e021c05381931a6d005e01c85e727b201e403585b90a1e09ac001803d1c76005c0bd818d1919005e4c9940b0de214249f086e50b7216ec222852f0a3232ec0098a510da615ec60a8c1b13421814301801694a3264c0c68c12936b06346504993831a3292369c6e50b7216ec36e8be917ce32bc5f68be50c021da43e28bea8bcf264c98e89932412179c001833902f626d22f3ca5104d600e432186f30b7218ec2df86dd0da61b1c63c85e706911b4e001817b00061b9413586dd0ede00e466d8cd70da6064c5c08ccd0d5e33242f3c0a70042179a528c993241126d60c98ccc932726d401c491b88aa13248da852a91bb13cc296488781be3202442c4af1571203e37986e506e51b4e66c8cdb0e82332a0f2c5bb1586264c46886091591000e01c8aef00061b4c4da81e48fb7221460746d38b7216f403c8a5084d71b4c01c4003800600e42dc85bd18ea5274135445b8b7216ec46e426b99ea246c670822d0066011c01e8cf108ae1f6c9e88cf308b63394a078bad01c2203c4089325196203dc89d808704d60d746718c1925f9203e070886d27a233cc2d084d10906122ca3c8c5088b71f6c6788047007a16fc2de880f01b63144043802d01ee257c3ed80470b7a16fc01e8cf1101e036c6288087005a03dc65893d119e60af407386e50de216ec12190f108b633bc1fc851909e62d32407c91b057a1f6c671804319ea33c422b8ce1045a00cc40787d9103a338c67a822d0b72143c1fc930e901f4f44679813517751f6e5118c8f0fb604ec5e447db808e00f46478cf10fb603846729409058221a4a0c880e90d30af437286f306f11f6ea3c8cf512363384116803319e2115c434917f110e1f6c436848327a2323c22b85b90b7633cc2d084e909a22ee429848698b7201144344bc9a7a233ca5d6cce719ea1b9436e851b0e821dbc5e4491b99ea2eb467386e50b7216fc36e93d119e61dbc3a08bc9123631e4ae08be118a233a40c18cc29793190c31d940f0d8e2e025d6d0bb19260cdc6748199191d2bbe0018aef19ed2e461a193de95df2bbc01c4a5194a21072577cc87136a4d52565cd231ad12946325863b276d264e2dd8acb158525766ae84a51aa921a62878cee8fd31ab431341238f561662042c0e9183d00ee0748a50800702c401c86430c961bc42dc85bb0006264c6618b8d19e203542aa8187030233a464793d119e6168422a895d09061fa425d8cef094a132443483bb024602140ac815b0e262bbc5e78bd117a6428c9b883d10b0e00ec5eb86610e0633023f4c0d5016216ec9d790ff0946132428988690e261fa24aeccf10162190c32585b90b7a107403c845b015e12ec677801312b92e36661818518a1264e01c89932a652b366b48d231abd2576252895c9327264c01c4a518b5647824dac07d27b1264e07494c527b125764ae8b910ad22e324aec5670afa2f5a3d0c5ad1abd151e0a292b6888b012407f8992800700e42dd8003088a4ebc87f85850389111622281c50b5a4f640359533132603fc65f44458c96190c05884bb0dca1bc42dc85bd02364f6421093d1088a45ac24185190b3e16b42a38d571abe035425284c910da1e846b2813509e614ac2bd8bcc800700e49e880b10072190c32585b90006143c25d400399e233cc22a89b5191e04ec4ae80d500721b9437885b90b764ebc67784a514a2264c07f8519196213cc5e48bcb0da633d4302800294a326d4511cc8f032e31424dac9b5007125766788cf30162190c3258049009a257465884bb239a33ba4dac0f90bcf4f6403e8112807300e467685e7007233b40bd8cd2807318ec3258497007226d464e86dd0fba0b142d6878c92bb1b943788049009a1462491c0472501179e4da8c9d032606446998c5f28aa46fc7194039944600e44da8c9d0c96)))) (q (q (ReplayFast.packedGroup 6 0x17e632385f888f71a3c43f409988f60262209c3eb15710c56110841282530c540944b9f86764992584c33b1ed50d2619d8348869f0cec1a7434b86760d2a38dc33b0e352b1619d93228db71b6c36e86df0db20cba50bc33b244527261848cfe938b0cec84a49c3a02a43324d5c6712b89269e237953a933719049154999a7b2435a4c7c779173d260e19d92ae92fb1c9cace496f8dfa4dca4b5c64b2715259e0258cfc92c32b14001493387fe5272497c33b288924961439100921b0f341e58a3691f34224a8d48f396d212bc59c48ad8d3619c423987830b16554424b840900064d64a2984bb21fe143c30880a7122d21f61f886a7252913ee1e989168957135c27d84ab10ca21f2430c3d10a7d214e33d90d88bb300dc0b3864708f247c2246c0372aae463a107c159161100764a2801d041e0134023859708f2072400f806b0aea176424b848d0ade2662246c48d0e2a107a40fc56d131d17662b9892e891b00740268047041e165c23c81c9093a49ac00d80190b9a2fa41e9816907e61b4c2aa420f891a083c00e858b0bb215cc4b5477b8e1e1e522ecc55d091b083c00e858b134e25bc2af898c883b25048e5932e841f00742c5820f134e158c4c6420f803a162c107841d0ab6155c4cc441d931615b44d5420f803a11bc023804d039212742c5896100ca006400f806b25e61e541dc90ad07a615bc4c588f50c6224920e4c6390c7e12ea00ec01d041e07244be420f841e00742cc847310e2123420e89c8891b019400d80190e1e19ec2e6877b2a7d107620e89ba841f00744dd820f139210762b6899a841f00744dd820f0ae625f2107c20f203e214a107c01d0b32019400d80190cde083c4be847310a654fc438877b122d083e00e81c98ae626ea00eca1703920074479856b11e907260e48a17003a15bc4b341d1834e06bc78c401d8b3211cc00e80650032007c035841f03d9072650b85d90d2200743bc804d0096007c023806b090612f4234841d039247ac7348e3918fe399443088650b3612341fb8447115a23a427881d12542464c216881f041d072625e8483009207247a4848f193e36320e4c4bd0906019c03281a3193e23e424781c91f9523e60338065039236aa47bc6d90dbe14622ecc01d142e17644c188530ae6258a429c599003e01ac239867b25e11deeaf0920b02d2450c85645d98ada25fa00ec01d0aea285a00ec01d0b7216643d0859a803b1664429801d11f223dc2cd922d009a012426c872f0a321d84605401d803a245c4ac401d942e214c499806700ca011c024877b138a176400e89c309823d3473781c903463f5a00ec01d00d2185c5e886cb050a07f22ecc85312661dec4e28599003a007c034806b0f9a19b42ec8bed17a11dee2cc8c0f12421dec4864c0f8cea1c540328019003a007c03583d3215a4efca9f841a8ef70f9c3bd88e52102499a429c5990b361cfc033804d009201ac26c854910a5302e48b86750e2a007400f806900d647740308bed883607f4148953e942f16642cd8a1713192fae1e88916942f1364026804929221cbc50b851897d3019400c90ac942f524450b8be90af225ba5f4c70f00ca007c035867b235211cc84785cd2a7e1d8424b920b00c1285e2bd89b694274d6425d4a0b806e097c7fe485bab96483c12286710d3611bcaa8849701d61024001915d22e20bea290c4b9096219521a6c33b0699147629084dd16d2147450b4521941e282c2908a1290af039442b47ed828e50dc98d4429806e44348b740bb81ce4884062846f057100363f6885b0176003421447d3805e033c3e9438d871a49425f3d5910b2d218e03c80770c5517963918689084e181c2f28863094d2d1e01b86e70ed2309c12392468fab0dbc94e83728e0b1c7c3928c228d9f1bec38387048807053c20145c987160cec18891ed069a0f3c87642a78cb21c8c2909386849f279c4f8868913c211a425f865d0faa27dc3bc9381241a27bc4748865113217243968be70d46273412782a7168e1b3c4f645c993e2278432e84bf0d1227dc90688e91132217c23489f30f9217244f686750e2a54a448b8be907a6027c4e54be993e2278432e84bf0d1227dc90688e911321ac42ff8469270227bc996824e8fab1f543dc857d13e91f564f5856b13c9093e4e689d5049e1df44f889e10cba12fc234868913ee0fcc90683e511d2350431b46cf8cba12fc23487110d122fa44fb8779270248344f788e911ca1cb45f3885f10ca22643ea86390c923114153952905b20b7431b809b13961b3c14f83d307722bec4fa4be98f7a1ed4b0889ea97cf1a2444c8865097e426a137c65f04960b74138409d813a0b841374be59dbe06246de411f81125372060c135023d026612e80c101312f5e3e286ca97a700dc040816f048a1daa5e8c66d0c2e4c225e7c37311520dd25e5cda1032e3a825e4cd87034635b25ddc2dd28952eb60d381af1e192d361918f8695df445c30a87310f764afc8d94ac986220de249bd17d07ad01ce0399033064a3b42496c24b03ce0f1c13a48a386764dfa406c8a311da581a1ccc30707310af6337870f0f7e1e3a039c31f057901c634b922e80db1a1c359403d8cde203201bc06d125a00dc01e849880df1a1c32d86cc80db01cc2bc806f00e201b449b4ac38082479255cd2c1062245a410d873b20fd297e2da8c0a94a3) (q (ReplayFast.packedGroup 6 0x35b66b38d6d034e06946f440d781ae3d246b949f9898a13044fc4e7b9cf6388a7a4c0db01aa35ba6b9cdab019e388a06bc0d701be03446b94ec59eca38a40d48f1e95271cc45494e7b83a23f0a540c13d026239ea2f1c5e31501390e58c88d51c8530a63038c289d033b142d28ea09cff168c8134dd39cfe374c6e54c73847a090c1a6424f849e278a569cadf15a631cc56b47038b4a40a2327cfa51d8e05d47b6463d8c7a193c24e4431a3761c0c21846058c0a28ea6f0ceab1d02068c6f04ed1826e3b4273acdcd1d0e068c73a4f45897e2ca2789c0d31c453c1e224905e9e03068c7834efb8b4a168c8314ee5807e37e2090c0f30241237602088dc9ce73d3c0d18e729da304ec0978f1a9d0704c409f8e829cff068c0d38e7e9bff06946ff4ecf8346069c7a24e7194860b74536437d86fa04aa6e9c1a51bb50aa615482ad1ba5047607a811c9cd319c48c14e678cf21c448494e65806a48c2377c6ef0dc60dca71dc7810c8a18f43bf87cb0f9a1d843634e398f024be270dc7ab0f950cd619d83350ded382e7058e1b0462088c8014e1b9c163fec113900c9c170894119822f1ffd38168028223201d37d632a855329dd37960a481ee9b8308cca9640ab845602aa27bc12f09ee2e72644c31119112336491818f1199363639c85189b0f071ca23923b00564efa6a2ce1b1eae06a4788418382fe060c6bc49239a8a248a6b6cf011eb2068c7054d679ace06b40d081ab1bd5359e4df819f033a37d2004c2ab001135960bb81751b09355e4e981bd154535563da870f2aea1e3433e83028f2307143da872b0e1e1e343c886390cfa51242d5876d071635526a7cd4f091612146e04d5587da0f5a6a7d055091e37126a6ce45094a40926a5cde7094a3bba253c22b045e3faa233c467094d35260cd8db09a8f06047584d43867616ec39d9326985b30b48994d4187a644da699c2510b7219e432a4d2d867655ca694c6a314b5348e07c92d49a4304cc0798321021d347e11e82850605347609d813f02823a8a689c6450c9e12ea3f3c64b0c8612ea215c44707ee1294a12842b10a21f9a144c1d32212012c23185d521da0a2461694609a234d6c9d44d0d82a61502684c33b24b533f641492b4977f38147a981a31df52ed6933908318092bfe9738cfc91831c9c8504879884e230443c911a956b3f2c2478daa94ff18ec3c649db82c2276a52acbbf14fe295455a87df176914c622a853093b32bfc9d889d895ff05640ad8afe9a0b0124025836e9a07012c11d808099ff06f44014cfdaa3e26c4904872d2be533ee387879099db3db47bf86af1f05338e7728323206d2fc619d830b07a22fc21ccc3bd07312a4e19d838b0ed5299623e8bde92031f0c9d948c986120e2c1a6484f8c024a9a421c0f902d5209637e88551122171c3a281df06f60d223fdc24b10491fae351825b07d6086c96084132322023c16b468d8e5625e48bc95010ed518de1208247069917f605f82ef2b0d171634686871525121e129884e85c74c8424386b70bf909a639e873b21fd038e2aa80fd0229000613480d304520ab4171800101c5130e0768285271d0a9e072942a84cf182432c86fd0b6a240447f87fb0d121fac53b87790e3e0a9c535846d2b0623a498088431136226431b81410b8a171c6f2806d08a208a413384c324390a9e53387eb14ee0a9c2bf88c914d11fae15385830fd629aa3fdc2a714ca1fec2c48a768ff72994153860914ce1fec2c28a68854f29b46718a652a060a9c4598a7720de2502671ca6709ba1fac9808a6b0b1e29da153ca6d054e29a43f5858d14d51fae2b18a668c0b2c6c16e8a628bb3096c96083eb0c0a1762104c7c1245902e62dc87110ded003e33c930880170c241a440098446003c3f580b90012002c1044ce1829e522266dc23d0691184e396861319b31c443b54a0f96d212bc5074cd7846a548266ac77f0d2e19bc32a4cd385ba533a665c471080d331e05680af00424ab2660c74b080524fe495893f0ade24d24aac72b0ed925460448168925724ac2bd8934925725544a8893527de15e44954cbf99320d3265ecc73227a483265cd1052979172e33091bb1ace172a659c7a32a3d172e01980350e06172a08ec1ab02660474a4190ce995f19d43c6876323b932b607c8168806f00dc9704ca7806e46125efc03717bd07be01b81ee994b00dc8484c9d806e4a2a649c0372ac5323e01b9510991b00dc9864695806e1a52645c0372a39322601b953c863300dc18c4c87806e4e9221bc037086d320601b940091b300dc46c4c7f806e49d263ec037202505be01b816e906f00dc41b4c7b806e38ea638c037274d31b601b939e98d700dc97a4c65806e4a2226dc03709b51e9601b87a498c300dc8ff4c5f806e451262ec03723c5315601b91da989700dc8e14c47806e32ca622c03720d5310e01b90b2987b00dc8364c37806e4592618c037229d30b601b914a985700dc89d4c23806e434a60dc037217d00b601b802c810300dc0404c198f0a1e0c0b648dd826a237260ac3a307b5304e3c09578981f137c26c84428f1f508c3c74c0ba33206bc0d38f1e823b04cc08e4bed826a13cc252891a93930cec4e44be989e231f255cc73b248521161f188448ff71a1c3fd49a78d36269a4cdc6511335282e04a8a0a90ff1bb4201468f8f0a496224fc3e9093d) (ReplayFast.packedGroup 6 0x3163568781174650d406480c50aaa0c64645802504ba1bd41ee868129ee0b3c1a585dc924716a484f82ff0f6a47843ab87a30f561e047fe946318a1203e0c98ff88f53061c0cd8d8e89f3064c0c88db889832f2c0c8818d1af510a67d18fba868f53043578ab2849f0e8c1ee405186120d2a000c24f1ac201443c087bd00023384660864b1fbd00066b08051068e0002084c6f30de204221a3c6a50eae1d843c0846f262a01ce2378fdf27a2143c5094001901e1eac3568d6100a21d943a587570f7a4cec94b87a709f24b9426080a523c21ed43b087810be610a4aa294f9124637941a39335052a50244df807318923e8c00044f9814a51448e084f90c9a438499882d7223913e633f87811d9a040c9e08c2c885302948f0929726763b74a0e86ad0cfe1e0427c933d04fa4474a4384290be749ec66144f99a0e13e4798857183023d7a27cc0a30f0249ec0de8ff5052a13e42388c7d069513e610081d7052a00ac01384f90ded13066b080510f7a4a5c3ab874b0eca1d8405187810b72399c0078417092607cc98a802d0f524432028c051049f16a417f40518f5635843de909f00a247840a7931d0f6a093c2c793710aca51e44df424f8f7a427c028814f0f5635848f0931d0d5a4dc41279307137d0d1e13e828f0be506560ca8b152b7e2c3a0cac19516d615dc59c41958ad615c45a140518f7a427c99d87650ec23584407878123c24c44a3c80a9011a01442dd869f2a8a514c14a8de5051e3fd43d589be80a335843de909f01520094af6808d28f24c448f086ad0eca203c3c087ab0f4e12ec0ca805102923fa20cac34b068e1bcc14a40519ac21ef484f80a9011a51e401295ed0f4e12ec3d5876129ee399c011931123c24cec3ab8765101e1e0402884c10329281e4fc8ab1097e281a6b0c80f0b520bfc3b28d610de64bec1a58dbb829e427c8f0931d18b135862d482ff0f0233042d4880f213e478474c480f9ac2203c9e886e50b521eac84f82ff0eca36eca5892e69b770a44009864b0de636ec7ffc0891f25203e6b0801327a2192c31d880f28a2126c7fe480f9ac216a417f87650f56203a7fed18f058935862d48d609bd301046f44e0d80fe38327fdc07900ea15127e5c4650c56383603d85449ae74cac96185449ac30bfc3ab88cd0f560bfc3da874b0eca2f62628c9bf1c1930ee1468d60924748e46b948cd82923f2a039c3471aae312461d8072832b51e4356837d1fd1060e4668923030606547434c4993aa0f144fa426d93aa06f456d421384da31441098c4902ea31327fcc19102f63652552c609154931ae0cb8daa85270a4c13f81d318d5316662c8cc399d2061c6614ff5868e274c68383208acb27844f4856513e93fce55e87e69fdf06346e94d81832236027f4c9bf049d3f961de83cb15c93f7e05180a503d9341e6838edc9b770d346dd4c3b9aae474419083cb0d5e30ea6ddd3a107b52f669b5881b07b52eae13e828f0ca92e3e5c78bd9171e12fc5d54daf9b5e06440c98dba9b5f36bc0cd8fba9f971e04095873726b53e4e0f680a89dbb3e4c0c9818d1db93e8e7cd86af1f6d3e4e7dd81991d5d3e3e31f92709db318e4ac44e999db23a640cc819b1af13b660c9818d032235f274ccda5032e3a925d7c6090c0e2eba559cab3031a05ec74c4ab39e6206047b14a8195022aca766c7810206565275cc45d088133be13f92608857000c1fc8c7519e233bc2158c509b3719fc24e4d83831a06446c14d6d86120d3269bc6af1b35341e35794c099c7065c6d74c91862610a2620c6590dfa4aac9cd4a6f84ce29ba205c687081530ee7f2900906463b0240dc3ed259117866718ff8852b0a542f043258c7e206a000cf311f463e4c6b68fbb1c4e0c940004a51a3b22cc218fca511d3a3a8c18f8ea486430c847668ed906463fca4a1c9431d552d367508b4d1f310c867668321063e3ae2039c0731fe930d661d8c411869250e7d583231f1d13062dd8c910982341c69b8d2b12863572766cfef1d9a0c948174e37808a010c01f8e369e8308f4a4f82fc9dcb0a1417e4eb3834a068c72e4de9808a3b925b7c22f04523aca559cde91cee04cc7514ab193f227fa260c6ad1566130455849ad935a2dbc5b94f038d5a16ec311940e9397273416e89ca9adb3f1c3578fc2945f13042628b0c945b389c6b68f1c945728bc5168607145535b60d78fc6985739dc75381af1b9d26fe6b689be945f182451746638c82198a084c109185526b630489ac9c8706ac7ab4e0d8d5a093a6f6c0411bd9359e70681a31e0507466fd81d11e81037606e8e42937f26fc6b38e03035e3be2798cf311d553c4e7898e42950304dc5404faf873e1bda7c4c229045e3e22789c0e11e253e2e11582331fd13cc675086af1d5d3c967cc86af1f5d250e18f8aa50c022a9a2e1c0330b86114c4a14ded808600fc6f64eed845608cc7c94deb808237aa774c44f08ae112477494271dd93c8e7928f23064a3cc2528ca5106420c8c7c54f6b81aa037c6e74f2586420c8c7924e499c9206946f84f4f9c8a3db40d48f2e9ceb3e9472281a31e5d302e6058e631f92068c7a342598c82096412892829b97372c73a4deb807e37aa7a4c22d044e3f7a443cd1d110d3c2678481a51eed30a66148b689bd304e409b812f1e1d372e6f4819f033a372a6f4ce770352373a6b9d0df2a89))) (q (ReplayFast.packedGroup 6 0x25ae33f90db02d92336467821c8f5f39cc7ee442b862e16ac0009472862f0bfc039c30300e6160c0b68303062e022403985830e561e043d7875f08560974a5947af86065144395881a8d4b064c76f468d83323ef2215c001060601cc2c1831725da4aec162431780e60c5c00086392bba4cdc6aa431780e60c0c2c18d47289101ce1818317213e14bc18b83030e5601cc3ad87810d5a11942a08c770206427c99d800108561ec4044895129c605aa215c0890eb61d9c39587812b1e1ecc34685510aa618e432486a701724474454829b0baa3e4a18bc07308ca0004686947283df0c5c0164073a13e4cec3d78ca1060610ac04481c50e5600043c0825d00e615440f787110d4a1ec446680891f2653d49e748cda8e214ba352c6ad0f661a9c1808509956606346b041efa52e1dac081919502aa00b48e9854080e7427c99d87af194210ac395830300021e042ca958f0d4a07bc38880730a5d07be352872b0f021dac2848155235e07bca0484ba915302241d381688f5f0c0c3d7842b838a3a645ef8303074607144b585510b1e427c8e0842b0e1e0cec60a442ba13e4cec39580010f021dac0aa854103de48e446685bf0c762b3445495dd07ba09949eb842a92d72f7c93183028a131dac4b5815503de12ec2848173159a040a6a3c3ed02d92f7e0e2872b00021ab43d986a72676427c1808ab3032237223d7d09f26210c0e1818d4717be1ebc3c0825d08052f7e5ef8d47029e16ac2c483031e1a3c4c98393fd09313c4e9b889bf0d5a00048bc8fcb029e15149048461250a28ac7c1817b1fb93c363c0872b2892190c2014f018332284c0c08f569a8f2f7c2d580010213351c084817b1d353bde24c867b245a1274238841e9d2b160cafb4d0782ea062c7ba4ca188e649b2628c67f050619525efc001119e427c8f082ff0e564cec00087810d5a0c046838bdf0c36100c6284bdf80020bfc1818d1b1942502402c8e950f620c0c23982ff0e56000499d86ad213e0c0468387810806478494b908f0dbe2f7c50294c1139619fc6214e9580b2427c356933b06020bfc3958303211e1b7c37a8bdf06e5328617f830327460c0c02c908f093254fc26f846124b931d6a2990ac98a32acc6768c5102ea32824dcc67f2bba0162389c71313710ca61948c74807300e46724e6799ee05ec66e4d77831a05ec0c88d769a8f0634084cd471ec9021e0239359010e04226cac19703323652708c17d02fe36f20c4c1891b39037606e8f129bf70c8c27b400981a60022670cce11bf6067c7804dfb9c2206746fd4e279e8a2c526b3ce271ec606a478e432f8ed6441419748cda8ea1daa181c8cd00021ab473390a50f2633ec33e8e0d1ff60c0c6b34e679aaa0bfc39587811e1a463c201858f213e3bdc46680011d3215c4a3c80a9015e399c5038e9504ae023414787b10ca93c3600088cd05fe33ec1624ef78b5649a2737ce6f1efe06a47a64dab9b56066c7db4ec5956605ec6764bd381d62f4a70fcde51eca3c7c0d58fc89b9336d46e486af1b8937966f28f7b034a3c2a6f2c1a1246d35866b08ec6919b23346f286ad00023fec706933e9bef12c48bd4de5919a0bfc2c182c5119a00049168d6780021ab470692a919da0bfc2d5817b1565358677b86af1de52f660cf8e62931327944fa856113d1233646680010e5626243c086ad1ac21cac3c08403114a0ce45ec4d61abba18ec2014989919a26242c1872b00021e040a790fb0c7657741624989919a1cac00087812676341c20148cd800226242c185890b56358438795dd0c7623344fd4cc39c3e359c0cf819d1bed27ee6f289fb0ae3330c2b88eaa93f727ec2bc89fd8ac627f26dcc28b29a528167628db91c2a068c78549fb940a12fc4fd4d61931235562c182c493130004356933b213e4cfc84f872b000226242c7933b17461c3caee922d17be19f46b04d078d5a16ec2dc94fd15992f7e000944302922334a3484651599262684f933b0e56341c6aa80010b2a427c99d92970d5a1e04181830105160a14146827b22b21a9c64589890ea6153c5ef4e958f6626fc323814920e1399e00083471cce1d6c4664d0780021654934918f032a1c3caee88cd0c7e155437a84df28fe0004aee86391cce48b433e86ad26763a542328767094243b41a68d069d2b00046284e67940e3796a3993071b9606347624dbb8c8e15526dcc19f033a38025dfcbbf1b72067c0ce8dee9b73385c0d48f0c9af7039c5e94d618bba341e95883d68bbb0e2c2ee4ce19e32388c0d48f5e8c4f1ab41ef83dd2a462c2418585bb0c4d328676386af1ded305e60b8ca0998706340bd8e948c4f2b3431b862698a333b455981751de52f6695883da97970ecc1ee4ab3a17a3e920fdc1fb11912ac60d281a71be5284e0c6819302f63a3a198c3312479248e2f8837490830f7c1da45578ada155c5af4001800216242c7884100b1232e465819303363682465cf9b032236ca420c7b50f720bfa004c13300111776464830910e909769e888c6818b126401284751081000606294330b520bfc3da80c500021d943d187ab213e514417f91e10a5e2f6474c40c58b520bfc3ab87650f461eac06287810b2a423c8c786f528c60dca062c0010b52427c356933b06060bfc3da87570eca1d8494b87a70f561e040578923018a053c9738cc102260c3c32688cb1b75) (q (ReplayFast.packedGroup 6 0x2e5c66081ab035a3802660ce15035e3c2a5cbce631e8e06a47bd49cd96d212bc5cb470b93aa274c4fb89ef0e16273245fc8151c42214678b81a91eb9205640a8e0f03463c1240ac19f033a37e23ebc8bf001a1ff2216c0450fae018c40a8851085932be11682331c160d447f1442d87ee4ccc21641718b1a1f3201dc6ad02e200ec5668527000610244638a7f1746463c9889433195b0714a394c8b9b8a065c7794c87993251ca313c0ff25a9142626c908e82e7365c24c403b807605c40e28173029e4c749a38ec482e705cc284819482431fdc0904509838a00ec0b88c8682e700ec0b881c519161e0c26c908f08e6140c0b984650a1105ce0e28c870c4e366c7ef81730e3617442844c8b807605c40e28059190f1ab491695050a1105c60b8803b0d5a1f4400981c50b7616e4311946504ba3c0c0578c67935a319a0b8c17100761ab42c687ce868f32341b94171868e05c4232803b0d5a4d1ca82807b00ce18ac4abc69f0f021cd42019465038a1ab470687d10f16255c6b99389202a321a4abd45329be314485a84930bbd0d1e01d895682e300ec4ab87810e6a100ca3281c50d5a38343e88d6502e20d1a4dac6af1369321e26d8f00910f08dc8a04661826e221a218c661086102ae09c80aa99031c3c6574bad8cbe334a50cc08f19591f4e01f87d28bd31ca42f44a13825e4d424fdc0e91a5922a608288a8824304bc090481b8e6e206a4dcc22f1f1521fe09b8e82906f16ec66a461d8dce21fa0fcc61d03f11e9634592788a0f0eac3d244078e2a2862197c3eb190103c638080f086571e0c64541db82ce321a0e4c785106d03be7208bad1bde069470b403b80761d9c3b28acd01de1d7c39781c90f0613640e281db02e6423c0ca41db8ece1d943af8acd0f060cbca3941c980b203be397803b0ebe1d9453f877f09fa1bdc195939d0e6500ee397803b286603bc3c1918f080503be397803b01de01643bf8a7f080503be0e286ad01de1f342c681c500b203be01d8e3b0e5e100c35687b5198214e47399433142500ee077872f09fa076c0e48783080e141c0ca803b04ba05cc3ad85088a0f1c3c53f8172880f423c2aa863f2bba06520e4c1db09fa03bc39781c9261638ac02c41c981de140428281db00b200ec68d95dd28f207244fd41db8d5a076c3e6858d00b1076e71d86ad1c1a14e473984fd01de00ec397834702e6097400992ec82e71bdc08188a881df03bc283819481df05cc2c584d90f061cbc29c85370d5a1c3c78689b90b1a29fcaee915b1b2e48b4715801d020637d431c863f0a02141420381db038a03ba0edd1c1011e01dc01681db094103beaee86410c7203bc68182d107e60dba786c70f02e613643c18555231e11fc23e858d003a32920b9c50702e62e8a780cdf502d905ce780870f1372577453f877f0e5e13f428081c91e1a040c6fa81729e1b26e4aee8f010a020724a4281089e031cbc4dc95dd0c721c3c53f877f0a0e14142cc90f90f221ecc1cf816d13f526e629c8e73038a35922e9d42907bd141e39785370d5a141c26c953f0b1a19ec33f85d28a0f071439785370d5a141c23794f11b36164427e867b0ba71f3431345078a0e126431e825d0e5e14dc78089b90c4e0f7c37a85d306993c0631e8537018a097439786ad1c1a52cc6b945079a361ed42cc449f8a0e127c1f18ae69bff28b47678dfe98a3514c628480d87ce20341cd4eab87aa3f02660ceab198209746634c678322319a53fc6dd14fd3aae3bf84029427284ca0745f785a617dc3ea4e738ec24d1a728c3a30d4938f6a328f929c571dfc8ad95dd0c764d7a713c30907ad2e562ae85730ade2e52706c7890eae1f426fac785251d37566c481971ced36be6b781971b9d36ae6ea8e3d064638aa0b8c77f0206022429783d302e1314662890ac9b533b9c0c08f7a9b2f48b42308ef72a8536566b081971b9122d645a85c69b073e247c3822b1f312ebe61a857d158f2ebc5634d81a60e5024a3c8fc108de539a69bd131226a01b255ad47923de3f02215c42b1569284e0bd81911426365a177cf251f550bb617782ed010133063bf801319821f3a509cd371b21232e4658f011426061c74348cb9e02284c75244f989f2232c3578dae999f064c0bd8cce9af311bc0e4849689f313e46d54a2f945e389a6bbd1011d3131ee63d8cf49ae735dc6b98d8f032e3a1a6b9c185030235e2635cd7318d63aaa6b2c4c114ae1abc6b28d73831a36026b2c4c114ae1abc6358f30868f0d1c2b841f983f2003a6acc6590cbe29126aac1811b29351e01181d91a612f260ef826e976706445e44ac7958e2eca696d3f3269934366e4818519d9338e232911299b31b841ba46a587ba0f6c148834c8d1b1a343528eb08d1b063434640e181aa03847224be59ac206046764ab3804a107a52bcd8319c63aba4b5c0d901b640a249bcbe51f7906266ac8d6503123a6a399c93707b5174e69683ff06074f3c9898cd880030004a1983028857122c2428da887df0f041e28a4c862f39440d18f3a80e7295c7de40018d5a00041818073062e10ac7fd8ab30a5e3f2c8bc82ff0b06498c34f8e0d2552119457e896b0ba605b41f7931e8ba719e4399869f0f020a042e983ed1be92f7e3d686f6862f0c5c2d58583060610ac03980010d5a05b428483efabc20fbc6b94ab3860610ac0398ffb2621) (ReplayFast.packedGroup 6 0x226ca989122921b16d43be830729aa41ea483d03d0e1e23ca47ec5970cce23f445288f48ad7158c5a245598ab215ac59b4525a5de2cd42928b50920b4bdc1e08a3692072a742b58a9890eb4814184838b25321cc443a48fd91fa1f3c89b88f491fb1dec33d88f58ade15cc58748a5915a166a422c1a31cd91f4e1e58aa28ccf156c5b5857b16710e4e333841087230e4c1c843ef921a29341e38aac879b0fbc51c83cd15c914e629c85a30b4a410a3cbcf3d0346394a362c2530059182e82785a31f911776a928731295a46e22e9c0f92b2909f680895510c9209f4a4a456da0ca3f6c2d08fd68ab715d42b78b428aaf1e0c8bb43bb87761f4a01dc61f007514e67dc85a11f6d14de3399166893718fc32386c885b3029416c4223846208a41118fe085530aa475e82ab1bb5123e001848f090a318a1fec31107fa0dca215c69929290ff60aa81eb102e308c56442e3a4a6074c17143319dfa381c0d18f548607119436342f5829e556a16cc6710c1506560ca800f007a10aa160cb3916d615dc58a419585b21bcc3978059231e065400c801b02d20e8c680419585b201648c794330a6e4f64379848d05ea1d9435282c103290bd629b853905ea016416c848d0aae0f2217ac00f16ce0b6402c800f0b1a1f340e293e319ed0b6616c803d05e90b6616c83030a7214dc17a8331128a12da198c3fd0b1a0cc429b853906060b6417a83dd07720bc414284b7120e2f444db8921137647144d743fd85b2003c1fe803d16cd0ff616c8b3905b22d5c16c88fc85eb156c16cc2f5007a0bd416c83030a721cbc29b805909b22c241fe858d00390ff625b83de85eb0b6417a870f2b320ff21ecc7b5235d0bd616c878506061cbc02c82f50516100c9b4858d0f9a51ca198c72f09b22c241ef42f58ba60b6618182d90a7214dc1dc82f5093616342c883d906620bc425b89210ade23d44c5897f108a2412198c7810e1e43e4397850506622f443c084030bba0f5a24dc49b05e90f6617a83db00b2136445142f587b200f41ec83030a7214dc1dc84c507ba0bc42b642f385e60bd4040456d850a12dc5e889591242240c8e289488aaf0f7425bc2f705f202021ecc00f0ade2cfa181c72f06061e041ec84b70d321eec4bc858d073e13f487c935f0e1e155a1ecc303096e1a643dd83d90cde1b221ecc30307b212da2adc00f16cd155e3628ba2896f0c0c24dc58d07f90f6634c87bb0d9213f433988a307b110b61f8936a86070c0c59c8557096e1cbc38784d9211210b425b85570cde162c3df83030772126c4f28ad5164633fc533455786062ce42ba8b4289371a743644303885a00f4abf81950f2e10b425b8557114a156c2b684b70e5e136458483df04aa1e0c20181c508e610b4abe88a50ce22cc455691d114ea043405b83e91d4e373c1cf8d97260e032c9b7875709360a7401283028ab715b41dc8ae5166247441ee88032abe29d22abc56d13e912de21684b7007a156a25bc42d007a155c25b48fd8ac22daa2adcb371686156c59c48a5a41e1d84312c6712ac9182e93f86c887230e4404044c596da11862b78b44885b003c215cb3f0ade2d9a1fec00f04d750f459f4173860e566a0b8c023216d050e50084bd141100ee30b90eb006d003e356803b001e16ec2dc800308124da40a18ce3118e36e40b88cf508562b1a0b8c5b90b76319a0a1c03b001e14dc29c8173041636e4356801305fa16e42dd915726d2570427881710eca050c3058ff28287000c20485b90b7616f421e826b171e050c0bd93d7263a0c660c88c4c84d7000c20493cd006a35746958c6319e2354c119813d091e09ac2164173801e05cc669820b800610244634173801e000c204803b2b821ab43e68173114a20ac16041738b7216ec35687cd1abe05c42628ca282e3357c00184090dca16e42dd86dd0d5a14dc29c8c2922ae3fcc1058b8e801f05cc2c8817100761ab49b4800f0f9e34b414583d505db4b9ca39400f82e6162c01d936902e21dfc397870f0806003c6dc84fd063105ce176858d0a0605c43bf803b0d5a100c9b481731b720ff469683d302da35ca1fec03b02e636e40b8850305da4da43bf84030b1a13f438783199e0235ca0b9c6ad007605c4176858d0efe19ec47e8a8902e64d1424e84991c1a1ed43d583fd1a5a259c9e7895729410bb60b8877f00761ab4176828d05160a1418c93690a06100c635431982e6127424c8e0d0f9e1d841fe846100c10bb601d81710efe140c35686251a5a14dc17e870f21f213f42cc801d05da347c18c8e2685db544c1764d1f9bea389a198c23d06610b0e16183f298d728bc635400f8a7214dc0b8803b0cf6346c7398d1f05160a140078cd49a3f14e40b88d1b1ce619ec39785370efe00ec3568def225a08f499e8d1f066203140328d7b03ea136c05c4d7b8d5a00ec0b885391a3639cc3bf85370cf637bc896933d266e35ec1eb825b27920fac7a04def99aa4f1c5448025279e53426bdcee505fa003c1458cd4857347d415c42ed873e0bb41eb4cd599aa1272614c0471af5131661484c5158d365e1c38faf07b505c6356805902e200ec02c84d91b2e0a2c3c193690a06100ca394d9780761ab41ef83dd1a5a1cbc58448fd8d4e23f499b4d2d8c4a51948cb854899ab11c4a864cd38b1a2e8a15bc2b705861952660c70f0a910bb617683f2972f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8e36586c908be1a5c21e4ed3a6ea3e426dbced3032e36da7eecfdd033606646c24d079a0e061c0cc8e9a9fc309549254fdd9b7a065c76f4d079eea060476f417f9a0e05fc7b24fdb82f23a6a561c13315850ca61948ce49fb33b1c0c68fa49fab06047014fc38dbe1bb437386f12a3d3eee3978c270a31265632089949f6f3b0c80583231fcd3e562d085a51f5908b6119822d1fd93e462f889849f0f19bc3ca45c3845a170a7c2c06709b512b6904811700ea12b2240c493090135ae0c8818d1ad53d568b093049e53338c9148d3121ca1a5ca9047d58e7a1f526a9c7852aa521fe43f8d5284433e147ca82211f0d365e3258d9696af0a0c14b86549247248caf34245851620ac12295d4901f3a649fd87a9901e1ea45ab4f219eb206047534ed18cfa19ec9764dfb9bf63d542d089429d2706340bd8e929cf300c40198e9c9cef0224a3290ac9aa73b446a981351ced19863a0953688a719847db906308a6414268ec5d70e35204635784d084ef09dc2f888628cc311547dd44c98cc234747e140438992532443680430082001c4088f211cf207a47944dfb9d5a3e446fd8f1a9c6b38d47dc4a01827e28027e5c45523493f0e7d68139027a3ab27ddc44f08ae415a7dbc45108b2414a7d7d33d110e0772764caa3077a2b6a71ad56f1ee5351e287851883a7074c6a34c239362482497393d32a3d2a1e7d3818d1d9128be5b484af150d22164428b68897b12f4517414d808600fc71a411183d6428c0a6811118453e8e0a5945e95d30bfc206439987322ba2682c06900ce0e546824ef180f202a25c9c5730ade2e4a0bec17d1f012e86778818d1fa529e66d681971d590e665d0839914f1229e45386d92ae93e862b78a9c9f3f15bc5874f9ba7f6045c270908e9f332ccc2138b7e9f1715bc59a4905a5ee241454b4f89a7da2d6a7bfc57316413d562ae8aa09ea719b48de4f4d9fca2a5c1e28aac916b196445a454d9e9a2e2a26bc4d70a993a8eaf78b589b4715e459b4da185ba299a23ad23b092e11d48748079215936466d0819102f636426d0cf53030a36826c9cda3032205ec6c94da39b463d52746cea3031a05ec7464ea39eaa06047514ebf9f32063475f4ecb9d9606347d44da3830a368a611c37906e6205c6114f77a7f63a627afcd73074635fa21fc02b087d05be29d816e9eaf491405c4f4d87962aba7a3d52f11913d16338849c9e830bc434e95689e6f29bc5384f3185ba29a2537ca6f14e509ce32f82dd049609ca792cf13166d254e3378952988318246204f1f8af228f278ec7c11c831c3c7204f17967e158c5ad4f138ace2c3a786cf031e1315e4782c567166d3c0eae18b0e9dfb1c9c5a84efb9f7a36f40bb8f7487230cec1c84c399b7e065c7734c35986a30e2772c6071a6d3b5e2bd857d161d0e461c8876c89ef043427b450b89aa142a57dd03b0b5a05ec7d9450b8efa0c1c386850a8df71bec9c98afa9d7b1cc494d840323d93a1e10d92ea813b077c04e4e838d42533273fc6e90ed939ce18893a09907035483b8c829cbf08e41bc4c718c124a9a369c6d318e127261c583d5139139063998cfa97eb12bc5fa4e3b8e5a1c449c14e2b811a125a714c7d5043a446418483789c4f096caa441e3829e078a0aac15524ad388634e82f12929385e76f8fbd02ea3dd23b9c7731f49384e01080a929f5383e7388b669c1b1c3c703c3d3207928be5178b6695cb2b946de4e01a522327a186c3db07ba0c340f8834c9bfb03ac14380149bf3327c5324df38622449a1f2cadb16da0f945364def8c7e191c3614ddb9b2e15526e1c4a5214d26e64dc8caf1fe208a48064da5a48210426cbc7830c7e191c23994de9af734141a34d5390fe3b447564d49844a08bc80044bd945e2cb425e8b1a835b06b4753427788be09dc6814caf846232ba665cc710aa9230e4d68b7111862e02633c23f06dd27e66828373068e1bd46654321863e169c1904245848a1dba0d6cdcf035a3a1a0a1c9f9028506ae6338f611f8a06ac78d4d338dba1b943b741d583aa513a631cc631f8a318c7b081ad1c4934b631f86470d8d34ae166834500960caa68fc66f0f253406398892099b31cc466c876c91fb118c68148c591fa231267fc2b707e533c63ae87510ded338e32086490d8d334e7b28e29035a3f22635c19f033a37ca633d2771e11318e6318f77033e397a631c1a1034e384a626c07915f9286e5138569143530a6079896c971f182450b4b579b4a06147ab4ae583223ef2460c6871181235e46b84e709d23b5a526c4ed1de928260cc8eac940304d40a08f0e937704f40988f36936f1aa416949af832635224c5c67b2a7d18be36c862e92cf39fc4b38f9e83eb173c0fa94a492ff1aa469949798332064c79849678b423e824abc7550e921bda4a4c0792b8d251639887d48e131c242d085a31f851136226905a92430cec993490d9b8616946d649079df63f542d08fd891fb06940d38dfc913f04cc78d4875ab9a4f1a41ac69d06551c2682685a51f89199e44f808925f5103633388fd081a2d5c59c94910ef619ec2af8b148a9b1a1c41a854c881b23f4333840d187a241c48b8b3929221dec33d88750e11103647e8667122e241c479877b057a19ec2064709a7f64bb474c440d96922b6c5b68b6716c62ce458a8a4309aa1c9c3438709081a2434551879911d2) (ReplayFast.packedGroup 6 0x52a45144477a7f651ca1c9cb6908ee27fc5138393145115f64ff857d144d0e4e34983928cc306946bf81a7035e375223bca7b0afa2a42154c2ad034b35ac6d740fb81f606941eb82a9045b071425688ca834b03ec1eb873282533ce40d28e431e2103ee15481c5025208b407d80131e9a333467489d904da06f43d840fb88ee428c330877f0cfa1ce440780fb0f9e1eac3d387a328a604445c940fb901e1ce4330867d0efe11dc11687b71fe2165c2cc94532412045c03e8075005203ec054901108de4d5c4cd92f32185203e330867d02521e4a3a3c0230032008412b8c9c8cc311dc851822d02520aa40e28f4d0e7219843c093590e8e386c4df8a1a8f6305844f447478e720aa4094822d08ee428c7a686610f024d640e28fe88cc307143e585970b3234fc7de8f751e7e13c425193591d6e395a116c129038a11dc8519209022e4b9c4d8807d00f604b401387470b72000c009805707862bf410080351e9a32ec69a8d3b196e34e4693882d09e608b4330474788ee045c270920900ea0aa46ed873982521cce154870b838a1ea2257c9bf0a3911de09482a908730714465421991de44fa0bac6730d324f6ca6f4129870e0f6c00984af0f121cccad087330e160f6c25787890cfa004c1c382a9038a35cc14582910506360410c87ab0f461e9caba859116ae514c3d885710bbe10e409480490a1a1fb437b8c91097904a60e28571137e283c0a1847102ea205ca2681291a0a241c0169477142105d6a608175144110e61c381c5055235cca29915128ca1d1c28089f929bd086633e80130f9e16647f88e01202214dca29922929be11dc03c807728ca26642ef86290e72457c10c935b18fd08668af84390432136a399c70b07b612bc3c48013070e165c65987328f632d5ca2984808e670e1c1ed80130cfa12bc3d381c5055235cca298b570f461eac38587890b2a363423b807503d652046bd470b87b612bc3c48013070e0aa40e2870b0f9e16343d187a70b1e547c6b98d8d0ae2029425e470b87b612bc3c48013070e0aa43db870b2a3e1b9c2aa84791f591c2e1ed84af0f6e1d4c3c48013070e0aa40e28d730506155c747801d0b3611fc2a78ca48d4f05844ee44af87b619f415481c50e6648b436f84af0e16428c9739209022e01f4a838029083e1a9ca7d8fbf0ada27645b48ced17e91c2e15481c5021112be1ed82a9038a12bca7d46a780ea400c84794350ada283c4e685e19986121467044af8cfa0a2c2578ff1292912be24d900285530aa425787cf0f561782154c2a907ae05b42a994f5038a1a9c3378795101e4bb4297807925e51a9e2578e1b0f9617863d193fb05520f5c0e28e9912a214bc07f810529c912be15483d7073307141a3d3fb0d190aa69fd816d0aa6071415483470d1a1f3c3e8858d0f561e9c17f8a5b1daa28242928ec8868f05b40e282a91d32254407f801b0112154c2a894f518320e642578013122e40f43db86d10db20fcc2f0840d1a8e3e4c0f583468bc31edc1f986d912a2041407f915106e512be1cc816d038a0aa474c8f4d1c361f2c2c6858f260e468c17f8ed488632dac2188b628733071434682a987b6004c33e839905521e243e783e58f461e9c76642a987320f6c009816d0aa605c460c81c5245a32b44a8828b052236045ab80ff07ca16343d886a70d3e0bfc2b68a0f15f228bc25780ef04720aa2257c62316d22be444284af17ea2ee42f043e5995a254407f816d0aa60f6c6c080890e661b8436c922d0cfa1544a7a83e51a52539c2cd8d471c7a23dc7f68ef108790f960e283f31816283c1f291510ad90f961f9837287330f6c009816d0aa61544a7a8c191c521edc3c4839912a20224141801b0a6e360a1cccc1902da154c1ed80131c521b443db83f30f120ee42a894f5038a35fc1f2849f1a0a55041cc8ca5012a20dc3854ecf8d7630ea714c16d0aa630641ed80130da219f40b894f50e661b64656895101120a2c1418b5701fe3f9c41b86991fc6166c1f988f724e638a2529ca531f4d39867308ecf1f8d385e82385a1208905fe70b817f1fb63ac2801d52b0f193bfe85581429c133bfc0d18e089dab3b5429c8af995f2283a76aced5031a3eca504c19314113e5e988947905aa302c7fc42a9855206347cb4fad8e7a166a0d2c1a503423bfa79ccfb31e7206747b84b93822e00a46bd4af996d212bc51783e315f1032e06595cf01910e664818b931efe15cc2b787270731393e7278f3903523dc2747d18f0aae21c26bec02303f935566aa8d7d030a3a3a7b3c6c91e0f1b2c34b86289b0732942cd47c78f8e51ca6a3d3cf1a8d28068c78dda82eb360c1178b6f045205d47b349bb88ae1154783489f940226ec44f8fac8bdb338c2f695ae9ffb16ec3c1847925b13fe62b68a0e940f281c5124a2b81f22542508ca2b141e15bc5084a1f943e27727fac00f00013efe14584ac9df716547df8598831f063c77d4ff18d321a6c2cc4dad8e7a0dd26cccdad1b3206447b04dad82f606146d64feda1ba10f250fc161143d3fa65028a1a9fcf47a490780a89bf70a3c0758e3929be32845d54c95992a33940ba8cc89b1b0a5c71c8b571942537a21cc4391b190b2616485209443283c2b88e8d0b4a37ea50dca1b0aba15d45104f979f2e0aac70e41d383a608727f2c67b29e1063e0c795711ec9063e0bc818f1b39)) (q (ReplayFast.packedGroup 6 0x1e1410c87890f161e9c3d187ab28a642b403a81eb0f0a0c4440d910d00b908661cc821901f50e6607d832107a6044405d8399095a0ff21ccc3d30f0a1e243c587cf003a0e6410189a720220e9462290c30b2d0e663c280ad2a720e641308ff109b2266a1fec1c5022204221ccd5392af63fc21a3cd491c090cc666981a703423852190c321022203ec05d878526b24b1c0e288cb21461f2c7f4935d18790c8608880fb066203ec08892b102220f7c05d80fb0f0a4d6419082a3051607141dc820302123f9c8ae90a329a2281417a856d01c50c8605d80fb02220c84198ce1b1ce50c863c29359038a04248518a050af9086608892b084271a643388a890d91080e2cc85090b3505de0e98374822302ec1cc8ed1038a03ec0bb8111122e080c3ca87930dc24fec9f29547075e4bb429786631292143c76e95451185080e0e287cf068d04460e280890f0a4d641d183d325da14bc33d807900ea080c08882130f121e9c3d188a6842719ec3c688cf198215b440742038f9e51943344177873202ec07d87850cde0ff468f87b702ee080c07591010d760bdc71384950661080e1cc83fd0cde4fec3ca86e1122e071405d80fb0426551c9e0852f1cee080c47981eb0a7228241908aab09ba2a72109c17707320ff468f87b70cde4fec3ca8917038a02ec07d878526b20eb44cd9011066203742cc84950a1e57f434186b711e63b74109852f1cee07aca1d88f70a72259c65784c906ce282471b832108b2355c73c917f1076433c7ca8faa8427071433793fb1dba03ec05d8d1f0f6e0cc448b850f01ba0f843ca86ad0112055c13280a522863ca41098e3711ee14e44b3811b06b2282411884c908b210c43cf88eb100a08640de81b2886308c44ad913e82ef0e641fe8d1f0f6e19bc9fd87950dc21b6448b86ad038a055c05d80fb0f0a4d64976931104ca4954a10807900ee033407581eb28ca0f841a89423287605dc264802b0d061a5c34d86b7087a114c70583751c6e046c4798967043206f40d9880711da1e7c7bf43fd873219bc05d95e107fa1a643db86c887fb02ec07d839907a614bc03b80790f0a0ea497690112bc219bc4cd83310b32124c41b87d5245a582a1ccc1c507fa0e643e8834687330ff405d808901f60e6470d87cb0d3210c4297807503d6044440d44318ce6436c92a81050ac90e661fe8398882f1b24a4a867125d90ff60e280bb01f61e149ac83fd0fa219a43e880fb07460ee40e29451181627c47fa81c50fa2302c4fa85750e710ff605d83df0e66029414b95e101f60e9c1d480890f0a40441fe84170f961a643d186c71aa651c46c6856508e247549c484db182603fc38d85190c22186421e441787fa03ec3c287330752404405d83df052e57841d183b9038a02243648efb0d3215444cd801d0d960cc42b684090862105c2e88ca4886317fc21843fd81f60ea405d95e107460f7c14b94510a061f2c3d183fc8a071e1436486991336140c1fe400fa8a20b540078c0b13e11cce05d931100ea07ac07d83a3074e0224a3287330f9604443d183728e670714334c56d11e50cc68c184970aa61662109c08924e6508c0158027279e15947c941778ce648a44e18027158a040a088c0ff10d24ada071c73316d102ee07d80bb01c61bcc3268643076e071410990a325820fb408881770f9e1f2c009920929d22062088c1c5022105de3348f54822331a467b817719b9038e19881c513ba038c05d80fb06224e841d883d30ee61f3c3d18d73022228c23b9d2c105fa07143b989cb13e127764ee90a3066203ec07189f90f9e1e8c088881a93f302ec4ee90a3038a387c198c0e327ca0cc24eec0bb038a35ca385ced905323e3c894820081c702ec07d80e30e161edc3d58e728e17038c9d580fa81c702ec38580bb01f60cc40e287cb0cde35cc3c489dd0f0a165c2cd899b08f2038a4eecfc325d1276609981411e35266e2cb91750b35038e622806701c526660e294fa8663071405d94fa833b0cc40ce8e1903523c3a0cec19f033a37c205dc1c511de02ea4bfc5b90b76188c3e788c31ad1241e72f8372901f0bf470780ef141d02ee0e280bb1eed0bb63e580f1935e2b9205dc0fb0f0a02ec07882ed101e1e8c3c587890f4e229e08185651aa5203e17681c5101e51ca176c1c50f9e11da078c0bb01f60e8c0e287850fa2321ca3982ed01f243448648565103603c22b2c0970aa605aa078c0750fa20f7c1dc81c50ada2da439c9221238225fca838fb11aae47445b68b6301e22d9a05dc0fb074602ec45380bb0cde03ec1d183a9038a1e142b291d527123fc42cc8d532aa2148461b80ff01f219845ca8a0e8acb03ec05d866f0aa6354c34d859b0aca1f563c495988acb071423b40bb81f60e8c1d383a9038a1e141ef86730faa1a646a990150aa647549c4816b18be03fc07c85650b2a47f460989070176198450d4907a71219cc14e8ac5245115961ef867301f61e143ea8699202a354c2a9816b01f203fc1d183a9038a554429086610ac91f561ef867301f60ea40e287850f9651cc07c90d100ce1f549c48c9d0b311f560e287cb28e6434403d90c9190e0f7c33980fb0746150c2a9859b22e21f521c9c56d266e0e4a477d3fb110b4f5c511482d86de4f0c10e480fa192428c40d47d5a7861f522bec57d0ae615d4501473996d2302c399ca25144e) (q (ReplayFast.packedGroup 6 0x11c2cb859b05aa11e4048827b106a2b3a0d2c0bd001e03ec05d833b034a098c18583d1040643e48618e1b0f962a341d987a304c23184109806b00d2019403380151ae5098e13181a5058f1634a2c4263817603ec0d2800f07ba1e2c3e78263017a0ba419d801d0b323fc41639453218610cc63e42e989b20762163c5991fe2269ca9c4263801e03ec1ee878b034a02f405d8d7306720ccc1a18c9901761f3c9c681cb86760fcc3d0873d1b5a521c2cc910500960b1c64e41a5817a003c07d80bb034a0f4470d83d10766072c7f08065046f311402c41cb85fe35cc64c81ca83b3423cabd41a5801e03ec1ee878b017a02ec19d82ff046e1e9c3d187ab03b23264a3389bf00ea31d40d241d9801e03ec1ee82370f561e8c3d3878b017a02ec19d8d732a72514c54490ad1942019403a84970caa52040ec859507f612ec63e88db0dee138c01392b904c507663a98d2b18fa098c0ec8378846f0bfc00780fb07ba1e2c05e87cf0b2e166c23c869b115a1554a9c84e11ae632640898067106a0fcc0e5c9bf034b14746cc40bd81760f2c1e88393001e02ec05e935905fe0ebc0e583d11432069447941cb81f602ec19d83dd0f961e8c6fa40bd801e02ec19d83cb07a21e2c1f287cf046e02ec1e583d1001e1e2c19d83e50f9e03ec05e81cb25d909662b78a66839722940b640bd8176003c1e583d10f1603ec05e41a58a4a24340c88a78817b069417f80bb06760f943e782e902da05c4a7a859b05aa154c45684a30d360254aca8263061e03fc08182a510fe035cad7948b065a1b0467f8c730396295c229866104b227ac28e80bd121a3d241dd432dab5e17b41968ce2846f08dc16a42e9820e154417484e48797003c07d80bb07ba1f2c3d18b090aa201621d7c55111c10e9639b90fc851b326408442138a323e14a3340e382b6056456c400f8176003caaa8212801f038c00780fb25620f72109c00f01f6084a071c0e3001e03ec05d95550425080e28a850d1611038e07d83dd001e0ee408494fb0426038c1014213874a0422071c85b01c5003e00794330cd1050e0a18a06801f02ec19d83af001e03ec05d833b07ba0c2ca3995e125da14bc10988cf1fb2383c146856c801f02ec19d800f075f1e347689472801f0ebc07d83dd075251cc7e095e125da14bc7ec83cb0772003c2b68b691486383c5b68b6b16ce197c89586a91b490f2e05d830b067619c44cd90f90cd10ebe07d80bb24c6093caaa85512af651ca17ac2ad0e11038e64c8fc104062814071856d05ea078c6bc43a5998e53ea1c9c7a102d90ba634d859285ab38e44cd42b58e7654841a6428da1f20b5213dc6530ca20e4c2aa42378c92194432085d2843308bc174912106fd072e3288237056a07646a1821c82ab330c2288447102a3f3a088c13d13b103ee0e280bb07aa03ec3e887cb0d321e8c08882830f022d5c0aa83d500b105561a0854f1bf1044605d83d501f61f2c19d87a30fa21a6433983cf1d9a35cc19c8e1b296103ee0e280bb07aa03ec14b828302220f3c0aa8781145632649ac8a0514361e049ac8c99140a16341468ff882ab02ec19d810911521e0410c816d02061eb40f2411181760f5407d83cf022203a4ab381cb02960c24352411181760f5407d8283052e0ee4088815504f50e4e3739466851b187416a8dda84f70c8405d827b0f420a32190ccdf02f633e2146cc9926b23fa213dce3913364dc49ac8a050ab6038a0aac0bb022203ec1e78a2a822303ec05d83d5021202241418297079e0ee419d8c1902d205b49ac88a901fe040c2a986a502220d6c39c87a10ada3e5c0aa849682231e844cd40fb838a03ec146811101760f3c19d9473066653ec07c82198f0205b4aca855117bd03ee0e294fb01760f3c088947301f208641e7816d01f6163c33f84bd072508663c086990ce65652088c321050a02ec0889107229a052c6b64111864209ec146811101760f541e783b929f61f1c50c94fb0f8e03e40ab8c1902da321c2b28cff18161ce46cd83931dfe0862190c32113310e4e7eb81911b890c8605d8111038a0f543e38343064a366c19983cf1432055c1dc833b183205b407d8c870aa218e437b818b0e720d1410c418b87e60da4ac34111933202ec0e2811104f60bc433983d5079e0ee4a398a190666062a10cd4730ada0bd46a7857515d62f0484b8a7c83cb1e0c865418b838a51cc07c80bb067630641f9899b190e565460590f9072504464cc80bb0ce6071407dc3cf183251cc1a180f9053a1924aca40bb81f602ec08885bb0c7616e4379864d0c8608641da83af03164404297807900ee18a436393e501760444379864d01f608641da818b0c8618ec88085bb0b7214bc03b80790c521b1cae886dd233607920c5c1110c9a1bcc07d8219075e02ec0098e1b0de619341da93f7038a33dc69e818b195107962dc85bb1a7a328c0f283cb18690866088864d0de602ec07d821900260c841cc83b70f56086408880bb00260e648c780030812190c4bf85991cd236e405788e310310e660018409118e4bb2190c11114fe08661ef811101760a2c10c83210f56044405d80fb0de64e8422280030812192c044881b03d63e4a190c0bb022203ec14582190c864aca116d18f00b10866321863b12fe1f2c36441118432044405d822d01f604449cb821987320c8407d83d30176) (ReplayFast.packedGroup 6 0x9ac2a08bd3032a1b241a4824129f908b697380388287221401c87670de616e42df839300722af4378822d0a0a22e412e80390ec211940f186e50c8618ec36e8c9f28f22f4c7f986c90a4e4c440548c170042050ca218712845b4f7c01c876103c6000c20486430c9a16e431d85bb267653f436495dd118e08b413194db25d900e618780390dca1b7415082e907661db469983bb01f21bcc2dc85bf11de09ac089834900fa01ec578845b26610eee1d98d3300722e4436e86e50eda0a8417480f903c6193431d85bf0b7a09ac089802d00fa31dc22d803d053a0f740b38058876700e4150838b21910a860e582a11a6600e40f1918f00b2004c01e852718ee2ff21d2c7ab07490a8601c81e30c76463c150877b00b100e61878038872718dc1a6839306950c3e0f181c485a7190c31d95b0807322141d9839900260224222800303c61024372864b0de23e4c03c80390a320f0c02c4039910a0ecc1cc8003081202243258f9307763f7c64f80eb007201e4a08947904ca111443f805705ae114439f80350dca1bcc37585bb0b7e1b7490087e719760f243b78c7b05a60c3c03182e710ba2224152860f04720fe427593e1090a20421e4c0eb00ee004c0f186f30ec6149c99887bb0d4a05942c943bb8dca190c36e876927b6149a1d9c1e3231e51621c9c29103fd0de632686f30f560edc3524319866e0a72174c26b1c650b5e4c98cf285a708c41148bf91a15078e0f182d705d20b4c0e542e985ae0ba400184090c76577418c42d785d2078c3e087c50b520de444282d703950de600184090633231c64f848d05890bb600980ae85d30ba40f18e6705d2463c00184090f82231c16242e985d2000c20486e50c96193431d86dd01120e6400982ed0f8a16a47c980eb0a4e1dbc45d8bf905350c3e4da940e85db0ba41cc801312a2006c0018409145602240f186e50c86192c36e85b10a7a14ec5e98f93292a149c3b588bb0d190ba60f182e90397072c5c642e983c6221416987c50b520b5e98e91cf18ee34ca169c885058f1b9436e94330407473c3b641e38b5616b48fb86dd0dca1db40a886430c7652dc0e086c90a4d06967688794823b003c05d808b023a0cec3c081a4823b022c00780bb067604743c28c990fda2e7a08ec08b001e04740ba82c7001e022c05d833b034b32643f6805082eb03fc4a8411d99323a62045c00f0176078c0d2869905a60474185924d076a0ec4ae8808b0f564f1cab4411d83c6069416980bb001e1a643c0811d01d6451c465867128a64f1c1438bab1bf611c439a826b18fa1e7208ec1a50f02078c9ac82d301760cec00782030d320c6c0ba86710d921e8c3d589bf189204742c68a1a823b0bfc257903920323dcc79e8e35023a030c81841758d321e048a388cb00ea331ca3387a302e90b4e05d833b001e1e0404482d327561e8c3d58103161245cc88193c1254614bc320865300ca00b41ff849685a7022434c8781067605a4515830f02060d3c3d18925082d0b1e3bf87cb19f234fc0bc8cde856b0a1c9c7427ba7ea2da2135c01b00ce044a0d2c1a5001e08dc0f19359034a003c05d833b04f646043e587a11fd108de6678cc5030e33aa0d2c1e3046e02ec19d826b1a46566413580f90aca1e149ac80bb0616003c19d859b1c020694206427b801e166c7008ae884d7003c05d833b23021f2c346423783c6022400780bb02da05a400d87a115d1078e00781e30f51080e337939083c702ec19d800f03c63a6410191cf0749080e00780bb0676078c3d580f083c74604176402f805e367a0d2d0f903c656bc2cd400f838a003c0d282030b7216ec3118049118631ea101c1a5001e190c32686f3017608dc009826b2b82080c75580eb193231cc1a682fb06b20d7416b426b846e003c0d2826b0026000c20486430c961bcc31d80bb19321b1c24b8637189a02ba135c00f0406069211bc1a5001e080c222822c8407326444241a5801e02ec0d282370672080c4158884840702ec11b8339001e069410180130c86193453f888527ca3aac1cc82d30e26463c64a89cb04d508de05d800f034a080c3728a7f27ca43f2101c5b90b761f444618ca2834b02ec19d81a52aea02ec1018339001e08dc131c8852bc208b211bc0bb04060ce419b800f0dca193437985bb0b7e0f2470d8907234208dc7e08884846f000c204864d0c760a7446394788407069400786e50176080c3db8e1b21f9084e035806915f9080e00786e50de616ec2df8bcf0792003a0d2c00f00061024325863b017606941018339092e36e44424203801e257c0d241cb82f60c620d2c00f00061024321864b0b7218ec2dd80bb07921f2c00981a50672221440c849728b601e405741a58176003c1e487cb07a2190c40c86e50de21bcc2dc90fd06ea0fcc16585f504761f9c57e859b08ca14620bec17d19ce04cc658417d826204f465a400f838a003a07dcdc702fa3bd205ec30921fa0ad41b740918e7a248428690fc801f03ec007877f2355003e04882c7012203ec0d28fc1017a003c05d87cb07a21e2c6b9833906660d0c05d87cf1f8235cc0e58c992719072e64c81ca812302ec19d800f01221e8c05e80fb034a3f046b983330dee1eac3d3804704061e2ca33945900ea153c19580928407011c1ee82371795024607d81a51f8202f400780bb06761f2c3e7878b1ae6)))) (q (q (ReplayFast.packedGroup 6 0x9f6001827c8d1f000c43a46858006255a336c0031755155e00185568a6f000c29b466780062482331c0032771195600192188c9b000caca42b780060ada325c00318a1190e0018f008c83000c6fa463b8006520230ec003187518660018df6852b000c14a4611800633ba307c0031d9917d60018c2c86fb000c1be45f3800634422f6c00315fd0a2600182888ba7000c65c45bf80061fb2290c0030a4116f6001868e8b77000cabe45b980064c6a2d7c00311f10176001805c8b27000c30e458d80061e82201c003080515f60018a888aef000c7954573800632922a4c00312d1150e0018c9c8a4f000c8ae451d8006547a28ac00322e1141e001955e8a0b000c80a450380064312275c00311b11396001935689c7000c855434180060d0226ec0030da112ee0018542895f000ca38449580064042247c0031611123600194528207000c08144818006519a059c00301651196001947488b7000c87d445380064d6a228c0032795111e0019088888b000c9ac443d8006228a219c00326c110c6001935e882f000c9a143fd8006141a049c00301250fee001910487f3000c83e43e5800644321eac00322650f2e00190f88793000c86d43c3800641a21dfc0030ca90ece00186f68357318c45581aa8473233c39592b325620fb4188869f271241fc11c83b28777109cab043b3930a1dc21d2c67127690e6632086490d850e4e34e95b2870b1d04495918c86f3045c904802900fa106a1b1c15b02b22c1219fc1a71e650cc6071832f8f622752194ccab26c50c6633686c685270a4c4f2430f804e2f3a16bc72105ad0bb664c80cb14090ba607c92d285b30b2c1ba42b9a222000c07382b885af1a144d442d39682043455542c786ce561c1f942c180060c2c9dc8b9e85433cc451f40c380061d44061429393e6147c4f3427b80060d8a13cc0032b31098e001939c848f1b8473f422d87ce2b52109c3e10661015e3738056841b0be416c420b811a12020eac27903a9078e1858ca683b3012c149417d8dbe2d1a0bcc0d517d903b622588dc80af138419740179aee232a009c3e71769000e0f18003038a004a001c20b0026000c321863b00ae16bc00b86c302f20a8202bc01300ae16b453f40578026192ca0a82c5231e1f7424684cb01da3f7200bc0170419004e00b8003081216e42dd85bf02fa0764034804b009a084c02b83f919ea26cc4de889303fe004c40f89c080af076413581d900ce01ac0be80170a92015c16b85a3131907660018409118e05f411681d902fa005c939824719ea357400b8003090a16944e64247802e25920ecc17d002e16ec2dc81d927aa09ea116c0170b7616e413d85730ade098a0eccc7b00061024463817d002e4f544e6848f05820764176417d82fa078e0018409118e078c1168c9f091d08b600b85b90b7625dc4ba860312e5078e023804d0fce000c20488c7002e084c6ae8c85090a25744b1417d83c629fc2d480030812231c0f180170b7616e436e89530c4605f46b18d5d09ce1214587417d80061024463817d045a139c12342a1802e328c116c0170b7616e45638bb111a22eda0f1c2a10c8618ec0f185a90d86000c20488c7002e0b1c1168ca2858f078c0018409118e005c8c7857f1ff650cc98888848543005c0f1820d8c8616e431d85bb041a0cfc3114263802e16e42dd8b9884bb12142684247890a356a0f1c0030812231c0f180170dca190c37985b90c7616ec2df82c5231e091c4428c99263a473c03e807b0c522f3c3634247a31e000c20488c70c861bc4abd931101d60764914422d802e16e42dd8c3502fa25842bb85611749078e0018409118e078c00b85bb0b72188c162918f091a28ac2478c7b175e25845d841e3802e16ec2dc862300ae05f463d41d9802e238a0e5c2471a2905f600b85b90b762e6c0e540ed8de60f741ed817d01da5704860834c82fb193431d831902f9072e00b85b90b762fea0cac2431a2905f600b86430b7218ec2dd86c90c462b346978b8082f312146af405780ae000a0a1c5350329021e36087cc80af139c9f3403997e62f1c6018bef08f6285200bc30f0072078c00184090c76021c00b81952866231c3bd83be802f00e4043801725ce4dc40ec876503c6072c5f08ff3074a166a00bc03903b21d94043937102fa16ec2de95ed1976015c0a780030812050c9e681e30e7e00d437985b90b7e08b418d94330226427c0108bfd04ca09741a48c7902f2005c3ec913f107a503c1c2940682f33464664817919c9097600993710c8618ec05386c7074a1f320ecc08702862a4c11640878072078c00184090de6021c3b2888503b206542f9834b118e199c1cc41d98072078c00184090c96097404381e30de2098c00987b503b2165a131c5f30072021c3b2814303c60de42cd8ff328123f0416987cc810f00e40f18087032a1a32043c8850dca1b740a1876b0072078c00184090c96021c12ec089213e3e4a043c6430c761b0c2f98c1710562b2c0438ff326760972043c6430c9a1baca04808706ba0d64167425d90561b94321864d0b7616fc2cd93070f6623341ac82d10e26098c4e793e30651050e0a180390ec2078c12e82a1032a0b1c62c42a18072050c0a7846503c61502131c5bb18222a3c5ed8a2517d230ba12ec039029e1d84232876703c61b9432186f30b7218ec2dd86dd045a) (ReplayFast.packedGroup 6 0x51407f859f00a6161481488311a9a246c241848b0181037e28d85b080c704fc006c1312052349400680e112d603da006c59f047a16ac81580df1d8e018c13e902320523db407a800d044e2c440df814b01d204645fe8493253e1f743ed42278906122c4fd8db481eb115409a8f6d01ea046c692896d1e9e089c24580f6844f246c251822684fb40a422a81351eda03d408d84e7081e25b41fb8f4f204a017c0df4063a0523db40df84f3204a3db408d80e900be39140708f4f00c6120c242827c80c713cc81284f509e2115409a814b0082320c251923b2046139c17b8c1b205a170c7f580630466403c19e8c0080c7010409a85c3006a11549928063234a21b4425874109a225bc20a4347804a10047c942f780fe087c21d83f51cc909f6a459022847b037c9f58ec681bf037c69280e5088a36d460f81971d8d06862d5902a825b040ca8740df832e36d409690ae8183132c6da400d99323cbc06f902b09e2161481485b108aa06849f590251eda03d406087fd001a3914113d307037f06146da40df827e037c7d293eb02363d3c2c28bff156d068681484550a263cbc278859f037e068476341bf89d230a20d0cd2502963004288833b090104c67d280d183723f640c9817b032240747b68db5047a3914068813106364fea098d455201e037c4e98343094e04c209fcc991e5d04c6807813d01be0dfc41c880b0e0606fa06fc1b91a4a037c73a8445032236d207bc4451b69037e09f902b0b4604fc81581a109e2144c8128c991d8e00c406f844b008a04c407b814789d214b207bc1a10a1a03dc6928147201e0d1c11984a7205a24bc0938450828f06842868d25028e16fc1ae835506764004113902d0da251ba0d0d37103723f6207bc13f205606e407f8f6d0342408481485a706b20dac2d880f7005234942298b3911e6576c388949d0ee104fe0dc9451288603dc32740df81be40a2098cd25027e04f409881372056403c7978ec704ef03dc9b8836106aa1b6c27f83b2847b349422241d38ce61c4a096d02900f6167c0a28f2f02a640ac0a58ec702a204b40748e4501c2115411e90251a9a13cc3eb8f4f0996120c0e9423da0563b1c274845501c200c48078f2f009e08347f582770fde08f43fb848326223d3c5ce42779426348418d901d216a0a446be423d88aa403c3f987f510de45fc43984d1068e08cc29886ad205a1cfc13b420d81e60ddc19195d6841721147a541d389d205e20e7c24b05ba1e920e6cc55024e3eea0b7c03d0afe00e4162403b8092281201cc03902de185c3e289aa807300e43e285b10076012c00d801f009200e4398816f0c2e1f140e685350c36100c9e783750f360c44a87817d8ce25344465857d2ad100ee0b787c527de00e43108c5d0b621d6c29a80eb2ad21a6434e80750e62185c1d294d1293a24cc2238753041900e6398816f0c3e18843e283a527de073407481cf007255a4907849b0d3200ec625817d010231541c886eb028a091c1b98cd9130a074c9ba8e51117215542ce403b8f8a05bc03381cf007255a4074803b29a1073e07487c5039a3d041fc40398f8a1cc40b7861f0c4200e46238067296d00e60b786b901d206e4398861f0c4217fc3e283a527de073436f86e106761d6c3ae81cf023208f404082fb028a19b413e8bcf23f211cc105934f11723d3446b8039071a15a417b8a84871b2b7c57a8af713ae11ec57642f78ad22f0c4018a0c847b01240258cd882df19c43e28bd71bde3d1424b816f00d6007c20f84b70e2201820b7c7c51bde3d149f78bd7047a2a4c0e7873101d619c4361869d0c921c5c0b786e105ee0bec2f79559071a0ed41f942f78f8a2f5c6f78f4501d608f417b8c4b21821dc215ac0eb056905be3b4816f0ed512de033806900d637f211ecbd70f8a37bc7a28671092e16c429e853b047a01a400f93cf1bfa2f4211ecbd70f8a16c429e853b096e37bc7a28671092e03ac625823d2612107c01293c68c6b18d458342b1856211b44458826903f14d40004819a3be18ea39acd410e6920461e987c3226e1cd2407c4a910ca5822403c403069513f627e80008fdb2a4c8f6929b0c3e4d923f3c14f19ae23223eac72f0a911f1e3da92ba8f6f4e14ab48715135653443658697293a118c012862900ee42b23d9c66f0efe4e1489b95690e2a15f44d547b18d760efa3d6cadd15c6107457347a183be101a362c2570d891e3e48b850e801b0354252800c83eb1e141c581f48c2730546f941f586221cc419d8a930f1e232431d861303e91e7e3af8df28f3b1cc419d863b26d508360e6873108b61b2c4ca95f10c421d6c3b380370c7625141f983110f1e098c4708933076a08341ef478f86221cc419d838b0b9218ec1ba464391c2190a1e4c67307911dce1f48a6a8cd70fa4531465d8cba19ac5244761a2624b445384751a54a092c83a4747a2924e24a65473587a61cd2390c3d1269e1c8239cc53f14e11cd69a7867d04aa345ca6d878f0e6701dc11e960c8e4342944e292cc8d4f056c4ed438382b61a9a175c15b02c2275a0f2c22f05d60e0a001c00303c90b2600182c88123000c048471380061d1a16ac00305a9022e001808a8def000c767411d80060472379c0031aa51bc60018b568dd7000c7d146e58006481a36ec0031d791b460018cf0866b000c19a46c98006340234fc0032bf9)) (q (ReplayFast.packedGroup 6 0xdd49618351228509b63568c330e7611ccad6826d27de2b9c1e982552a9e0c441da8d4122da274427d8165282a3a6405282bb1f26450c28782e3065f0d442fd426d88e60714438921101761c3c7038af314c209b44ef83f3093e4b2a14dc29b18662aba14dc07f05361ddcad6831b077a02ec197839707e615fc7cd8b45021a326c5c48a7716aa1c8c285432f872e081214dc3bd27de2db44fb8b33037a166440195ad14ed06b626a85b70e5221e20d0c4e91d4d05861f9849f1f9101fe1b9807f0d5a05840bbc3d31c1a1f3c89b416186e601fc3bf84e502c20fcc10281770e6227220bbc1c50e621c3c356877f02ee3e6c3a98d7f014609ac1d984e102d2063e8c58f2082ef0714398870f0efe308c0b6877f1ae611140bb416180fe1ab43e7877f09ca07141f9820511e605842c582ff0c1505860e28fc9037a063a03fc07f0b021dfc27283d3040a3f94222816d07e619f423780a50c961a8405180a7052230cc9f786ad09d61e240b0907900f607049048177853606040bd81ad065d05869f78fe507a619f43bf846f014a192c35084e5298610240b683f3040a1eb40d0816102ed13ae356922d0c462f9408c8ec4853746247ac41778d5a188c4d68f7880ff3f9461993ef0d5a16042e6829b0dc21b6405180a508de1dfc2728255076a214c8a4816b25e603fc03f8817265605da14dd1370b9a1b8436c89170cfa1604619816d0b5a232c4d890a30535139e1f982051afd136e081895089af26fca1b85b8886f1aa42fe43739f3e2c542c08f0285774b0c7d7911d110e461c9e28375086e04aa14dc37506e60d441f9825105760a6a25bc55f163512ce03384a8840b127c10289f6846b08d463344a98e7a199a228c451119d129e1e985cc894b2cdc0b682eb1edd124e3e092ba88f71eec467445f8f6a33ea229cf89027511463dc80ba86fb115422c905c8293050c0a4837c889354bc8f641ef87f6486a00ac01503dd0d7600a835c839b00540e64131802a04c221fc0150d8910ee00a8cca881b005420642f3802a0bca219c0152945105600a85f4881f00545054037802a00da0f1c01503c50ff600a8a6487f300542b94391802a1be21c6c0150a850cae00a8c92857b0054647426b802a3232110c0150d29076e00a832a83870054644417d802a076a02bc01500ad045600a84ea81b700544354081802a31b2035c015181101a600a8c6480cf005426d4065802a0ff2026c01518bd012e00a8c54809300546224047802a310a021c015187900ee00a8c36805b0054618401f802a00b200ec0150101006e2d185a11c4500667f09344802b23c400a806700ca007c0e180470092006c00c8169137e00ec3d5801c803f019c00d8019008e012415e804301b616a400a8169003e044c6e5401f809a01240c0818d242900560be82bd00ce019400d8019009605f415e80670036159408a806700ca007c034806b193e00549798e0681b705f415e80650036006400f806b044200ec2b2922d04d6107c7c980da844305f402184f1057a006c00c8169044216c208ac11302290886033806b04d615146b993ef193d00ee15e803a82fb05f44ac4115803600646b980db02d1010e0218115008615fcafb4115934615ec4c340db808e0124045cd731d320e8c3304043857a019c032801b0032103c021804b980e2fc485681151ae5010e207841527de120c15e838d0092011c6708449137e0f841c8859f00ce0194025801900d201ac045857f0b0a0fe41358d731b96232c00a8031031a029c85a826518663be470180db04420e5489284a50085022e04589a5133a267c49386870e3e250485088e511f6420461992671221105615e806700ca006c00c80a9022635ca207d1d50afe24f21c8c583057a006400d816b008e01241c889be8803171436643f982b6056449442bd80ce01940e0408b811605f62bd893a8117256400d82bd003205a403280670382012401e808b0efe007c03587c3245a09ac20f8d7302fa327a15ec3f907a20af403280670382240408e43f980ce0194034806b07f21004aa7801488030fe4033801b022a01940e080470092198447843f980ce006c08a8065038200641fc82bd0f7e4aec1d190ad03110fe6033801b022a19bc025804900d20e5418883750db20fe41d1879487f3019403381c11ae6019c032806900d600547f083d3076900ee023803a87ef33f447443a58b4223121c8c7ab14090e360268047009222fa1bfc6890d6907be08281ef02d10dde17e85b300190d8687f925e867b11bc19e435d867631f41d9433d8cfe0efa17bc6931809075e0eb868484fb1a2423484bf095109de34880b7101d08f612882f10fc24c1c8d041d19cf63acc0e842278d2e06fe3e187b283432d745b0841d16b1036e06a80db1c064c1c6c7418f93d615744f4413f9f922f647bd4099891a026209dc2fd001904de379864c8263015c32a40f787e23a1a07ac33b0e561e048d9838b06122a4c94d861f08660f2c1ba87e70a81037e23584d681a311540a087d8818312cc91d4063888a063a006c0d1001a3e92029c45f1f2217c421f400d838a014c006902b0276018c763400d80a616ac7d2813d201e003479781371d8e349413b4053826206840068f2f00a63264763405389d2003479781811eda037c2a3858500a640a441880e080a70034797854709e2) (q (ReplayFast.packedGroup 6 0x10469f8d071fba03a426585ef124a19fc140800d11b64364117800924764694803834729a2105c56040f381fa26047ee407387aa411c08f8f3f01fa3b7c079812f044a0404090821f07b214ac4b688830fe2043c18d814700e60544484414781fa34fc2228fdc824308941ea9047023e3cfc07e8edf025e00c402081468203089408f8f3f01fa3b7c0798031206a2b0c1ea9047023e3cfc07e8edf025e0404aae852b02422202112c3d5044a411a1ecc3d5208e03f42748ede87ab04642d581c502310dfe222893682331a3407ec0fd1b7a0f540c28f7481fb0f547ba837f023e3cfc69f811913f64d34ad580fd211e111472b81a913110f569f5837f86fe16c41bf90471f7a047c69f80f10b46111403989ea86ff3ef40a7837e851338447ba40d59cae0354822411f87aa0a249f580ff0a8e05147ee811f27fd0f5664c8d06872f05149aa439188ba1502080d035045604047fb428999321a320bfcc9902fd089622a9044820340d469f8225045e08cc803901d20920404144437f82f64c747ba4373aada06340cc8fb286671ba419986e486e31f4c5b541fb8716024207bc78107e210b407b879d26e207ec4e3432f953a30944f2431989b216fc28c42e18f6a1e4422f8ff50ad903d657780f485bf138400f42dd895e0e4215dc2f104a25612158c0391e0e55a214dd2e7180216c2124cb33164e160c594401b803639b42d28e2480db029c036833b07a23e1a036c06d167d029e0368b3f007a02ec40887c3007a2cdc9168d1f0ace2c3c3d987b713564c5ca688ab3014d08b6a7494b680db01b41e9937b049217040368047045a19f41e98c0704cf0954a6d934f0e660802124c06d07a6245c59d422d986601b6036824900da2cec13386ad05360f643da822c85371c541338f25227202ea133cb4504ce2cdc14d806d16761ab433a87150efe0c44157814105762d0451e89e514ce1cec38f865f02b6092c1f483b3216234dc26982070bfe0ac4a2b8b22857705045a08a3d13ca299c59e871f0cbe0fa477242af86224b041f587eb2712489c03d9155285a0dbc9198370853701b459d826705360abc0e2870f0d5a1dfc39892c10a3a0bf40a094c0855f1f0435692c104590a6e33a870f04ce4fa459c93ef0e8d099e5f5806d167509265f58b3a80db01b45a293e916721ee446787b90d5a08b617e8141001908863dc8587103e08e20f3c7b90e4105066d08a3c80db01b40a081e7147a180459e865913ca08b4474882904421564587422d93ca4a843f58a66844319ec39685ff0d0e1dfc432889904420b743578a6704b61a8c91f8853077e10942338b22844319ec343877f06fe2c8c23788531d0616f4124820714ce0fa415741e78cb208b445b88b310aa41bc45796070dae1c741f081e704422cd2116c68726fa1accadd8b0f0cf628f459182dd08de16f453341e7947a4a9c54e4141845a2d02036c65916720a6c5a0871f0dfa18240a0806d116e21542e38267153a079c51e426787a20c2c412414196821c7c32c8935127228f416f82dd05c2099c0a08a9d07a20c2ca478b8f098d050630486fd0e3e1a1c0f392a712de310445a88950282115483786d70a590a6e59b93ef1e2508b632c86872bca182498088e911321684358421188de438c1df41ad8c2e0c620bbc3570941011e241867d035a05dc9f780470afe08441e982552a9e13ec1f0822d117a2cec2b18b58845b2d042b18b5c8423120c0bb80470afe30cc9f781ad042227cc14d856313c908462418177008e15fc61993ef035a08444a088e5210208b414dcb3706e60ee448b8ea3154108b62b183d5045a499c56a421195560a6cb0388e52102499c571404782ee4fbc24181ad008e05a638f8efc808f10fc33e953f02ee10fc1cb86ad090601fc108804727de19f40b4816526ee10243d6426da6ee4f3c20f94c50b6105a605180a5008e30cc9f7867d02d20f4c12a954f062214fc25384af0d561b649bb82bb0f1e450c990832e808f11cc33e908f211a011c27084df04da12721cbc21102ee10fc2398c3327de120c0d6807f0d5a19f41cb8753093a0f9c2438157211e423402384e104d90f9e1cb829b192e0f9caa695ef13c9121e343912f11ce2394448908107362aac552848687370ef490b421182ee10fc2398c3327de120c0d6868700fe1ab433e877f0e2a13ec48b87530772262c9bb83f901460a4405384450de21064135912d04da08442ff929309c215542d781570e3a1cec3cc86ab11d22394166883f21020f841cd8aab242e2b4a1cdc6870f3223a441f8ad30d0e1e64472908111ce22441cd8307090f2a7c8638a9c887f120c03f859c87f30a0c9a2421183e6121ca3b821120f109b621f826c87ab158c54e437395421c7c3438ad913d20b8e1838990853727cc1f38ae284db028c148801f290e51dc355417782ee553c241807f186619f43bf80bb0b32166c387875309b21424a5a83f882ef120c03f81770b3230cc1f9877f08e602ec28188710e1e1cc40818951266d05de3568176835b01fc136829b0eee30cc26293ef0afe2afc5738b3316fe2abc5a28b8916aa1df4183851f03590a6e356867d0efe0f4c12a8311076a14fc35583d5095e14149a7816b009a03fc07c8655094e1b6419d87150c464bfc05282e3135a3b72136c07f053609b43bb42e387a614fc18890c10382) (ReplayFast.packedGroup 6 0x17e90481c500965054a63807301b6017c10d8535238e3f743098486843752dc02f80730436531c06d83450589086e0259415048e1cc402f8c19184e02e43b681c1038a1dc4a5b94c700e6036c1a2857f0aa61fe420b8cd90c5e145c1a8821b182a17ac14c83f30d020af21a2c731068a3064388867702061056a9f938908650d160e280730b5a4d141a29389040226841ef846e868b11cc6cd843e80bf531c03980db009652dc02f811484133d5c211411586660c443c28731038a531c2d685ab184e02e408a82c502ef4d146cd8840822b18fc66a82c480bf1cc403981c5298e1e0c199857f0622010c1ef85ad0b56105c3b88c270aaa02e432390df064a0d44250404b805652dc0e28073072a105c39894c701b616b42d5804b0f06160402f81150e1e3904aee82090ed2111c31c86d3233a05da08ac1c5082e0ccc021831107be045499b84ae822b07142d585ad0f06531c08a85550da2405c2524115a48a03ec212404b838a16b401594c700e6036c1ca94b72412045477b804b06670f6c7a68d54809712649a28ef706224ac41da83df0096366c33f89a10b3a11c466a85d72626228208ac1c50b5a0b1472095c300d900aea5b81c500e60e540e084170e620394a6380db2bb2119c243802b22924e242d6841509320454387875d094904560e284992bb216b408a848707460ee420b81b90ed2190c2ff858708360f7c0368c812bba0ccc1a28a550c0a3d6c33589fc8837126424982c4882b3064398841b083e3bdc99b871107be040c20a411582861d7c225402b838a16b40398395038a119c24383a3074e0ea4aec94b7082e1cc4a6380db092e0f7c01581150e221d7410089a108461292015c467296e01cc1ca94c701b600ac0e284172bb2121c1d3849707be059460c94c70aca15446cd86d1083612966ca8d4f161e15ec5de44978e621c3c0be44879e3a0f6a233c073298e036c23344779b66065c7604467a82a119a237c3ef0011119eaec8fdc80230b3400882ce88bf30342b48c1c83af09043c2848f03ad113e5ae8b8f16b1112e0b688e1088d0366a18852e8107036415687e3010510fe1ef8fdc88570fd4215442da5ba525c33d8e2a88573bd40cb81811b8e17bc7c040fb81f613a46c281851d3510966a78b0e882f00f420b8b4300723b5a20bc039007a56f21fac4e91dd50f9eadc8f4287b335c46c581a31b4d012e2378d9b014a012a105d0f5025e26ec1054383808e0f5a1bfc6731aa210ac2ce42ebaa7e05b2136c26d29f609b40138d4106fd0ac615b82fc84db19ec3c98d410f1a1b64013922d0efe0e8c1d4826d088a578429787b700f201dc03a81eb12920f642a2850128a215fc8a4841f29a217da136c02708ed029e1968027161e029c7cd826d28e60cb4587867b0f1a1b7c053908f011209b40138d1b017615fc3c9922d07b24ddc7fd93cf215a0f4ca7a426d804e0cb45878d1b014e02ec33d878d0dbe423c3c9922d131603a4af0920b0bde450c3a9826c814f0cb4587867b0f26009c05383d7004e029c0b6877f0562428c60094fb088a28144f242b1804e0cb45878d1b166e157447980a705d605b433d8793245a1dfc0848e9b00e6531ca768197094a3674222828b0522036c70a82b1001a3da40a280d30c5a0c8c7858f8315762aac306820c865b120c1c1867d065a15e41fa84cb01d202a404683e687eb0e0c33e95dd004e02ec01383830cfa57743c683d90af20cb436f84830ace2cdc2bf8ffb262228021f3d0031e090f662d880ba865b120c1c1867d245a1e4c1e9832d29ea10846a7432d87b2120c916832d1ae50f66241802718024fec904811700ea384a1eac20507e6063a1c1c483004e0ccc0dc8383066606e4a398333037253ec01393fa82bb0ccc0dc8483004e05741c1d2ed06ff12b4084415d866606e4a398333037a06e40ae837d804e4b9c2d8434782f62eca199c4831e3e027c19983472aee04221a3c027095a36c2199c48325ba48b4196d4c70846353a18cd209004f009c19d878d0cde555458d8579167d009e01395551e19009e01395ab07a2555461985830afe0c6451d8ad116222c8446089e0863330cc78f95ab07a2009c2bf858301aa15e459a89e512fa2d1206ac57915a9009e18c83090676555461995ab245a1dfc398838b15264a6c20180d50c6e23240ff90ed0046009c1ba80ad275251ca18cc00f2b550b0619d846500a1024e064869b01250aa614082a9098104060a88100854f1e0c18c42a185422d3a106c13304190976227825c85131e1416042819ebe3a62112c6bf0d1d087e60c864c81cf12e407341e3879e078a0a3c6e1066502662828098825f112c1be41218ca60cb208fc72d1245039e0738618823330642d7405d828a0172087c671092d04060a995f281fb287c1c18159160503ce35395a91601035639781430ed901ce03b884c80bf53b439886ea801300240a380d4801300241ea8e1680130f5482380fd023e3cfc69f807309e64104112800906fe03f476f805f054e0a22004c07309e20f5408f81191cae411c79f84f320820f6407e8edf025e00c40208d3f01e640d41068ff7001206a47ba8fdd099617bc49284830cfe0a0400688db21b208bc91d91a5207e2b0473283f52779002607e8edf023e3cfc097807307b2395c27883d5023203cc81a820d1fee411c27990410062))))) (q (q (q (ReplayFast.packedGroup 6 0x2d045ae86310abe0ee42e68b1c81ab027c619833b0f861f041e88bf71a122fac43085cd07c218e432b8a6f01aa2d4458e858d1682157c5ae40d586121c7c48a88e9171e22645a58a450e7a2eb40e788c2813b027c34380e5061230cc19d87c30f821c9c3cc88e91052226404e83d117e22fdc6848beb10c217340ab83e10cae29bc06a8b8f148a4ad44588bad1656081c2ff93291185035639386870f3223a44148a4b163a4ad406f9603165d02760728c330f8202740f08ae2813b0354072809d0e4e027c343879911ca4204473889110f60c24619833b211628ec51e85cd297e49f486383b906f6046c303820f148e542451a409d81aa1c9c04f86870f32239c448887b11d2208c619833b06361f0448f891d14722b4433d85cd07722b5419984d5297e431c9808233233e17fc3068add287e02742ed40d581aa03946198579026d07864be8a4a826f25f451e409f8f86027c5708313170a1f045c0871f01ca04dc5548307077a566c3188b2d0b022d6a09bc0e50f86027c5708313170a30cc52483c112fa18c45a7858d16b5027e18887c303c2027c1db80491e2d027e3e18f170f86027c58d867b03c2553c524831301ca11ac5548b850f822e0438f877f0afe05942399377169e10241148799254a1a0c09b8738845319ec47488e7113641ec5b88715091a2cfa04fc7c303c2553c524831301ca2e143e08b810e3e120c04f822925da159c5ad8275254a0fa412588e918b6263c2c08b2c84eb0c4c3e18b850f822e042b38b5b14e21fac5bc857f0b02464c5a78b2d11ce109c43d8665167d08a618883b70092121c03641e18f860c4c07287c1170211ac5548701170a1c7c4a6894f07c20fac95e8a7111d2239c349885f104620a44488493180e29241e3824b092e2c6c2b3892d0cba027c13a94eb16b62dc40ef822903c20b6c2c0857f0cea1c542ed85df165a2d3c2ff840908d202dc3a18745197a124415980d1103a25c224bc7c309260c4c3e08b81170a0f8495e88e710ee11ac554867b167e1c042b1810d16b614249bb908f169e1024269851f09dd124e3e187c117020fac53880e508d62aa418883a3075a245c59f89d108e204342c0857f165a52342d48b4f016e147c6f1446b86220c4c3e18b850ef21f045c0871f067630cc1e88bf117ee34245f588610b9a29241f0865716e23cdc3b08b1b01ca16d43498751142e11ac4618b5b0e7605f2246c10d2b3d121e25b8b5a88e311c4189877688e31f043e1856316b62a845ac95ef16b911be57187eb16f510b6a4b8ab3085910fe39384d5087d119e69180f901121b9c85c89d100ea078c29744478f920c4c3e8443f8e1a48921fbd605112e213a17bc3e907ee0bda13ec84704f910ce1f18427016e396a212c547120d106ea6380730c55065e55085690626106c5568493032d106e1898a970c623d342b380471531065e3e48047032d085e1e6821687330c4c590434f804e39021a4c56117890d1639e8548867f16b46b9433395c6147c56a43198ac2299a189c7b91d290bee1858cbe858b39240d1833e84cf525c96e802324de1232121c2430601080e39685fa83ab13fc25441c38ec651ba0c1c74b0eca201a04cc6a90131030e35b86bd077d01a603480c3058901a6034830b132a0ed4365833b0f0a50cc1a583cb0c35030e034830b0d961e1494d874f0ece201a034c18303860c2c3c28069076a19241cc8f5303aa030c1a440698306070c034833b286616c48e78293057901a6185833b0f0a1cbc1d980690b26080a0e1c1830616099c19d82c528660ed471381c31ff50b162b685b111e5060e9d5830b069e0b141da825b056a060a162c30b069e099c19d82c522e6440ca4782fb0c92075403c8f531a1e335c0e194a70b621032162c2c50b624a6c33442c5858a1e1419d830b07950b16185834b06761e141d78464857b071420642ad8616260c1da42618f0a0e34130801e85271eec4aa42678486336a11cc14f0819086e2228a04842f0f74004406380c62812109c0370d9504fe109813e832f19f460383d309f6099a09cc05704c5012e0a8804a81cb03944f0857913c903964f280e50ade27aa072c9e501ca27dc2c1813881cb03944f281398ac627a2072c57f027203942c089e2827327d42bd89e481cb279c39389e509aa19ec9f789f305261bfc07289f1260225044f688e70e2a21ec448959f24fa52fc3a1823309ed03969f789f3270a1c544f68125044e27ba041d5bd1dae2d0a02fc5a109d22ce2027c313042d0036a5b94c700e6070406d805f282a4824006804f298e3bdc916832d1292365458d404f801a505402f94c700e652dc24d86cb132a20dc9168628801b4824a0a81c1298e01cc06d804b296e36dc08a800d01ca03340278139045e3f741ef8c1504ca30e4041848b191504e60cb8de6809f00340278dc51aea361409c8031045e07142d58fdd1b8e0f7c60a845504ca36fc156921c822b04540c281811b09045674d81971b3903ee0e285ad298e01cc06d81c50b56045477b8319065a2c3c07d94c700e6036c0e281151dee16ac18c922d08460cb4587858302da1cd42154115838a161c2c194c700e6036c0259209022a05b495b881a822b4ac4199405fa98e01cc06d81c50096017c90485ab038a1e443de85830b0e045411c816c80bf0714025873100be1c3c3e085ab0ed9) (ReplayFast.packedGroup 6 0x2d9c03f83c71486383404e407f80225164009806d00221efc5b3809d0e1e09e405380d500da004c0088b6d16ca0c6c8c988e9107e208c44d8b490f7e2d9c04e86870e1e1dfc086873102621474536807f1c0e290c73882fd0496037c760407f80222d945b1941d177658148918a4300fe2ca2053c01300da00443df8b67013a2db4343870f0efe1cb40538b490e4e1e6447488e71046035426a8125060a0ecc02b8a6d02ba2d8c5dd813682bb00443df8b670e1e4e5489681df04de04de7038a42824b20cc0088b6d0ef20c9c0ef8a5f16c64e5489640d580222ce2053c01300da00443df8b67013a027e3878278813b00445b6831b01ca3b2456d830702b22032036d22d00d9026e369826280db00f418d870f0efe17b400881c50e1e46a4072806d037a3ac408680a680db00440af401380220c6c00980bb0f6a0d3a009c31b00261c3c3da877f0e5646bc3e393a30022071428e80a72aea0cb408682fd162a18147404047858a3c3c70c81af1f51004e18d80bb0023004c2c1801100da1a640df832d008e2c4a036c0130b06011c5ad80130022233c008806d245a004c2c1809d253e05b404d8587000216c4600800d29c2541c5f2406d813a0044013806c813b004c0088583008e026c39a845303ce114204dc0130b060044110834e808f0044023406d87ae241400440138022029c2b18012808f158c053402987ea293482c4013802601b401480470022026caaa913704da0f5a04dc0110135004e01480470026531c6d18b130cf610b466a406d8022011c59b93ef0052219c0ae8b128053011c0088b370e6a05b494f8013013a44dc03689ab1e8206fc14594d10d965274014811707e62a841988205021a3a4204ec011008e026a036c011004e011c5ad806d01370cb4589406d80220e0c89b404780da011c04d809d0022027c1be8011014e043400880e528e63f0405792ed015a02346e580750afe1fe204fc013008e026c0088027298e30042118027014e00340a9842a813b011c00880270139026e0238011004e026c04ec32d1531026e00880470cfa16043c983d307725774072809b0e3e0cb456881731619026e1968b1c808f004405380110cf611cc801857f1a36011ca9f852f0bde3fec2d840478cf600442399003226e15fc01380130efe35043a982eb05161bc4341809b013a011c554409d81ca011c5b88ae1169e16d421f409babf61e6a036c011065a009c009859f16422ddc89b8d1b0b0215fc5c480a704922d5428f84d5024a2dfc1138b85008e0ddc3f583d6802748b4008c09d0022004c036891708e101b60368011013a1f043c481370136292c70380d515c5026e09b87890026004404d8e070ac6290204dc06d0e3e04dc1dc809f0d0e004c008809d0f86026c07281970ac60b8c56c409b9482026c51c4137826e158c00940d1903a034209bc0e5026e09943c58789013e01b43438013002202743e187c115b22d7423882af0ee629ac7c489150496037c474413784ca0274ac6406d8026004403640df8cbe0ee441188990f4209c2036c3130a65004e008806d15aa004404e8313002503565558b5d077a026e31880e480272cdc1978b448023004c2bc8010802703542bf809f01361a1c00880e5013a2504474883f166a2a740098ad501be160459140df81ca12fc234959304ee037a06ac0110f8215e45a0409b8afe16041898b550f822e24008809d013e2ccc25f84690bca2dfc04d8b7729fe2d1204dc0e516662abc33a8715122e0ee404d8e0715722b9c1028a7702b20e6c05b827c81372ccc25f8a4f1b0e1fec53b4011813a027c3e183130f8200445c48aaf164219ec023857f0b024ddc5278b55166648ec32f83c70d12026c38a8917168a0434a4d959f16fe208445b81c70b6629dc5e48406813756d45bb87df07ee29dc0e38b7e802315fc072809d013e0c4c3e080d5153e2d4458889410cf6011c2c088e911ca4ddc51f8b251136208c840923b18e20f1c0e78b4b0e2a245c59a8f9b021a16b4a9f809b1b0209cc8eb8a6907d6096c9608dd302fa57841b6801081ab160404f86870e4e1e64474889b01ca027418987c10efe03545558b1d165e004c33d804708e62b8c9bb8a4b081248ec17b907b14e62dcc3f583eb04b64b042378419077e4fec21382d3295e377477085ad034e475a06ac09f0d0e1c9c3cc88e9107e039404e831301aa2a6454d867b008e564c9bb8a37154e48ec17b81c714b9035604f86870e4e1e6406a8b0f013e1a1c393879911d220fc072809d062619ec02393770812107459d891707ae28f459182f72b26037e53387eb1679035638088e7112221dc04f810d063a431c26a851f09de17fc20491dd162e19ec9bb409d862630cc19d809f0f861f0404e8b8901aa0f445f588610b9a56d45bb8a6f0b662c8434594d7168903561898c33013a293c3e08b8901ca0cec04f87c315ce093406a8b5501be2d845a281370b9a1d4c1dc81590b022ccca4d8b7f288e08142d9839d14ed04de189809d168a15e41cc40df862602742b540d5813a0c4c2c68776813b0394619809f013a035406f894111ca420409b83b9039e16340f08ad50ac62b620f0c631211629020e7cad7211628fa09bc09f128230cc19d87c1122e17346ac871f06122e3c5a58b170b1a2cec2af844e81bf027406a80e506761f045718b510b1a)) (q (ReplayFast.packedGroup 6 0x44186427d8022156a13bc01107dd09d60088a5084e70044352424f8022093a138c011274109be0088c1484db00445d1426b8022480a12bc01123cd094e00891d0849b004448c424b80221f2a124c011088d091600887cc848700445ba423980220f72119c011163d08a60088a74844f00445e6422180222daa10fc0111429085e0088b7c841f00445ee420980222cc2101c011146507de0088b5283df004460e41e780222f8a0f0c011152907760088b8a82ef00445c1414f80222c2a09cc011187d04a6008871a813704a43a6875903c2026c2a8864081371d640f081390f56026a09cc0110f06078409481e7073e0e8433184e109be153c09c814f07be0a44051801f06ae07720a7c01102ed04e60fb814f0eb21d340f0812903ce0e7c2a4859b0b5a1f143c181ef0cc603943b18139260e0cfa09ccb0f0f0607bc2a785bf1b9613b466180b304122ea403c813906ae090c1018bbf0d5644a430241f78022053c3ac874d03c204a40f3839f0a92166c2d687c50f0607bc331854f0b7e03941dc87650ec6120c19f8245260e2efc67085e1091202cc5d4813906ae080c3559129054256dc2d992030e4e1c1c20041e78eb2026c0f0414f8022078409485810b1e053c3e641e180220f6c09441df80220f6a0a7c4bb07bd04a63ac874d0f0607bc0948313029e07140edc8cb09b63a62094c01102521f343c181db029e077c2a8866283bf1d4c864826b011216b474c41db82521d343ac81df03b6160c21c41df8f0607ba0edc0110f9a16b4465414f8e9a1d640be804282530044094814f0f8a1eec3ac8765229a077c4f581e11e9a14e2094c011029e1f143dd87830eb21d948a681df03c23d3409487590eca1eec3e286bb0d7e077c0f0914d071e1e0c3a681a503b60d5413581e708fa15da0f3d14d14b2127c179840d085e0a9a0edc7590eca076a0f0c31104c642141d884df081d077e8a6835303b70d14206414f80221f143dd87590eca1d8c671814f1e9a076c07281df06ae0d4c1f983450d3a0b4442b840c83bf1d943ac87bb0f8a053c3c1874d03be215c094c5bf0251077e1c7878309ae46841028e4f0be60d543ea41db8eca1d643dd87c5029e1d343c18103243607144a88e98829f09e415e411388ae116422640db87e61a74128835705a101661ac937100a100761c58059003a014413f80db00271eec00940db8ce60b5200ec05906861fb43dd81f70e6219cc19d808709020074328807905f2427c14f80db081900761848731071632641ba8059068607c40fb86730676120401b801d0c8a1944af381db060601c4a0f4087829608e202cc01102264a6c1c5873106761dbc35b86210c2a0a4c0438309069a19cc64c837521ce561402c86c908b60fec1df80751b2e101202cc0110f060162089c38b06120d34398814f072201c40ef811319320c3a0efc38b06120d340a787310806191433983030a81076e22e9364837f00441e6418580222e1a0bdc17b198a0614629417b82f606fa0e7cef9030a36220e3c01107bd06fe0c88c4e835f02c440a88508357380c0c28d6e8193033406488d4834b1aec35f85048307060c0c68fd4828f1e1498380c92422493c3d48d7300ea051c1db4197a5b616c20c1cdcf02f637320b9c57f026d057609a852b2392284a09bc0112bed04c6086800924c604c4643947305d2302a098d3070c4e302a086c3b9021904960088b5e821b26bc691868c81eb0a6c06fd34d06760fea06ac181010a027e74281a91bcd02760088216812b004456b83c516a500567a881851b3d004e467801480230044009945880db1ec414f403d809a210c160402784ae094c25940138022004c0368027012a1dfc2cd84d90e5e199a009c09d007a004c481403d8022027459c80112b4d009e04a87b50022004c01e8027154500f604a87b50026004401e802705c22aa204ac01111e6071404e80e500da025417f8525037a047425e8fd2812b004404a409d813a163406a409d81aa009c19d8011013e23cc0e2809d08e619ec072806d05fe14942cd87ab0f461e9c30781db0355035600880bb013f19ec3bd806d08e600449d188710e1e166c3ea81051152105204ec67b002201b468480bb2746027c2cd40958b1a02ea03fcf9916a901b62c780130b160044072807f038a01b4619809508c23e2c619809d12fa15bc51e409d8ade2b5204ac01116922b6c5b6897d148501fe0088fa1154501b600880272b4600443bf83d10616060c2064065867645cc032924c802b0cec07a40138636004405d801128b2005404e831b00da004c39880110f7e1c3c3bf859b184611e400881c500fe232c1eb94e707a901fe3a98011038a1dfc0b88103003e254404a8e990f16138c2734015863601b43df870f0efe1cbc611806d0f7e162c00881c5002a142425e8570802b0c6c009870f00da1efc03f809d0e5e1f542c5875309b2004407281bd038a1dfc081801512a211fc0478e990f160f5c0a1821f01aa35fc33082050b7e0d941668285266e12f44a140d58e5e1c3c3bf83f304f60d4c69485190ffe57aa04ec31b00fe01b4387801304f200440e287bf0e1e1dfc703809d0e62166c23c80d50876232c3c585bd056253042b78141167d035600881c5075e19040d28e98814f07441d28708813b0044387877f18464fec373942e80ff0044009806d0f7e) (q (ReplayFast.packedGroup 6 0x2b655880ac820316b41ed80b90201077e6b082f2802f0b3c20481df002e0a4c9fd81048387064c0cc8c2a820b30640728e9906e605d42228fef015b4eb4788401783be0a4c1fb80170812306418b8445052605d40ef80e502da154c0448a2b02e20fcc152831d06a60f0c88080ad00ee01d406692e3060e0efc1e381fd05ea070c5408a870542086200bc40902da077c18b817501ca3064222855312a2041c0828a2b082e1064161866d002d106634682490d0a001220bc29303be0fda18bc1df1d324fec20440059dba25e400284290d5e0c5a076cea51f723ed478884e901d9105660c86df0dce076a204c1df0811103e018818d0302060c7268f5c881b003c07286e30dda1e0c71c84050286146425a8c6e88131024167829301ca428c11087a9046e1112204c2cf1195101e0a2800c82a7054c00642cf83be101a141c28328122ad447e82ce880f07142d6840680830104887440785260022202c59902e61672200ce8b1b9a0aac74443fd830e337a1fbc7ab001106c6020803f03610ab62a9858305590f2e1e5859687eb120498e9340855b0d4c1f94177855a05da079c6ad01e5004e009817683c31ab40f0423d847a05da087c10f02ed04ee356813a81b7036c0bb41a5834a05da00ec01d02ed0e4e1c9817680db01b40bb43ef8d5a53821f1c6ad08a50f7e356841a87bb3d9c0bb40c3818605da130c26102ed01a603481768427084c0bb43db882e05da049c09302ed0406356810086ff0dfc0bb43d78d5a52e21ead58502ed06b60d68176855f0abc0bb42bb857605da1e4c3c902ed00e601c817682df05bc0bb43d39c4205da0e9c1d302ed0f46aa08176824304840bb42d585aa05da1e6c6f702ed047608e8176878f26540bb43c5ab0205da1e0cd2d02ed0efe34f8176877b126c0bb4225844a05da1ddd1a102ed0ece2ab8176876314dc0bb43a59e8a05da1d0d49502ed0e7e3128176873b39a40bb439b8d5a57a21ccc6ad138d0e4642d8176871f16ec0bb438d8d5a218a1c1c6ad0bcd00de01b817680e301c40bb437d8fc205da1bdc79b02ed0ddeae9817686e30e340bb436dab2e05da1b2c9a702ed0d8e283817686bb55440bb4355995605da1a0c34102ed0d4e26e8176869f12ec0bb434da8d605da1a4c49502ed0d1635692c280ab01540bb426b8d5a09aa199d1a302ed09163568244865f18540bb432d8f7605da194c7c502ed0c9e360817686471aec0bb431f8d6e05da18ec69d02ed0c6634d8176861f1a640bb430d8d2e05da185c67302ed0c1e3388176860b18840bb43038c3e05da180c6ad0d550bf635682fc85ff1ab418042f185e205da17cc6ad0c590bde356862285eb1b1c0bb42f38d9605da10ac2152a2908a69bc822885d7080c0f742e991ea057a171c2290aea29b2170c3ed05bf0c4413841e99bfe3982055c0ab102607a200dc2f500350b6e7db8b4d034e36aa100d389040107c64d687ae83af1d240eb4151879e07c2015c151005503de23d80f6827b04f476d417782ee2cfa123c9b127f6091c1db41778af605da169ce9f1d5e3aa48eb85e28347392c79a81a31f550b463cb8fb885430c7c5298a8306463c8c0d18e2c846b143c71d93ae82b74fec00b4159a3f6412a07ec33b0e624dac94d81d5103102f605e82351ad903ce0ad815901e60a8431a80fd0df62b7a162c74103c9091e37086e90ba6091a073c0e7057104fe6059451027d0ace1598d94843f087c68342b38a5e2f92124c6ad04910ab62ec8514839b234c76981cc844335146358e08834306847e2405d8e2201743b686170489081e11c848f038d080e1f680d483e309543c284a9055a07c4033402f806600ba0fcc309010a0144042827283df09f459c857b04fa08820f3c73b06761e0c24041e184aa19e40fc911f28b9065e78c81931e75058e0c2857b1681053e7c68f27034638ba09cd2b70519035618988cf01a903ee830911520cd0356189958b01ca04e406a831322f2161c2c4814f0b0630345458c21084e02dc9a9816325b60b1407d416382c63ae42d841639cd63f4445592111bc9053e09c80d50b12160c5ea413981aa0c4c8bc85870b12053c39b816303c204e41a481e68273065c2b4813883c30c640f041978a960acc05b8729084e17a4255820702362b220b1c0d50ad2080a0a7c0d5062645e42c385890ad2080c0f381ef03c204e40a7846d077622340b140fb8c722c0450e8a8b17aa03ec1f180b70182236c72e8e59090a2e9a07dcb01181a28745458bd50866308206ac0e50626161c0008589032e160c06a83130b0e00042c182c50e6e16240cb878102da2e5c2f98145067603ea162c737062645e42c394ab06221094958412f9376044c0979062843f17bc7ee4131858a48441db40d5826204fa046c1c704ee002202ec76f01361da2014c245003a092a012c24b0011008608a810901d202a404680251a0e4b741488f0d0aaa0b44010856f005216ac0af4021822a042496e8d07052203a40548025011a3c342aa82d10f061b7c01086f500ba3b5ca3c8b0f043e39bc06a84851ef90b4636f842129e64d2a166cc99022904ee135813a858b096c92742bd8f060b7c1ae409b8716026a041c54f07f9004600880828567004422f42b180220dc2157c01106510a9e00891a6854300441b1429f8022153214dc0111a390a4e0088f4c84ff) (ReplayFast.packedGroup 6 0xb4c0dd82ce81770c5c1558e9f03263aea05ac02d27f600d2050d3fb014102c67238e3f1ca60b1472a40a19bb2064c6e7403580ca027c2d68069008e0fac1f0802d0f0a00d40588445017500d61888255076a019404f85a90b5a15fc2cf810d061601a402383eb07c20394016878504ca031c8518ce10196191c01a8327050a06542be889f033a366405d80d7068e073c77690f3007e359c01781a91b8220246c787e5016a122c0504035819600d41e040cb9f86155201ad0a3177e0374670859f063e030c0e5834108fa227c0ce93bd045e37a41bc85e102aa330c26880350ee9031e1888255076a019404f85a90b5a15fc03c859f021a01a402383e101ca1e1413282811b960a44145835906ce0daca6084c916de53042b88f6b01ca372c06387f90c760f042fc81292672174471b84cd01964b7c74940cb9b9e393475440c78ae23dac03e80751b2e030c2aa8ee90dbe137c8ce80611c6e133489f4079813e01942d68069008e0fac08583e1013e0a04063803100ca167c086830b062200b412a857f0b52032c03c8075019a03ac05281eb01c20e8c00192b729b60c3418f8cd70882382c0cc818d01d9038608584c904aa0ed42b894c11d1a0a4411780e121be042c20740e181ca09543c280c307921fe42aa830d181e0382065c065013e16a4034804707d6042c1f08281018e00c42cf810d01ca0c4412a878504ca365c06183c906460c3406e80cb076a15c42aa94c10522303c09780e106b20d9c2648e0b1c6e44fa070c10b006221fc0c18181031a06bc7b190d51b85032e086810b008e0f8404f82811b2e0f2418683230f0a095406180650b5215fc03483eb018e09941d1816502ce1544988946d1ffe3b7417a8cd702260a6c13d846515020b9c0f9832a8177039414090a301960d1c0d5409f862200b412a809f076a059405d802d00ca054c1888255013e0ed4aec81b905d6002414f8157008e0fac034948d0b3e04341f080e5004215fc24184af06f605a4341923b225e23ac40281b3036a06647778ef31dea352c0bc84f30af6089a04fc069008e0fac072802d04de046ca7692db02a600340a58145022a39bc148828b01c2027c7b78f0b1f023da474d84e908aa083204fc181013d046e09280e4821b0924034804707d60394016810d02360496176810882370c4412a810d076a0924034804707d60bac01692db004219fc2578473211e54fc38c82a306020ffc270829128ee007a086c02d021a576402383eb07de154c2a881670746092403482eb04aa00847ee84af014a1c64698830105360b0a086c165008e0e8c124802d0177045c346406980ca160409b4021801a052c03a802126220e8c7ee4065805a02ea023c02d0176011c2c28069008e0c4412a83b70f0a1604032806f049201fe1a48f0c80df0394605844525a603e4a394065808e0194152831104aa0edc0168785214603fc95b86270aca4b4c1548345076101a60238065054a00b4a768073001a051441685812955011e03282a5062209541db80e5005a01a41f4807f0176011c0dc94ed298e01cc0a9854700de0dbc4168b2526ea16b40ac4047805a039412a908506220edc0ab8065054a04c403483e905d601fc05d810d04920c2c95088eb100a1e1413284050aa616a40018167079a030c18680dd008e055c072806f036206cc21a8fc51f3a3f1c498813525ad011e1f48265031a064408d8dd303a203bc0f483d92192115c14882f5008e053c6f480330279046e0c683e902ae046c8518e7d036e21647718ec31d9600fc5928b2f1262148c09e410d98164a34851818d1dcd01fe0b980ba80d30bac03481dc80df0c44152813101ca02dc70e94151cc501a617586d480cb01a4114807f0ad200b436787eb04aa42141dc82eb001e04342c0870500de0194199410d8d9e1fac20282af0cb6102c03784110e4a2dea03fc7eb04aa4214175802d0f0a003c0b9825700fe0494157858108161e64474883f0412085c0c2959303ed01fe2a5840509ca159c119406985d61ddc1758a7705d607741758b89005a1b3c12a908507720bac15787eb001e05cc2c08b7f0cb61e1c46f883f00fe0b5a032c31104aa0edc96993890f0a0c2c01e85210c8e0c2c3c28445005a09548fe82b909320a749298376807b09543c283b106a604c2016c255079e01a4124803d078a00b45cf924d011209541e7910306761e14232815106b6041c0f1844a805b00f41e78069049250543c28255078a111406e924d22060d34086830b24920194125808907c2265c18d80f908ce348c44e833506e200b42c682dd018616a41868369113e0bd46f68e0b025e058c0cd857b126a2cec59e8b45287e4c0a0cdc275042e090c29481dc807b01a4124830b249a1e1419181a507920b7412a83cf220649343c29389007901a61e78069033625eca5b814b173d066e1e7806900e6531c4cb819b03bf0c2c1ee419b801201cca6382f90332066c0ef80851b9104361ac8c99173d01a61e7878500d211140784069879e0394034800904aa440c4cb924d01e202240a88059021a05940f1873b05ee07c21e1c16f04d90bd687f844100f23e4a173cded1dba0b9c17a8317a5c6064c0cc8ea085eb08c417a42e785ce24aa17ac0dd227d0b9e4a58603128d0b3e47f82e685871cec08c42a181ca4c1c51589be85271eac12241fd94b2)))) (q (q (ReplayFast.packedGroup 6 0xce01880331cf23ad40d38dd0806f039475f82db12160e0441d917f049a172c4894027826e16a404d80170622160412a859f0e7e09941db92c1004e132419f85711d1a0a2c148930711aa53040c1822f007e00dc01f822f11aa03946e5836700be067c74b840108aa23fc90e405f807e08bc73c8e9f1d3a3ab415580d1062900de018818d03023d842748fca804f3e6c008401b868a0afc30e401382e6516400d8013002e0bac1228255070e009c0e2801701ca091c2c59473260e302c289827d167215ec10782532469006e009801704aa05bca2c83b306220c2c0bb84d9038a0e1c0a1802700d2051c9fd801b006e0244065805e81230714643405f838a15b40af4037838a017c072402789b2005c1d1908f05d1004e1e7858d02da05cc0a1929b0142004c20294ad060a0c0c197831f038a009c04883f3006e103410883c2806f0d9c0938437006d02460b9858d07164e349758091024e09b468180a50c79028612280a1014d009e328802681131cc4201929a80db022419d835b08ca01b4096410b86160f1c84c81de8207004c08e40f79a1a0bca078c1d5238d035e139818880d31b2403440cb85160294179821306060732063c17f00c7018c07240c581e228ac34640ad81ca0f8474c9409038602b205cc3bf002102661ae8f0c810316c430d82f280ff0e9400840018b0e0004049404181ca39f4605402b82e630640158e9900820ebc19482f301fe0eac063402b80f60ca4015817318324feca1883af0cce4c443a484f880f750cc2d840418d1a05cc74c83af00fe037439f8c1901ca16a406383ab01fe198c76e84c900f60c5c357823100822e8203dc1731d320ebc60c80c7051200142a983ad075602243fc836b00fa01ec03a80b9262234c4a1c81ec808311646f08197034600c4020402b8056026460c8a2b0056348c04086c927f5026607c849909f203c423180c501ae05aa03fcc19011e111474c84f901f24b4c06b80f0805700aca18807f049203c203fca2b000614ba015c2490d1900160158021002e01fc1d583a301ca1e1404c8fc11a460224313816b020e001407f80ca8133005c1d683a307c203da015c02100fe005c1d183d702b5008600b807f07560e8c9c48785000600ac0818021002e000c1d183e105321c2c03d823f0482434414081530131040e0b980e50996348c98884450112189c075816b11c2001407fc685086216c2015c017000601fc1758405075a0e8c8a493890f0a0cf433f84e523de12e499b94b51a46189c0b5802b250e0a1c0f0841e8057039480d9253000a054c01580998b5a1dc2010c01707c2026414780ff020600841404103802e0eb41d189d081ff005c1d683a307c216b407bc9d10501026600b807f05d610141d683a307c21e14a6d892501ee16b414080f921a205ac04c834481ef249400b83e100420a049dd85b08043008400b407f8126101400b8785075a01fa076c3d10021038618e82f1058e0cca06fc14b296d035e2a887550e920462065c0170006092404640c7802e28ac20a82c08177000c0b68cdf016f139478640b586a612c4199405f808e00f402f81d081631cac3c087ab0f4e020c7a384490c2208e2053c5950f0210f40fd84fd02464a6a050c2eb0e561e0400b833b071610f418484fd184e16443d5936d25d6449c22483e50476326411c827f1ada03dc0ec821c813f0a3410d94fa812f01e412540938b0e0c4c03c830f0f02080c39b88cf0126028404b8981013d02863c0830f00f20c4c10187370126037c00b409f82da025c4bd837f047206fc6aa4097802e0c246b6834b0472130c1d0409382da16c400b833b080635cc0ed8239054e0e8203cc58303dd01b626f82bc80cf019c00b406985be005a033c003011901961248c0a80bb05140e080e90a8e0b32023c8c507cd00f66e98c2a806b006c17582448037000c3c2830b06520cb402383a7003645249c48035007a03fc1308598807b00f42cb40358eae0f2a00dc04700060ca419682550766006c0a1859a803709541d98047006a000c19481c507460cb4072801b0b360174053815e8037000c1948047038a1e1401a83a306660cb42a983cd00ca259c00d825880cb326401a83a306662ce403281a10af6094a032c0e5098a0fa4171404780ce011c07f816b0aa6000c19481c50f0a011c64c806701fe05ac04d8065099209541d9832d173e0d5490880e50e7e099406183c9061a0c8c80d8cd701ba382c49f8069029a166c2648513025e44fc75f406981ba07944b382b1165229b405b80b080cb471c3ab8278808f019c0018329065a1e14023874b0eae040c0b5827900c9019e18582550f0a025c044806c80cb095418582d4808f000c194832d0616095416a8003065a0ca412a8785008e0d242cc805d8e5e05940b3847309b214640e4810e808f000c3978329065a0c2c12a94db008e026c26c805d03ae1772023d34f007b000c39782550f0a16640e983b100ce4b1201ac3a3074e0f3c185800304aa1e14222803d0c8e00d404990ef242201dc0d683d50766080201ac2f105760db40d68350805b03940ce84451b25000e001806905d61012001c10d061601a402383eb01ca00b412a878504ca019404f80790afe16b42d48035074648440b380030aa60c8c186831f203601b406e82f519ae38dc09780a1016a3b7418b82310176) (q (ReplayFast.packedGroup 6 0x8e400180c4800b005c000823902da15440df8c1905820414001c5ad013900060008007000a000c00b816d0b1a002473e8c9900a100260048007000a000c00080c50012001c00d8005000605b42c08553001e3064000824906a60ab4076820505420dca004c01b000e0014001816d0b02005c2c694f500161cec2218553000220042d685ab003e0f7c004890f012a26b407d4005800a001c00d873100160c44000888f183205cca0a85ab0a8e4a6c006804b00420dd46138771002204042f584ae800b001c00d87310016095418880010a7e223c0078c1902e600ac1d786c901fe00144e8855322da3a642c080eb0cda02a47ff80c100720bfc10a83008037001c00d8017006a09540e2800113a21a3200dc01d000e306400d86c8803b071400780070002000c12580c48037001c60c80010036000c01a86dc803707140078007000205b420a858d010e4c72007c00700021cdc9bd800b8036005a003c001000e002c00792c7002e00740e28103038a009422482930db9009612480c6803b000400792c7000e005c39b800b062605cc06a805900c603d4683400f80024e5c0008007002e08141f98449001e009457d8f70801f061c0008007002e0fcc22482051ef6092c2d681931eb1002e3c287810f0608141f9833119a1001e00092c1002e001c007800b003a0ff4004401d848a16b411b400b80161aa400092c1002e001c00794930676007412482450b5a1cc48f692990f520fec01d8294803b002c00e80012582005c07286dd007d007600580012582005c003800f0f0616342c08029006d002e00092c1002e001c00784050f061634005859b0f5251f42d686dd07be3f7406f8d0c801f233c1f884490491002e98392c1002e0cec00080e50f06003c0758287051e365c00582b721820e2426b400fa582005c98380070002039400784490492341c64c8b96801f21f4960800f0dce36ec0c5400fa582005c3a99493057a0a8c0084007a582005c128800105e20df418e8007047a315c1f88369080a020c3c18352800f001c18e800106fa0bc4960801706360944152826501ca0ecc00783bb2b0e0d5c1b4805103f206745df822f01c60b944178839219e04440dd8cc50805003e1288001061614841e99415046d001e000837d2582003c0039306801f0bc443e80e0800f09441858001072e08dc29040018002000c00b8309000e092400e800f02e6024c013839304a202e4202803326e2038419f8637017e2ad4139838900d500ce00e8001000e09240078093004e094405c840505e20a942d485ad0616000c00b830906360394019804101ba2efc06d889f04320672020c2cb05921b8c0bd837500aa51e2019c001003a003c00385ad0492024c01382510172101418e82f10726000c00b95a5016a02fc0bd86ef07120a0a013c001000e092400e800f012616b40b9830b0006005c07283f3040a063c1a1833926e21bbc4df844501ce03b4192849d1e190076000800704920c2c001801701ca30640b6809700f200442cf858109060f441bd83f9068211cc79683630b5a16a400d82ad05160a440ba8a2b04d20c7c0e88205041603bc064803310fe3fbc6f48f15145a08c4a6440078002000c0728007003a05b403c83d3003e009c47981bd02c1009e0008007003a007c001816d00f20f4c1f980e50b0216c4908813e803f000c0b68079002e0f4c1f9858d02e201cca63805d00361cec10e836f218225ec074810a803b001c0008003001e05cc049801300ba0f4c0134013803a0392003c0e50026001c00ec321013d001e00e8013000e00040018173002e017409b87830ea6160c0418667004e1f74270949300220454051801e807f038c05d402781ca0fcc1028b97109236a200ec0130002000c00b83b901ca1b8c37387370e76027c1ef890f004e03cc4d68f82802700040018007002e006ca7a816d0e76004ca6383df0022243c33f841f26ed004e0b6858102e230640b98017061203942d88ffb28664704a39813f00da09ca003c00f00031cc40098001038a001c71c801d002e006c184838b0112035a00ec001002638e400381c50e6203941e78255003a0bac2cd834f006e0e8c0be93fb28e61c442228297008204fc6058ffd0ee20e6409c4037838a027c072401d97ce0fb42cb40078002004c00e8035000d007600b801d005202c40504007879e09541708597048a0ecc2cd4001800216b400085ab2536005c0258407184e37cc1d18007004f423c0084007800216ac94d804b0e62101c00b83110ee21db438883750406531c039840507b61fa42f585271e1900060008311079e001c009802704e216c41d791c70f3e098a013c0010f0a001c07283a3013d000600380130e62039400b830907164a6c00d8001006e04241a193711e8e0b64502400780261cc41898329000e0c241e7838b0b5252b400d8027080a00dc05b817b04e64dc49b583752a120b2c6898361070500de1f9820526d64dc40c74027a95a1cc43a98083002219fc9bb849d01464c4c15e8f4729260fca00dcc1902da154433340078652004c398873f077209940728387002e0c4409b8581013616a401383a327f641fc0b2816702fa154c31784c902561c443aa807506a2470400d89b91aca03747c98235025e00dc019805f231a011401f80071bbe02ac718405f9d960bbc0c681a71bad) (ReplayFast.packedGroup 5 0x1b72003c73100021e14960845b119607d40e34005800600042d685ab2536071c00b800d04ee0c4403a814b1aaa0ed400c80ae8007000400180070b5a0014004814b010a0704a5b80f7001e0e3404e87eb03ce0072007c0070b5a0014004814b296e02141de807e8013000c00385ad00e60004004811525ba525c0748023218207e46b6878504ce07fca6885d517ca0bca004c30912f608b41a592c10471001e00180070212000c0038009049215c400088cb04721e140e3833b0b7e16a426492c11ae60bec15a94c11d1a0c6c2cf800f09461604784805b280a21b2007c5710002232c11c8785038e0cec2df85a909923a349608d7305f60ad4a60822f1f82060c0698203063605cc2cf8405009200442418473060e11d4061812f0c661342004c0010006001c46582390f0a071c184833b063635cc7e081830b3e03946e58181031a3be400482490b5208947b08571163213a422a8a1302ba1fcc909886f099e097425180b31985001e0018173000203949b88007047206fc3d48fc10441001e0018001000e3f04a7d8001000e3f04101824901da0264202400780064b04101878501ca05cc9b88001137e001c00482490b5208940078405198e0c443c2834906ca0e741cf805504be3e441348374801f1e140218049002212b41a1908f08e60dec19d84df01860fd403e80608013000c00940078006080c3c280e502e64dc400087a9068e071c1a18339035600bc0e78015005a06a4099822b1eca000c07283470356073c0d48d8f019e37ac2cf82490b5203b46cc8ce1080a1154aef400580020232001c003000a001c004801d07d6000c1018005000e002400e825b00ce101400d800e803b000409d856907c5006e03980010736104c4db80bf07be2124159400f983216c4078806e8013001c0018203000a10141c88f0c800f000c1018005080a05cc000824901320c648a48c191f824bb4880862723e60d241b28377075a04840298ac8800b05cc0018c190b3e000407285510aa6059c2c08005000e092400885a90b5a03b4241838f060e14bc7e093c708ea01dc03a80cd256e21fc6f48009062e02b41b983ad0582030c1ca82771dba082c529838505a100266f4887f1832000407281c7049e0ea410380bd008e00f407781d101863fbc19b835f1f9a00c411191b6800f001400181650aa605cc0008007038e093c00485b12886003ca39816725da4f1c1c780810179003e00080e500ca3f04a394009983215440008007038e350c00280730bde00441e8839b07be3652003c0050002087c3468005800a4fac03d40058002092406c80ec800705b40028a2b0006092407640038002))) (q (ReplayFast.packedGroup 3 0x41c07c82071d3100260018731000a002c1018c1900020fac29f81c7040e0e2c07e936b25d6015c0278c9902920bec2e4804d295a173c2de8404800f001c0018005001205cc07c8c19075e1b2408b400980061cc4002800b183200040728173011644041d786c9040e09dc01581fc800f000400180051932001c19482fd0e62002c0b992b700ea14bc26082a926f209aa003d4510b6100160b9800300020014003832900124b0417e800f19320034a60400f80020bf4072800d177e3f046c8400d800209ac2bd8140801300040728239037e1ea44658fc126e20882003c00502e6000c00085b10a7a001c00b8239046e) (q (ReplayFast.packedGroup 2 0x1400080070bde000c39880090aa216b41038fdc8013001400080070006306400481c7049e16b407e4009800a4e2400080070bde01cc001873100160c4429f91ed045a054c025840704ee11dc1ba821d001200340384009823e41cc1ed88d70281001e00280030e6200040048007011e3f04908858102d6) (ReplayFast.packedGroup 0 0x7bc002800727d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35302 : (runProg 6 (evenMask 217) (s35302,get4 s35302 0) p35302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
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
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h104 h106 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35302 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,(R Z7577 u64 64),(R u1 Z4 1)⟩,⟨Z914,(R Z4998 u79 79),Z914,Z914⟩,⟨(R u65 Z1698 65),(R Z5780 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R Z6916 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z174 68),Z3725,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨Z1919,(R Z6078 u104 104),Z1919,Z1919⟩,⟨Z2805,(R Z7047 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4203 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),Z5562,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2220 111),Z6364,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2950 57),Z7179,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4520,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R Z1418 u27 27),(R (R Z5647 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u111 Z2429 111),(R Z6742 u104 104),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7391 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3530,(R Z7659 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z5034 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),Z5828,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2710,Z6939,Z2710,Z2710⟩⟩,⟨⟨Z251,Z3787,Z251,Z251⟩,⟨Z1127,(R (R Z5344 u32 32) u96 96),Z1127,Z1127⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6146 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2844 117),Z7070,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4372 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1300,(R (R Z5597 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2248,Z6486,Z2248,Z2248⟩,⟨(R u57 Z3001 57),Z7202,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z708,Z4613,Z708,Z708⟩,⟨Z1475,(R Z5671 u106 106),Z1475,Z1475⟩,⟨(R u46 Z2465 46),Z6781,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3237 u47 47),Z7429,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7753 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,Z5866,Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z6973,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z323,Z3835,Z323,Z323⟩,⟨Z1163,Z5399,Z1163,Z1163⟩,⟨Z2038,(R Z6232 u64 64),Z2038,Z2038⟩,⟨Z2903,Z7108,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4442 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1330,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1330,Z1330⟩,⟨(R Z2290 u106 106),(R Z6577 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3072,(R Z7259 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4704,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1508 14),Z5707,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2560,(R Z6862 u64 64),Z2560,Z2560⟩,⟨Z3302,Z7454,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3682,(R Z7832 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5234,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7007,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3880,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,(R (R Z5517 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z7138,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4468 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u91 Z1377 91),(R (R Z5631 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u46 Z2354 46),(R (R Z6672 u64 64) u104 104),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3095,Z7302,Z3095,Z3095⟩⟩,⟨⟨Z869,(R (R (R Z4979 u32 32) u79 79) u96 96),Z869,Z869⟩,⟨Z1553,Z5746,Z1553,Z1553⟩,⟨Z2613,(R Z6895 u104 104),Z2613,Z2613⟩,⟨Z3359,Z7499,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z7633,(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R Z5008 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1712,(R Z5787 u106 106),Z1712,Z1712⟩,⟨Z2677,Z6922,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1115,(R Z5275 u106 106),Z1115,Z1115⟩,⟨(R u46 Z1938 46),(R Z6100 u64 64),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u53 Z2809 53),Z7055,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z436,Z4243,Z436,Z436⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5579,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z7183,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4558 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u91 Z1423 91),(R (R Z5651 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2435 111),Z6749,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3197,Z7400,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7677 u64 64) u104 104),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z5041 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,Z5838,Z1787,Z1787⟩,⟨Z2716,(R Z6945 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R Z276 u78 78),Z3799,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1134,(R (R Z5348 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2001 u47 47),(R Z6166 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2848 117),Z7075,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4392,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1314,(R (R Z5601 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2258,Z6502,Z2258,Z2258⟩,⟨(R u57 Z3013 57),Z7216,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z716,Z4642,Z716,Z716⟩,⟨Z1481,Z5685,Z1481,Z1481⟩,⟨(R u111 Z2486 111),Z6785,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3246,Z7435,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R Z7768 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R (R Z5123 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5958,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z6983,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3858,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1169,Z5408,Z1169,Z1169⟩,⟨Z2052,Z6246,Z2052,Z2052⟩,⟨(R Z2909 u104 104),Z7118,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4448 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,(R (R Z5618 u32 32) u96 96),Z1336,Z1336⟩,⟨(R Z2294 u106 106),(R Z6606 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3083,(R Z7266 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4732,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1518,Z5719,Z1518,Z1518⟩,⟨Z2584,(R Z6883 u64 64),Z2584,Z2584⟩,⟨(R Z3312 u96 96),(R Z7460 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,(R (R Z5238 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u53 Z1874 53),(R Z6026 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R Z7016 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3884,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1207 u32 32),(R Z5522 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u46 Z2149 46),Z6310,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2938 121),Z7150,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4482,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1385 91),(R (R Z5635 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z6710 u64 64),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3099,(R Z7319 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z885,(R (R (R Z4983 u32 32) u79 79) u96 96),Z885,Z885⟩,⟨Z1573,(R Z5756 u106 106),Z1573,Z1573⟩,⟨Z2639,Z6901,Z2639,Z2639⟩,⟨Z3382,Z7510,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7643,(R u1 Z16 1)⟩,⟨(R u91 Z945 91),(R (R Z5017 u79 79) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1735,Z5798,Z1735,Z1735⟩,⟨Z2693,(R Z6926 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,Z5296,Z1119,Z1119⟩,⟨Z1947,Z6114,Z1947,Z1947⟩,⟨(R u53 Z2820 53),Z7059,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4280,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5589 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u111 Z2232 111),Z6418,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2974 121),Z7192,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4579 u106 106),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1435,Z5661,Z1435,Z1435⟩,⟨(R u111 Z2444 111),Z6767,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R Z3207 u110 110),Z7406,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,Z7692,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z5049 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1796,Z5845,Z1796,Z1796⟩,⟨(R u53 Z2728 53),Z6952,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1153,Z5352,Z1153,Z1153⟩,⟨(R u111 Z2018 111),Z6174,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2880 u64 64),(R Z7081 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4425 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,(R (R Z5606 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2268,(R Z6532 u64 64),Z2268,Z2268⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7238,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z727 u47 47),Z4654,(R Z727 u47 47),(R Z727 u47 47)⟩,⟨Z1496,Z5694,Z1496,Z1496⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6792 u64 64),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨(R u111 Z3257 111),(R Z7443 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,(R Z7803 u104 104),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),Z5131,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),Z5970,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z6995 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R (R Z5509 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2056,Z6260,Z2056,Z2056⟩,⟨(R u57 Z2921 57),Z7126,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4457 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1340,(R (R Z5622 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u111 Z2334 111),(R Z6628 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3087,Z7293,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z823 1),(R Z4935 u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1533,Z5726,Z1533,Z1533⟩,⟨Z2600,Z6887,Z2600,Z2600⟩,⟨(R Z3316 u96 96),(R Z7473 u64 64),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3694,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R (R Z5243 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6038,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),(R Z7030 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R (R (R Z4072 u32 32) u79 79) u96 96),Z387,Z387⟩,⟨Z1212,Z5540,Z1212,Z1212⟩,⟨Z2189,(R Z6326 u104 104),Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7158 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4490,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1389 91),(R (R Z5639 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2362 46),Z6722,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3103,Z7353,Z3103,Z3103⟩⟩,⟨⟨Z895,(R (R (R Z4987 u32 32) u79 79) u96 96),Z895,Z895⟩,⟨(R u91 Z1597 91),(R Z5761 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z6906,Z2649,Z2649⟩,⟨Z3413,Z7520,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7647,(R u65 Z24 65)⟩,⟨(R u91 Z958 91),(R Z5027 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1750,Z5808,Z1750,Z1750⟩,⟨Z2704,Z6935,Z2704,Z2704⟩⟩,⟨⟨Z225,Z3778,Z225,Z225⟩,⟨Z1123,(R (R Z5340 u32 32) u96 96),Z1123,Z1123⟩,⟨(R (R Z1972 u104 104) u110 110),Z6130,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2834 117),Z7066,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4305,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z5593 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6454,Z2239,Z2239⟩,⟨(R u121 Z2981 121),(R Z7196 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4584 u106 106),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1469,(R Z5666 u106 106),Z1469,Z1469⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6774,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7423,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,Z7736,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,Z5858,Z1808,Z1808⟩,⟨(R u117 Z2737 117),(R Z6965 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z302,Z3829,Z302,Z302⟩,⟨Z1158,(R Z5375 u106 106),Z1158,Z1158⟩,⟨(R u111 Z2023 111),Z6202,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2892,(R Z7089 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1326,Z1326⟩,⟨Z2278,Z6550,Z2278,Z2278⟩,⟨(R u121 Z3039 121),Z7248,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z758,Z4670,Z758,Z758⟩,⟨Z1500,Z5699,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6842 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3293,Z7448,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R Z7811 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z5170,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),Z5990,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7001,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3874,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R (R Z5513 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6274,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),(R Z7131 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4464 u32 32) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1373 91),(R (R Z5626 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u46 Z2350 46),(R Z6652 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3091,Z7298,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z849 65),(R Z4972 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),Z5732,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2607,Z6891,Z2607,Z2607⟩,⟨Z3352,Z7481,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,(R Z5248 u106 106),Z1103,Z1103⟩,⟨(R u117 Z1911 117),Z6050,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),Z7040,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4116 u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5544 u106 106),Z1224,Z1224⟩,⟨(R Z2212 u47 47),(R Z6348 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,Z7173,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z655 14),Z4506,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u91 Z1393 91),(R (R Z5643 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6733,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7368,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z903,(R Z4991 u79 79),Z903,Z903⟩,⟨(R u1 Z1668 1),(R Z5774 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,Z6910,Z2661,Z2661⟩,⟨Z3424,Z7537,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z7586,(R u1 Z5 1)⟩,⟨Z915,(R Z5000 u79 79),Z915,Z915⟩,⟨(R u65 Z1700 65),(R Z5781 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z6917,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z176 1),Z3726,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,Z5266,Z1110,Z1110⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨Z2806,Z7048,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4204 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),Z5563,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2221 111),Z6370,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2951 57),Z7180,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4548,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5648 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u111 Z2430 111),Z6746,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R Z7666 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z5035 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),Z5829,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2713,(R Z6940 u104 104),Z2713,Z2713⟩⟩,⟨⟨Z264,Z3789,Z264,Z264⟩,⟨Z1128,(R (R Z5345 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1977,Z6149,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z7071,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4377,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1302,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1302,Z1302⟩,⟨Z2250,(R Z6490 u64 64),Z2250,Z2250⟩,⟨(R u57 Z3002 57),Z7204,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z710,Z4616,Z710,Z710⟩,⟨Z1476,Z5680,Z1476,Z1476⟩,⟨(R u46 Z2467 46),Z6782,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u111 Z3243 111),Z7432,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,(R Z7754 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,Z5867,Z1817,Z1817⟩,⟨(R u117 Z2742 117),(R Z6976 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3837,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨Z2040,Z6234,Z2040,Z2040⟩,⟨(R Z2906 u104 104),Z7109,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4443 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1331,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1331,Z1331⟩,⟨(R Z2291 u106 106),Z6594,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3073 u64 64),Z7260,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4716,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1509,(R Z5709 u106 106),Z1509,Z1509⟩,⟨Z2576,(R Z6869 u104 104),Z2576,Z2576⟩,⟨Z3304,(R Z7455 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,(R Z7835 u104 104),(R u4 Z158 4)⟩,⟨Z1070,(R (R Z5235 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R Z6006 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z7008 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),Z6298,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z7140,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z615,Z4472,Z615,Z615⟩,⟨(R u91 Z1379 91),(R (R Z5632 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6682,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3096,Z7305,Z3096,Z3096⟩⟩,⟨⟨Z873,(R (R (R Z4980 u32 32) u79 79) u96 96),Z873,Z873⟩,⟨Z1567,Z5748,Z1567,Z1567⟩,⟨Z2623,Z6896,Z2623,Z2623⟩,⟨Z3373,Z7501,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,Z7634,(R u1 Z13 1)⟩,⟨(R Z941 u27 27),(R (R Z5012 u79 79) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1726,(R Z5788 u106 106),Z1726,Z1726⟩,⟨Z2679,Z6923,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z207 65),Z3735,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,Z5288,Z1116,Z1116⟩,⟨(R u46 Z1939 46),Z6102,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2810 53),Z7056,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,(R (R Z4263 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1268 121),Z5582,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2226 111),Z6394,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2955 57),(R Z7187 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4560 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u91 Z1424 91),(R (R Z5652 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u111 Z2438 111),Z6755,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3199,Z7401,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R Z7681 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z5042 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,Z5839,Z1788,Z1788⟩,⟨Z2717,Z6947,Z2717,Z2717⟩⟩,⟨⟨Z277,Z3800,Z277,Z277⟩,⟨Z1135,(R (R Z5349 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2003 u47 47),(R Z6168 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2857,(R Z7076 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4421 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1315,(R (R Z5602 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2264,(R Z6510 u104 104),Z2264,Z2264⟩,⟨(R u121 Z3026 121),Z7228,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z717,Z4644,Z717,Z717⟩,⟨Z1485,Z5687,Z1485,Z1485⟩,⟨(R u111 Z2487 111),(R Z6787 u104 104),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u111 Z3247 111),(R Z7438 u104 104),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R Z7781 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5124 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),Z5962,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z6986 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3859,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1172,Z5409,Z1172,Z1172⟩,⟨Z2053,Z6250,Z2053,Z2053⟩,⟨(R Z2910 u104 104),Z7119,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4449 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1337,(R (R Z5619 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2295,Z6610,Z2295,Z2295⟩,⟨Z3084,(R Z7278 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4908 u32 32) u79 79) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u14 Z1519 14),Z5720,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2585,Z6884,Z2585,Z2585⟩,⟨(R Z3313 u96 96),(R Z7462 u104 104),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R (R Z5239 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R Z6028 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),(R Z7021 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3885,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1208 u32 32),Z5530,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,Z6312,Z2151,Z2151⟩,⟨(R u121 Z2939 121),(R Z7151 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4484,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u91 Z1386 91),(R (R Z5636 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u46 Z2359 46),Z6713,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3100,Z7333,Z3100,Z3100⟩⟩,⟨⟨Z887,(R (R (R Z4984 u32 32) u79 79) u96 96),Z887,Z887⟩,⟨(R u91 Z1590 91),(R Z5757 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,Z6902,Z2646,Z2646⟩,⟨Z3385,(R Z7511 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7644,(R u1 Z18 1)⟩,⟨(R u91 Z948 91),(R (R Z5018 u79 79) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1736,Z5802,Z1736,Z1736⟩,⟨Z2694,Z6927,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3763,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1120,Z5303,Z1120,Z1120⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z7061,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4289,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5590 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u111 Z2233 111),(R Z6426 u104 104),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2976 121),Z7193,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4581 u106 106),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1436,(R Z5663 u106 106),Z1436,Z1436⟩,⟨(R u111 Z2448 111),Z6768,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3208 u110 110),Z7409,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,Z7695,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z5052 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,Z5852,Z1802,Z1802⟩,⟨(R u53 Z2729 53),(R Z6958 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨Z1155,Z5356,Z1155,Z1155⟩,⟨(R u111 Z2020 111),Z6176,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2881 u64 64),Z7084,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4428 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1320,(R (R Z5607 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2273,Z6538,Z2273,Z2273⟩,⟨(R u121 Z3036 121),Z7239,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z728 u47 47),Z4656,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1497,Z5695,Z1497,Z1497⟩,⟨Z2507,Z6819,Z2507,Z2507⟩,⟨Z3259,Z7444,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3637,(R Z7806 u104 104),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),Z5136,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),Z5972,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6996,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R (R Z5510 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z7127 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4458 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1368 91),(R (R Z5623 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2336 111),(R Z6630 u104 104),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3088,Z7295,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1535,Z5727,Z1535,Z1535⟩,⟨Z2601,Z6888,Z2601,Z2601⟩,⟨Z3319,(R Z7474 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1100,(R (R Z5244 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z6040,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),(R Z7036 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4076 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,Z5541,Z1215,Z1215⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R (R Z7162 u64 64) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4492,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u91 Z1390 91),(R (R Z5640 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z6725 u104 104),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3104,Z7357,Z3104,Z3104⟩⟩,⟨⟨Z897,(R (R (R Z4988 u32 32) u79 79) u96 96),Z897,Z897⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5766 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2658,Z6907,Z2658,Z2658⟩,⟨Z3417,(R Z7525 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7650,(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R Z5029 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1760 u106 106),Z5809,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2706,Z6936,Z2706,Z2706⟩⟩,⟨⟨Z228,Z3780,Z228,Z228⟩,⟨Z1124,(R (R Z5341 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z1973 u104 104),Z6133,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2835 117),(R Z7067 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z493,Z4310,Z493,Z493⟩,⟨Z1288,(R (R Z5594 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2242,Z6456,Z2242,Z2242⟩,⟨(R Z2998 u106 106),Z7197,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4588 u106 106),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1470,(R Z5667 u106 106),Z1470,Z1470⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6777,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R Z3233 u64 64),Z7424,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R Z7740 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,Z5860,Z1813,Z1813⟩,⟨(R u117 Z2738 117),(R Z6970 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z303,Z3830,Z303,Z303⟩,⟨Z1160,(R Z5378 u106 106),Z1160,Z1160⟩,⟨(R Z2026 u104 104),Z6206,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2894,Z7097,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1327,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1327,Z1327⟩,⟨Z2285,Z6562,Z2285,Z2285⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7251 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 Z759 14),Z4672,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1505,Z5702,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6846,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3295,Z7451,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3647,(R Z7818 u104 104),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z5179,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),Z5993,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z7002,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1185,(R (R Z5514 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u121 Z2123 121),Z6286,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z7132,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4465 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u91 Z1374 91),(R (R Z5628 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u46 Z2351 46),(R Z6654 u104 104),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3092,Z7299,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z851 65),(R Z4975 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5734,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2608,Z6892,Z2608,Z2608⟩,⟨Z3353,(R Z7482 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,Z5251,Z1104,Z1104⟩,⟨(R u117 Z1913 117),Z6070,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),Z7042,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4156,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),(R Z5549 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2215 u47 47),Z6350,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2947 57),Z7176,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4510,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1394,(R (R Z5644 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6736,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z908,(R (R Z4992 u79 79) u106 106),Z908,Z908⟩,⟨(R u65 Z1689 65),(R Z5775 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z6911 u104 104),Z2663,Z2663⟩,⟨Z3425,Z7567,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R Z7587 u64 64),(R u1 Z7 1)⟩,⟨Z916,(R (R Z5002 u79 79) u106 106),Z916,Z916⟩,⟨(R u65 Z1703 65),(R Z5783 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z6920,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z186 1),Z3727,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1113,(R Z5269 u106 106),Z1113,Z1113⟩,⟨(R u46 Z1935 46),Z6094,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2807 53),(R Z7052 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4216 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5564,Z1235,Z1235⟩,⟨(R u111 Z2222 111),Z6374,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2952 57),Z7181,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4550,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R Z1420 u32 32),(R (R Z5649 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2432 111),(R Z6747 u64 64),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7398,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,(R Z7672 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z5038 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨Z2714,Z6941,Z2714,Z2714⟩⟩,⟨⟨Z270,Z3791,Z270,Z270⟩,⟨Z1129,(R (R Z5346 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1984,Z6150,Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z7072,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4384 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1305,(R (R Z5599 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2254,(R Z6492 u64 64),Z2254,Z2254⟩,⟨(R u57 Z3010 57),Z7205,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z711,Z4620,Z711,Z711⟩,⟨Z1478,Z5681,Z1478,Z1478⟩,⟨(R u46 Z2469 46),Z6783,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3244,(R Z7433 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R (R Z7758 u64 64) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R Z6981 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3841,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1165,Z5404,Z1165,Z1165⟩,⟨Z2044,Z6236,Z2044,Z2044⟩,⟨Z2907,(R Z7112 u104 104),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4444 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1334,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1334,Z1334⟩,⟨(R Z2292 u106 106),(R Z6600 u64 64),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3074 u64 64),Z7263,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4724,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1510 14),(R Z5713 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2581,(R (R Z6873 u64 64) u104 104),Z2581,Z2581⟩,⟨Z3307,Z7456,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3684,(R (R Z7836 u64 64) u104 104),(R u68 Z160 68)⟩,⟨Z1076,(R (R Z5236 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z6010,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z7010 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3882,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1204 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2138,Z6302,Z2138,Z2138⟩,⟨(R u121 Z2936 121),Z7143,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z644,(R Z4474 u106 106),Z644,Z644⟩,⟨(R u91 Z1381 91),(R (R Z5633 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2356 46),(R Z6686 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3097,(R Z7306 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z879,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z879,Z879⟩,⟨Z1568,(R Z5754 u106 106),Z1568,Z1568⟩,⟨Z2634,Z6899,Z2634,Z2634⟩,⟨Z3375,Z7502,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,Z7641,(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R (R Z5013 u79 79) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1729,Z5792,Z1729,Z1729⟩,⟨Z2683,Z6924,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z208 65),Z3738,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1117,Z5290,Z1117,Z1117⟩,⟨(R u46 Z1941 46),Z6106,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u53 Z2817 53),Z7057,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4264 u32 32) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u121 Z1270 121),(R (R Z5587 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2228 111),(R Z6398 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2956 57),Z7190,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4564 u106 106),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u91 Z1429 91),Z5655,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 Z2439 111),(R Z6758 u104 104),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R Z3205 u110 110),Z7402,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R Z7687 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z5044 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,Z5841,Z1789,Z1789⟩,⟨Z2718,Z6949,Z2718,Z2718⟩⟩,⟨⟨(R Z279 u78 78),Z3803,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1137,(R (R Z5350 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u111 Z2014 111),Z6170,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2859,Z7077,Z2859,Z2859⟩⟩,⟨⟨Z546,(R (R Z4422 u32 32) u96 96),Z546,Z546⟩,⟨Z1316,(R (R Z5604 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2266,Z6526,Z2266,Z2266⟩,⟨(R u121 Z3027 121),Z7229,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z719,Z4650,Z719,Z719⟩,⟨Z1487,Z5688,Z1487,Z1487⟩,⟨(R u111 Z2490 111),Z6788,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R u111 Z3254 111),Z7439,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,(R Z7782 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5125 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z5966,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z6991 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1176,Z5412,Z1176,Z1176⟩,⟨Z2054,Z6254,Z2054,Z2054⟩,⟨(R Z2911 u104 104),(R Z7122 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4453 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,(R (R Z5620 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2321 u47 47),Z6622,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3085,(R (R Z7282 u64 64) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z811,(R (R (R Z4924 u32 32) u79 79) u96 96),Z811,Z811⟩,⟨(R u14 Z1520 14),Z5723,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2597,Z6885,Z2597,Z2597⟩,⟨(R Z3314 u96 96),(R Z7468 u104 104),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R (R Z5240 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R Z7022 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3886,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1209,(R Z5532 u106 106),Z1209,Z1209⟩,⟨(R u46 Z2154 46),Z6318,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2940 121),Z7156,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4486,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u91 Z1387 91),(R (R Z5637 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2360 46),Z6715,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3101,(R Z7342 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z888,(R (R (R Z4985 u32 32) u79 79) u96 96),Z888,Z888⟩,⟨(R u91 Z1592 91),(R Z5758 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z6904,Z2647,Z2647⟩,⟨Z3386,Z7512,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7645,(R u65 Z20 65)⟩,⟨(R u91 Z952 91),(R (R Z5019 u79 79) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1738,Z5805,Z1738,Z1738⟩,⟨Z2697,(R Z6931 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z218 65),Z3775,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1121,Z5308,Z1121,Z1121⟩,⟨Z1969,Z6122,Z1969,Z1969⟩,⟨(R u53 Z2822 53),(R Z7062 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4291,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5591 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 Z2234 111),Z6430,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2977 121),Z7194,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4582 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1446 u96 96),(R Z5664 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6769,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨(R Z3209 u110 110),Z7411,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,(R Z7696 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5060 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,Z5855,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z6960,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z296,Z3827,Z296,Z296⟩,⟨Z1156,Z5362,Z1156,Z1156⟩,⟨(R u111 Z2021 111),Z6190,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2883 u64 64),Z7086,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1322,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1322,Z1322⟩,⟨Z2274,Z6542,Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R Z7242 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4658,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1498,Z5697,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3291,Z7446,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3641,(R (R Z7807 u64 64) u104 104),(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),Z5137,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),Z5982,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),Z6999,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1180,Z1180⟩,⟨(R u57 Z2086 57),Z6266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),Z7128,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4461 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1370 91),(R (R Z5624 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2346 u110 110),Z6646,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3089,Z7296,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,Z5728,Z1544,Z1544⟩,⟨Z2602,Z6889,Z2602,Z2602⟩,⟨Z3331,(R Z7477 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3707,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,(R (R Z5245 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6042,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z7037,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4084 u79 79) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1218,(R Z5542 u106 106),Z1218,Z1218⟩,⟨Z2199,Z6342,Z2199,Z2199⟩,⟨(R u121 Z2944 121),(R Z7166 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4496,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u91 Z1391 91),(R (R Z5641 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z6730 u64 64),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3105,(R Z7361 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z899,(R (R (R Z4989 u32 32) u79 79) u96 96),Z899,Z899⟩,⟨Z1659,(R Z5770 u106 106),Z1659,Z1659⟩,⟨Z2659,Z6908,Z2659,Z2659⟩,⟨Z3420,Z7529,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7651 u64 64),(R u65 Z26 65)⟩,⟨Z966,(R Z5032 u79 79),Z966,Z966⟩,⟨Z1761,Z5812,Z1761,Z1761⟩,⟨Z2707,Z6937,Z2707,Z2707⟩⟩,⟨⟨(R u14 Z242 14),Z3784,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1125,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨(R (R Z1974 u104 104) u110 110),Z6138,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2836 117),Z7068,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4369 u32 32) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1290,(R (R Z5595 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,⟨Z2999,Z7200,Z2999,Z2999⟩⟩,⟨⟨Z706,Z4608,Z706,Z706⟩,⟨Z1471,(R Z5669 u106 106),Z1471,Z1471⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z6778 u64 64),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7425,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,Z7743,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,Z5861,Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z6971,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z306,Z3832,Z306,Z306⟩,⟨Z1161,(R Z5379 u106 106),Z1161,Z1161⟩,⟨Z2032,Z6226,Z2032,Z2032⟩,⟨Z2896,Z7098,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4436 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1328,Z1328⟩,⟨Z2287,(R Z6566 u64 64),Z2287,Z2287⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7252,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u14 Z762 14),Z4676,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u14 Z1506 14),Z5703,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3296,(R Z7452 u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,(R Z7821 u104 104),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R (R Z5195 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z5994,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R Z7003 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3876,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R (R Z5515 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z6290 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z7135,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4466 u32 32) u96 96),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u91 Z1375 91),(R (R Z5629 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z6666 u104 104),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3093,Z7300,Z3093,Z3093⟩⟩,⟨⟨Z859,(R Z4976 u79 79),Z859,Z859⟩,⟨(R (R Z1550 u78 78) u96 96),Z5736,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2610,Z6893,Z2610,Z2610⟩,⟨Z3355,(R Z7488 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3721,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨(R u117 Z1914 117),Z6074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),Z7043,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4186,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1230 u96 96),Z5557,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2216 111),Z6358,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2948 57),Z7177,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4512,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1409,(R (R Z5645 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6738,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7376 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z911,(R Z4994 u79 79),Z911,Z911⟩,⟨(R u65 Z1692 65),(R Z5776 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6912,Z2665,Z2665⟩,⟨Z3427,Z7568,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R Z7596 u64 64),(R u1 Z10 1)⟩,⟨Z917,(R Z5005 u79 79),Z917,Z917⟩,⟨Z1706,(R Z5784 u106 106),Z1706,Z1706⟩,⟨Z2671,Z6921,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1114,(R Z5270 u106 106),Z1114,Z1114⟩,⟨Z1937,(R Z6098 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z7053,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4228,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5565,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,(R Z6378 u104 104),Z2223,Z2223⟩,⟨(R u57 Z2953 57),(R Z7182 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4556 u106 106),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u91 Z1422 91),(R (R Z5650 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 Z2433 111),Z6748,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3180 u64 64),Z7399,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R Z7673 u104 104),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z5040 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z5837,Z1782,Z1782⟩,⟨Z2715,Z6944,Z2715,Z2715⟩⟩,⟨⟨(R Z275 u78 78),Z3795,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1132,(R (R Z5347 u32 32) u96 96),Z1132,Z1132⟩,⟨(R Z1998 u47 47),Z6162,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2847 117),Z7073,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4388,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1313,(R (R Z5600 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2256,Z6494,Z2256,Z2256⟩,⟨(R u57 Z3011 57),Z7206,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z713,Z4624,Z713,Z713⟩,⟨Z1479,Z5683,Z1479,Z1479⟩,⟨Z2472,Z6784,Z2472,Z2472⟩,⟨(R u111 Z3245 111),Z7434,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R Z7762 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5954,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6982,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨Z1166,Z5405,Z1166,Z1166⟩,⟨Z2051,Z6238,Z2051,Z2051⟩,⟨(R Z2908 u104 104),(R Z7117 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4445 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1335,(R (R Z5617 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2293,Z6602,Z2293,Z2293⟩,⟨(R Z3075 u64 64),(R Z7264 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4727,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1517 14),(R Z5715 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2582,(R Z6877 u64 64),Z2582,Z2582⟩,⟨Z3311,Z7459,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3686,(R Z7848 u64 64),(R u68 Z161 68)⟩,⟨Z1077,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1077,Z1077⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7015 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3883,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1205,(R (R Z5520 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u46 Z2147 46),Z6306,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2937 121),(R Z7144 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z645,(R Z4476 u106 106),Z645,Z645⟩,⟨(R u91 Z1384 91),(R (R Z5634 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z6688 u64 64),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3098,Z7309,Z3098,Z3098⟩⟩,⟨⟨Z882,(R (R (R Z4982 u32 32) u79 79) u96 96),Z882,Z882⟩,⟨Z1569,(R Z5755 u106 106),Z1569,Z1569⟩,⟨Z2635,(R Z6900 u64 64),Z2635,Z2635⟩,⟨Z3380,Z7503,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R Z7642 u64 64),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),(R (R Z5014 u79 79) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1734,Z5794,Z1734,Z1734⟩,⟨Z2691,Z6925,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z212 65),Z3741,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,Z5294,Z1118,Z1118⟩,⟨(R u46 Z1942 46),Z6110,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2818 53),Z7058,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R Z4275 u106 106),Z464,Z464⟩,⟨(R u121 Z1271 121),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨(R u121 Z2973 121),Z7191,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4572 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u91 Z1430 91),Z5657,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 Z2441 111),Z6764,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3206,(R Z7405 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3547,(R Z7691 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z5048 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1793,Z5843,Z1793,Z1793⟩,⟨(R u53 Z2725 53),Z6950,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3806,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1151,(R (R Z5351 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2016,Z6172,Z2016,Z2016⟩,⟨Z2878,Z7080,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4424 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,(R (R Z5605 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2267,(R Z6530 u64 64),Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R Z7237 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z722,Z4652,Z722,Z722⟩,⟨Z1495,Z5693,Z1495,Z1495⟩,⟨Z2499,Z6791,Z2499,Z2499⟩,⟨(R u111 Z3256 111),Z7442,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,(R Z7790 u64 64),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z5968,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z6992,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,Z5416,Z1177,Z1177⟩,⟨Z2055,Z6256,Z2055,Z2055⟩,⟨(R u57 Z2916 57),Z7123,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4455 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1339,(R (R Z5621 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u111 Z2332 111),(R Z6626 u64 64),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3086,(R Z7292 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z814 1),(R Z4933 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,Z5725,Z1531,Z1531⟩,⟨Z2599,Z6886,Z2599,Z2599⟩,⟨(R Z3315 u96 96),Z7469,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1097,(R (R Z5241 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u117 Z1900 117),Z6036,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),(R (R Z7026 u64 64) u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1211,Z5534,Z1211,Z1211⟩,⟨Z2160,Z6322,Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R Z7157 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4488,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u91 Z1388 91),(R (R Z5638 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6716,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3102,(R Z7352 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z890,(R (R (R Z4986 u32 32) u79 79) u96 96),Z890,Z890⟩,⟨Z1594,(R Z5759 u106 106),Z1594,Z1594⟩,⟨Z2648,Z6905,Z2648,Z2648⟩,⟨Z3412,(R Z7516 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7646 u104 104),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),(R Z5026 u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1744,Z5807,Z1744,Z1744⟩,⟨Z2703,Z6934,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z219 65),Z3776,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1122,(R (R Z5327 u32 32) u96 96),Z1122,Z1122⟩,⟨(R (R Z1971 u104 104) u110 110),Z6126,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2833 117),Z7063,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4303,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R (R Z5592 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6442,Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z7195,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4583 u106 106),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1447,(R Z5665 u106 106),Z1447,Z1447⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z6773 u104 104),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3211,Z7414,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,Z7703,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z5856,Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z6964,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z301,Z3828,Z301,Z301⟩,⟨Z1157,Z5366,Z1157,Z1157⟩,⟨Z2022,Z6194,Z2022,Z2022⟩,⟨Z2890,Z7087,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1325,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1325,Z1325⟩,⟨Z2276,(R Z6546 u104 104),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7243,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4668,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1499,Z5698,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3292,(R Z7447 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,Z7810,(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R Z5155 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),Z5986,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z7000 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z3873,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,(R (R Z5512 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R Z6270 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z7129,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z599,(R (R Z4463 u32 32) u96 96),Z599,Z599⟩,⟨(R u91 Z1372 91),(R (R Z5625 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u46 Z2349 46),(R Z6650 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3090,Z7297,Z3090,Z3090⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4969 u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5730,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2606,Z6890,Z2606,Z2606⟩,⟨Z3351,(R (R Z7478 u64 64) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3710,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1102,(R (R Z5246 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z6044,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),Z7038,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4112 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,(R Z5543 u106 106),Z1221,Z1221⟩,⟨(R Z2210 u47 47),(R Z6346 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2945 121),(R Z7172 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4504,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u91 Z1392 91),(R (R Z5642 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2365 46),Z6732,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7365,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z901,(R (R (R Z4990 u32 32) u79 79) u96 96),Z901,Z901⟩,⟨(R u1 Z1663 1),(R Z5772 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,⟨Z3422,(R Z7530 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7655,(R u65 Z27 65)⟩,⟨Z970,(R Z5033 u79 79),Z970,Z970⟩,⟨(R Z1762 u106 106),Z5821,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2709,Z6938,Z2709,Z2709⟩⟩,⟨⟨(R u14 Z248 14),Z3786,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1126,(R (R Z5343 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z6142,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2843 117),Z7069,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,(R (R Z4371 u32 32) u96 96),Z515,Z515⟩,⟨Z1299,(R (R Z5596 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2245,(R Z6470 u104 104),Z2245,Z2245⟩,⟨(R u57 Z3000 57),(R Z7201 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z707,Z4612,Z707,Z707⟩,⟨Z1474,(R Z5670 u106 106),Z1474,Z1474⟩,⟨Z2454,Z6779,Z2454,Z2454⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7428 u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,(R Z7747 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,Z5864,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6972,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z317,Z3833,Z317,Z317⟩,⟨Z1162,(R Z5381 u106 106),Z1162,Z1162⟩,⟨Z2033,(R Z6230 u64 64),Z2033,Z2033⟩,⟨Z2900,Z7107,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4441 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1329,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1329,Z1329⟩,⟨(R Z2289 u106 106),(R Z6568 u64 64),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,(R Z7256 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z783 u32 32),Z4683,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1507,Z5704,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3301,Z7453,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,Z7825,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z5998,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z7004,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3877,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1195,(R (R Z5516 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2126 121),(R Z6292 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R Z7136 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4467 u32 32) u96 96),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u91 Z1376 91),(R (R Z5630 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u46 Z2353 46),(R (R Z6670 u64 64) u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3094,(R Z7301 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z864,(R Z4978 u79 79),Z864,Z864⟩,⟨(R (R Z1552 u78 78) u96 96),Z5745,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2611,Z6894,Z2611,Z2611⟩,⟨Z3357,Z7496,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3722,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,Z5257,Z1107,Z1107⟩,⟨(R u117 Z1917 117),(R Z6077 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z7044,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4201 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),Z5559,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨(R u57 Z2949 57),Z7178,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4516 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5646 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u111 Z2428 111),Z6739,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7387 u64 64) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z913,(R Z4995 u79 79),Z913,Z913⟩,⟨(R u65 Z1694 65),(R Z5779 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6915,Z2666,Z2666⟩,⟨Z3428,Z7576,Z3428,Z3428⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35302 ok35302)
